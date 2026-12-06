/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.CoverDimensionLower
import EffectiveDimension.Optimal.CHNonoptimalSetDimension
import EffectiveDimension.Optimal.CHNonoptimalSetOracle
import EffectiveDimension.Oracle.LiteralLength
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Copied-coordinate density and the scheduled lower bound
Stull's square-separated copying blocks have upper coordinate density
at most 1-s. A schedule oracle computes their endpoints, permitting
finite decoding of donors with one literal bit per copied coordinate.
The extraction comparison is made with the same joined oracle on both
sides: the mixed-oracle formulation fails for arbitrary schedule
oracles that can encode donor information. This distinction is
required when using the point-to-set principle.
Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Lemmas 18 and 19 and Theorem 2.
-/
namespace Kolmogorov.PointToSet
open Filter
open scoped ENNReal Topology Computability BigOperators

/-- Computability of both block endpoints from a schedule oracle. Stull, Lemma 18, fixed schedule. -/
def ScheduleComputes (s : ℝ) (S : Set ℕ) : Prop := ComputableIn {charOracle S}
    (fun n : ℕ => (stullBlockStart s n, stullBlockEnd s n))

/-- The copied coordinates below a precision. Stull, Lemma 19, block occupation count. -/
noncomputable def coverCopiedPositions (s : ℝ) (r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range r).filter fun k =>
    ∃ n : ℕ, stullBlockStart s n ≤ k ∧ k < stullBlockEnd s n

/-- The copied-coordinate count equals the cardinality of the set of copied positions. Stull, Lemma 19. -/
theorem coverBlockCount_eq_copiedPositions (s : ℝ) (r : ℕ) : coverBlockCount s r = (coverCopiedPositions s r).card := by
  classical
  unfold coverBlockCount coverCopiedPositions
  rfl

/-- Up to the following block start, copied coordinates lie among the previous positions or in the current truncated block. Stull, Lemma 19, coordinate occupation. -/
theorem coverBlockCount_le_of_block_sharp
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (n r : ℕ)
    (hrleft : stullBlockStart s n ≤ r)
    (hrright : r ≤ stullBlockStart s (n + 1)) :
    coverBlockCount s r ≤ stullPreviousBlockEnd s n + (min r (stullBlockEnd s n) - stullBlockStart s n) := by
  classical
  let F := coverCopiedPositions s r
  let G := Finset.range (stullPreviousBlockEnd s n) ∪
    Finset.Ico (stullBlockStart s n) (min r (stullBlockEnd s n))
  have hsub : F ⊆ G := by
    intro k hk
    simp only [F, coverCopiedPositions, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkr, m, hmleft, hmright⟩
    by_cases hmn : m < n
    · apply Finset.mem_union.mpr
      left
      have hprev : stullBlockEnd s m ≤ stullPreviousBlockEnd s n := by
        cases n with
        | zero => omega
        | succ q =>
            simp only [stullPreviousBlockEnd_succ]
            exact (stullBlockEnd_strictMono hs hsone).monotone
              (by omega)
      exact Finset.mem_range.mpr (lt_of_lt_of_le hmright hprev)
    · have hmn' : n ≤ m := by omega
      have hmn : m = n := by
        by_contra hne
        have hnext : n + 1 ≤ m := by omega
        have hstart := (stullBlockStart_strictMono hs hsone).monotone hnext
        omega
      subst m
      apply Finset.mem_union.mpr
      right
      exact Finset.mem_Ico.mpr ⟨hmleft, lt_min hkr hmright⟩
  have hcard : F.card ≤ G.card := Finset.card_le_card hsub
  have hG : G.card ≤ stullPreviousBlockEnd s n + (min r (stullBlockEnd s n) - stullBlockStart s n) := by
    calc
      G.card ≤ (Finset.range (stullPreviousBlockEnd s n)).card + (Finset.Ico (stullBlockStart s n)
          (min r (stullBlockEnd s n))).card :=
        Finset.card_union_le _ _
      _ = _ := by simp only [Finset.card_range, Nat.card_Ico]
  calc
    coverBlockCount s r = F.card := by
      simp only [F, coverBlockCount_eq_copiedPositions]
    _ ≤ G.card := hcard
    _ ≤ _ := hG

/-- The number of copied coordinates in the current precision prefix is bounded by the previous endpoint plus the elapsed block time. Stull, Lemma 19. -/
theorem coverBlockCount_le_of_block
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (n r : ℕ) (hrleft : stullBlockStart s n ≤ r)
    (hrright : r ≤ stullBlockStart s (n + 1)) :
    coverBlockCount s r ≤ stullPreviousBlockEnd s n + (r - stullBlockStart s n) := by
  have h := coverBlockCount_le_of_block_sharp
    hs hsone n r hrleft hrright
  have hab := stullBlockStart_le_end hs hsone n
  omega

/-- At each block interval, copied positions occupy at most the fraction 1-s plus the preceding endpoint error. Stull, Lemma 19. -/
theorem coverBlockCount_le_linear_error
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (n r : ℕ) (hrleft : stullBlockStart s n ≤ r)
    (hrright : r ≤ stullBlockStart s (n + 1)) :
    (coverBlockCount s r : ℝ) ≤ (1 - s) * (r : ℝ) + (stullPreviousBlockEnd s n : ℝ) := by
  have hcount := coverBlockCount_le_of_block_sharp hs hsone n r hrleft hrright
  by_cases hrb : r ≤ stullBlockEnd s n
  · have hNat : coverBlockCount s r ≤ stullPreviousBlockEnd s n + (r - stullBlockStart s n) := by
      simpa only [min_eq_left hrb] using hcount
    have hReal := (Nat.cast_le (α := ℝ)).2 hNat
    rw [Nat.cast_add, Nat.cast_sub hrleft] at hReal
    have hFloor := stullBlock_copy_interval_bound hs n r hrb
    linarith only [hReal, hFloor]
  · have hbr : stullBlockEnd s n ≤ r := by omega
    have hab := stullBlockStart_le_end hs hsone n
    have hNat : coverBlockCount s r ≤ stullPreviousBlockEnd s n + (stullBlockEnd s n - stullBlockStart s n) := by
      simpa only [min_eq_right hbr] using hcount
    have hReal := (Nat.cast_le (α := ℝ)).2 hNat
    rw [Nat.cast_add, Nat.cast_sub hab] at hReal
    have hFloor := stullBlock_fresh_interval_bound hs hsone n r hbr
    linarith only [hReal, hFloor]
private theorem coverBlockInterval_exists
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (N r : ℕ) (hNr : stullBlockStart s N ≤ r) :
    ∃ n : ℕ, N ≤ n ∧ stullBlockStart s n ≤ r ∧ r < stullBlockStart s (n + 1) := by
  classical
  have hex : ∃ m : ℕ, r < stullBlockStart s m := by
    refine ⟨r, ?_⟩
    have h := stullBlockStart_index_le hs hsone r
    omega
  let m : ℕ := Nat.find hex
  have hm : r < stullBlockStart s m := Nat.find_spec hex
  have hNm : N < m := by
    by_contra h
    have hmN : m ≤ N := by omega
    have hmono := (stullBlockStart_strictMono hs hsone).monotone hmN
    omega
  let n : ℕ := m - 1
  have hnm : n + 1 = m := by dsimp only [n]; omega
  have hnlt : n < Nat.find hex := by change n < m; omega
  have hnstart : stullBlockStart s n ≤ r := le_of_not_gt (Nat.find_min hex hnlt)
  refine ⟨n, by omega, hnstart, ?_⟩
  rw [hnm]
  exact hm

/-- The copied positions have upper asymptotic density at most 1-s. Stull, Lemma 19. -/
theorem coverBlockDensity_holds
    {s : ℝ} (hs : 0 < s) (hsone : s < 1) :
    CoverBlockDensity s := by
  intro ε hε
  have hPrevEvent : ∀ᶠ n : ℕ in atTop, (stullPreviousBlockEnd s n : ℝ) / (stullBlockStart s n : ℝ) < ε := (tendsto_order.1
      (stullPreviousBlockEnd_ratio_tendsto hs hsone)).2 ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 hPrevEvent
  filter_upwards [eventually_ge_atTop (stullBlockStart s N)]
    with r hr
  obtain ⟨n, hnN, hleft, hright⟩ := coverBlockInterval_exists hs hsone N r hr
  have hcount := coverBlockCount_le_linear_error
    hs hsone n r hleft hright.le
  have haPos : (0 : ℝ) < (stullBlockStart s n : ℝ) := Nat.cast_pos.mpr (stullBlockStart_pos hs hsone n)
  have hsmall : (stullPreviousBlockEnd s n : ℝ) < ε * (stullBlockStart s n : ℝ) := (div_lt_iff₀ haPos).mp (hN n hnN)
  have har : (stullBlockStart s n : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hleft
  have herror : ε * (stullBlockStart s n : ℝ) ≤ ε * (r : ℝ) := mul_le_mul_of_nonneg_left har hε.le
  nlinarith only [hcount, hsmall, herror]

/-- A natural number encodes the pair of schedule endpoints at one block index. Stull, Lemma 18. -/
private noncomputable def coverScheduleCode (s : ℝ) (n : ℕ) : ℕ := Nat.pair (stullBlockStart s n) (stullBlockEnd s n)

/-- The exact graph of the endpoint code, given as an oracle. Stull, Lemma 18. -/
private noncomputable def coverScheduleOracle (s : ℝ) : Set ℕ := {z | (Nat.unpair z).2 = coverScheduleCode s (Nat.unpair z).1}

/-- Any fixed slope has an oracle that computes both block endpoints. Stull, Lemma 18, oracle representation. -/
theorem exists_scheduleOracle (s : ℝ) : ∃ S : Set ℕ, ScheduleComputes s S := by
  classical
  let S : Set ℕ := coverScheduleOracle s
  have hpair : Computable
      (fun p : ℕ × ℕ => Nat.pair p.1 p.2) :=
    (Primrec₂.natPair.comp Primrec.fst Primrec.snd).to_comp
  have hquery : PartrecIn {charOracle S}
      (fun p : ℕ × ℕ => charOracle S (Nat.pair p.1 p.2)) :=
    PartrecIn.comp (PartrecIn.oracle _ (Set.mem_singleton _))
      hpair.computableIn
  have htest : ComputableIn₂ {charOracle S}
      (fun (_ : ℕ × ℕ) (v : ℕ) => decide (v = 1)) := by
    exact (PrimrecPred.decide
      (PrimrecRel.comp Primrec.eq Primrec.snd
        (Primrec.const 1))).to₂.to_comp.computableIn₂
  let E : ℕ →. ℕ := fun r =>
    Nat.rfind (fun n =>
      (charOracle S (Nat.pair r n)).map
        (fun v => decide (v = 1)))
  have hE : PartrecIn {charOracle S} E := PartrecIn.rfind (hquery.map htest).to₂
  have hmem (r : ℕ) : coverScheduleCode s r ∈ E r := by
    apply Nat.mem_rfind.mpr
    constructor
    · simp [S, coverScheduleOracle, charOracle, Nat.unpair_pair]
    · intro m hm
      have hne : coverScheduleCode s r ≠ m := Nat.ne_of_gt hm
      simp [S, coverScheduleOracle, charOracle, Nat.unpair_pair, hne.symm]
  have hcode : ComputableIn {charOracle S} (coverScheduleCode s) := PartrecIn.of_eq_tot hE hmem
  have hdecode := (Primrec.unpair.to_comp.computableIn (O := {charOracle S})).comp hcode
  refine ⟨S, ?_⟩
  exact hdecode.of_eq fun n => by
    simp only [coverScheduleCode, Nat.unpair_pair]

/-- Binary-prefix complexity divided by precision is nonnegative. Stull, Lemma 19, lower rate. -/
theorem coverScheduledStreamRate_nonneg
    (A : Set ℕ) (w : ℕ → Bool) (r : ℕ) :
    0 ≤ (oracleComplexity A (binaryPrefix w r) : ℝ) / (r : ℝ) := by
  positivity

/-- Binary-prefix complexity has eventually bounded normalized rate. Stull, Lemma 19, finite coding upper bound. -/
theorem coverScheduledStreamRate_eventually_bounded
    (A : Set ℕ) (w : ℕ → Bool) :
    ∀ᶠ r : ℕ in atTop, (oracleComplexity A (binaryPrefix w r) : ℝ) / (r : ℝ) ≤ 3 := by
  obtain ⟨c, hc⟩ := oracleComplexity_le_length_add_log A
  have hlog := stullCopiedBlock_logarithm_tendsto_zero.const_mul (2 : ℝ)
  have hlogEvent : ∀ᶠ r : ℕ in atTop, 2 * (Real.logb 2 ((r : ℝ) + 2) / (r : ℝ)) < 1 := (tendsto_order.1 hlog).2 1 (by norm_num)
  have hconst : Tendsto (fun r : ℕ => c / (r : ℝ))
      atTop (𝓝 0) :=
    Tendsto.const_div_atTop tendsto_natCast_atTop_atTop c
  have hconstEvent : ∀ᶠ r : ℕ in atTop, c / (r : ℝ) < 1 := (tendsto_order.1 hconst).2 1 (by norm_num)
  filter_upwards [hlogEvent, hconstEvent, eventually_ge_atTop (1 : ℕ)] with r hlogr hcr hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hword := hc (binaryPrefix w r)
  rw [binaryPrefix_length] at hword
  have hdiv := div_le_div_of_nonneg_right hword hrpos.le
  simp only [add_div] at hdiv
  have hself : (r : ℝ) / (r : ℝ) = 1 := div_self hrpos.ne'
  rw [hself] at hdiv
  have hlogMono : Real.logb 2 ((r : ℝ) + 1) ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    linarith
  have hscale : 2 * Real.logb 2 ((r : ℝ) + 1) / (r : ℝ) ≤ 2 * (Real.logb 2 ((r : ℝ) + 2) / (r : ℝ)) := by
    calc
      _ ≤ 2 * Real.logb 2 ((r : ℝ) + 2) / (r : ℝ) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlogMono
            (by norm_num : (0 : ℝ) ≤ 2)) hrpos.le
      _ = _ := by ring
  linarith only [hdiv, hscale, hlogr, hcr]

/-- The normalized binary-prefix complexity sequence is cobounded with respect to the reversed order. Stull, Lemma 19. -/
theorem coverScheduledStreamRate_isCobounded
    (A : Set ℕ) (w : ℕ → Bool) :
    Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun r : ℕ =>
        (oracleComplexity A (binaryPrefix w r) : ℝ) / (r : ℝ)) := by
  change ∃ b : ℝ, ∀ a : ℝ, (∀ᶠ r : ℕ in atTop, (oracleComplexity A (binaryPrefix w r) : ℝ) / (r : ℝ) ≥ a) → b ≥ a
  refine ⟨3, ?_⟩
  intro a ha
  obtain ⟨r, hr, ha'⟩ := ((coverScheduledStreamRate_eventually_bounded A w).and ha).exists
  exact ha'.trans hr

/-- The normalized binary-prefix complexity sequence is bounded below. Stull, Lemma 19. -/
theorem coverScheduledStreamRate_isBounded
    (A : Set ℕ) (w : ℕ → Bool) :
    Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun r : ℕ =>
        (oracleComplexity A (binaryPrefix w r) : ℝ) / (r : ℝ)) := by
  exact isBoundedUnder_of_eventually_ge
    (Eventually.of_forall (coverScheduledStreamRate_nonneg A w))

/-- The fixed schedule oracle permits lower-dimension transfer when the donor and splice complexity are compared relative to the same joined oracle. Stull, Lemma 19. -/
theorem coverSplice_lowerDimension_of_scheduled_extraction
    {s q : ℝ}
    (hDensity : CoverBlockDensity s)
    (S : Set ℕ)
    (hExtract : ∀ (A : Set ℕ) (own T : ℕ → Bool), ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, (oracleComplexity (oracleJoin A S) (binaryPrefix own r) : ℝ) ≤ (oracleComplexity (oracleJoin A S)
            (binaryPrefix (coverSplice s own T) r) : ℝ) +
          (coverBlockCount s r : ℝ) +
          C * (Real.logb 2 ((r : ℝ) + 2) + 1) + C)
    (A : Set ℕ) (own T : ℕ → Bool)
    (hq : CoverDonorDimension A S own q) :
    q - (1 - s) ≤ coverStreamLowerDimension (oracleJoin A S)
        (coverSplice s own T) := by
  let J : Set ℕ := oracleJoin A S
  obtain ⟨C, _, hcost⟩ := hExtract A own T
  have hdonor : q < Filter.liminf (fun r : ℕ =>
        (oracleComplexity J (binaryPrefix own r) : ℝ) / (r : ℝ))
          atTop := by
    simpa only [CoverDonorDimension, coverStreamLowerDimension, J] using hq
  have hdonorEvent : ∀ᶠ r : ℕ in atTop, q < (oracleComplexity J (binaryPrefix own r) : ℝ) / (r : ℝ) := eventually_lt_of_lt_liminf hdonor
      (coverScheduledStreamRate_isBounded J own)
  have hrate : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop, (coverBlockCount s r : ℝ) / (r : ℝ) ≤ 1 - s + ε := by
    intro ε hε
    filter_upwards [hDensity ε hε, eventually_ge_atTop (1 : ℕ)]
      with r hr hr0
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
    exact (div_le_iff₀ hrpos).2 hr
  have hlog : Tendsto (fun r : ℕ =>
        (C * (Real.logb 2 ((r : ℝ) + 2) + 1) + C) / (r : ℝ))
        atTop (𝓝 0) := by
    convert coverLogarithmicQuotient_tendsto_zero C (2 * C) using 1
    funext r
    ring
  have htail : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop, q - (1 - s) - ε < (oracleComplexity J
              (binaryPrefix (coverSplice s own T) r) : ℝ) / (r : ℝ) := by
    intro ε hε
    have hδ : 0 < ε / 2 := by linarith
    have hlogEvent : ∀ᶠ r : ℕ in atTop, (C * (Real.logb 2 ((r : ℝ) + 2) + 1) + C) / (r : ℝ) < ε / 2 := (tendsto_order.1 hlog).2 (ε / 2) hδ
    filter_upwards [hdonorEvent, hrate (ε / 2) hδ, hlogEvent, eventually_ge_atTop (1 : ℕ)]
      with r hdonorAt hcountAt herrorAt hr
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hcostScaled : (oracleComplexity J (binaryPrefix own r) : ℝ) / (r : ℝ) ≤ (oracleComplexity J
            (binaryPrefix (coverSplice s own T) r) : ℝ) / (r : ℝ) +
          (coverBlockCount s r : ℝ) / (r : ℝ) +
          (C * (Real.logb 2 ((r : ℝ) + 2) + 1) + C) / (r : ℝ) := by
      calc
        _ ≤ ((oracleComplexity J
              (binaryPrefix (coverSplice s own T) r) : ℝ) +
              (coverBlockCount s r : ℝ) +
              C * (Real.logb 2 ((r : ℝ) + 2) + 1) + C) / (r : ℝ) :=
          div_le_div_of_nonneg_right (hcost r) hrpos.le
        _ = _ := by ring
    linarith only [hdonorAt, hcountAt, herrorAt, hcostScaled]
  change q - (1 - s) ≤ Filter.liminf
    (fun r : ℕ =>
      (oracleComplexity J
        (binaryPrefix (coverSplice s own T) r) : ℝ) / (r : ℝ)) atTop
  apply (le_liminf_iff
    (coverScheduledStreamRate_isCobounded J (coverSplice s own T))
    (coverScheduledStreamRate_isBounded J (coverSplice s own T))).2
  intro y hy
  have hε : 0 < q - (1 - s) - y := by linarith
  simpa only [sub_sub_cancel_left] using
    (htail (q - (1 - s) - y) hε).mono
      (fun r hr => by
        have heq : q - (1 - s) - (q - (1 - s) - y) = y := by ring
        simpa only [heq] using hr)
private theorem scheduledOnePrefix_computable : Computable (binaryPrefix (fun _ => true)) := by
  have h := Primrec.list_map
    (Primrec.list_range : Primrec (List.range : ℕ → List ℕ))
    (Primrec₂.const true)
  exact h.to_comp.of_eq fun _ => rfl
private theorem scheduledStream_canonical_of_positiveDimension
    (A : Set ℕ) (w : ℕ → Bool)
    (hpos : 0 < coverStreamLowerDimension A w) :
    HasCanonicalBinaryExpansion w := by
  intro N
  by_contra hnone
  push Not at hnone
  have hall : ∀ i : ℕ, N ≤ i → w i = true := by
    intro i hi
    cases hw : w i with
    | false => exact False.elim (hnone i hi hw)
    | true => rfl
  obtain ⟨C, hC, hbound⟩ := stullCopiedBlock_binaryPrefix_upper A (fun _ => true)
      scheduledOnePrefix_computable.computableIn
  have hUpperEvent : ∀ᶠ r : ℕ in atTop, (oracleComplexity A (binaryPrefix w r) : ℝ) / (r : ℝ) ≤ ((N : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ) := by
    filter_upwards [eventually_ge_atTop (N + 1)] with r hr
    have hNr : N ≤ r := by omega
    have hrpos : (0 : ℝ) < (r : ℝ) := by
      exact_mod_cast (show 0 < r by omega)
    exact div_le_div_of_nonneg_right
      (hbound w N r hNr (fun i hi _ => hall i hi)) hrpos.le
  have hUpperRate : Tendsto (fun r : ℕ =>
      ((N : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ)) atTop (𝓝 0) := by
    convert coverLogarithmicQuotient_tendsto_zero C ((N : ℝ) + C) using 1
    funext r
    ring
  have hhalf : 0 < coverStreamLowerDimension A w / 2 := by
    positivity
  have hbelow : ∀ᶠ r : ℕ in atTop, coverStreamLowerDimension A w / 2 < (oracleComplexity A (binaryPrefix w r) : ℝ) / (r : ℝ) := by
    apply eventually_lt_of_lt_liminf
    · change coverStreamLowerDimension A w / 2 < coverStreamLowerDimension A w
      linarith only [hpos]
    · exact coverScheduledStreamRate_isBounded A w
  have habove : ∀ᶠ r : ℕ in atTop, ((N : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ) < coverStreamLowerDimension A w / 2 := (tendsto_order.1 hUpperRate).2 _ hhalf
  obtain ⟨r, hbelowAt, haboveAt, hboundAt⟩ := (hbelow.and (habove.and hUpperEvent)).exists
  linarith only [hbelowAt, haboveAt, hboundAt]
private theorem scheduledStream_point_lower
    (A B : Set ℕ)
    (hAB : charOracle A ≤ᵀ charOracle B)
    (w : ℕ → Bool) (hw : HasCanonicalBinaryExpansion w)
    (q : ℝ)
    (hq : q ≤ coverStreamLowerDimension B w) :
    ENNReal.ofReal q ≤ (staticPointDimensions (euclideanPresentation 1) A
        (coverBinaryPoint w)).1 := by
  obtain ⟨cMono, hMono⟩ := oracle_monotonicity A B hAB
  obtain ⟨C, hC, hCompare⟩ := stullBinaryPrefix_precision_equiv A
  have herror : Tendsto (fun r : ℕ =>
      (C * Real.logb 2 ((r : ℝ) + 2) + C + (cMono : ℝ)) / (r : ℝ)) atTop (𝓝 0) := by
    convert coverLogarithmicQuotient_tendsto_zero C (C + (cMono : ℝ))
      using 1
    funext r
    ring
  apply pinnedDyadicLowerDimension_of_eventual
  intro ε hε
  have hδ : 0 < ε / 2 := by linarith
  have hqEvent : ∀ᶠ r : ℕ in atTop, q - ε / 2 < (oracleComplexity B (binaryPrefix w r) : ℝ) / (r : ℝ) := by
    apply eventually_lt_of_lt_liminf
    · exact lt_of_lt_of_le (by linarith : q - ε / 2 < q) hq
    · exact coverScheduledStreamRate_isBounded B w
  have herrorEvent : ∀ᶠ r : ℕ in atTop, (C * Real.logb 2 ((r : ℝ) + 2) + C + (cMono : ℝ)) / (r : ℝ) < ε / 2 := (tendsto_order.1 herror).2 _ hδ
  have hEvent := (hqEvent.and herrorEvent).and (eventually_ge_atTop (1 : ℕ))
  have hpointwise : ∀ᶠ r : ℕ in atTop, (q - ε) * (r : ℝ) ≤ (precisionComplexityNat (euclideanPresentation 1) A
          (euclideanOne (binaryReal w)) (dyadicRadius r) : ℝ) := by
    refine hEvent.mono ?_
    intro r hAt
    rcases hAt with ⟨⟨hqAt, herrAt⟩, hrone⟩
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrone
    have hprefix : (q - ε / 2) * (r : ℝ) < (oracleComplexity B (binaryPrefix w r) : ℝ) := (lt_div_iff₀ hrpos).mp hqAt
    have herr : C * Real.logb 2 ((r : ℝ) + 2) + C + (cMono : ℝ) < (ε / 2) * (r : ℝ) := (div_lt_iff₀ hrpos).mp herrAt
    have hMonoNat := hMono (binaryPrefix w r)
    have hMonoReal : (oracleComplexity B (binaryPrefix w r) : ℝ) ≤ (oracleComplexity A (binaryPrefix w r) : ℝ) + (cMono : ℝ) := by
      exact_mod_cast hMonoNat
    have hBits := (abs_le.mp (hCompare w hw r hrone)).2
    nlinarith only [hprefix, herr, hMonoReal, hBits]
  exact eventually_atTop.1 hpointwise

/-- A full-dimensional donor family supplies the lower Hausdorff dimension bound when extraction uses a fixed schedule oracle. Stull, Lemma 19 and Theorem 2. -/
theorem coverSet_hausdorff_lower_scheduled
    {s : ℝ} (hs : 0 < s)
    (hDensity : CoverBlockDensity s) (S : Set ℕ)
    (hExtract : ∀ (A : Set ℕ) (own T : ℕ → Bool), ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, (oracleComplexity (oracleJoin A S) (binaryPrefix own r) : ℝ) ≤ (oracleComplexity (oracleJoin A S)
            (binaryPrefix (coverSplice s own T) r) : ℝ) +
          (coverBlockCount s r : ℝ) +
          C * (Real.logb 2 ((r : ℝ) + 2) + 1) + C)
    (X : CoverFullDimensionFamily)
    (E : Set (EuclideanSpace ℝ (Fin 1)))
    (hcontains : ∀ own ∈ X.donors, ∃ T : ℕ → Bool, coverBinaryPoint (coverSplice s own T) ∈ E)
    (hdonor : ∀ A q, q < 1 → ∃ own ∈ X.donors, CoverDonorDimension A S own q) :
    ENNReal.ofReal s ≤ _root_.dimH E := by
  rw [classicalPointToSet (euclideanPresentation 1) E]
  refine le_iInf fun A => ?_
  apply le_of_forall_lt
  intro z hz
  have hzfinite : z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz.le
  have hzcast : z = ENNReal.ofReal z.toReal := (ENNReal.ofReal_toReal hzfinite).symm
  have hzreal : z.toReal < s := by
    have hz' : ENNReal.ofReal z.toReal < ENNReal.ofReal s := by
      calc
        ENNReal.ofReal z.toReal = z := ENNReal.ofReal_toReal hzfinite
        _ < ENNReal.ofReal s := hz
    exact (ENNReal.ofReal_lt_ofReal_iff hs).mp hz'
  let q : ℝ := 1 - (s - z.toReal) / 2
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hz0 : 0 ≤ z.toReal := ENNReal.toReal_nonneg
  have hqpos : 1 - s < q := by
    dsimp only [q]
    linarith only [hs, hz0]
  have hzq : z.toReal < q - (1 - s) := by
    dsimp only [q]
    linarith only [hzreal]
  obtain ⟨own, hown, hqDonor⟩ := hdonor A q hq1
  obtain ⟨T, hT⟩ := hcontains own hown
  have hLow := coverSplice_lowerDimension_of_scheduled_extraction
    hDensity S hExtract A own T hqDonor
  have hPositive : 0 < coverStreamLowerDimension (oracleJoin A S)
        (coverSplice s own T) := by
    have hp : 0 < q - (1 - s) := sub_pos.mpr hqpos
    exact hp.trans_le hLow
  have hCanonical := scheduledStream_canonical_of_positiveDimension
      (oracleJoin A S) (coverSplice s own T) hPositive
  have hPoint := scheduledStream_point_lower
      A (oracleJoin A S) (oracle_joins A S)
      (coverSplice s own T) hCanonical (q - (1 - s)) hLow
  have hSup : ENNReal.ofReal (q - (1 - s)) ≤ (⨆ x ∈ E, (staticPointDimensions (euclideanPresentation 1) A x).1) := hPoint.trans (le_iSup_of_le (coverBinaryPoint (coverSplice s own T))
      (le_iSup_of_le hT le_rfl))
  rw [hzcast]
  exact lt_of_lt_of_le
    ((ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hqpos)).mpr hzq)
    hSup

end Kolmogorov.PointToSet
