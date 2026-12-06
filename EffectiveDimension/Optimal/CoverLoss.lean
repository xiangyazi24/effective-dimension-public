/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.CoverDimensionLower
import EffectiveDimension.Optimal.CHNonoptimalSetBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Precision-complexity loss from copied donor words

D. M. Stull, *Optimal Oracles for Point-to-Set Principles*,
Lemmas 18 and 20, the later-point nonoptimality argument.

At every table hit, an endpoint prefix of the splice contains a full
initial word of the selected donor. The substring-revelation inequality
bounds the information saved by an oracle that computes this donor. Since
the donor has lower prefix dimension above one half and the copying-block
density tends to 1-s, the gain exceeds a fixed positive linear fraction
of the endpoint precision at all sufficiently late hits.

The conclusion assumes an infinitely often hitting table and an oracle
computing the donor, as required for the late-output case of the covering
construction. It does not construct these objects or prove nonoptimality
for the entire set. The module is written in the project's dyadic
Euclidean prefix-complexity convention.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology Computability

/-- The prefix of a donor selected by the length of an interval.
Stull, Lemma 18, substring-revelation formula. -/
private def coverIntervalDonorWord
    (d : ℕ → Bool) (a b : ℕ) : BitString :=
  binaryPrefix d (b - a)

/-- An oracle computing donor prefixes computes the word selected
by any two natural-number endpoints.
Stull, Lemma 18, substring-revelation formula. -/
private theorem coverIntervalDonorWord_computableIn
    (B : Set ℕ) (d : ℕ → Bool)
    (hd : ComputableIn {charOracle B} (fun k => binaryPrefix d k)) :
    ComputableIn {charOracle B}
      (fun ab : ℕ × ℕ => coverIntervalDonorWord d ab.1 ab.2) := by
  have hfirst : Computable (fun ab : ℕ × ℕ => ab.1) := Computable.fst
  have hsecond : Computable (fun ab : ℕ × ℕ => ab.2) := Computable.snd
  have hdiff := Computable₂.comp Primrec.nat_sub.to_comp hsecond hfirst
  have h := hd.comp hdiff.computableIn
  exact h.of_eq (fun _ => rfl)

/-- At a table hit, the suffix of the splice prefix beginning at
the copying-block start is the corresponding donor's initial word.
Stull, Lemma 18, finite-word hit identity. -/
theorem coverSplice_hit_prefix
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (own T d : ℕ → Bool) (n : ℕ)
    (hmatch : tableBlock (coverBlockLength s) T n =
      tableInitialWord d (coverBlockLength s n)) :
    (binaryPrefix (coverSplice s own T)
      (stullBlockEnd s n)).drop (stullBlockStart s n) =
        binaryPrefix d (coverBlockLength s n) := by
  let a : ℕ := stullBlockStart s n
  let b : ℕ := stullBlockEnd s n
  have hab : a ≤ b := stullBlockStart_le_end hs hsone n
  have hcopy := (coverSplice_hit hs hsone own T d n
    (by simpa only [tableInitialWord] using hmatch)).2
  have hsplit :
      binaryPrefix (coverSplice s own T) b =
        binaryPrefix (coverSplice s own T) a ++
        (List.range (b - a)).map
          (fun j => coverSplice s own T (a + j)) := by
    unfold binaryPrefix
    calc
      (List.range b).map (coverSplice s own T) =
          (List.range (a + (b - a))).map (coverSplice s own T) := by
            rw [Nat.add_sub_of_le hab]
      _ = (List.range a).map (coverSplice s own T) ++
          (List.range (b - a)).map
            (fun j => coverSplice s own T (a + j)) := by
            rw [List.range_add, List.map_append, List.map_map]
            rfl
  change (binaryPrefix (coverSplice s own T) b).drop a =
    binaryPrefix d (b - a)
  rw [hsplit, List.drop_left' (by simp only [binaryPrefix_length])]
  change (List.range (b - a)).map
      (fun j => coverSplice s own T (a + j)) =
        (List.range (b - a)).map d
  apply List.map_congr_left
  intro j hj
  have hj' : j < coverBlockLength s n := by
    simpa only [coverBlockLength, a, b] using List.mem_range.mp hj
  exact hcopy j hj'

/-- The copied donor prefix provides a lower bound on the reduction
in string complexity at a hit endpoint. The constants precede the
spliced stream, table, and block index.
Stull, Lemma 18, formula (1). -/
theorem coverSplice_hit_stringLoss
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (A B : Set ℕ) (d : ℕ → Bool)
    (hd : ComputableIn {charOracle B} (fun k => binaryPrefix d k)) :
    ∃ C cB : ℝ, 0 ≤ C ∧ 0 ≤ cB ∧
      ∀ (own T : ℕ → Bool) (n : ℕ),
        tableBlock (coverBlockLength s) T n =
          tableInitialWord d (coverBlockLength s n) →
        (oracleComplexity A
          (binaryPrefix (coverSplice s own T) (stullBlockEnd s n)) : ℝ) -
          (oracleComplexity (oracleJoin A B)
            (binaryPrefix (coverSplice s own T) (stullBlockEnd s n)) : ℝ) ≥
          (oracleComplexity A (binaryPrefix d (coverBlockLength s n)) : ℝ) -
            C * (Real.logb 2 ((stullBlockEnd s n : ℝ) + 2) + 1) - cB := by
  obtain ⟨C, cB, hC, hcB, hcost⟩ :=
    oracleComplexity_substring_revelation_of_computable_endpoints
      A B (coverIntervalDonorWord d)
      (coverIntervalDonorWord_computableIn B d hd)
  refine ⟨C, cB, hC, hcB, ?_⟩
  intro own T n hmatch
  let p : BitString :=
    binaryPrefix (coverSplice s own T) (stullBlockEnd s n)
  have hp : p.length = stullBlockEnd s n :=
    binaryPrefix_length (coverSplice s own T) (stullBlockEnd s n)
  have hab : stullBlockStart s n ≤ stullBlockEnd s n :=
    stullBlockStart_le_end hs hsone n
  have hsegment :
      coverIntervalDonorWord d (stullBlockStart s n) (stullBlockEnd s n) =
        p.drop (stullBlockStart s n) := by
    dsimp only [coverIntervalDonorWord, p]
    exact (coverSplice_hit_prefix hs hsone own T d n hmatch).symm
  have hbound := hcost p (stullBlockStart s n)
    (stullBlockEnd s n) hp hab hsegment
  rw [← hsegment] at hbound
  dsimp only [coverIntervalDonorWord, p] at hbound
  exact hbound

/-- The scheduled copying-block lengths grow without bound.
Stull, Lemmas 18 and 19, endpoint ratio and growth. -/
theorem coverBlockLength_tendsto_atTop
    {s : ℝ} (hs : 0 < s) (hsone : s < 1) :
    Tendsto (coverBlockLength s) atTop atTop := by
  have hb := stullBlockEnd_tendsto_atTop hs hsone
  have hratio := stullBlock_ratio_tendsto hs hsone
  have hmid : s < (s + 1) / 2 := by linarith
  have hratioEvent : ∀ᶠ n : ℕ in atTop,
      (stullBlockStart s n : ℝ) / (stullBlockEnd s n : ℝ) <
        (s + 1) / 2 :=
    (tendsto_order.1 hratio).2 _ hmid
  have hc : 0 < (1 - s) / 2 := by linarith
  apply tendsto_atTop.2
  intro M
  obtain ⟨K, hK⟩ := exists_nat_gt ((M : ℝ) / ((1 - s) / 2))
  filter_upwards [hratioEvent,
    hb.eventually (eventually_ge_atTop K)] with n hr hn
  have hab := stullBlockStart_le_end hs hsone n
  have hbpos : (0 : ℝ) < (stullBlockEnd s n : ℝ) :=
    Nat.cast_pos.mpr (stullBlockEnd_pos hs hsone n)
  have hscaled := (div_lt_iff₀ hbpos).mp hr
  have hlen :
      ((1 - s) / 2) * (stullBlockEnd s n : ℝ) <
        (coverBlockLength s n : ℝ) := by
    dsimp only [coverBlockLength]
    rw [Nat.cast_sub hab]
    nlinarith only [hscaled]
  have hKn : (K : ℝ) ≤ (stullBlockEnd s n : ℝ) :=
    by exact_mod_cast hn
  have hMK : (M : ℝ) < ((1 - s) / 2) * (K : ℝ) := by
    have h := (div_lt_iff₀ hc).mp hK
    linarith only [h]
  have hKscaled := mul_le_mul_of_nonneg_left hKn hc.le
  have hMreal : (M : ℝ) ≤ (coverBlockLength s n : ℝ) := by
    linarith only [hMK, hKscaled, hlen]
  exact_mod_cast hMreal

/-- The constant-one stream has a computable family of finite
binary prefixes. Stull, Lemma 18, binary expansion convention. -/
private theorem coverOneStreamPrefix_computable :
    Computable (binaryPrefix (fun _ : ℕ => true)) := by
  have h := Primrec.list_map
    (Primrec.list_range : Primrec (List.range : ℕ → List ℕ))
    (Primrec₂.const true)
  exact h.to_comp.of_eq (fun _ => rfl)

/-- Positive lower prefix dimension excludes eventually-one expansions.
Stull, Lemma 18, canonical binary coding. -/
private theorem coverDonor_canonical_of_positiveDimension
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
  obtain ⟨C, hC, hbound⟩ :=
    stullCopiedBlock_binaryPrefix_upper A (fun _ => true)
      coverOneStreamPrefix_computable.computableIn
  have hUpperEvent : ∀ᶠ r : ℕ in atTop,
      (oracleComplexity A (binaryPrefix w r) : ℝ) / (r : ℝ) ≤
        ((N : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C) /
          (r : ℝ) := by
    filter_upwards [eventually_ge_atTop (N + 1)] with r hr
    have hNr : N ≤ r := by omega
    have hrpos : (0 : ℝ) < (r : ℝ) := by
      exact_mod_cast (show 0 < r by omega)
    exact div_le_div_of_nonneg_right
      (hbound w N r hNr (fun i hi _ => hall i hi)) hrpos.le
  have hUpperRate : Tendsto (fun r : ℕ =>
      ((N : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C) /
        (r : ℝ)) atTop (𝓝 0) := by
    convert coverLogarithmicQuotient_tendsto_zero C ((N : ℝ) + C) using 1
    funext r
    ring
  have hhalf : 0 < coverStreamLowerDimension A w / 2 := by
    positivity
  have hbelow : ∀ᶠ r : ℕ in atTop,
      coverStreamLowerDimension A w / 2 <
        (oracleComplexity A (binaryPrefix w r) : ℝ) / (r : ℝ) := by
    apply eventually_lt_of_lt_liminf
    · change coverStreamLowerDimension A w / 2 <
        coverStreamLowerDimension A w
      linarith only [hpos]
    · exact isBoundedUnder_of_eventually_ge
        (Eventually.of_forall (fun r : ℕ => by positivity))
  have habove : ∀ᶠ r : ℕ in atTop,
      ((N : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C) /
        (r : ℝ) < coverStreamLowerDimension A w / 2 :=
    (tendsto_order.1 hUpperRate).2 _ hhalf
  obtain ⟨r, hbelowAt, haboveAt, hboundAt⟩ :=
    (hbelow.and (habove.and hUpperEvent)).exists
  linarith only [hbelowAt, haboveAt, hboundAt]

/-- Repeated matches of a donor possessing a zero bit force the
spliced stream to have zeros at arbitrarily late positions.
Stull, Lemma 18, canonical binary representation. -/
private theorem coverSplice_canonical_of_hits
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (own T d : ℕ → Bool)
    (hd : HasCanonicalBinaryExpansion d)
    (hhit : ∀ N : ℕ, ∃ n > N,
      tableBlock (coverBlockLength s) T n =
        tableInitialWord d (coverBlockLength s n)) :
    HasCanonicalBinaryExpansion (coverSplice s own T) := by
  obtain ⟨j, _, hj⟩ := hd 0
  have hlen := coverBlockLength_tendsto_atTop hs hsone
  intro N
  obtain ⟨L, hL⟩ := eventually_atTop.1
    (hlen.eventually (eventually_ge_atTop (j + 1)))
  obtain ⟨n, hn, hmatch⟩ := hhit (max N L)
  have hnL : L ≤ n := by omega
  have hnN : N ≤ n := by omega
  have hjlen : j < coverBlockLength s n := by
    have h := hL n hnL
    omega
  have hstart := stullBlockStart_index_le hs hsone n
  refine ⟨stullBlockStart s n + j, by omega, ?_⟩
  exact (coverSplice_hit hs hsone own T d n
    (by simpa only [tableInitialWord] using hmatch)).2 j hjlen |>.trans hj

/-- At arbitrarily late copying-block endpoints, revealing a donor of
relative lower dimension greater than one half saves a linear amount
of precision complexity. The positive loss is min(s,1-s)/8 and the
auxiliary oracle may be joined to the arbitrary base oracle.
Stull, Lemma 20, later-point nonoptimality argument. -/
theorem coverSplice_precisionLoss_frequently
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (own T d : ℕ → Bool) (A B : Set ℕ)
    (hd : ComputableIn {charOracle B} (fun k => binaryPrefix d k))
    (hDim : CoverDonorDimension A (∅ : Set ℕ) d (1 / 2))
    (hhit : ∀ N : ℕ, ∃ n > N,
      tableBlock (coverBlockLength s) T n =
        tableInitialWord d (coverBlockLength s n)) :
    ∃ᶠ r : ℕ in atTop,
      (precisionComplexityNat (euclideanPresentation 1)
        (oracleJoin A B) (coverBinaryPoint (coverSplice s own T))
        (dyadicRadius r) : ℝ) +
        (min s (1 - s) / 8) * (r : ℝ) <
      (precisionComplexityNat (euclideanPresentation 1) A
        (coverBinaryPoint (coverSplice s own T)) (dyadicRadius r) : ℝ) := by
  let y : ℕ → Bool := coverSplice s own T
  let ε : ℝ := min s (1 - s) / 8
  have hsrem : 0 < 1 - s := by linarith
  have hmin : 0 < min s (1 - s) := lt_min hs hsrem
  have hε : 0 < ε := by
    dsimp only [ε]
    exact div_pos hmin (by norm_num)
  have hεBound : 2 * ε ≤ (1 - s) / 4 := by
    have h := min_le_right s (1 - s)
    dsimp only [ε]
    linarith only [h]
  have hlen := coverBlockLength_tendsto_atTop hs hsone
  have hdimPos : 0 < coverStreamLowerDimension
      (oracleJoin A (∅ : Set ℕ)) d := by
    change (1 / 2 : ℝ) <
      coverStreamLowerDimension (oracleJoin A (∅ : Set ℕ)) d at hDim
    linarith only [hDim]
  have hdCanonical :=
    coverDonor_canonical_of_positiveDimension
      (oracleJoin A (∅ : Set ℕ)) d hdimPos
  have hyCanonical := coverSplice_canonical_of_hits
    hs hsone own T d hdCanonical hhit
  obtain ⟨C, cB, hC, hcB, hLoss⟩ :=
    coverSplice_hit_stringLoss hs hsone A B d hd
  obtain ⟨cA, hcA, hGridA⟩ :=
    stullBinaryPrefix_precision_equiv A
  obtain ⟨cR, hcR, hGridR⟩ :=
    stullBinaryPrefix_precision_equiv (oracleJoin A B)
  obtain ⟨cMono, hMono⟩ :=
    oracle_monotonicity A (oracleJoin A (∅ : Set ℕ))
      (oracle_joins A (∅ : Set ℕ))
  have hb := stullBlockEnd_tendsto_atTop hs hsone
  have hratio := stullBlock_ratio_tendsto hs hsone
  have hmid : s < (s + 1) / 2 := by linarith only [hsone]
  have hratioEvent : ∀ᶠ n : ℕ in atTop,
      (stullBlockStart s n : ℝ) / (stullBlockEnd s n : ℝ) <
        (s + 1) / 2 :=
    (tendsto_order.1 hratio).2 _ hmid
  have hrate :
      (1 / 2 : ℝ) < Filter.liminf
        (fun k : ℕ =>
          (oracleComplexity (oracleJoin A (∅ : Set ℕ))
            (binaryPrefix d k) : ℝ) / (k : ℝ)) atTop := by
    simpa only [CoverDonorDimension, coverStreamLowerDimension] using hDim
  have hbounded :
      Filter.IsBoundedUnder (· ≥ ·) atTop
        (fun k : ℕ =>
          (oracleComplexity (oracleJoin A (∅ : Set ℕ))
            (binaryPrefix d k) : ℝ) / (k : ℝ)) :=
    isBoundedUnder_of_eventually_ge
      (Eventually.of_forall (fun k : ℕ => by positivity))
  have hdonorEvent :
      ∀ᶠ n : ℕ in atTop,
        (1 / 2 : ℝ) <
          (oracleComplexity (oracleJoin A (∅ : Set ℕ))
            (binaryPrefix d (coverBlockLength s n)) : ℝ) /
            (coverBlockLength s n : ℝ) :=
    hlen.eventually (eventually_lt_of_lt_liminf hrate hbounded)
  let D : ℝ := C + cA + cR
  let F : ℝ := C + cB + (cMono : ℝ) + cA + cR
  have herrorTendsto :
      Tendsto (fun r : ℕ =>
        (D * Real.logb 2 ((r : ℝ) + 2) + F) / (r : ℝ))
        atTop (𝓝 0) :=
    coverLogarithmicQuotient_tendsto_zero D F
  have herrorEvent : ∀ᶠ n : ℕ in atTop,
      (D * Real.logb 2 ((stullBlockEnd s n : ℝ) + 2) + F) /
        (stullBlockEnd s n : ℝ) < ε :=
    hb.eventually ((tendsto_order.1 herrorTendsto).2 ε hε)
  have hgood : ∀ᶠ n : ℕ in atTop,
      tableBlock (coverBlockLength s) T n =
        tableInitialWord d (coverBlockLength s n) →
      (precisionComplexityNat (euclideanPresentation 1)
        (oracleJoin A B) (euclideanOne (binaryReal y))
        (dyadicRadius (stullBlockEnd s n)) : ℝ) +
        ε * (stullBlockEnd s n : ℝ) <
      (precisionComplexityNat (euclideanPresentation 1) A
        (euclideanOne (binaryReal y))
        (dyadicRadius (stullBlockEnd s n)) : ℝ) := by
    filter_upwards [hratioEvent, hdonorEvent, herrorEvent,
      hb.eventually (eventually_ge_atTop 1),
      hlen.eventually (eventually_ge_atTop 1)] with
      n hRatioN hDonorN hErrorN hbOne hlenOne
    intro hmatch
    let a : ℕ := stullBlockStart s n
    let b : ℕ := stullBlockEnd s n
    let ell : ℕ := coverBlockLength s n
    have hab : a ≤ b := stullBlockStart_le_end hs hsone n
    have hbpos : (0 : ℝ) < (b : ℝ) := by
      exact_mod_cast (show 0 < b by omega)
    have hellpos : (0 : ℝ) < (ell : ℝ) := by
      exact_mod_cast (show 0 < ell by omega)
    have hscaled : (a : ℝ) < ((s + 1) / 2) * (b : ℝ) := by
      exact (div_lt_iff₀ hbpos).mp hRatioN
    have hlenCast : (ell : ℝ) = (b : ℝ) - (a : ℝ) := by
      dsimp only [ell, coverBlockLength, a, b]
      exact Nat.cast_sub hab
    have hεscaled := mul_le_mul_of_nonneg_right hεBound hbpos.le
    have hGap : 2 * ε * (b : ℝ) ≤ (ell : ℝ) / 2 := by
      rw [hlenCast]
      nlinarith only [hscaled, hεscaled]
    have hDonor :
        (ell : ℝ) / 2 <
          (oracleComplexity (oracleJoin A (∅ : Set ℕ))
            (binaryPrefix d ell) : ℝ) := by
      have h := (lt_div_iff₀ hellpos).mp hDonorN
      linarith only [h]
    have hMononat := hMono (binaryPrefix d ell)
    have hMonoReal :
        (oracleComplexity (oracleJoin A (∅ : Set ℕ))
          (binaryPrefix d ell) : ℝ) ≤
        (oracleComplexity A (binaryPrefix d ell) : ℝ) +
          (cMono : ℝ) := by
      exact_mod_cast hMononat
    have hString := hLoss own T n hmatch
    have hComparisonA :=
      (abs_le.mp (hGridA y hyCanonical b hbOne)).2
    have hComparisonR :=
      (abs_le.mp (hGridR y hyCanonical b hbOne)).1
    have hErrorScaled :
        D * Real.logb 2 ((b : ℝ) + 2) + F < ε * (b : ℝ) :=
      (div_lt_iff₀ hbpos).mp hErrorN
    dsimp only [D, F] at hErrorScaled
    change
      (oracleComplexity A (binaryPrefix y b) : ℝ) -
        (oracleComplexity (oracleJoin A B) (binaryPrefix y b) : ℝ) ≥
        (oracleComplexity A (binaryPrefix d ell) : ℝ) -
          C * (Real.logb 2 ((b : ℝ) + 2) + 1) - cB at hString
    change
      (oracleComplexity A (binaryPrefix y b) : ℝ) -
        (precisionComplexityNat (euclideanPresentation 1) A
          (euclideanOne (binaryReal y)) (dyadicRadius b) : ℝ) ≤
        cA * Real.logb 2 ((b : ℝ) + 2) + cA at hComparisonA
    change
      -(cR * Real.logb 2 ((b : ℝ) + 2) + cR) ≤
        (oracleComplexity (oracleJoin A B) (binaryPrefix y b) : ℝ) -
          (precisionComplexityNat (euclideanPresentation 1)
            (oracleJoin A B) (euclideanOne (binaryReal y))
            (dyadicRadius b) : ℝ) at hComparisonR
    nlinarith only [hGap, hDonor, hMonoReal, hString,
      hComparisonA, hComparisonR, hErrorScaled]
  apply frequently_atTop.mpr
  intro N
  obtain ⟨L, hL⟩ := eventually_atTop.1 hgood
  obtain ⟨n, hn, hmatch⟩ := hhit (max N L)
  have hnL : L ≤ n := by omega
  have hstart := stullBlockStart_index_le hs hsone n
  have hab := stullBlockStart_le_end hs hsone n
  have hN : N ≤ stullBlockEnd s n := by omega
  refine ⟨stullBlockEnd s n, hN, ?_⟩
  simpa only [y, ε, coverBinaryPoint] using hL n hnL hmatch

end Kolmogorov.PointToSet
