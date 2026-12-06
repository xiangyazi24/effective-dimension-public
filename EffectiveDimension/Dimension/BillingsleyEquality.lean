/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.BillingsleyCodingMass
import EffectiveDimension.Dimension.BillingsleyCodingEffective
import EffectiveDimension.Dimension.BillingsleyComputability
import EffectiveDimension.Dimension.BillingsleyCharacterization
import EffectiveDimension.Line.CompetingLines
import EffectiveDimension.Line.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Billingsley dimensions as oracle information complexity rates

The finite mass of large-capital words, charged with the
self-delimiting word-length code, gives one relative prefix
description bound. Ordinary and strong success then imply
lower and upper information-rate bounds, respectively.

Lutz–Mayordomo (2008), Theorem 4.1.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter
open scoped ENNReal Topology BigOperators Computability

noncomputable section

/-- The length of the fixed self-delimiting code of an order is
computable. Lutz–Mayordomo (2008), Theorem 4.1. -/
theorem billingsleyLengthCode_length_computable :
    Computable (fun n : ℕ => (billingsleyLengthCode n).length) := by
  have hpair := pairCode_computable.comp
    (natBits_computable.pair (Computable.const ([] : BitString)))
  have h := Computable.list_length.comp hpair
  exact h.of_eq fun n => rfl

/-- An active encoded word decodes to a word with capital above
one. Lutz–Mayordomo (2008), Theorem 4.1. -/
private theorem billingsleyDecodedCode_active {k : ℕ}
    (d : List (Fin k) → ℝ≥0∞)
    (x : Subtype (billingsleyWordCodeDomain d)) :
    (1 : ℝ≥0∞) < d (billingsleyWordCodeDecode k x.val) := by
  obtain ⟨w, hw, hx⟩ := x.property
  rw [← hx, billingsleyWordCodeDecode_wordBits]
  exact hw

/-- Re-encoding an active code's decoded word returns the
original code. Lutz–Mayordomo (2008), Theorem 4.1. -/
private theorem billingsleyDecodedCode_wordBits {k : ℕ}
    (d : List (Fin k) → ℝ≥0∞)
    (x : Subtype (billingsleyWordCodeDomain d)) :
    wordBits (Fin k) (billingsleyWordCodeDecode k x.val) =
      x.val := by
  obtain ⟨w, hw, hx⟩ := x.property
  rw [← hx, billingsleyWordCodeDecode_wordBits]

/-- The order and word determined by an active binary code.
Lutz–Mayordomo (2008), Theorem 4.1. -/
private def billingsleyCodePair {k : ℕ}
    (d : List (Fin k) → ℝ≥0∞)
    (x : Subtype (billingsleyWordCodeDomain d)) :
    Σ _n : ℕ, List (Fin k) :=
  ⟨(billingsleyWordCodeDecode k x.val).length,
    billingsleyWordCodeDecode k x.val⟩

/-- Distinct active binary codes yield distinct order-word
pairs. Lutz–Mayordomo (2008), Theorem 4.1. -/
private theorem billingsleyCodePair_injective {k : ℕ}
    (d : List (Fin k) → ℝ≥0∞) :
    Function.Injective (billingsleyCodePair d) := by
  intro x y hxy
  have hword :
      billingsleyWordCodeDecode k x.val =
        billingsleyWordCodeDecode k y.val :=
    congrArg (fun p : Σ n : ℕ, List (Fin k) => p.2) hxy
  apply Subtype.ext
  calc
    x.val = wordBits (Fin k) (billingsleyWordCodeDecode k x.val) :=
      (billingsleyDecodedCode_wordBits d x).symm
    _ = wordBits (Fin k) (billingsleyWordCodeDecode k y.val) :=
      congrArg (wordBits (Fin k)) hword
    _ = y.val := billingsleyDecodedCode_wordBits d y

/-- The exponential mass of active binary codes is bounded
by the order-word pair mass of large Billingsley capital.
Lutz–Mayordomo (2008), Theorem 4.1. -/
theorem billingsleyEncodedWordCost_mass_le_pair {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ)
    (d : List (Fin k) → ℝ≥0∞) :
    (∑' x : Subtype (billingsleyWordCodeDomain d),
      (2 : ℝ≥0∞) ^
        (-billingsleyEncodedWordCost
          π s billingsleyLengthCode d x)) ≤
      billingsleyLargePairMass π s d := by
  classical
  let f : Subtype (billingsleyWordCodeDomain d) →
      Σ n : ℕ, List (Fin k) := billingsleyCodePair d
  let weight : (Σ n : ℕ, List (Fin k)) → ℝ≥0∞ :=
    fun p =>
      if p.2 ∈ billingsleyLargeWords d p.1 then
        (2 : ℝ≥0∞) ^
          (-((s : ℝ) * billingsleyInformation π p.2 +
            ((billingsleyLengthCode p.1).length : ℝ)))
      else 0
  have hactive (x : Subtype (billingsleyWordCodeDomain d)) :
      (f x).2 ∈ billingsleyLargeWords d (f x).1 := by
    change billingsleyWordCodeDecode k x.val ∈
      billingsleyLargeWords d
        (billingsleyWordCodeDecode k x.val).length
    exact (billingsleyLargeWords_mem_iff d _ _).mpr
      ⟨rfl, billingsleyDecodedCode_active d x⟩
  have hpoint (x : Subtype (billingsleyWordCodeDomain d)) :
      (2 : ℝ≥0∞) ^
        (-billingsleyEncodedWordCost
          π s billingsleyLengthCode d x) = weight (f x) := by
    dsimp only [weight]
    rw [ite_eq_left (hactive x)]
    rfl
  calc
    (∑' x : Subtype (billingsleyWordCodeDomain d),
      (2 : ℝ≥0∞) ^
        (-billingsleyEncodedWordCost
          π s billingsleyLengthCode d x)) =
        ∑' x : Subtype (billingsleyWordCodeDomain d),
          weight (f x) := tsum_congr hpoint
    _ ≤ ∑' p : Σ n : ℕ, List (Fin k), weight p :=
      ENNReal.tsum_comp_le_tsum_of_injective
        (billingsleyCodePair_injective d) weight
    _ = billingsleyLargePairMass π s d := by rfl

/-- A positive rational exponent and constructive supergale
supply a constant before every large-capital word.
The Kraft–Chaitin coding theorem is invoked once.
Lutz–Mayordomo (2008), Theorem 4.1. -/
theorem billingsleyLargeCapital_complexity_bound {k : ℕ}
    (π : BillingsleyProbability k) (A : Set ℕ)
    (s : ℚ) (hs : 0 < s)
    (d : List (Fin k) → ℝ≥0∞)
    (hd : BillingsleyIsSupergale π s d)
    (hc : BillingsleyConstructiveIn A d)
    (hπc : IsComputableRealFamilyIn A (fun a : Fin k => π.weight a)) :
    ∃ c : ℕ, ∀ w : List (Fin k), (1 : ℝ≥0∞) < d w →
      (kAryWordComplexity k A w : ℝ) ≤
        (s : ℝ) * billingsleyInformation π w +
          ((billingsleyLengthCode w.length).length : ℝ) +
          (c : ℝ) := by
  have hupper :=
    billingsleyEncodedWordCost_upperSemicomputable_of_probability
      A π s hs billingsleyLengthCode
      billingsleyLengthCode_length_computable
      d hc hπc
  obtain ⟨C, hC, hmass, hfinite⟩ :=
    billingsleyLargePairMass_finite π s d hd
  have hsum :
      (∑' x : Subtype (billingsleyWordCodeDomain d),
        (2 : ℝ≥0∞) ^
          (-billingsleyEncodedWordCost
            π s billingsleyLengthCode d x)) ≤ d [] * C :=
    (billingsleyEncodedWordCost_mass_le_pair π s d).trans hmass
  obtain ⟨c, hbound⟩ :=
    oracle_coding_finite_mass A (billingsleyWordCodeDomain d)
      (billingsleyEncodedWordCost π s billingsleyLengthCode d)
      hupper (d [] * C) hsum hfinite
  refine ⟨c, ?_⟩
  intro w hw
  have h := hbound
    (⟨wordBits (Fin k) w, ⟨w, hw, rfl⟩⟩ :
      Subtype (billingsleyWordCodeDomain d))
  simpa only [kAryWordComplexity, billingsleyEncodedWordCost,
    billingsleyWordCodingCost, billingsleyWordCodeDecode_wordBits]
    using h

/-- One fixed prefix-description constant and the self-delimiting
order-code length are sublinear compared with information.
Lutz–Mayordomo (2008), Theorem 4.1. -/
private theorem billingsleyLengthCode_negligible {k : ℕ}
    (π : BillingsleyProbability k) (hk : 2 ≤ k)
    (T : KarySequence k) (c : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      ((billingsleyLengthCode m).length : ℝ) + (c : ℝ) ≤
        ε * billingsleyInformation π (kAryPrefix T m) := by
  let C : ℝ := (c : ℝ) + 3
  have _hC : 0 ≤ C := by dsimp [C]; positivity
  have hSlope : 0 < billingsleyInformationSlope π :=
    billingsleyInformationSlope_pos k hk π
  have hδ : 0 < ε * billingsleyInformationSlope π :=
    mul_pos hε hSlope
  obtain ⟨N, hN⟩ :=
    eventually_logarithmic_precision_bound C
      (ε * billingsleyInformationSlope π) hδ
  refine ⟨N, ?_⟩
  intro m hm
  have hLog :
      Real.logb 2 (((m + 1 : ℕ) : ℝ)) ≤
        Real.logb 2 ((m : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2) (by positivity)
    push_cast
    linarith
  have hLog0 : 0 ≤ Real.logb 2 ((m : ℝ) + 2) := by
    apply Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hRemain :
      0 ≤ ((c : ℝ) + 1) * Real.logb 2 ((m : ℝ) + 2) :=
    mul_nonneg (by positivity) hLog0
  have hLength := billingsleyLengthCode_length_le m
  have hBound : C * Real.logb 2 ((m : ℝ) + 2) + C ≤
      (ε * billingsleyInformationSlope π) * (m : ℝ) := hN m hm
  have hSlopeBound :
      billingsleyInformationSlope π * (m : ℝ) ≤
        billingsleyInformation π (kAryPrefix T m) := by
    simpa only [kAryPrefix_length] using
      (billingsleyInformation_ge_slope_length π (kAryPrefix T m))
  calc
    ((billingsleyLengthCode m).length : ℝ) + (c : ℝ) ≤
        C * Real.logb 2 ((m : ℝ) + 2) + C := by
          dsimp [C]
          nlinarith only [hLength, hLog, hLog0, hRemain]
    _ ≤ (ε * billingsleyInformationSlope π) * (m : ℝ) := hBound
    _ = ε * (billingsleyInformationSlope π * (m : ℝ)) := by ring
    _ ≤ ε * billingsleyInformation π (kAryPrefix T m) :=
      mul_le_mul_of_nonneg_left hSlopeBound hε.le

/-- At every sufficiently late large-capital prefix the
information-normalized prefix complexity is at most s plus
an arbitrary positive error.
Lutz–Mayordomo (2008), Theorem 4.1. -/
private theorem billingsleyRate_eventually_le_of_large {k : ℕ}
    (π : BillingsleyProbability k) (hk : 2 ≤ k)
    (A : Set ℕ) (T : KarySequence k)
    (s : ℚ) (d : List (Fin k) → ℝ≥0∞)
    (c : ℕ)
    (hcode : ∀ w : List (Fin k), (1 : ℝ≥0∞) < d w →
      (kAryWordComplexity k A w : ℝ) ≤
        (s : ℝ) * billingsleyInformation π w +
          ((billingsleyLengthCode w.length).length : ℝ) + (c : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (1 : ℝ≥0∞) < d (kAryPrefix T m) →
      billingsleyComplexityRate π A T m ≤
        ENNReal.ofReal ((s : ℝ) + ε) := by
  obtain ⟨N, hN⟩ :=
    billingsleyLengthCode_negligible π hk T c ε hε
  refine ⟨max N 1, ?_⟩
  intro m hm hactive
  have hmN : N ≤ m := (le_max_left N 1).trans hm
  have hm1 : 0 < m := by omega
  have hlength := hN m hmN
  have hK := hcode (kAryPrefix T m) hactive
  have hI : 0 < billingsleyInformation π (kAryPrefix T m) :=
    billingsleyInformation_prefix_pos π hk T m hm1
  have hBound :
      (kAryWordComplexity k A (kAryPrefix T m) : ℝ) ≤
        ((s : ℝ) + ε) * billingsleyInformation π (kAryPrefix T m) := by
    have hlen :
        (kAryPrefix T m).length = m := kAryPrefix_length T m
    rw [hlen] at hK
    linarith only [hK, hlength]
  have hratio :
      (kAryWordComplexity k A (kAryPrefix T m) : ℝ) /
          billingsleyInformation π (kAryPrefix T m) ≤
        (s : ℝ) + ε :=
    (div_le_iff₀ hI).2 (by nlinarith only [hBound])
  rw [billingsleyComplexityRate_eq_ofReal_div π hk A T m hm1]
  exact ENNReal.ofReal_le_ofReal hratio

/-- A finite-root zero-exponent supergale cannot succeed
unboundedly on an infinite word.
Lutz–Mayordomo (2008), Section 3. -/
private theorem billingsleySupergale_success_positive {k : ℕ}
    (π : BillingsleyProbability k) (s : ℚ)
    (d : List (Fin k) → ℝ≥0∞)
    (T : KarySequence k)
    (hd : BillingsleyIsSupergale π s d)
    (hsuc : BillingsleySucceeds d T) :
    0 < s := by
  rcases lt_or_eq_of_le hd.1 with hs | hs
  · exact hs
  · have hzero : s = 0 := hs.symm
    subst s
    have hmono : ∀ m : ℕ, d (kAryPrefix T m) ≤ d [] := by
      intro m
      induction m with
      | zero => simp [kAryPrefix]
      | succ n ih =>
          have hstep := hd.2.2 (kAryPrefix T n)
          have hfactor (a : Fin k) :
              billingsleyLetterFactor π (0 : ℚ) a = 1 := by
            simp [billingsleyLetterFactor]
          have hpart :
              d (kAryPrefix T n ++ [T n]) ≤
                ∑ a : Fin k,
                  d (kAryPrefix T n ++ [a]) *
                    billingsleyLetterFactor π (0 : ℚ) a := by
            have h :=
              Finset.single_le_sum
                (fun a ha => (bot_le :
                  (0 : ℝ≥0∞) ≤
                    d (kAryPrefix T n ++ [a]) *
                      billingsleyLetterFactor π (0 : ℚ) a))
                (Finset.mem_univ (T n))
            simpa only [hfactor, mul_one] using h
          rw [kAryPrefix_succ]
          exact (hpart.trans hstep).trans ih
    obtain ⟨B, hB⟩ :=
      ENNReal.exists_nat_gt (ne_of_lt hd.2.1)
    obtain ⟨m, hm, hmB⟩ := hsuc B 0
    exact False.elim ((not_le_of_gt hB) (hmB.trans (hmono m)))

/-- Success of a constructive Billingsley supergale implies
that the lower information-complexity rate is at most its
positive exponent.
Lutz–Mayordomo (2008), Theorem 4.1. -/
theorem billingsleyLowerRate_le_of_success {k : ℕ}
    (π : BillingsleyProbability k) (hk : 2 ≤ k)
    (A : Set ℕ) (T : KarySequence k)
    (s : ℚ) (hs : 0 < s)
    (d : List (Fin k) → ℝ≥0∞)
    (hd : BillingsleyIsSupergale π s d)
    (hc : BillingsleyConstructiveIn A d)
    (hsuc : BillingsleySucceeds d T)
    (hπc : IsComputableRealFamilyIn A (fun a : Fin k => π.weight a)) :
    billingsleyLowerComplexityRate π A T ≤
      ENNReal.ofReal (s : ℝ) := by
  obtain ⟨c, hcode⟩ :=
    billingsleyLargeCapital_complexity_bound
      π A s hs d hd hc hπc
  apply le_of_forall_gt_imp_ge_of_dense
  intro y hy
  by_cases hytop : y = ⊤
  · simp [hytop]
  have hne : ENNReal.ofReal (s : ℝ) ≠ ⊤ := by simp
  have hsnonneg : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.le
  have hyreal : (s : ℝ) < y.toReal := by
    have h := (ENNReal.toReal_lt_toReal hne hytop).mpr hy
    simpa only [ENNReal.toReal_ofReal hsnonneg] using h
  let ε : ℝ := (y.toReal - (s : ℝ)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith only [hyreal]
  obtain ⟨N, hN⟩ :=
    billingsleyRate_eventually_le_of_large
      π hk A T s d c hcode ε hε
  have hbig : ∃ᶠ m : ℕ in atTop,
      (1 : ℝ≥0∞) < d (kAryPrefix T m) := by
    apply Filter.frequently_atTop.mpr
    intro M
    obtain ⟨m, hm, hdm⟩ := hsuc 2 M
    refine ⟨m, hm, ?_⟩
    exact (by norm_num : (1 : ℝ≥0∞) < (2 : ℝ≥0∞)).trans_le hdm
  have hsmall : ∃ᶠ m : ℕ in atTop,
      billingsleyComplexityRate π A T m ≤
        ENNReal.ofReal ((s : ℝ) + ε) :=
    (hbig.and_eventually (Filter.eventually_ge_atTop N)).mono
      (fun m hm => hN m hm.2 hm.1)
  have hlim :
      billingsleyLowerComplexityRate π A T ≤
        ENNReal.ofReal ((s : ℝ) + ε) :=
    Filter.liminf_le_of_frequently_le hsmall (by isBoundedDefault)
  have hlast : ENNReal.ofReal ((s : ℝ) + ε) ≤ y := by
    rw [← ENNReal.ofReal_toReal hytop]
    apply ENNReal.ofReal_le_ofReal
    dsimp [ε]
    linarith only [hyreal]
  exact hlim.trans hlast

/-- Strong success of a constructive Billingsley supergale
implies that the upper information-complexity rate is at most
its positive exponent.
Lutz–Mayordomo (2008), Theorem 4.1, strong form. -/
theorem billingsleyUpperRate_le_of_strongSuccess {k : ℕ}
    (π : BillingsleyProbability k) (hk : 2 ≤ k)
    (A : Set ℕ) (T : KarySequence k)
    (s : ℚ) (hs : 0 < s)
    (d : List (Fin k) → ℝ≥0∞)
    (hd : BillingsleyIsSupergale π s d)
    (hc : BillingsleyConstructiveIn A d)
    (hsuc : BillingsleyStronglySucceeds d T)
    (hπc : IsComputableRealFamilyIn A (fun a : Fin k => π.weight a)) :
    billingsleyUpperComplexityRate π A T ≤
      ENNReal.ofReal (s : ℝ) := by
  obtain ⟨c, hcode⟩ :=
    billingsleyLargeCapital_complexity_bound
      π A s hs d hd hc hπc
  apply le_of_forall_gt_imp_ge_of_dense
  intro y hy
  by_cases hytop : y = ⊤
  · simp [hytop]
  have hne : ENNReal.ofReal (s : ℝ) ≠ ⊤ := by simp
  have hsnonneg : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.le
  have hyreal : (s : ℝ) < y.toReal := by
    have h := (ENNReal.toReal_lt_toReal hne hytop).mpr hy
    simpa only [ENNReal.toReal_ofReal hsnonneg] using h
  let ε : ℝ := (y.toReal - (s : ℝ)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith only [hyreal]
  obtain ⟨N, hN⟩ :=
    billingsleyRate_eventually_le_of_large
      π hk A T s d c hcode ε hε
  obtain ⟨M, hM⟩ := hsuc 2
  have hbig : ∀ᶠ m : ℕ in atTop,
      (1 : ℝ≥0∞) < d (kAryPrefix T m) :=
    (Filter.eventually_ge_atTop M).mono (fun m hm =>
      (by norm_num : (1 : ℝ≥0∞) < (2 : ℝ≥0∞)).trans_le (hM m hm))
  have hsmall : ∀ᶠ m : ℕ in atTop,
      billingsleyComplexityRate π A T m ≤
        ENNReal.ofReal ((s : ℝ) + ε) :=
    (hbig.and (Filter.eventually_ge_atTop N)).mono
      (fun m hm => hN m hm.2 hm.1)
  have hlim :
      billingsleyUpperComplexityRate π A T ≤
        ENNReal.ofReal ((s : ℝ) + ε) :=
    Filter.limsup_le_of_le (by isBoundedDefault) hsmall
  have hlast : ENNReal.ofReal ((s : ℝ) + ε) ≤ y := by
    rw [← ENNReal.ofReal_toReal hytop]
    apply ENNReal.ofReal_le_ofReal
    dsimp [ε]
    linarith only [hyreal]
  exact hlim.trans hlast

/-- The lower Billingsley complexity rate is bounded by every
successful constructive supergale exponent.
Lutz–Mayordomo (2008), Theorem 4.1. -/
theorem billingsleyLowerComplexityRate_le_dimension {k : ℕ}
    (π : BillingsleyProbability k) (hk : 2 ≤ k)
    (A : Set ℕ) (T : KarySequence k)
    (hπc : IsComputableRealFamilyIn A (fun a : Fin k => π.weight a)) :
    billingsleyLowerComplexityRate π A T ≤
      billingsleyDimension π A T := by
  unfold billingsleyDimension
  refine le_iInf fun s => le_iInf fun hs =>
    le_iInf fun hex => ?_
  obtain ⟨d, hd, hc, hsuc⟩ := hex
  have hspos := billingsleySupergale_success_positive π s d T hd hsuc
  exact billingsleyLowerRate_le_of_success
    π hk A T s hspos d hd hc hsuc hπc

/-- The upper Billingsley complexity rate is bounded by every
strongly successful constructive supergale exponent.
Lutz–Mayordomo (2008), Theorem 4.1, strong form. -/
theorem billingsleyUpperComplexityRate_le_strongDimension {k : ℕ}
    (π : BillingsleyProbability k) (hk : 2 ≤ k)
    (A : Set ℕ) (T : KarySequence k)
    (hπc : IsComputableRealFamilyIn A (fun a : Fin k => π.weight a)) :
    billingsleyUpperComplexityRate π A T ≤
      billingsleyStrongDimension π A T := by
  unfold billingsleyStrongDimension
  refine le_iInf fun s => le_iInf fun hs =>
    le_iInf fun hex => ?_
  obtain ⟨d, hd, hc, hsuc⟩ := hex
  have hspos :=
    billingsleySupergale_success_positive π s d T hd hsuc.succeeds
  exact billingsleyUpperRate_le_of_strongSuccess
    π hk A T s hspos d hd hc hsuc hπc

/-- The constructive Billingsley dimension equals the lower
oracle prefix-complexity rate under the computable information
and fixed-width coding hypotheses.
Lutz–Mayordomo (2008), Theorem 4.1. -/
theorem billingsleyDimension_eq_lowerComplexityRate {k : ℕ}
    (π : BillingsleyProbability k) (hk : 2 ≤ k)
    (A : Set ℕ) (T : KarySequence k)
    (hπc : IsComputableRealFamilyIn A (fun a : Fin k => π.weight a)) :
    billingsleyDimension π A T =
      billingsleyLowerComplexityRate π A T := by
  apply le_antisymm
  · exact billingsleyDimension_le_lowerRate π hk A T
      (billingsleyProbabilityComputableIn_of_computableRealFamily A π hπc)
  · exact billingsleyLowerComplexityRate_le_dimension
      π hk A T hπc

/-- The constructive strong Billingsley dimension equals the
upper oracle prefix-complexity rate when the probability
vector is computable relative to the oracle.
Lutz–Mayordomo (2008), Theorem 4.1, strong form. -/
theorem billingsleyStrongDimension_eq_upperComplexityRate {k : ℕ}
    (π : BillingsleyProbability k) (hk : 2 ≤ k)
    (A : Set ℕ) (T : KarySequence k)
    (hπc : IsComputableRealFamilyIn A (fun a : Fin k => π.weight a)) :
    billingsleyStrongDimension π A T =
      billingsleyUpperComplexityRate π A T := by
  apply le_antisymm
  · exact billingsleyStrongDimension_le_upperRate π hk A T
      (billingsleyProbabilityComputableIn_of_computableRealFamily A π hπc)
  · exact billingsleyUpperComplexityRate_le_strongDimension
      π hk A T hπc

end

end Kolmogorov.PointToSet
