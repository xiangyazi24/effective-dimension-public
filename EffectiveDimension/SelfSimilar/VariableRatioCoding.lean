/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.VariableRatioOverlap
import EffectiveDimension.SelfSimilar.EqualRatioDecoder
import EffectiveDimension.SelfSimilar.EqualRatioGeometry
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational stopping-word candidates and finite rank decoding

The rational stopping threshold and the uniform upper contraction
margin bound the lengths of crossing words. Finite words passing
the rational stopping and squared-distance tests form a canonical,
duplicate-free candidate list with a uniform overlap bound.

Lutz–Mayordomo (2008), Theorem 4.6, symbolic coding.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter Metric Set
open scoped Topology Computability ENNReal BigOperators

noncomputable section

private theorem variableRatioStoppingThreshold_cast (r m₀ : ℕ) :
    (variableStoppingThreshold r m₀ : ℝ) =
      (2 : ℝ)⁻¹ ^ r - (2 : ℝ)⁻¹ ^ (r + m₀) := by
  simp [variableStoppingThreshold]

private theorem variableRatioStoppingThreshold_positive (r m₀ : ℕ)
    (hm₀ : 2 ≤ m₀) :
    0 < variableStoppingThreshold r m₀ := by
  have hm₀' : 1 ≤ m₀ := le_trans (by decide : 1 ≤ 2) hm₀
  have hhalf : (2 : ℝ)⁻¹ ^ m₀ ≤ (2 : ℝ)⁻¹ := by
    simpa using
      (pow_le_pow_of_le_one
        (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ ≤ 1) hm₀')
  have hhalf' : (2 : ℝ)⁻¹ ^ m₀ < 1 :=
    lt_of_le_of_lt hhalf (by norm_num)
  have hp : 0 < (2 : ℝ)⁻¹ ^ r := pow_pos (by norm_num) _
  have hpow :
      (2 : ℝ)⁻¹ ^ (r + m₀) =
        (2 : ℝ)⁻¹ ^ r * (2 : ℝ)⁻¹ ^ m₀ := by rw [pow_add]
  have hreal :
      0 < (2 : ℝ)⁻¹ ^ r - (2 : ℝ)⁻¹ ^ (r + m₀) := by
    rw [hpow]
    nlinarith
  have hcast :
      (0 : ℝ) < (variableStoppingThreshold r m₀ : ℝ) := by
    rw [variableRatioStoppingThreshold_cast]
    exact hreal
  exact_mod_cast hcast


/-- Each rational approximation factor is nonnegative and bounded
above by the fixed rational contraction margin.
Lutz–Mayordomo (2008), Appendix C. -/
private theorem variableRatioStopping_approx_bounds {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (i : Fin k) (t : ℕ) :
    0 ≤ A.approx i t ∧ A.approx i t ≤ 1 - A.δ := by
  constructor
  · exact (le_of_lt A.δ_pos).trans (A.approx_lower i t)
  · exact A.approx_upper i t

/-- Finite rational stopping products are nonnegative.
Lutz–Mayordomo (2008), Appendix C. -/
private theorem variableRatioWordApprox_nonneg {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (w : List (Fin k)) (t : ℕ) :
    0 ≤ variableWordProductApprox S A w t := by
  induction w generalizing t with
  | nil =>
      simp [variableWordProductApprox]
  | cons i w ih =>
      change 0 ≤ A.approx i t *
        variableWordProductApprox S A w (t + 1)
      exact mul_nonneg (variableRatioStopping_approx_bounds S A i t).1
        (ih (t + 1))

/-- Every finite approximate word product is bounded by the
fixed rational upper contraction factor raised to its length.
Lutz–Mayordomo (2008), Appendix C. -/
theorem variableRatioWordApprox_le_upper_pow {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (w : List (Fin k)) (t : ℕ) :
    variableWordProductApprox S A w t ≤
      (1 - A.δ) ^ w.length := by
  have hu0 : (0 : ℚ) ≤ 1 - A.δ := by
    let i : Fin k :=
      ⟨0, lt_of_lt_of_le (by decide : 0 < 2) S.card_ge_two⟩
    exact (variableRatioStopping_approx_bounds S A i 0).1.trans
      (A.approx_upper i 0)
  induction w generalizing t with
  | nil =>
      simp [variableWordProductApprox]
  | cons i w ih =>
      change A.approx i t *
        variableWordProductApprox S A w (t + 1) ≤
          (1 - A.δ) ^ (w.length + 1)
      rw [pow_succ]
      calc
        A.approx i t *
            variableWordProductApprox S A w (t + 1) ≤
          (1 - A.δ) * (1 - A.δ) ^ w.length :=
            mul_le_mul (A.approx_upper i t) (ih (t + 1))
              (variableRatioWordApprox_nonneg S A w (t + 1)) hu0
        _ = (1 - A.δ) ^ w.length * (1 - A.δ) := by ring

/-- The rational upper contraction factor belongs to the open
unit interval. Lutz–Mayordomo (2008), Appendix C. -/
private theorem variableRatioStopping_upperFactor_range {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S) :
    0 < 1 - A.δ ∧ 1 - A.δ < 1 := by
  let i : Fin k :=
    ⟨0, lt_of_lt_of_le (by decide : 0 < 2) S.card_ge_two⟩
  have hu : 0 < S.ratio i := S.ratio_pos i
  have hUpper : S.ratio i < 1 - (A.δ : ℝ) := A.upper i
  have hδ : (0 : ℝ) < (A.δ : ℝ) := by
    exact_mod_cast A.δ_pos
  have hPos : (0 : ℝ) < (1 - A.δ : ℚ) := by
    have hcast : ((1 - A.δ : ℚ) : ℝ) =
        1 - (A.δ : ℝ) := by push_cast; ring
    rw [hcast]
    exact hu.trans hUpper
  exact ⟨by exact_mod_cast hPos, by linarith only [A.δ_pos]⟩

/-- The rational stopping search has a finite solution because
its uniform upper contraction factor has modulus below one.
Lutz–Mayordomo (2008), Appendix C. -/
theorem variableRatioStopping_upperPow_exists {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀) (r : ℕ) :
    ∃ N : ℕ,
      (1 - A.δ) ^ N ≤ variableStoppingThreshold r m₀ := by
  have hu := variableRatioStopping_upperFactor_range S A
  have huR : (0 : ℝ) ≤ (1 - (A.δ : ℝ)) := by
    have h : (0 : ℝ) ≤ ((1 - A.δ : ℚ) : ℝ) := by
      exact_mod_cast hu.1.le
    simpa using h
  have hu1R : (1 - (A.δ : ℝ)) < 1 := by
    have h : (((1 - A.δ : ℚ) : ℝ)) < 1 := by
      exact_mod_cast hu.2
    simpa using h
  have hτR : (0 : ℝ) < (variableStoppingThreshold r m₀ : ℝ) := by
    exact_mod_cast variableRatioStoppingThreshold_positive r m₀ hm₀
  have hlim :
      Tendsto (fun N : ℕ => (1 - (A.δ : ℝ)) ^ N)
        atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one huR hu1R
  have hevent :
      ∀ᶠ N : ℕ in atTop,
        (1 - (A.δ : ℝ)) ^ N <
          (variableStoppingThreshold r m₀ : ℝ) :=
    hlim.eventually (Iio_mem_nhds hτR)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hevent
  refine ⟨N, ?_⟩
  have hReal := (hN N le_rfl).le
  have hcast :
      (((1 - A.δ) ^ N : ℚ) : ℝ) =
        (1 - (A.δ : ℝ)) ^ N := by push_cast; ring
  rw [← hcast] at hReal
  exact_mod_cast hReal

/-- A rational-search length bound for every word crossing the
precision-r threshold. The value depends on precision but not
on the symbolic address.
Lutz–Mayordomo (2008), Lemma 4.5 and Appendix C. -/
noncomputable def variableRatioStoppingWordBound {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀) (r : ℕ) : ℕ :=
  Nat.find (variableRatioStopping_upperPow_exists S A m₀ hm₀ r)

/-- A word satisfying the minimal rational crossing test has
length at most the fixed rational-search bound.
Lutz–Mayordomo (2008), Lemma 4.5(i). -/
theorem variableRatioStoppingCrossing_length_le {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀)
    (r : ℕ) (w : List (Fin k))
    (hw : VariableStoppingCrossing S A m₀ r w) :
    w.length ≤ variableRatioStoppingWordBound S A m₀ hm₀ r := by
  let N : ℕ := variableRatioStoppingWordBound S A m₀ hm₀ r
  by_contra hnot
  have hbig : N < w.length := Nat.lt_of_not_ge hnot
  have hprevLen : w.length - 1 < w.length := by omega
  have hprevN : N ≤ w.length - 1 := by omega
  have hprev := hw.2 (w.length - 1) hprevLen
  have hupper :=
    variableRatioWordApprox_le_upper_pow S A
      (w.take (w.length - 1)) (r + m₀ + 1)
  have hlength :
      (w.take (w.length - 1)).length = w.length - 1 := by
    simp only [List.length_take]
    omega
  rw [hlength] at hupper
  have hu := variableRatioStopping_upperFactor_range S A
  have hmono :
      (1 - A.δ) ^ (w.length - 1) ≤
        (1 - A.δ) ^ N :=
    pow_le_pow_of_le_one hu.1.le hu.2.le hprevN
  have hN :
      (1 - A.δ) ^ N ≤ variableStoppingThreshold r m₀ := by
    dsimp only [N, variableRatioStoppingWordBound]
    exact Nat.find_spec
      (variableRatioStopping_upperPow_exists S A m₀ hm₀ r)
  exact (not_lt_of_ge (hupper.trans (hmono.trans hN))) hprev

/-- The complete finite enumeration of words of all lengths no
greater than a fixed natural bound.
Lutz–Mayordomo (2008), Theorem 4.6. -/
def variableRatioFiniteWordsUpTo (k N : ℕ) :
    List (List (Fin k)) :=
  (List.range (N + 1)).flatMap (equalRatioFiniteWordsList k)

/-- Membership in the finite word enumeration is equivalent to
the desired length bound.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioFiniteWordsUpTo_mem
    (k N : ℕ) (w : List (Fin k)) :
    w ∈ variableRatioFiniteWordsUpTo k N ↔ w.length ≤ N := by
  unfold variableRatioFiniteWordsUpTo
  constructor
  · intro h
    obtain ⟨m, hm, hw⟩ := List.mem_flatMap.mp h
    have hm' : m < N + 1 := List.mem_range.mp hm
    have hlen := (equalRatioFiniteWordsList_mem k m w).mp hw
    omega
  · intro h
    apply List.mem_flatMap.mpr
    refine ⟨w.length, List.mem_range.mpr (Nat.lt_succ_of_le h), ?_⟩
    exact (equalRatioFiniteWordsList_mem k w.length w).mpr rfl

/-- The finite nearby-word list filters the bounded word search
using the exact rational crossing test and rational squared distance.
Lutz–Mayordomo (2008), Theorem 4.6. -/
noncomputable def variableRatioNearbyStoppingList {n k : ℕ}
    (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀) (l r : ℕ)
    (hub : List (Fin k) → Fin n → ℚ)
    (q : Fin n → ℚ) : List (List (Fin k)) := by
  classical
  exact ((variableRatioFiniteWordsUpTo k
      (variableRatioStoppingWordBound S.ratios A m₀ hm₀ (r + l))).filter
    (fun w => decide
      (VariableStoppingCrossing S.ratios A m₀ (r + l) w ∧
        equalRatioSquaredDistance q (hub w) ≤
          (2 * ((2 : ℚ)⁻¹ ^ r)) ^ 2))).dedup

/-- List membership characterizes the rational stopping test,
the finite search bound and the rational distance condition.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioNearbyStoppingList_mem {n k : ℕ}
    (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀) (l r : ℕ)
    (hub : List (Fin k) → Fin n → ℚ)
    (q : Fin n → ℚ) (w : List (Fin k)) :
    w ∈ variableRatioNearbyStoppingList S A m₀ hm₀ l r hub q ↔
      w.length ≤
        variableRatioStoppingWordBound S.ratios A m₀ hm₀ (r + l) ∧
      VariableStoppingCrossing S.ratios A m₀ (r + l) w ∧
      equalRatioSquaredDistance q (hub w) ≤
        (2 * ((2 : ℚ)⁻¹ ^ r)) ^ 2 := by
  classical
  simp only [variableRatioNearbyStoppingList, List.mem_dedup,
    List.mem_filter, decide_eq_true_eq]
  rw [variableRatioFiniteWordsUpTo_mem]

/-- The rational candidate list is duplicate-free.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioNearbyStoppingList_nodup {n k : ℕ}
    (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀) (l r : ℕ)
    (hub : List (Fin k) → Fin n → ℚ)
    (q : Fin n → ℚ) :
    (variableRatioNearbyStoppingList S A m₀ hm₀ l r hub q).Nodup := by
  classical
  unfold variableRatioNearbyStoppingList
  exact List.nodup_dedup _

/-- Indexing the finite nearby-word list gives an option-valued
rank decoder. Lutz–Mayordomo (2008), Theorem 4.6. -/
noncomputable def variableRatioNearbyStoppingDecoder {n k : ℕ}
    (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀) (l r : ℕ)
    (hub : List (Fin k) → Fin n → ℚ)
    (q : Fin n → ℚ) (e : ℕ) : Option (List (Fin k)) :=
  (variableRatioNearbyStoppingList S A m₀ hm₀ l r hub q)[e]?

/-- Any word in the finite candidate list has a rank at which the
option-valued decoder returns precisely that word.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioNearbyStoppingDecoder_complete {n k : ℕ}
    (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀) (l r : ℕ)
    (hub : List (Fin k) → Fin n → ℚ)
    (q : Fin n → ℚ) (w : List (Fin k))
    (hw : w ∈ variableRatioNearbyStoppingList
      S A m₀ hm₀ l r hub q) :
    ∃ e : ℕ, e < (variableRatioNearbyStoppingList
        S A m₀ hm₀ l r hub q).length ∧
      variableRatioNearbyStoppingDecoder
        S A m₀ hm₀ l r hub q e = some w := by
  let L := variableRatioNearbyStoppingList S A m₀ hm₀ l r hub q
  let e := L.idxOf w
  have he : e < L.length := List.idxOf_lt_length_iff.mpr hw
  refine ⟨e, he, ?_⟩
  exact List.getElem?_idxOf hw

/-- Rational squared-distance admission implies the genuine
Euclidean distance bound needed for stopping-cylinder packing.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioNearbyStoppingList_dist_le {n k : ℕ}
    (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀) (l r : ℕ)
    (hub : List (Fin k) → Fin n → ℚ)
    (q : Fin n → ℚ) (w : List (Fin k))
    (hw : w ∈ variableRatioNearbyStoppingList
      S A m₀ hm₀ l r hub q) :
    dist (rationalEuclideanPoint q)
      (rationalEuclideanPoint (hub w)) ≤
        2 * dyadicRadius r := by
  have hq := (variableRatioNearbyStoppingList_mem
    S A m₀ hm₀ l r hub q w).mp hw |>.2.2
  have hreal :
      dist (rationalEuclideanPoint q)
        (rationalEuclideanPoint (hub w)) ^ 2 ≤
          (2 * dyadicRadius r) ^ 2 := by
    rw [← equalRatioSquaredDistance_eq]
    have hcast :
        (((2 * ((2 : ℚ)⁻¹ ^ r)) ^ 2 : ℚ) : ℝ) =
          (2 * dyadicRadius r) ^ 2 := by
      simp [dyadicRadius]
    have hrealQ :
        (equalRatioSquaredDistance q (hub w) : ℝ) ≤
          (((2 * ((2 : ℚ)⁻¹ ^ r)) ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast hq
    simpa only [hcast] using hrealQ
  have hp : 0 < dyadicRadius r := dyadicRadius_pos r
  have hd : 0 ≤ dist (rationalEuclideanPoint q)
      (rationalEuclideanPoint (hub w)) := dist_nonneg
  nlinarith only [hreal, hp, hd]


/-- The number of rational stopping candidates is uniformly
bounded, independently of precision and the rational center.
Lutz–Mayordomo (2008), Theorem 4.6, overlap estimate. -/
theorem variableRatioNearbyStoppingList_length_uniform {n k : ℕ}
    (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (d α : ℝ) (m₀ : ℕ)
    (hm₀ : StoppingSafetyMargin S.ratios d α m₀)
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hOSC : VariableRatioOSC S G)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : VariableRatioHubAccurate g scale hub) :
    ∃ Γ : ℕ, 0 < Γ ∧
      ∀ r : ℕ, ∀ q : Fin n → ℚ,
        (variableRatioNearbyStoppingList S A m₀ hm₀.1
          scale.l r hub q).length < Γ := by
  classical
  obtain ⟨Γ, hΓ, hPack⟩ :=
    variableRatioStoppingCylinder_packing
      S A d α m₀ hm₀ g scale hOSC hub hhub
  refine ⟨Γ, hΓ, ?_⟩
  intro r q
  let L := variableRatioNearbyStoppingList
    S A m₀ hm₀.1 scale.l r hub q
  let F : Finset (List (Fin k)) := L.toFinset
  have hNoDup : L.Nodup :=
    variableRatioNearbyStoppingList_nodup
      S A m₀ hm₀.1 scale.l r hub q
  have hLength : L.length = F.card := by
    simpa only [F] using
      (List.toFinset_card_of_nodup hNoDup).symm
  change L.length < Γ
  rw [hLength]
  apply hPack r (rationalEuclideanPoint q) F
  · intro w hw
    have hmem : w ∈ L := by
      simpa only [F, List.mem_toFinset] using hw
    exact ((variableRatioNearbyStoppingList_mem
      S A m₀ hm₀.1 scale.l r hub q w).mp hmem).2.1
  · intro w hw
    have hmem : w ∈ L := by
      simpa only [F, List.mem_toFinset] using hw
    refine ⟨rationalEuclideanPoint (hub w), ?_, ?_⟩
    · exact subset_closure
        (variableRatioHub_mem_cylinder g scale hub hhub w)
    · have hd :=
        variableRatioNearbyStoppingList_dist_le
          S A m₀ hm₀.1 scale.l r hub q w hmem
      simpa only [dist_comm] using hd

/-- A rational candidate passing the stopping and nearby tests
has a rank smaller than one fixed packing constant.
Lutz–Mayordomo (2008), Theorem 4.6, rank recovery. -/
theorem variableRatioNearbyStoppingDecoder_rank_uniform {n k : ℕ}
    (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (d α : ℝ) (m₀ : ℕ)
    (hm₀ : StoppingSafetyMargin S.ratios d α m₀)
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hOSC : VariableRatioOSC S G)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : VariableRatioHubAccurate g scale hub) :
    ∃ Γ : ℕ, 0 < Γ ∧
      ∀ (r : ℕ) (q : Fin n → ℚ) (w : List (Fin k)),
        w ∈ variableRatioNearbyStoppingList
          S A m₀ hm₀.1 scale.l r hub q →
        ∃ e : ℕ, e < Γ ∧
          variableRatioNearbyStoppingDecoder
            S A m₀ hm₀.1 scale.l r hub q e = some w := by
  obtain ⟨Γ, hΓ, hlen⟩ :=
    variableRatioNearbyStoppingList_length_uniform
      S A d α m₀ hm₀ g scale hOSC hub hhub
  refine ⟨Γ, hΓ, ?_⟩
  intro r q w hw
  obtain ⟨e, he, hdecode⟩ :=
    variableRatioNearbyStoppingDecoder_complete
      S A m₀ hm₀.1 scale.l r hub q w hw
  exact ⟨e, he.trans (hlen r q), hdecode⟩

/-- An OSC-stopped canonical prefix has a rational hub within
one dyadic target radius of its coded point.
Lutz–Mayordomo (2008), Theorem 4.6, cylinder estimate. -/
theorem variableRatioCanonicalHub_near_codingMap {n k : ℕ}
    (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀)
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hOSC : VariableRatioOSC S G)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : VariableRatioHubAccurate g scale hub)
    (r : ℕ) (T : KarySequence k) :
    dist (rationalEuclideanPoint
      (hub (canonicalApproxPrefix S.ratios A
        m₀ hm₀ (r + scale.l) T)))
      (variableCodingMap S T) ≤ dyadicRadius r := by
  let w : List (Fin k) :=
    canonicalApproxPrefix S.ratios A m₀ hm₀ (r + scale.l) T
  have hcanon :=
    canonicalApproxPrefix_isCanonical
      S.ratios A m₀ hm₀ (r + scale.l) T
  have hwpre : w = kAryPrefix T w.length := hcanon.2
  have hclose :
      variableCodingMap S T ∈
        closure (variableCylinder S G w) := by
    simpa only [← hwpre] using
      (g.codingMap_mem_closure_cylinder
        hOSC T w.length)
  have hHub : rationalEuclideanPoint (hub w) ∈
      variableCylinder S G w :=
    variableRatioHub_mem_cylinder g scale hub hhub w
  have hBall :
      closure (variableCylinder S G w) ⊆
        Metric.closedBall (rationalEuclideanPoint (hub w))
          (variableWordRatio S.ratios w * Metric.diam G) := by
    apply closure_minimal
    · intro z hz
      exact Metric.mem_closedBall.mpr
        (hOSC.cylinder_distance w z
          (rationalEuclideanPoint (hub w)) hz hHub)
    · exact Metric.isClosed_closedBall
  have hDist :
      dist (rationalEuclideanPoint (hub w))
        (variableCodingMap S T) ≤
        variableWordRatio S.ratios w * Metric.diam G := by
    simpa only [dist_comm] using
      (Metric.mem_closedBall.mp (hBall hclose))
  have hRatio :
      variableWordRatio S.ratios w <
        (2 : ℝ)⁻¹ ^ (r + scale.l) :=
    variableStoppingCrossing_ratio_lt S.ratios A
      m₀ (r + scale.l) w hcanon.1
  have hhalf :
      0 ≤ (2 : ℝ)⁻¹ ^ (r + scale.l) :=
    pow_nonneg (by norm_num) _
  have hcancel :
      ((2 : ℝ)⁻¹ ^ scale.l) * (2 : ℝ) ^ scale.l = 1 := by
    rw [← mul_pow]
    norm_num
  have hD :
      variableWordRatio S.ratios w * Metric.diam G ≤
        dyadicRadius r := by
    calc
      variableWordRatio S.ratios w * Metric.diam G ≤
          (2 : ℝ)⁻¹ ^ (r + scale.l) * Metric.diam G :=
        mul_le_mul_of_nonneg_right hRatio.le Metric.diam_nonneg
      _ ≤ (2 : ℝ)⁻¹ ^ (r + scale.l) * scale.D :=
        mul_le_mul_of_nonneg_left scale.diameter_bound hhalf
      _ ≤ (2 : ℝ)⁻¹ ^ (r + scale.l) * (2 : ℝ) ^ scale.l :=
        mul_le_mul_of_nonneg_left scale.D_le_two_pow hhalf
      _ = dyadicRadius r := by
        rw [pow_add]
        simp only [dyadicRadius]
        calc
          (2 : ℝ)⁻¹ ^ r * (2 : ℝ)⁻¹ ^ scale.l *
              (2 : ℝ) ^ scale.l =
            (2 : ℝ)⁻¹ ^ r *
              ((2 : ℝ)⁻¹ ^ scale.l * (2 : ℝ) ^ scale.l) := by ring
          _ = (2 : ℝ)⁻¹ ^ r := by rw [hcancel]; ring
  exact hDist.trans hD

/-- A canonical stopping prefix passes the finite rational
nearby test whenever the rational query point approximates its
coding point at the requested dyadic precision.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioCanonicalPrefix_mem_nearby {n k : ℕ}
    (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀)
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hOSC : VariableRatioOSC S G)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : VariableRatioHubAccurate g scale hub)
    (r : ℕ) (T : KarySequence k) (q : Fin n → ℚ)
    (hq : dist (rationalEuclideanPoint q)
      (variableCodingMap S T) < dyadicRadius r) :
    canonicalApproxPrefix S.ratios A m₀ hm₀
      (r + scale.l) T ∈
        variableRatioNearbyStoppingList
          S A m₀ hm₀ scale.l r hub q := by
  let w := canonicalApproxPrefix S.ratios A m₀ hm₀ (r + scale.l) T
  have hcanon :=
    canonicalApproxPrefix_isCanonical
      S.ratios A m₀ hm₀ (r + scale.l) T
  have hbound :
      w.length ≤ variableRatioStoppingWordBound
        S.ratios A m₀ hm₀ (r + scale.l) :=
    variableRatioStoppingCrossing_length_le
      S.ratios A m₀ hm₀ (r + scale.l) w hcanon.1
  have hhubClose :=
    variableRatioCanonicalHub_near_codingMap
      S A m₀ hm₀ g scale hOSC hub hhub r T
  have hdist :
      dist (rationalEuclideanPoint q)
          (rationalEuclideanPoint (hub w)) ≤
        2 * dyadicRadius r := by
    have htri :=
      dist_triangle (rationalEuclideanPoint q)
        (variableCodingMap S T)
        (rationalEuclideanPoint (hub w))
    have hsecond :
        dist (variableCodingMap S T)
          (rationalEuclideanPoint (hub w)) ≤ dyadicRadius r := by
      simpa only [dist_comm] using hhubClose
    linarith only [htri, hsecond, hq]
  have hsq :
      dist (rationalEuclideanPoint q)
          (rationalEuclideanPoint (hub w)) ^ 2 ≤
        (2 * dyadicRadius r) ^ 2 := by
    have hrad : 0 ≤ 2 * dyadicRadius r := by
      unfold dyadicRadius; positivity
    have hd : 0 ≤ dist (rationalEuclideanPoint q)
        (rationalEuclideanPoint (hub w)) := dist_nonneg
    nlinarith only [hdist, hrad, hd]
  have hrat :
      equalRatioSquaredDistance q (hub w) ≤
        (2 * ((2 : ℚ)⁻¹ ^ r)) ^ 2 := by
    have hcast :
        (((2 * ((2 : ℚ)⁻¹ ^ r)) ^ 2 : ℚ) : ℝ) =
          (2 * dyadicRadius r) ^ 2 := by simp [dyadicRadius]
    have hreal :
        (equalRatioSquaredDistance q (hub w) : ℝ) ≤
          (((2 * ((2 : ℚ)⁻¹ ^ r)) ^ 2 : ℚ) : ℝ) := by
      rw [equalRatioSquaredDistance_eq]
      simpa only [hcast] using hsq
    exact_mod_cast hreal
  exact (variableRatioNearbyStoppingList_mem
      S A m₀ hm₀ scale.l r hub q w).mpr
    ⟨hbound, hcanon.1, hrat⟩

/-- Canonical variable-ratio prefixes have one bounded rank
in the rational nearby list, uniformly over address and
precision. Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioCanonicalPrefix_rank_uniform {n k : ℕ}
    (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (d α : ℝ) (m₀ : ℕ)
    (hm₀ : StoppingSafetyMargin S.ratios d α m₀)
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hOSC : VariableRatioOSC S G)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : VariableRatioHubAccurate g scale hub) :
    ∃ Γ : ℕ, 0 < Γ ∧
      ∀ (T : KarySequence k) (r : ℕ) (q : Fin n → ℚ),
        dist (rationalEuclideanPoint q)
          (variableCodingMap S T) < dyadicRadius r →
        ∃ e : ℕ, e < Γ ∧
          variableRatioNearbyStoppingDecoder
            S A m₀ hm₀.1 scale.l r hub q e =
              some (canonicalApproxPrefix S.ratios
                A m₀ hm₀.1 (r + scale.l) T) := by
  obtain ⟨Γ, hΓ, hRank⟩ :=
    variableRatioNearbyStoppingDecoder_rank_uniform
      S A d α m₀ hm₀ g scale hOSC hub hhub
  refine ⟨Γ, hΓ, ?_⟩
  intro T r q hq
  have hMem :=
    variableRatioCanonicalPrefix_mem_nearby
      S A m₀ hm₀.1 g scale hOSC hub hhub r T q hq
  exact hRank r q _ hMem

end

end Kolmogorov.PointToSet
