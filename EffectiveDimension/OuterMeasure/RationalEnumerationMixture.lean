/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.RationalEnumerationClass
import Mathlib.MeasureTheory.OuterMeasure.Operations
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Global optimality of the enumerated mixture

Lutz--Lutz, Algorithmically Optimal Outer Measures, Theorem 3.6.

For the natural pairing enumeration the budget of component j is
at most j. The geometric coefficients of the paper therefore give
a finite singleton sum after admissibility has been imposed.
The finite rational approximations use the same external stage
for the finite mixture and each of its component reports.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open Kolmogorov
open scoped ENNReal BigOperators

/-- The coefficient of a component of the natural pairing
enumeration. Lutz--Lutz, Theorem 3.6. -/
noncomputable def rationalMixtureWeight (j : ℕ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ (j+1)

/-- The geometric coefficients have total mass one.
Lutz--Lutz, Theorem 3.6. -/
theorem rationalMixtureWeight_tsum :
    (∑' j : ℕ, rationalMixtureWeight j) = 1 := by
  simp only [rationalMixtureWeight, pow_succ',
    ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Every component has a strictly positive coefficient.
Lutz--Lutz, Theorem 3.6. -/
theorem rationalMixtureWeight_pos (j : ℕ) :
    0 < rationalMixtureWeight j :=
  ENNReal.pow_pos (by norm_num) _

private theorem rationalMixture_indexPartialSum (t : ℕ) :
    (∑ j ∈ Finset.range t, (j : ℝ) * (2 : ℝ)⁻¹ ^ (j+1)) =
      1 - ((t : ℝ)+1) * (2 : ℝ)⁻¹ ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem rationalMixture_indexTerm (j : ℕ) :
    ENNReal.ofReal ((j : ℝ) * (2 : ℝ)⁻¹ ^ (j+1)) =
      (j : ℝ≥0∞) * rationalMixtureWeight j := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg j), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat,
    rationalMixtureWeight]

/-- The index-weighted geometric series is bounded by one.
The stronger bound on the singleton masses is not a consequence
of the unweighted unit bound on each outer measure.
Lutz--Lutz, Theorem 3.6. -/
theorem rationalMixture_indexBudget :
    (∑' j : ℕ, (j : ℝ≥0∞) * rationalMixtureWeight j) ≤ 1 := by
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro t
  simp_rw [← rationalMixture_indexTerm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
  have h :
      (∑ j ∈ Finset.range t, (j : ℝ) * (2 : ℝ)⁻¹ ^ (j+1)) ≤ 1 := by
    rw [rationalMixture_indexPartialSum]
    exact sub_le_self _ (by positivity)
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h

/-- The mixture of the validated rational outer measures, indexed
by the natural code of the pair (program,budget).
Lutz--Lutz, Theorem 3.6. -/
noncomputable def rationalEnumerationMixture (n : ℕ) :
    OuterMeasure (EuclideanSpace ℝ (Fin n)) :=
  OuterMeasure.sum fun j : ℕ =>
    rationalMixtureWeight j •
      euclideanRationalReportOuterMeasure n j.unpair.1 j.unpair.2

/-- The mixture acts on arbitrary sets by the weighted series.
Lutz--Lutz, Theorem 3.6. -/
theorem rationalEnumerationMixture_apply (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    rationalEnumerationMixture n E =
      ∑' j : ℕ, rationalMixtureWeight j *
        euclideanRationalReportOuterMeasure n j.unpair.1 j.unpair.2 E :=
  rfl

/-- The mixture takes values in the unit interval.
Lutz--Lutz, Theorem 3.6. -/
theorem rationalEnumerationMixture_le_one (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    rationalEnumerationMixture n E ≤ 1 := by
  rw [rationalEnumerationMixture_apply]
  calc
    _ ≤ ∑' j : ℕ, rationalMixtureWeight j * 1 :=
      ENNReal.tsum_le_tsum fun j =>
        mul_le_mul_of_nonneg_left
          ((euclideanRationalReportOuterMeasure_sound n
            j.unpair.1 j.unpair.2).1 E) zero_le
    _ = 1 := by simp only [mul_one, rationalMixtureWeight_tsum]

/-- The total singleton mass of the mixture is at most one.
This uses the component budget, rather than only its unit bound.
Lutz--Lutz, Theorem 3.6. -/
theorem rationalEnumerationMixture_singleton_budget (n : ℕ) :
    (∑' q : Fin n → ℚ,
      rationalEnumerationMixture n {rationalEuclideanPoint q}) ≤ 1 := by
  simp_rw [rationalEnumerationMixture_apply]
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' j : ℕ, (j : ℝ≥0∞) * rationalMixtureWeight j := by
      apply ENNReal.tsum_le_tsum
      intro j
      have hb : (j.unpair.2 : ℝ≥0∞) ≤ (j : ℝ≥0∞) := by
        exact_mod_cast Nat.unpair_right_le j
      calc
        _ ≤ rationalMixtureWeight j * (j.unpair.2 : ℝ≥0∞) :=
          mul_le_mul_of_nonneg_left
            (euclideanRationalReportOuterMeasure_singleton_budget
              n j.unpair.1 j.unpair.2) zero_le
        _ ≤ rationalMixtureWeight j * (j : ℝ≥0∞) :=
          mul_le_mul_of_nonneg_left hb zero_le
        _ = _ := mul_comm _ _
    _ ≤ 1 := rationalMixture_indexBudget

/-- The enumerated mixture is strongly finite.
Lutz--Lutz, Theorem 3.6. -/
theorem rationalEnumerationMixture_stronglyFinite (n : ℕ) :
    StronglyFiniteOuterMeasure (rationalEnumerationMixture n) := by
  refine ⟨?_, (rationalEnumerationMixture_singleton_budget n).trans_lt
    ENNReal.one_lt_top⟩
  rw [rationalEnumerationMixture_apply]
  have hs (j : ℕ) :
      euclideanRationalReportOuterMeasure n j.unpair.1 j.unpair.2
        (Set.range (rationalEuclideanPoint (d := n)))ᶜ = 0 :=
    (euclideanRationalReportOuterMeasure_sound n j.unpair.1 j.unpair.2).2.1.1
  simp_rw [hs, mul_zero, tsum_zero]

/-- A single component is dominated on every set with its
geometric coefficient. Lutz--Lutz, Theorem 3.6. -/
theorem rationalEnumerationMixture_dominates_component
    (n k b : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) :
    rationalMixtureWeight (Nat.pair k b) *
      euclideanRationalReportOuterMeasure n k b E ≤
        rationalEnumerationMixture n E := by
  rw [rationalEnumerationMixture_apply]
  have h := ENNReal.le_tsum
    (f := fun j : ℕ => rationalMixtureWeight j *
      euclideanRationalReportOuterMeasure n j.unpair.1 j.unpair.2 E)
    (Nat.pair k b)
  simpa only [Nat.unpair_pair] using h

private def rationalMixtureTerm (n t : ℕ)
    (L : List (Fin n → ℚ)) (j : ℕ) : ℚ :=
  ((1 : ℚ) / 2 ^ (j+1)) *
    euclideanRationalReportStage n j.unpair.1 j.unpair.2 t L

private theorem rationalMixtureTerm_nonneg (n t : ℕ)
    (L : List (Fin n → ℚ)) (j : ℕ) :
    0 ≤ rationalMixtureTerm n t L j :=
  mul_nonneg (by positivity)
    (euclideanRationalReportStage_nonneg n _ _ t L)

private theorem rationalMixtureTerm_mono (n : ℕ)
    (L : List (Fin n → ℚ)) (j : ℕ) :
    Monotone (fun t => rationalMixtureTerm n t L j) := by
  intro s t h
  exact mul_le_mul_of_nonneg_left
    (euclideanRationalReportStage_mono n _ _ h
      (show L.toFinset ⊆ L.toFinset from le_rfl)) (by positivity)

/-- The rational approximation of the entire mixture uses the
first t components and their t-th rational reports.
Lutz--Lutz, Theorem 3.6. -/
def rationalEnumerationMixtureStage (n t : ℕ)
    (L : List (Fin n → ℚ)) : ℚ :=
  ((List.range t).map (rationalMixtureTerm n t L)).foldl (·+·) 0

private theorem rationalMixture_foldl_range (f : ℕ → ℚ) (t : ℕ) (a : ℚ) :
    ((List.range t).map f).foldl (·+·) a =
      a + ∑ j ∈ Finset.range t, f j := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton,
      List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ]
    ring

private theorem rationalEnumerationMixtureStage_eq_sum
    (n t : ℕ) (L : List (Fin n → ℚ)) :
    rationalEnumerationMixtureStage n t L =
      ∑ j ∈ Finset.range t, rationalMixtureTerm n t L j := by
  unfold rationalEnumerationMixtureStage
  rw [rationalMixture_foldl_range, zero_add]

private def rationalMixtureAdd (_ : List ℚ) (p : ℚ × ℚ) : ℚ :=
  p.1 + p.2

private theorem rationalMixtureAdd_computable : Computable₂ rationalMixtureAdd := by
  have h : Computable (fun p : ℚ × ℚ => p.1 + p.2) :=
    Kolmogorov.computable₂_ratAdd
  exact (h.comp Computable.snd).to₂

/-- The entire mixture approximation is computable uniformly in
the wait parameter and the finite rational list.
Lutz--Lutz, Theorem 3.6. -/
theorem rationalEnumerationMixtureStage_computable (n : ℕ) :
    Computable₂ (rationalEnumerationMixtureStage n) := by
  have hterm : Computable₂
      (fun (a : ℕ × List (Fin n → ℚ)) (j : ℕ) =>
        rationalMixtureTerm n a.1 a.2 j) := by
    have harg : Computable (fun p : (ℕ × List (Fin n → ℚ)) × ℕ =>
        (p.2.unpair,p.1.1)) :=
      (Computable.unpair.comp Computable.snd).pair
        (Computable.fst.comp Computable.fst)
    have hlist : Computable (fun p : (ℕ × List (Fin n → ℚ)) × ℕ =>
        p.1.2) := Computable.snd.comp Computable.fst
    have hreport := (euclideanRationalReportStage_computable n).comp harg hlist
    have hcoef := lscComputable_dyadicRat.comp
      ((Computable.const 1).pair
        (Computable.succ.comp
          (Computable.snd : Computable (@Prod.snd
            (ℕ × List (Fin n → ℚ)) ℕ))))
    have h := Kolmogorov.computable₂_ratMul.comp hcoef hreport
    have h' : Computable (fun p : (ℕ × List (Fin n → ℚ)) × ℕ =>
        rationalMixtureTerm n p.1.1 p.1.2 p.2) :=
      h.of_eq (fun p => by simp only [rationalMixtureTerm, Nat.cast_one])
    exact h'.to₂
  have hL : Computable (fun a : ℕ × List (Fin n → ℚ) =>
      List.range a.1) := Primrec.list_range.to_comp.comp Computable.fst
  have hmap : Computable (fun a : ℕ × List (Fin n → ℚ) =>
      (List.range a.1).map (fun j => rationalMixtureTerm n a.1 a.2 j)) :=
    Computable.list_map hL hterm
  have hsum : Computable (fun L : List ℚ => L.foldl (·+·) 0) :=
    Computable.list_foldl Computable.id (Computable.const 0)
      rationalMixtureAdd_computable
  have h : Computable (fun a : ℕ × List (Fin n → ℚ) =>
      rationalEnumerationMixtureStage n a.1 a.2) := hsum.comp hmap
  exact h.to₂

/-- The mixture approximation is nonnegative at every stage.
Lutz--Lutz, Theorem 3.6. -/
theorem rationalEnumerationMixtureStage_nonneg
    (n t : ℕ) (L : List (Fin n → ℚ)) :
    0 ≤ rationalEnumerationMixtureStage n t L := by
  rw [rationalEnumerationMixtureStage_eq_sum]
  exact Finset.sum_nonneg fun j _ => rationalMixtureTerm_nonneg n t L j

/-- The mixture approximation increases with the wait parameter.
Lutz--Lutz, Theorem 3.6. -/
theorem rationalEnumerationMixtureStage_mono
    (n : ℕ) (L : List (Fin n → ℚ)) :
    Monotone (fun t => rationalEnumerationMixtureStage n t L) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [rationalEnumerationMixtureStage_eq_sum,
    rationalEnumerationMixtureStage_eq_sum, Finset.sum_range_succ]
  exact (Finset.sum_le_sum fun j _ =>
    rationalMixtureTerm_mono n L j (Nat.le_succ t)).trans
      (le_add_of_nonneg_right (rationalMixtureTerm_nonneg n (t+1) L t))

private theorem rationalMixtureWeight_ofReal (j : ℕ) :
    ENNReal.ofReal ((((1 : ℚ) / 2 ^ (j+1) : ℚ)) : ℝ) =
      rationalMixtureWeight j := by
  simpa only [Nat.cast_one, rationalMixtureWeight, dyadicValue_one_eq_inv_two_pow']
    using (lscDyadicValue_eq_ofReal 1 (j+1)).symm

private theorem rationalMixtureTerm_ofReal
    (n t : ℕ) (L : List (Fin n → ℚ)) (j : ℕ) :
    ENNReal.ofReal (rationalMixtureTerm n t L j : ℝ) =
      rationalMixtureWeight j *
        ENNReal.ofReal (euclideanRationalReportStage n
          j.unpair.1 j.unpair.2 t L : ℝ) := by
  rw [rationalMixtureTerm, Rat.cast_mul,
    ENNReal.ofReal_mul (by positivity), rationalMixtureWeight_ofReal]

private theorem rationalEnumerationMixtureStage_ofReal
    (n t : ℕ) (L : List (Fin n → ℚ)) :
    ENNReal.ofReal (rationalEnumerationMixtureStage n t L : ℝ) =
      ∑ j ∈ Finset.range t, rationalMixtureWeight j *
        ENNReal.ofReal (euclideanRationalReportStage n
          j.unpair.1 j.unpair.2 t L : ℝ) := by
  rw [rationalEnumerationMixtureStage_eq_sum]
  push_cast
  rw [ENNReal.ofReal_sum_of_nonneg
    (fun j _ => by exact_mod_cast rationalMixtureTerm_nonneg n t L j)]
  simp_rw [rationalMixtureTerm_ofReal]

/-- The increasing finite mixture approximations exhaust the
outer measure on every finite rational set. This requires no
computable rate of convergence of the component approximations.
Lutz--Lutz, Theorem 3.6. -/
theorem rationalEnumerationMixtureStage_iSup
    (n : ℕ) (L : List (Fin n → ℚ)) :
    (⨆ t : ℕ, ENNReal.ofReal (rationalEnumerationMixtureStage n t L : ℝ)) =
      rationalEnumerationMixture n (rationalVectorSet L.toFinset) := by
  let F (j t : ℕ) : ℝ≥0∞ := rationalMixtureWeight j *
    ENNReal.ofReal (euclideanRationalReportStage n j.unpair.1 j.unpair.2 t L : ℝ)
  let G (j : ℕ) : ℝ≥0∞ := rationalMixtureWeight j *
    euclideanRationalReportOuterMeasure n j.unpair.1 j.unpair.2
      (rationalVectorSet L.toFinset)
  have hmon (j : ℕ) : Monotone (F j) := by
    intro s t h
    have hq := euclideanRationalReportStage_mono n j.unpair.1 j.unpair.2 h
      (show L.toFinset ⊆ L.toFinset from le_rfl)
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
      (by exact_mod_cast hq)) zero_le
  have hlim (j : ℕ) : (⨆ t, F j t) = G j := by
    dsimp only [F,G]
    rw [← ENNReal.mul_iSup, euclideanRationalReportStage_iSup]
  rw [rationalEnumerationMixture_apply]
  simp_rw [rationalEnumerationMixtureStage_ofReal]
  change (⨆ t : ℕ, ∑ j ∈ Finset.range t, F j t) = ∑' j, G j
  apply le_antisymm
  · refine iSup_le fun t => ?_
    exact (Finset.sum_le_sum fun j _ =>
      (le_iSup (F j) t).trans_eq (hlim j)).trans (ENNReal.sum_le_tsum _)
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun m => ?_
    simp_rw [← hlim]
    rw [ENNReal.finsetSum_iSup_of_monotone hmon]
    refine iSup_le fun t => ?_
    let u := max m t
    calc
      _ ≤ ∑ j ∈ Finset.range m, F j u :=
        Finset.sum_le_sum fun j _ => hmon j (le_max_right _ _)
      _ ≤ ∑ j ∈ Finset.range u, F j u :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (le_max_left m t)) (fun _ _ _ => zero_le)
      _ ≤ _ := le_iSup (fun t => ∑ j ∈ Finset.range t, F j t) u

/-- The enumerated mixture is rationally lower semicomputable.
Lutz--Lutz, Theorem 3.6. -/
theorem rationalEnumerationMixture_lowerSemicomputableRat (n : ℕ) :
    LowerSemicomputableOuterMeasureRat (rationalEnumerationMixture n) := by
  refine ⟨(rationalEnumerationMixture_stronglyFinite n).1,
    rationalEnumerationMixtureStage n,
    rationalEnumerationMixtureStage_computable n,
    rationalEnumerationMixtureStage_nonneg n,
    fun t L => rationalEnumerationMixtureStage_mono n L (Nat.le_succ t),
    ?_, rationalEnumerationMixtureStage_iSup n⟩
  intro t L
  rw [← rationalEnumerationMixtureStage_iSup n L]
  exact le_iSup (fun t : ℕ =>
    ENNReal.ofReal (rationalEnumerationMixtureStage n t L : ℝ)) t

/-- Multiplication by a positive dyadic constant preserves strong
finiteness. Lutz--Lutz, Theorem 3.6, normalization. -/
theorem stronglyFinite_dyadic_smul {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hμ : StronglyFiniteOuterMeasure μ) (d : ℕ) :
    StronglyFiniteOuterMeasure (((2 : ℝ≥0∞)⁻¹ ^ d) • μ) := by
  constructor
  · change (2 : ℝ≥0∞)⁻¹ ^ d *
      μ (Set.range (rationalEuclideanPoint (d := n)))ᶜ = 0
    rw [hμ.1, mul_zero]
  · change (∑' q : Fin n → ℚ, (2 : ℝ≥0∞)⁻¹ ^ d *
      μ {rationalEuclideanPoint q}) < ⊤
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by
      exact lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top (by norm_num))) hμ.2

/-- Multiplication by a dyadic constant preserves computable
rational approximations. Lutz--Lutz, Theorem 3.6, normalization. -/
theorem lowerSemicomputableRat_dyadic_smul {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hμ : LowerSemicomputableOuterMeasureRat μ) (d : ℕ) :
    LowerSemicomputableOuterMeasureRat (((2 : ℝ≥0∞)⁻¹ ^ d) • μ) := by
  obtain ⟨hs,a,ha,hn,hm,hbelow,hsup⟩ := hμ
  have hcoef : ENNReal.ofReal ((((1 : ℚ) / 2 ^ d : ℚ)) : ℝ) =
      (2 : ℝ≥0∞)⁻¹ ^ d := by
    simpa only [Nat.cast_one, dyadicValue_one_eq_inv_two_pow']
      using (lscDyadicValue_eq_ofReal 1 d).symm
  refine ⟨?_, fun t L => ((1 : ℚ) / 2 ^ d) * a t L,
    ?_, ?_, ?_, ?_, ?_⟩
  · change (2 : ℝ≥0∞)⁻¹ ^ d *
      μ (Set.range (rationalEuclideanPoint (d := n)))ᶜ = 0
    rw [hs, mul_zero]
  · have h := Kolmogorov.computable₂_ratMul.comp
      (Computable.const ((1 : ℚ) / 2 ^ d))
      (show Computable (fun p : ℕ × List (Fin n → ℚ) => a p.1 p.2) from ha)
    exact h.to₂
  · intro t L
    exact mul_nonneg (by positivity) (hn t L)
  · intro t L
    exact mul_le_mul_of_nonneg_left (hm t L) (by positivity)
  · intro t L
    change ENNReal.ofReal (((((1 : ℚ) / 2 ^ d) * a t L) : ℚ) : ℝ) ≤
      (2 : ℝ≥0∞)⁻¹ ^ d * μ (rationalVectorSet L.toFinset)
    rw [Rat.cast_mul, ENNReal.ofReal_mul (by positivity), hcoef]
    exact mul_le_mul_of_nonneg_left (hbelow t L) zero_le
  · intro L
    change (⨆ t, ENNReal.ofReal
      (((((1 : ℚ) / 2 ^ d) * a t L) : ℚ) : ℝ)) =
        (2 : ℝ≥0∞)⁻¹ ^ d * μ (rationalVectorSet L.toFinset)
    have hpos : (0 : ℝ) ≤ ((((1 : ℚ) / 2 ^ d : ℚ)) : ℝ) := by positivity
    simp_rw [Rat.cast_mul, ENNReal.ofReal_mul hpos, hcoef]
    rw [← ENNReal.mul_iSup, hsup L]

/-- Every strongly finite outer measure has a dyadic normalization
with value at most one on the whole space, including the zero
outer measure. Lutz--Lutz, Theorem 3.6. -/
theorem exists_outerMeasure_dyadic_normalization {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hμ : StronglyFiniteOuterMeasure μ) :
    ∃ d : ℕ, (((2 : ℝ≥0∞)⁻¹ ^ d) • μ) Set.univ ≤ 1 := by
  have h := stronglyFiniteOuterMeasure_le_tsum_singletons μ hμ Set.univ
  simp only [Set.mem_univ, ↓reduceIte] at h
  have hf := h.trans_lt hμ.2
  obtain ⟨d,hd⟩ := ENNReal.exists_nat_gt hf.ne
  have hpow : (d : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ d := by
    exact_mod_cast (show d ≤ 2 ^ d from le_of_lt Nat.lt_two_pow_self)
  refine ⟨d, ?_⟩
  change (2 : ℝ≥0∞)⁻¹ ^ d * μ Set.univ ≤ 1
  calc
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ d * (2 : ℝ≥0∞) ^ d :=
      mul_le_mul_of_nonneg_left (hd.le.trans hpow) zero_le
    _ = 1 := by
      rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]

/-- The mixture dominates every strongly finite rationally
lower semicomputable outer measure with one positive constant
independent of the set. Lutz--Lutz, Theorem 3.6. -/
theorem rationalEnumerationMixture_dominates (n : ℕ)
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hμ : StronglyFiniteOuterMeasure μ)
    (hlsc : LowerSemicomputableOuterMeasureRat μ) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧
      ∀ E : Set (EuclideanSpace ℝ (Fin n)),
        C * μ E ≤ rationalEnumerationMixture n E := by
  obtain ⟨d,hd⟩ := exists_outerMeasure_dyadic_normalization μ hμ
  let ν := ((2 : ℝ≥0∞)⁻¹ ^ d) • μ
  have hmem : ν ∈ Set.range (fun kb : ℕ × ℕ =>
      euclideanRationalReportOuterMeasure n kb.1 kb.2) := by
    rw [range_euclideanRationalReportOuterMeasure_normalized]
    exact ⟨hd, stronglyFinite_dyadic_smul μ hμ d,
      lowerSemicomputableRat_dyadic_smul μ hlsc d⟩
  obtain ⟨⟨k,b⟩,he⟩ := hmem
  refine ⟨rationalMixtureWeight (Nat.pair k b) * (2 : ℝ≥0∞)⁻¹ ^ d,
    ENNReal.mul_pos (ne_of_gt (rationalMixtureWeight_pos _))
      (pow_ne_zero _ (by norm_num)),
    ?_, ?_⟩
  · exact ENNReal.mul_lt_top
      (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top (by norm_num)))
      (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top (by norm_num)))
  · intro E
    rw [mul_assoc]
    change rationalMixtureWeight (Nat.pair k b) * ν E ≤ _
    rw [← he]
    exact rationalEnumerationMixture_dominates_component n k b E

/-- The direct validated-enumeration mixture is globally optimal.
Lutz--Lutz, Theorem 3.6. -/
theorem rationalEnumerationMixture_globallyOptimal (n : ℕ) :
    IsGloballyOptimal (rationalEnumerationMixture n) := by
  refine ⟨rationalEnumerationMixture_stronglyFinite n,
    lowerSemicomputableOuterMeasure_of_rat
      (rationalEnumerationMixture_lowerSemicomputableRat n), ?_⟩
  intro μ hμ hlsc
  obtain ⟨C,hC,_,hdom⟩ := rationalEnumerationMixture_dominates n μ hμ
    (lowerSemicomputableOuterMeasureRat_of_dyadic hlsc)
  exact ⟨C,hC,hdom⟩

/-- A globally optimal outer measure exists in each finite
Euclidean dimension by a computably enumerated mixture.
Lutz--Lutz, Theorem 3.6. -/
theorem exists_globallyOptimalOuterMeasure_of_enumeration (n : ℕ) :
    ∃ μ : OuterMeasure (EuclideanSpace ℝ (Fin n)), IsGloballyOptimal μ :=
  ⟨rationalEnumerationMixture n,
    rationalEnumerationMixture_globallyOptimal n⟩

end Kolmogorov.PointToSet
