/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.LocalOptimalityRat
import KolmogorovMathlib.Foundation.PrimrecExtras
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.Dedup
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Finite rational sets and domination of singleton masses

Lutz–Lutz, Algorithmically Optimal Outer Measures, Section 3,
Observation 4.3, and Theorem 4.5, equation (4.3).
-/

namespace Kolmogorov.PointToSet

open Filter MeasureTheory
open scoped ENNReal Topology

private theorem listDedup_computable (α : Type*) [Primcodable α]
    [DecidableEq α] :
    Computable (fun L : List α => L.dedup) := by
  have htest :
      Primrec (fun z : List α × (α × List α) =>
        decide (z.2.1 ∈ z.2.2)) :=
    listMemDecide_primrec.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)
  have hstep :
      Primrec₂ (fun (_ : List α) (p : α × List α) =>
        if p.1 ∈ p.2 then p.2 else p.1 :: p.2) := by
    have h := Primrec.cond htest (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd))
    exact h.of_eq fun z => by simp only [Bool.cond_decide]
  have hfold := Primrec.list_foldr
    (Primrec.id : Primrec (@id (List α))) (Primrec.const ([] : List α)) hstep
  exact hfold.to_comp.of_eq fun L => by
    induction L with
    | nil => rfl
    | cons q L ih =>
        have ih' : List.foldr (fun b s => if b ∈ s then s else b :: s) [] L =
            L.dedup := by
          simpa only [id_eq] using ih
        simp only [List.foldr_cons, ih', id_eq]
        rw [List.dedup_cons']

/-- The duplicate-free rational-vector listing selected by the input order.
Lutz–Lutz, Algorithmically Optimal Outer Measures, Section 3 and Theorem 4.5. -/
def rationalVectorListing (n : ℕ) (L : List (Fin n → ℚ)) :
    List (Fin n → ℚ) :=
  L.dedup

/-- Removing repeated rational vectors is computable from their list.
Lutz–Lutz, Algorithmically Optimal Outer Measures, Section 3 and Theorem 4.5. -/
theorem rationalVectorListing_computable (n : ℕ) :
    Computable (rationalVectorListing n) :=
  listDedup_computable (Fin n → ℚ)

/-- The selected listing has no repeated rational vectors.
Lutz–Lutz, Algorithmically Optimal Outer Measures, Section 3 and Theorem 4.5. -/
theorem rationalVectorListing_nodup (n : ℕ) (L : List (Fin n → ℚ)) :
    (rationalVectorListing n L).Nodup :=
  List.nodup_dedup L

/-- The selected listing represents exactly the original finite rational set.
Lutz–Lutz, Algorithmically Optimal Outer Measures, Section 3 and Theorem 4.5. -/
theorem rationalVectorListing_toFinset (n : ℕ) (L : List (Fin n → ℚ)) :
    (rationalVectorListing n L).toFinset = L.toFinset := by
  ext q
  simp [rationalVectorListing]

/-- The prefix-complexity outer measure has a computable increasing rational
approximation on finite rational sets, with full rational support.
Lutz–Lutz, Algorithmically Optimal Outer Measures, Section 3,
Observation 4.3, and Theorem 4.5. -/
theorem prefixComplexityOuterMeasure_lowerSemicomputableRat {n : ℕ}
    (U : Map) (hU : IsOptimalPrefixConditional U) :
    LowerSemicomputableOuterMeasureRat
      (prefixComplexityOuterMeasure (n := n) U) := by
  obtain ⟨a, ha, hnonneg, hmono, hbound, hlim⟩ :=
    prefixComplexityOuterMeasure_lowerSemicomputable_onFiniteLists n U hU
  have hset (L : List (Fin n → ℚ)) :
      rationalEuclideanPoint '' {q | q ∈ rationalVectorListing n L} =
        rationalVectorSet L.toFinset := by
    ext x
    simp [rationalVectorListing, rationalVectorSet]
  refine ⟨prefixComplexityOuterMeasure_rational_support U,
    fun s L => a s (rationalVectorListing n L), ?_, ?_, ?_, ?_, ?_⟩
  · have hlisting := (rationalVectorListing_computable n).comp
      (Computable.snd :
        Computable (@Prod.snd ℕ (List (Fin n → ℚ))))
    have h := ha.comp
      (Computable.fst :
        Computable (@Prod.fst ℕ (List (Fin n → ℚ)))) hlisting
    exact h.of_eq fun p => rfl
  · intro s L
    exact hnonneg s (rationalVectorListing n L)
  · intro s L
    exact hmono (rationalVectorListing n L) (Nat.le_succ s)
  · intro s L
    simpa only [hset L] using hbound s (rationalVectorListing n L)
  · intro L
    apply iSup_eq_of_tendsto
    · intro s t hst
      exact ENNReal.ofReal_le_ofReal
        (by exact_mod_cast hmono (rationalVectorListing n L) hst)
    · simpa only [hset L] using hlim (rationalVectorListing n L)

/-- Rational lower approximations restricted to singleton lists yield
uniform dyadic numerators. Lutz–Lutz, Algorithmically Optimal Outer
Measures, Section 3 and equation (4.3). -/
theorem LowerSemicomputableOuterMeasureRat.isLowerSemicomputableSingletonMass
    {n : ℕ} {μ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    (hμ : LowerSemicomputableOuterMeasureRat μ) :
    IsLowerSemicomputableSingletonMass μ := by
  classical
  obtain ⟨a, ha, _, hmono, _, hsup⟩ := hμ.2
  have hset (q : Fin n → ℚ) :
      rationalVectorSet ([q].toFinset) =
        ({rationalEuclideanPoint q} : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x
    simp [rationalVectorSet, eq_comm]
  have hmon (q : Fin n → ℚ) : Monotone (fun s => a s [q]) :=
    monotone_nat_of_le_succ (fun s => hmono s [q])
  have hlim (q : Fin n → ℚ) :
      (⨆ s, dyadicValue (ratDyadicFloor (a s [q]) s) s) =
        μ {rationalEuclideanPoint q} := by
    rw [iSup_dyadicValue_ratDyadicFloor (hmon q)]
    simpa only [hset] using hsup [q]
  refine ⟨fun s q => ratDyadicFloor (a s [q]) s, ?_, ?_, ?_, ?_⟩
  · intro q s
    exact (le_iSup (fun k => dyadicValue (ratDyadicFloor (a k [q]) k) k) s).trans_eq
      (hlim q)
  · intro q s
    exact dyadicValue_ratDyadicFloor_mono_of_le (hmono s [q]) s
  · exact hlim
  · have hf : Computable (Prod.fst : ℕ × (Fin n → ℚ) → ℕ) :=
      Computable.fst
    have hq : Computable (Prod.snd : ℕ × (Fin n → ℚ) → (Fin n → ℚ)) :=
      Computable.snd
    have hlist := (Primrec.list_cons (α := Fin n → ℚ)).to_comp.comp
      hq (Computable.const ([] : List (Fin n → ℚ)))
    have hvalue := ha.comp hf hlist
    have h := computable_ratDyadicFloor.comp hvalue hf
    exact h.of_eq fun p => rfl

/-- A single positive coefficient bounds every rational singleton mass
by the a priori semimeasure. Lutz–Lutz, Algorithmically Optimal Outer
Measures, Section 4, equation (4.3). -/
theorem LowerSemicomputableOuterMeasureRat.singletonMass {n : ℕ}
    {μ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    (hμ : LowerSemicomputableOuterMeasureRat μ)
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (hstrong : StronglyFiniteOuterMeasure μ) :
    ∃ a : ℝ≥0∞, 0 < a ∧ ∀ q : Fin n → ℚ,
      a * μ {rationalEuclideanPoint q} ≤
        aprioriMeasure U (rationalEuclideanVectorCode n q) [] := by
  let T : ℝ≥0∞ := ∑' q : Fin n → ℚ, μ {rationalEuclideanPoint q}
  let B : ℝ≥0∞ := max 1 T
  have hBpos : 0 < B :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1) (le_max_left 1 T)
  have hBfin : B < ⊤ := max_lt (by norm_num) hstrong.2
  have hbound : (∑' q : Fin n → ℚ, μ {rationalEuclideanPoint q}) ≤ B :=
    le_max_right 1 T
  have hmass : IsLowerSemicomputableSingletonMass μ :=
    hμ.isLowerSemicomputableSingletonMass
  obtain ⟨C, hpos, _, hdom⟩ :=
    canonicalRationalVectorMass_le_prefixComplexityWeight
      μ hmass B hBpos hBfin hbound hU
  refine ⟨C / B, hpos, ?_⟩
  intro q
  have hq := hdom (rationalEuclideanVectorCode n q)
  rw [canonicalRationalVectorMass_code] at hq
  exact hq.trans (complexityWeight_KP_le_aprioriMeasure U
    (rationalEuclideanVectorCode n q) [])

end Kolmogorov.PointToSet
