/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DirectionProgramSampling
import KolmogorovMathlib.MonotoneComplexity.REClosure
import KolmogorovMathlib.AlgorithmicRandomness.StageComputable

/-! # Effective first-output certificates

Lutz--Stull, Theorem 4.4. The finite observation table need not be
monotone. Eventual exactness on each individual test suffices,
because a first-output witness uses only finitely many tests. -/

namespace Kolmogorov.PointToSet

open Kolmogorov MeasureTheory Filter Set
open scoped ENNReal Computability

private def unresolvedCount (T : BitString → ℕ → Option (Option ℕ))
    (p : BitString) (k : ℕ) : ℕ :=
  ((List.range k).map (fun l => if T p l = some none then 0 else 1)).sum

private theorem unresolvedCount_eq_zero (T : BitString → ℕ → Option (Option ℕ))
    (p : BitString) (k : ℕ) :
    unresolvedCount T p k = 0 ↔ ∀ l < k, T p l = some none := by
  induction k with
  | zero => simp [unresolvedCount]
  | succ k ih =>
      have he : unresolvedCount T p (k+1) =
          unresolvedCount T p k + (if T p k = some none then 0 else 1) := by
        simp [unresolvedCount, List.range_succ, List.map_append, List.sum_append]
      rw [he, Nat.add_eq_zero_iff, ih]
      constructor
      · rintro ⟨h, hk⟩ l hl
        by_cases hlt : l < k
        · exact h l hlt
        · have hEq : l = k := by omega
          subst l
          by_contra hn
          simp [hn] at hk
      · intro h
        exact ⟨fun l hl => h l (by omega), by simp [h k (by omega)]⟩

private theorem unresolvedCount_computable (T : BitString → ℕ → Option (Option ℕ))
    (hT : Computable₂ T) :
    Computable (fun p : BitString × ℕ => unresolvedCount T p.1 p.2) := by
  have ht := hT.comp
    (Computable.fst.comp Computable.fst :
      Computable (fun q : (BitString × ℕ) × ℕ => q.1.1))
    (Computable.snd : Computable (fun q : (BitString × ℕ) × ℕ => q.2))
  have heq : Computable
      (fun q : Option (Option ℕ) × Option (Option ℕ) => decide (q.1 = q.2)) :=
    Primrec.eq.decide.to_comp
  have htest := heq.comp (ht.pair (Computable.const (some none : Option (Option ℕ))))
  have hstep := Computable.cond htest
    (Computable.const (0 : ℕ)) (Computable.const (1 : ℕ))
  have hlist : Computable (fun p : BitString × ℕ => List.range p.2) :=
    Primrec.list_range.to_comp.comp Computable.snd
  have h := computable_list_sum_map hlist hstep.to₂
  refine h.of_eq ?_
  intro p
  simp only [unresolvedCount, Bool.cond_decide]

private def firstOutputCheck (T : BitString → ℕ → Option (Option ℕ))
    (p : (BitString × BitString) × ℕ) : Bool :=
  decide (T p.1.1 p.2 = some (some (Encodable.encode p.1.2))) &&
    decide (unresolvedCount T p.1.1 p.2 = 0)

private theorem firstOutputCheck_computable (T : BitString → ℕ → Option (Option ℕ))
    (hT : Computable₂ T) : Computable (firstOutputCheck T) := by
  have hargs : Computable (fun p : (BitString × BitString) × ℕ => (p.1.1,p.2)) :=
    (Computable.fst.comp Computable.fst).pair Computable.snd
  have ht := hT.comp
    (Computable.fst.comp Computable.fst :
      Computable (fun p : (BitString × BitString) × ℕ => p.1.1))
    (Computable.snd : Computable (fun p : (BitString × BitString) × ℕ => p.2))
  have henc := Computable.encode.comp (Computable.snd.comp Computable.fst :
    Computable (fun p : (BitString × BitString) × ℕ => p.1.2))
  have hs := Computable.option_some.comp (Computable.option_some.comp henc)
  have heq : Computable
      (fun q : Option (Option ℕ) × Option (Option ℕ) => decide (q.1 = q.2)) :=
    Primrec.eq.decide.to_comp
  have htest := heq.comp (ht.pair hs)
  have hcount := (unresolvedCount_computable T hT).comp hargs
  have heqNat : Computable (fun q : ℕ × ℕ => decide (q.1 = q.2)) :=
    Primrec.eq.decide.to_comp
  have hzero := heqNat.comp (hcount.pair (Computable.const 0))
  have h := Primrec.and.to_comp.comp htest hzero
  exact h

/-- The first-success relation of a computable finite observation
table is recursively enumerable in the two string arguments. -/
theorem directionPrefixFirst_isRE (T : BitString → ℕ → Option (Option ℕ))
    (hT : Computable₂ T) :
    IsRE (fun q : BitString × BitString => directionPrefixFirst T q.1 q.2) := by
  have h : IsRE (fun p : (BitString × BitString) × ℕ =>
      T p.1.1 p.2 = some (some (Encodable.encode p.1.2)) ∧
        ∀ l < p.2, T p.1.1 l = some none) := by
    apply isRE_of_computable_bool _ (firstOutputCheck T) _ (firstOutputCheck_computable T hT)
    intro p
    simp only [firstOutputCheck, Bool.and_eq_true, decide_eq_true_eq,
      unresolvedCount_eq_zero]
  exact h.exists_encodable

/-- Eventual exactness of each separate test gives a common finite
prefix witnessing a first-success output. No monotonicity assumption
on the table is needed. -/
theorem directionPrefixFirst_cantorOpen_of_eventually (n j : ℕ)
    (F : CantorSeq → EuclideanSpace ℝ (Fin n) × CantorSeq)
    (T : BitString → ℕ → Option (Option ℕ))
    (hsound : ∀ b p k a, b ∈ cantorCylinder p → T p k = some a →
      directionProgramTest n j (F b).1 (F b).2 k = a)
    (b : CantorSeq)
    (hcomplete : ∀ k, ∀ᶠ s : ℕ in atTop, T (cantorPrefix b s) k =
      some (directionProgramTest n j (F b).1 (F b).2 k))
    (w : BitString) :
    F b ∈ directionProgramEvent n j w ↔
      b ∈ cantorOpen (directionPrefixFirst T) w := by
  constructor
  · rintro ⟨k, hk, hprev⟩
    have hall : ∀ m : ℕ, ∀ᶠ s : ℕ in atTop, ∀ l < m,
        T (cantorPrefix b s) l =
          some (directionProgramTest n j (F b).1 (F b).2 l) := by
      intro m
      induction m with
      | zero => exact Eventually.of_forall (fun _ l hl => (Nat.not_lt_zero l hl).elim)
      | succ m ih =>
          filter_upwards [ih, hcomplete m] with s hs ht
          intro l hl
          by_cases h : l < m
          · exact hs l h
          · have he : l = m := by omega
            subst l
            exact ht
    obtain ⟨s, hs⟩ := (hall (k+1)).exists
    have hcert : directionPrefixFirst T (cantorPrefix b s) w := by
      refine ⟨k, ?_, fun l hl => ?_⟩
      · rw [hs k (by omega), hk]
      · rw [hs l (by omega), hprev l hl]
    apply mem_iUnion.mpr
    refine ⟨cantorPrefix b s, mem_iUnion.mpr ⟨hcert, ?_⟩⟩
    change IsCantorPrefix (cantorPrefix b s) b
    rw [isCantorPrefix_iff_cantorPrefix_eq, cantorPrefix_length]
  · intro h
    obtain ⟨p, hp⟩ := mem_iUnion.mp h
    obtain ⟨hc, hb⟩ := mem_iUnion.mp hp
    obtain ⟨k, hk, hprev⟩ := hc
    exact ⟨k, hsound b p k _ hb hk, fun l hl => hsound b p l _ hb (hprev l hl)⟩

/-- A computable finite table that is sound everywhere and eventually
exact almost everywhere supplies effective sampled output masses. -/
theorem directionProgramMass_isLSC_of_eventual_observations (n j : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (F : CantorSeq → EuclideanSpace ℝ (Fin n) × CantorSeq)
    (hF : MeasurePreserving F uniformMeasure (μ.prod uniformMeasure))
    (T : BitString → ℕ → Option (Option ℕ)) (hT : Computable₂ T)
    (hsound : ∀ b p k a, b ∈ cantorCylinder p → T p k = some a →
      directionProgramTest n j (F b).1 (F b).2 k = a)
    (hcomplete : ∀ᵐ b ∂uniformMeasure, ∀ k, ∀ᶠ s : ℕ in atTop,
      T (cantorPrefix b s) k =
        some (directionProgramTest n j (F b).1 (F b).2 k)) :
    IsLSCIn (∅ : Set ℕ) (fun w _ => directionProgramMass n μ j w) := by
  apply directionProgramMass_isLSC_of_ae_cylinders n μ j F hF
    (directionPrefixFirst T) (directionPrefixFirst_isRE T hT)
  intro w
  filter_upwards [hcomplete] with b hb
  exact directionPrefixFirst_cantorOpen_of_eventually n j F T hsound b hb w

end Kolmogorov.PointToSet
