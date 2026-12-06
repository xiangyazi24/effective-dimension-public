/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Kolmogorov.PointToSet
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- A positive lower bound on the total degree gives a quadratic lower bound
on the sum of squared degrees. -/
theorem incidence_squared_degree_lower {X : Type*} (s : Finset X)
    (degree : X → ℝ) (α v : ℝ) (hs : s.Nonempty) (hα : 0 ≤ α) (hv : 0 ≤ v)
    (hdegree : α * v * (s.card : ℝ) ≤ ∑ d ∈ s, degree d) :
    α ^ 2 * v ^ 2 * (s.card : ℝ) ≤ ∑ d ∈ s, degree d ^ 2 := by
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hbase : 0 ≤ α * v * (s.card : ℝ) := by positivity
  have hsum : 0 ≤ ∑ d ∈ s, degree d := hbase.trans hdegree
  have hsq : (α * v * (s.card : ℝ)) ^ 2 ≤ (∑ d ∈ s, degree d) ^ 2 :=
    pow_le_pow_left₀ hbase hdegree 2
  have hcs : (∑ d ∈ s, degree d) ^ 2 ≤ (s.card : ℝ) * ∑ d ∈ s, degree d ^ 2 :=
    by simpa [mul_comm] using (Finset.sum_mul_sq_le_sq_mul_sq s degree (fun _ => (1 : ℝ)))
  have hprod : (s.card : ℝ) * (α ^ 2 * v ^ 2 * (s.card : ℝ)) ≤
      (s.card : ℝ) * ∑ d ∈ s, degree d ^ 2 := by
    calc
      _ = (α * v * (s.card : ℝ)) ^ 2 := by ring
      _ ≤ _ := hsq.trans hcs
  exact le_of_mul_le_mul_left hprod hc

/-- With a quarter-budget for nearby pairs, at least three quarters of the
incidence second-moment lower bound consists of separated pairs. -/
theorem incidence_separated_total_lower {X : Type*} (s : Finset X)
    (degree : X → ℝ) (α v separated : ℝ)
    (hs : s.Nonempty) (hα : 0 ≤ α) (hv : 0 ≤ v)
    (hdegree : α * v * (s.card : ℝ) ≤ ∑ d ∈ s, degree d)
    (hsep : (∑ d ∈ s, degree d ^ 2) - α ^ 2 / 4 * v ^ 2 * (s.card : ℝ) ≤ separated) :
    3 * α ^ 2 / 4 * v ^ 2 * (s.card : ℝ) ≤ separated := by
  have hmoment := incidence_squared_degree_lower s degree α v hs hα hv hdegree
  linarith only [hmoment, hsep]

private noncomputable def hasWeight {T : Type*} (P : T → Prop) (t : T) : ℝ := by
  classical
  exact if P t then 1 else 0

private theorem incidence_sum_indicators {T : Type*} (s : Finset T) (P : T → Prop) [DecidablePred P] :
    (∑ t ∈ s, hasWeight P t) = ((s.filter P).card : ℝ) := by
  classical
  unfold hasWeight
  convert Finset.sum_boole (R := ℝ) P s using 1
  apply Finset.sum_congr rfl
  intro x hx
  split_ifs <;> rfl

/-- Two vertices share more than half the quadratic density bound in
common incidences at which they are separated. The neighbour relation
may depend on the incidence, and need not be symmetric. -/
theorem exists_separated_incidence_pair {X V : Type*} (points : Finset X)
    (vertices : Finset V) (N : V → Finset X) (near : X → V → V → Prop)
    (α : ℝ) (hp : points.Nonempty) (hv : vertices.Nonempty)
    (ha : 0 < α) (hN : ∀ v ∈ vertices, N v ⊆ points)
    (hwide : ∀ v ∈ vertices, α * (points.card : ℝ) ≤ ((N v).card : ℝ))
    (hnarrow : ∀ v ∈ vertices, ∀ d ∈ N v,
      ((vertices.filter fun u => near d u v).card : ℝ) ≤
        α ^ 2 / 4 * (vertices.card : ℝ)) :
    ∃ u ∈ vertices, ∃ v ∈ vertices,
      α ^ 2 / 2 * (points.card : ℝ) <
        ((points.filter fun d => d ∈ N u ∧ d ∈ N v ∧ ¬ near d u v).card : ℝ) := by
  classical
  let w (d : X) (u : V) := hasWeight (fun v => d ∈ N v) u
  let a (d : X) (u v : V) := hasWeight (fun d => d ∈ N u ∧ d ∈ N v ∧ ¬ near d u v) d
  let b (d : X) (u v : V) := hasWeight (fun d => d ∈ N u ∧ d ∈ N v ∧ near d u v) d
  let degree (d : X) := ∑ u ∈ vertices, w d u
  have hvc : 0 < (vertices.card : ℝ) := by exact_mod_cast hv.card_pos
  have hpc : 0 < (points.card : ℝ) := by exact_mod_cast hp.card_pos
  have hrow : ∀ v ∈ vertices, (∑ d ∈ points, w d v) = ((N v).card : ℝ) := by
    intro v hmem
    change (∑ d ∈ points, hasWeight (fun d => d ∈ N v) d) = _
    rw [incidence_sum_indicators]
    have heq : (points.filter fun d => d ∈ N v) = N v := by
      ext x
      exact Finset.mem_filter.trans ⟨And.right, fun hx => ⟨hN v hmem hx, hx⟩⟩
    rw [heq]
  have hsum : α * (vertices.card : ℝ) * (points.card : ℝ) ≤ ∑ d ∈ points, degree d := by
    change _ ≤ ∑ d ∈ points, ∑ u ∈ vertices, w d u
    rw [Finset.sum_comm]
    simpa [mul_left_comm, mul_comm, mul_assoc] using
      (Finset.sum_le_sum fun v hv => (hwide v hv).trans_eq (hrow v hv).symm :
        (∑ v ∈ vertices, α * (points.card : ℝ)) ≤
          ∑ v ∈ vertices, ∑ d ∈ points, w d v)
  have hlocal : ∀ d v u, w d u * w d v = a d u v + b d u v := by
    intro d v u
    by_cases h1 : d ∈ N u <;> by_cases h2 : d ∈ N v <;>
      by_cases h3 : near d u v <;> simp [w, a, b, hasWeight, h1, h2, h3]
  have hsplit : ∀ d, degree d ^ 2 =
      (∑ v ∈ vertices, ∑ u ∈ vertices, a d u v) +
      ∑ v ∈ vertices, ∑ u ∈ vertices, b d u v := by
    intro d
    rw [pow_two]
    change (∑ v ∈ vertices, w d v) * (∑ u ∈ vertices, w d u) = _
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    rw [mul_comm, hlocal]
  have hb : ∀ d v, v ∈ vertices →
      (∑ u ∈ vertices, b d u v) ≤ α ^ 2 / 4 * (vertices.card : ℝ) := by
    intro d v hv
    by_cases hd : d ∈ N v
    · calc
        _ ≤ ∑ u ∈ vertices, hasWeight (fun u => near d u v) u := by
          apply Finset.sum_le_sum
          intro u hu
          by_cases h1 : d ∈ N u <;> by_cases h2 : near d u v <;>
            simp [b, hasWeight, hd, h1, h2]
        _ = ((vertices.filter fun u => near d u v).card : ℝ) :=
          incidence_sum_indicators _ _
        _ ≤ _ := hnarrow v hv d hd
    · have hz : (∑ u ∈ vertices, b d u v) = 0 := by simp [b, hasWeight, hd]
      rw [hz]
      positivity
  have hbs : (∑ d ∈ points, ∑ v ∈ vertices, ∑ u ∈ vertices, b d u v) ≤
      α ^ 2 / 4 * (vertices.card : ℝ) ^ 2 * (points.card : ℝ) := by
    calc
      _ ≤ ∑ _d ∈ points, ∑ _v ∈ vertices, α ^ 2 / 4 * (vertices.card : ℝ) :=
        Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun v hv => hb d v hv
      _ = _ := by simp; ring
  have hA : 3 * α ^ 2 / 4 * (vertices.card : ℝ) ^ 2 * (points.card : ℝ) ≤
      ∑ d ∈ points, ∑ v ∈ vertices, ∑ u ∈ vertices, a d u v := by
    apply incidence_separated_total_lower points degree α (vertices.card : ℝ) _ hp ha.le hvc.le hsum
    simp_rw [hsplit, Finset.sum_add_distrib]
    linarith only [hbs]
  by_contra! h
  have hpiece : ∀ v ∈ vertices, ∀ u ∈ vertices,
      (∑ d ∈ points, a d u v) ≤ α ^ 2 / 2 * (points.card : ℝ) := by
    intro v hv u hu
    dsimp only [a]
    rw [incidence_sum_indicators]
    convert h u hu v hv using 2
  have hbound : (∑ v ∈ vertices, ∑ u ∈ vertices, ∑ d ∈ points, a d u v) ≤
      α ^ 2 / 2 * (vertices.card : ℝ) ^ 2 * (points.card : ℝ) := by
    calc
      _ ≤ ∑ _v ∈ vertices, ∑ _u ∈ vertices, α ^ 2 / 2 * (points.card : ℝ) :=
        Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun u hu => hpiece v hv u hu
      _ = _ := by simp; ring
  rw [Finset.sum_comm] at hA
  simp_rw [Finset.sum_comm (s := points)] at hA
  have hpos : 0 < α ^ 2 * (vertices.card : ℝ) ^ 2 * (points.card : ℝ) := by positivity
  linarith only [hA, hbound, hpos]

end

end Kolmogorov.PointToSet
