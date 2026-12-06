/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWAxisGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Two-stage slope weight bounds at a pair of pins -/

namespace Kolmogorov.PointToSet

open scoped ENNReal BigOperators

/-- Sum the incident second-index weights at each first index, then sum the
first-index weights only over indices that can have an incident partner. -/
theorem weightedClosePairSum_le {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (w : ι → ℝ≥0∞) (z : κ → ℝ≥0∞)
    (P : ι → Prop) [DecidablePred P] (Q : ι → κ → Prop)
    [∀ i, DecidablePred (Q i)] {A B : ℝ≥0∞}
    (hP : ∀ i ∈ I, ∀ j ∈ J, Q i j → P i)
    (hA : ∑ i ∈ I.filter P, w i ≤ A)
    (hB : ∀ i ∈ I, ∑ j ∈ J.filter (Q i), z j ≤ B) :
    (∑ i ∈ I, ∑ j ∈ J.filter (Q i), w i * z j) ≤ A * B := by
  have he (i : ι) (hi : i ∈ I) :
      (∑ j ∈ J.filter (Q i), w i * z j) ≤ if P i then w i * B else 0 := by
    by_cases hp : P i
    · rw [ite_eq_left hp, ← Finset.mul_sum]
      exact mul_le_mul' le_rfl (hB i hi)
    · rw [ite_eq_right hp]
      have hj : J.filter (Q i) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact hp (hP i hi j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)
      simp [hj]
  calc
    _ ≤ ∑ i ∈ I, if P i then w i * B else 0 := Finset.sum_le_sum he
    _ = (∑ i ∈ I.filter P, w i) * B := by rw [← Finset.sum_filter, Finset.sum_mul]
    _ ≤ _ := mul_le_mul' hA le_rfl

noncomputable section
open Classical

/-- Product-index form of the incident pair sum, as supplied by the
weighted-pushforward pair law. -/
theorem weightedClosePairSum_eq_product {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (w : ι → ℝ≥0∞) (z : κ → ℝ≥0∞) (Q : ι → κ → Prop) :
    (∑ ij ∈ I ×ˢ J, if Q ij.1 ij.2 then w ij.1 * z ij.2 else 0) =
      ∑ i ∈ I, ∑ j ∈ J.filter (Q i), w i * z j := by
  rw [Finset.sum_product]
  simp only [Finset.sum_filter]

/-- Coordinate closeness of line charts through the two specified pins. The
intercepts use the OSW convention (b=v+a u). -/
def axisPairClose (u₁ v₁ u₂ v₂ ρ a b : ℝ) : Prop :=
  |b-a| ≤ ρ ∧ |(v₁+a*u₁)-(v₂+b*u₂)| ≤ ρ

/-- The two-pin close-chart sum is at most the local second-slope interval
bound times the total first mass in the near-pin regime. In the far regime,
the first mass can instead be restricted to a secant-slope interval. -/
theorem weightedCloseAxisPairSum_le {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (a : ι → ℝ) (b : κ → ℝ) (w : ι → ℝ≥0∞) (z : κ → ℝ≥0∞)
    {u₁ v₁ u₂ v₂ M L ρ d : ℝ} {Anear Afar B : ℝ≥0∞}
    (hρ : 0 ≤ ρ) (hd : 0 < d) (hu₂ : |u₂| ≤ M)
    (hL : ∀ i ∈ I, |a i| ≤ L)
    (hsep : d ≤ max |u₁-u₂| |v₁-v₂|)
    (hnear : ∑ i ∈ I, w i ≤ Anear)
    (hfar : ∑ i ∈ I.filter (fun i => |a i - (-(v₁-v₂)/(u₁-u₂))|
      ≤ 2*(L+1)*(M+1)*ρ/d), w i ≤ Afar)
    (hsecond : ∀ c : ℝ, ∑ j ∈ J.filter (fun j => |b j-c| ≤ ρ), z j ≤ B) :
    (∑ i ∈ I, ∑ j ∈ J.filter (fun j => axisPairClose u₁ v₁ u₂ v₂ ρ (a i) (b j)),
      w i * z j) ≤ (if d ≤ 2*(M+1)*ρ then Anear else Afar) * B := by
  let Q i j := axisPairClose u₁ v₁ u₂ v₂ ρ (a i) (b j)
  have hB (i : ι) (_ : i ∈ I) : ∑ j ∈ J.filter (Q i), z j ≤ B :=
    (Finset.sum_le_sum_of_subset (by
      intro j hj
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2.1⟩)).trans
      (hsecond (a i))
  by_cases hg : d ≤ 2*(M+1)*ρ
  · rw [ite_eq_left hg]
    apply weightedClosePairSum_le I J w z (fun _ => True) Q
    · intros; trivial
    · simpa only [Finset.filter_true] using hnear
    · exact hB
  · rw [ite_eq_right hg]
    refine weightedClosePairSum_le I J w z _ Q ?_ hfar hB
    intro i hi j _ hij
    have hL' : |-(a i)| ≤ L := by rw [abs_neg]; exact hL i hi
    have ha' : |-(b j) - -(a i)| ≤ ρ := by
      rw [show -(b j) - -(a i) = -(b j-a i) by ring, abs_neg]
      exact hij.1
    have hb' : |(v₁-(-a i)*u₁)-(v₂-(-b j)*u₂)| ≤ ρ := by
      simpa only [neg_mul, sub_neg_eq_add] using hij.2
    rcases axis_secant_slope_or_parameter_gap u₁ v₁ u₂ v₂ (-a i) (-b j)
      M L ρ d hρ hd hu₂ hL' hsep ha' hb' with hgap | ⟨_, hlocal⟩
    · exact (hg hgap).elim
    · change |a i- (-(v₁-v₂)/(u₁-u₂))| ≤ _
      rw [show a i- (-(v₁-v₂)/(u₁-u₂)) =
        -(-a i - (v₁-v₂)/(u₁-u₂)) by rw [neg_div]; ring, abs_neg]
      exact hlocal

end

end Kolmogorov.PointToSet
