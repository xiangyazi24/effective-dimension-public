/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FractionalFibreLocalGeometry
import EffectiveDimension.Projections.UniformRecenteredIncidence

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

noncomputable section

private theorem dyadic_mul_gap (J : ℝ) (hJ : 0 ≤ J) :
    ∃ gap : ℕ, 4 ≤ gap ∧
      ∀ a r : ℕ, a+gap ≤ r → J*dyadicRadius r ≤ dyadicRadius a / 2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*J)
  let gap := max 4 n
  refine ⟨gap,le_max_left _ _,?_⟩
  intro a r h
  have hcast : (n : ℝ) ≤ (gap : ℝ) := by exact_mod_cast (le_max_right 4 n)
  have hPow : (gap : ℝ) ≤ (2 : ℝ)^gap := by
    exact_mod_cast (Nat.lt_two_pow_self (n := gap)).le
  have hs : 2*J ≤ (2 : ℝ)^gap := hn.le.trans (hcast.trans hPow)
  have hp : 0 < (2 : ℝ)^gap := by positivity
  have hd := mul_le_mul_of_nonneg_left (dyadicRadius_antitone h) hJ
  have he : dyadicRadius (a+gap) = dyadicRadius a / (2 : ℝ)^gap := by
    simp [dyadicRadius,pow_add,inv_pow,div_eq_mul_inv]
  rw [he] at hd
  have hhalf : J / (2 : ℝ)^gap ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hhalf (dyadicRadius_pos a).le
  calc
    _ ≤ _ := hd
    _ = (J / (2 : ℝ)^gap)*dyadicRadius a := by ring
    _ ≤ (1/2)*dyadicRadius a := hmul
    _ = _ := by ring

private theorem fibreRecenterQuery_computable_fractional :
    Computable (fun u : (((BitString × BitString) × ℕ) × ℕ) × ℕ =>
      fibreRecenterQuery u.1.1.1.1 u.1.1.1.2 u.1.1.2 u.1.2 u.2) := by
  let T := (((BitString × BitString) × ℕ) × ℕ) × ℕ
  have hf : Computable (fun u : T => u.1) := Computable.fst
  have hff := Computable.fst.comp hf
  have hjk := Computable.fst.comp hff
  have ha := Computable.snd.comp hff
  have hr := Computable.snd.comp hf
  exact (fibreRecenterQuery_computable.comp
    (hjk.pair (ha.pair (hr.pair Computable.snd)))).of_eq (fun _ => rfl)

/-- Recentered incidence supplies the per-centre fractional decoder
for the strict competitor ball around the distinguished point. -/
theorem fractionalFibreLocalCodeBound_recentered
    (A : Set ℕ) (z : PlanePoint) (q₀ : Fin 2 → ℚ) (M : ℚ)
    (hcoarse : dist (rationalEuclideanPoint q₀) z < (1/16 : ℝ))
    (hM : ‖rationalEuclideanPoint q₀‖+5 ≤ (M : ℝ))
    (slope : ℝ) (hsl : 0 < slope) (θ : ℚ) (hθ : 0 < θ) :
    FractionalFibreLocalCodeBound A z slope θ := by
  have hM0 : (0 : ℝ) ≤ M := by linarith only [hM,norm_nonneg (rationalEuclideanPoint q₀)]
  have hJ : 0 ≤ 3*(M : ℝ) := mul_nonneg (by norm_num) hM0
  obtain ⟨gap,hgap,hGap⟩ := dyadic_mul_gap (3*(M : ℝ)) hJ
  have hGeo : LocalFibreGeometry z (3*(M : ℝ)) gap (129^2)
      (fibreRecenterTest q₀ M) fibreRecenterQuery := by
    intro e r a j k he ha har hj hk
    have hr : 4 ≤ r := by omega
    obtain ⟨beta,hbeta,ha',hs⟩ := fibreRecenter_geometry q₀ M z e j k a r he hr
      hcoarse hM (hGap a r har) hj hk
    refine ⟨beta,hbeta.le,ha',?_⟩
    intro y hy
    obtain ⟨w,hproj,hd,hn⟩ := hs y hy
    exact ⟨w,hd,hn,hproj⟩
  exact fractionalFibreLocalCodeBound_of_geometry A z slope hsl θ hθ _ hJ gap (129^2)
    (fibreRecenterTest q₀ M) (fibreRecenterTest_computable q₀ M)
    fibreRecenterQuery fibreRecenterQuery_computable_fractional hGeo

/-- The fractional first-hit decoder can use the finite centre of the
distinguished point without any additional geometric assumption. -/
theorem fractionalFibreLocalCodeBound
    (A : Set ℕ) (z : PlanePoint) (slope : ℝ) (hsl : 0 < slope) (θ : ℚ) (hθ : 0 < θ) :
    FractionalFibreLocalCodeBound A z slope θ := by
  let j := euclideanPointIndex z 5
  let q₀ := rationalEuclideanVectorDecode 2 (natBits (euclideanCanonicalIndex 2 j))
  have hcoarse : dist (rationalEuclideanPoint q₀) z < (1/16 : ℝ) := by
    have hj := euclideanPointIndex_spec z 5
    dsimp only [q₀,j]
    rw [localDecode_index_center]
    norm_num [dyadicRadius] at hj
    linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (‖rationalEuclideanPoint q₀‖+5)
  exact fractionalFibreLocalCodeBound_recentered A z q₀ (n : ℚ) hcoarse
    (by exact_mod_cast hn.le) slope hsl θ hθ

end
end Kolmogorov.PointToSet
