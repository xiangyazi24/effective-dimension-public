/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FractionalYellowEstimate
import EffectiveDimension.Distance.FiedlerStullLemma42

/-!
# A unit-increment alternative to Fiedler–Stull (2309.11701), Proposition 40

If the downward excursions of `K_n(x) - n` are sublinear, all the balanced
blocks of the finite-window projection estimate are approximately yellow. No
strict slope gap is needed, nor need the lower and upper dimensions coincide.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal

/-- The unit-rate profile has sublinear drawdown: its current value is
within `o(q)` of its running maximum, after subtracting the unit slope. -/
def UnitIncrementProfile (A : Set ℕ) (x : PlanePoint) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ q : ℕ, N ≤ q → ∀ p : ℕ, p ≤ q →
    (q : ℝ) - p - η * q ≤ pinnedDistancePrecisionProfile A x q -
      pinnedDistancePrecisionProfile A x p

/-- Exact regularity at any dimension at least one gives the unit-increment
profile, including at the endpoint of Fiedler–Stull Theorem 43. -/
theorem unitIncrementProfile_of_regular (A : Set ℕ) (x : PlanePoint) {d : ℝ} (hd : 1 ≤ d)
    (hlo : (staticPointDimensions (euclideanPresentation 2) A x).1 = ENNReal.ofReal d)
    (hup : (staticPointDimensions (euclideanPresentation 2) A x).2 = ENNReal.ofReal d) :
    UnitIncrementProfile A x := by
  intro η hη
  have hdpos : 0 < d := by linarith
  have hl : ENNReal.ofReal (d - η / 2) <
      (staticPointDimensions (euclideanPresentation 2) A x).1 := by
    rw [hlo]; exact (ENNReal.ofReal_lt_ofReal_iff hdpos).mpr (by linarith)
  have hu : (staticPointDimensions (euclideanPresentation 2) A x).2 <
      ENNReal.ofReal (d + η / 2) := by
    rw [hup]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨N,hN⟩ := fiedlerStull_eventually_nearLinearStrip A x hl hu
  obtain ⟨M,hM⟩ := exists_nat_gt (pinnedDistancePrecisionProfile A x N / (η / 2))
  refine ⟨max N M, ?_⟩
  intro q hq p hp
  have hqN := (le_max_left N M).trans hq
  have hqM : (M : ℝ) ≤ q := by exact_mod_cast (le_max_right N M).trans hq
  have hpr : (p : ℝ) ≤ q := by exact_mod_cast hp
  by_cases hNp : N ≤ p
  · have hk := fiedlerStull_yellowProfile_of_strip A x (σ := 1) hd
      (γ := η/2) (by positivity) hp le_rfl (hN p hNp).2 (hN q hqN).1
    linarith only [hk]
  · have hm := pinnedDistancePrecisionProfile_monotone A x (le_of_not_ge hNp)
    have hcost := (div_lt_iff₀ (show 0 < η/2 by positivity)).mp (hM.trans_le hqM)
    have hdq := mul_nonneg (sub_nonneg.mpr hd) (Nat.cast_nonneg (α := ℝ) q)
    nlinarith only [(hN q hqN).1, hcost, hm, hdq, Nat.cast_nonneg (α := ℝ) p]

/-- Finite-window projection saving for Fiedler–Stull Lemma 42, obtained
from approximate-yellow blocks rather than exclusion of long green blocks. -/
theorem UnitIncrementProfile.projectionRow {A : Set ℕ} {x : PlanePoint}
    (h : UnitIncrementProfile A x) {C₀ : ℕ} (hC₀ : 0 < C₀) :
    FiedlerStullProjectionRow A x C₀ := by
  intro Cdir δ hδ
  let C := 2 * C₀
  let m := 2 * C
  have hC : 0 < C := by dsimp [C]; omega
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hδr : 0 < (δ : ℝ) := by exact_mod_cast hδ
  obtain ⟨θ,hθ,hθtop⟩ := exists_rat_btwn (show (0 : ℝ) <
    min (1/8) ((δ : ℝ) / (7*(m : ℝ))) by positivity)
  have hθq : 0 < θ := by exact_mod_cast hθ
  have hθsmall := hθtop.trans_le (min_le_left _ _)
  have hbudget := (lt_div_iff₀ (show 0 < 7*(m : ℝ) by positivity)).mp
    (hθtop.trans_le (min_le_right _ _))
  obtain ⟨J,hJ,N,hLocal⟩ := fiedlerStull_fractionalYellowBound A x (Cdir : ℝ)
    (by positivity) 1 θ (by decide) hθq
  obtain ⟨N',hU⟩ := h θ hθ
  let a := max (N+1) N'
  have ha₀ : N' ≤ a := le_max_right _ _
  have ha₁ : N+1 ≤ a := le_max_left _ _
  obtain ⟨F,_,hSum⟩ := fiedlerStull_projection_sumBlocks A m J hJ
  obtain ⟨L,hL⟩ := eventually_atTop.mp (projectionScale_log_error_eventually F
    (F+(a:ℝ)) (show 0 < (δ : ℝ) - (m:ℝ)*(7*(θ:ℝ)) by linarith only [hbudget]))
  refine ⟨max L (2*(a+2*C)), ?_⟩
  intro r t v hr _ hrt hv hRand
  have hlarge := (le_max_right L (2*(a+2*C))).trans hr
  obtain ⟨hp₀,hpm,hp⟩ := fiedlerStullBlockEndpoint_spec a r C t hC hlarge hrt
  let p := fiedlerStullBlockEndpoint a r m
  have hprof : FractionalDirectionProfile A x (Cdir : ℝ) (1 : ℝ) t v := by
    intro u hu
    simpa only [one_mul] using hRand u hu
  have hF₀ : 0 ≤ pinnedDistancePrecisionProfile A x 0 := Nat.cast_nonneg _
  have heach (j : ℕ) (hj : j < m) :
      stullProjectionCanonicalLocalInformation A x v (p (j+1)) (p j) ≤
        pinnedDistancePrecisionProfile A x (p (j+1)) - pinnedDistancePrecisionProfile A x (p j) -
        1*((p (j+1):ℝ)-(p j:ℝ)) + (7*(θ:ℝ))*(r:ℝ) + J*Real.logb 2 ((r:ℝ)+2)+J := by
    obtain ⟨haj,hjq,hqr,hwidth,_⟩ := hp j hj
    change a ≤ p j at haj
    change p j < p (j+1) at hjq
    change p (j+1) ≤ r at hqr
    have hjN := ha₀.trans haj
    have hj₁ : 0 < p j := by omega
    have hqpos : 0 < (p (j+1) : ℝ) := by exact_mod_cast hj₁.trans hjq
    have hjq' : (p j : ℝ) ≤ p (j+1) := by exact_mod_cast hjq.le
    have hpr := hU (p j) hjN 0 (Nat.zero_le _)
    simp only [Nat.cast_zero,sub_zero] at hpr
    have hcap : 0 < pinnedDistancePrecisionProfile A x (p j) +
        ((p (j+1):ℝ)-(p j:ℝ)) - 3*(θ:ℝ)*(p (j+1):ℝ) := by
      nlinarith only [hpr,hF₀,mul_le_mul_of_nonneg_left hjq' hθ.le,
        mul_pos (show (0:ℝ) < 1-4*(θ:ℝ) by linarith only [hθsmall]) hqpos]
    have hg (u : ℕ) (hju : p j ≤ u) (huq : u ≤ p (j+1)) :
        (u:ℝ) - p j - (θ:ℝ)*(p (j+1):ℝ) ≤
        pinnedDistancePrecisionProfile A x u - pinnedDistancePrecisionProfile A x (p j) := by
      have hq' : (u:ℝ) ≤ p (j+1) := by exact_mod_cast huq
      linarith only [hU u (hjN.trans hju) (p j) hju, mul_le_mul_of_nonneg_left hq' hθ.le]
    have hloc := hLocal (p j) (p (j+1)) t v (by omega) hj₁ hjq hwidth hv
      (by simpa only [Rat.cast_one] using hprof) (by simpa only [Rat.cast_one,one_mul] using hcap)
      (by simpa only [Rat.cast_one,one_mul] using hg)
    norm_num only [Rat.cast_one,one_mul,div_one] at hloc
    have hqr' : (p (j+1):ℝ) ≤ r := by exact_mod_cast hqr
    linarith only [hloc,mul_le_mul_of_nonneg_left hqr' (show 0 ≤ 7*(θ:ℝ) by positivity),
      mul_le_mul_of_nonneg_left (stullLocal_log_mono (p (j+1)) r hqr) hJ]
  have hS := hSum x v m a r p 1 ((7*(θ:ℝ))*(r:ℝ)) le_rfl (by omega) hp₀ hpm
    (fun j hj => (hp j hj).2.2.1) heach
  have hErr := hL r ((le_max_left _ _).trans hr)
  linarith only [hS,hErr]

end Kolmogorov.PointToSet
