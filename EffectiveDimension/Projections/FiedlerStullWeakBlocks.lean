/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullProfileDeficit
import EffectiveDimension.Projections.FiedlerStullRegularSparse

/-!
# Short scales for nearly regular complexity profiles

Fiedler--Stull, Universal Sets for Projections, Proposition 20.
A bounded ratio between the terminal precision and the direction
cutoff permits a bounded number of intervals. The linear loss has
a coefficient depending only on the slope and the ratio bound.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology Computability

noncomputable section

/-- The linear coefficient of the short-scale projection error.
Fiedler--Stull, Proposition 20. -/
def fiedlerStullShortLoss (s : ℝ) (M : ℕ) : ℝ :=
  (2*(M : ℝ))*(2*(3+2/s))+1

/-- A nearly linear profile and linear noninterference imply the
short-scale projection bound. The coefficient of the linear loss
is independent of the point and both oracles.
Fiedler--Stull, Proposition 20. -/
theorem fiedlerStull_weakShortScale
    (A O : Set ℕ) (hAO : charOracle A ≤ᵀ charOracle O)
    (x e : PlanePoint) (he : ‖e‖ = 1)
    (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (α s ℓ C γ : ℝ) (hs : 0 < s) (hsα : s ≤ α)
    (hℓ : 0 ≤ ℓ) (hC : 0 ≤ C) (hγ : 0 < γ)
    (M a : ℕ) (hM : 0 < M) (ha : 1 ≤ a)
    (hStrip : ∀ k : ℕ, a ≤ k →
      (α-ℓ)*(k : ℝ) ≤ finiteFibrePointCost A x k ∧
      finiteFibrePointCost A x k ≤ (α+ℓ)*(k : ℝ))
    (hRet : ∀ k : ℕ, a ≤ k →
      finiteFibrePointCost A x k-ℓ*(k : ℝ) ≤ finiteFibrePointCost O x k) :
    ∃ N : ℕ, ∀ (r t : ℕ), N ≤ r → t ≤ r → r ≤ M*t →
      (∀ u : ℕ, u ≤ t →
        s*(u : ℝ)-C*finiteFibreAllowance t ≤ finiteFibrePointCost A e u) →
      (s-fiedlerStullShortLoss s M*ℓ-γ)*(r : ℝ) ≤
        (precisionComplexityNat realPresentation O
          (projectionScalar e x) (dyadicRadius r) : ℝ) := by
  obtain ⟨P,hP,hSym⟩ := conditionalPrecisionComplexityNat_pointOracle_symmetry
    A O hAO e x heO
  obtain ⟨Z,hZ,hProf⟩ := fiedlerStull_profile_deficit A x s hs
  obtain ⟨G,hG,hGrid⟩ := stullProjection_canonicalLocalInformation_le_fibre A
  obtain ⟨Q,hQ,hPay⟩ := fiedlerStull_projection_information_payment A O hAO x e heO
  let W : ℝ := 3+2/s
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  let D := Z+G+W*(C+P)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  obtain ⟨J,hJ,hSum⟩ := fiedlerStull_projection_sumBlocks A (2*M) D hD
  let E := J+Q+s*(a : ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (projectionScale_log_error_eventually E E hγ)
  refine ⟨max N (2*(a+2*M)),?_⟩
  intro r t hr htr hrt hdir
  let m := 2*M
  let p := fiedlerStullBlockEndpoint a r m
  let U := finiteFibreAllowance r
  let L := finiteConditionedLog r
  have hU : 1 ≤ U := by
    change 1 ≤ L+1
    have h := finiteConditionedLog_one_le r
    linarith only [h]
  have hL : 0 ≤ L := (by norm_num : (0 : ℝ) ≤ 1).trans (finiteConditionedLog_one_le r)
  have har : a ≤ r := by have := (le_max_right N (2*(a+2*M))).trans hr; omega
  obtain ⟨hleft,hright,hblock⟩ := fiedlerStullBlockEndpoint_spec a r M t hM
    ((le_max_right N (2*(a+2*M))).trans hr) hrt
  have hlocal : ∀ j < m,
      stullProjectionCanonicalLocalInformation A x e (p (j+1)) (p j) ≤
      finiteFibrePointCost A x (p (j+1))-finiteFibrePointCost A x (p j)-
        s*((p (j+1) : ℝ)-(p j : ℝ))+2*W*ℓ*(r : ℝ)+D*L+D := by
    intro j hj
    obtain ⟨ha',hab,hbr,hwidth,_⟩ := hblock j hj
    let i := p j
    let b := p (j+1)
    have hib : i ≤ b := hab.le
    have hai : 1 ≤ i := ha.trans ha'
    have hab' : a ≤ b := ha'.trans hib
    let T := finiteFibrePointCost A x i+s*((b : ℝ)-(i : ℝ))
    have hT : 0 ≤ T := by
      dsimp only [T,finiteFibrePointCost]
      have hsub : 0 ≤ (b : ℝ)-(i : ℝ) := sub_nonneg.mpr (by exact_mod_cast hib)
      positivity
    let δ := 2*ℓ*(r : ℝ)+(C+P)*U
    have hδ : 0 ≤ δ := by
      dsimp only [δ]
      have hU0 : 0 ≤ U := (by norm_num : (0 : ℝ) ≤ 1).trans hU
      positivity
    have hdir' : ∀ u : ℕ, u ≤ b-i →
        s*(u : ℝ)-δ ≤ finiteFibreConditionCost A e x u b := by
      intro u hu
      have h1 := hdir u (hu.trans hwidth)
      have h2 := hSym u b (hu.trans (Nat.sub_le _ _))
      change finiteFibrePointCost A e u+finiteFibrePointCost O x b ≤
        finiteFibrePointCost A x b+finiteFibreConditionCost A e x u b+
          P*finiteConditionedLog b+P at h2
      have h3 := mul_le_mul_of_nonneg_left (fiedlerStull_log_mono htr) hC
      have h4 := mul_le_mul_of_nonneg_left (fiedlerStull_log_mono hbr) hP
      have h5 := mul_le_mul_of_nonneg_left
        (show (b : ℝ) ≤ (r : ℝ) by exact_mod_cast hbr) hℓ
      have h6 := mul_nonneg hℓ (Nat.cast_nonneg (α := ℝ) r)
      have hUeq : U=L+1 := rfl
      have hCeq : C*finiteFibreAllowance t=C*finiteConditionedLog t+C := by
        unfold finiteFibreAllowance
        ring
      rw [hCeq] at h1
      dsimp only [δ]
      nlinarith only [h1,h2,h3,h4,h5,h6,hRet b hab',hUeq]
    have htarget : ∀ k : ℕ, i ≤ k → k ≤ b →
        T-δ ≤ finiteFibrePointCost A x k+s*((b-k : ℕ) : ℝ) := by
      intro k hik hkb
      have h := fiedlerStull_yellowProfile_of_strip A x hsα hℓ hik
        (hkb.trans hbr) (hStrip i ha').2 (hStrip k (ha'.trans hik)).1
      change s*((k : ℝ)-(i : ℝ))-2*ℓ*(r : ℝ) ≤
        finiteFibrePointCost A x k-finiteFibrePointCost A x i at h
      rw [Nat.cast_sub hkb]
      have hh := mul_nonneg (add_nonneg hC hP) ((by norm_num : (0 : ℝ) ≤ 1).trans hU)
      dsimp only [T,δ]
      nlinarith only [h,hh]
    have h := hProf e i b T δ he hai hib hT hδ hdir' htarget
    have hbT := htarget b hib le_rfl
    simp only [Nat.sub_self,Nat.cast_zero,mul_zero,add_zero] at hbT
    have hMax : max 0 (finiteFibrePointCost A x b-T) ≤
        finiteFibrePointCost A x b-T+δ := by
      apply max_le
      · linarith only [hbT]
      · linarith only [hδ]
    have hg := hGrid x e b i hib
    change _ ≤ (fibreConditionalComplexityNat A x e b i : ℝ)+
      G*finiteConditionedLog b+G at hg
    have hZ' := mul_le_mul_of_nonneg_left (fiedlerStull_log_mono hbr) hZ
    have hG' := mul_le_mul_of_nonneg_left (fiedlerStull_log_mono hbr) hG
    have hUeq : U=L+1 := rfl
    have hZe : Z*finiteFibreAllowance b=Z*finiteConditionedLog b+Z := by
      unfold finiteFibreAllowance
      ring
    rw [hZe] at h
    change _ ≤ finiteFibrePointCost A x b-finiteFibrePointCost A x i-
      s*((b : ℝ)-(i : ℝ))+2*W*ℓ*(r : ℝ)+D*L+D
    dsimp only [T,δ,D,W] at hMax h ⊢
    nlinarith only [h,hMax,hg,hZ',hG',hUeq]
  have hsum := hSum x e m a r p s (2*W*ℓ*(r : ℝ)) le_rfl har hleft hright
    (fun j hj => (hblock j hj).2.2.1) hlocal
  change stullProjectionConditionalInformation A x e r ≤
    finiteFibrePointCost A x r-s*((r : ℝ)-(a : ℝ))+
      (m : ℝ)*(2*W*ℓ*(r : ℝ))+J*L+J at hsum
  have hpay := hPay r
  have hlog := hN r ((le_max_left N (2*(a+2*M))).trans hr)
  change E*L+E ≤ γ*(r : ℝ) at hlog
  have hExtra := mul_nonneg (mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) a)) hL
  have hQeq : Q*U=Q*L+Q := by change Q*(L+1)=_; ring
  rw [hQeq] at hpay
  dsimp only [m,W,E] at hsum hlog
  unfold fiedlerStullShortLoss
  push_cast at hsum
  nlinarith only [hsum,hpay,hRet r har,hlog,hExtra]

end

end Kolmogorov.PointToSet
