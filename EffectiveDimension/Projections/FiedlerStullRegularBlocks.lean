/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullProjectionBlocks
import EffectiveDimension.Projections.ADRegularPointWitness

/-!
# Regular points and short direction-information intervals

Fiedler--Stull, Universal Sets for Projections, Proposition 23.
A logarithmic corridor for the source point makes each interval
yellow at every positive rate not exceeding its exponent. The
direction's finite information is obtained from noninterference.
The local logarithmic bounds are summed over a partition starting
at precision one.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology Computability RealInnerProductSpace

noncomputable section

private theorem regularAllowance_mono {a b : ℕ} (h : a ≤ b) :
    finiteFibreAllowance a ≤ finiteFibreAllowance b := by
  have h' := fiedlerStull_log_mono h
  unfold finiteFibreAllowance
  linarith

private theorem regularAllowance_one (r : ℕ) : 1 ≤ finiteFibreAllowance r := by
  have h := finiteConditionedLog_one_le r
  unfold finiteFibreAllowance
  linarith

private theorem regularAllowance_nonneg (r : ℕ) : 0 ≤ finiteFibreAllowance r :=
  (by norm_num : (0 : ℝ) ≤ 1).trans (regularAllowance_one r)

/-- A clipped equal-width precision partition. Fiedler--Stull, Proposition 23. -/
def fiedlerStullRegularBlock (r t j : ℕ) : ℕ := min r (1+j*t)

/-- Endpoint, width and order bounds for the clipped partition. Fiedler--Stull, Proposition 23. -/
theorem fiedlerStullRegularBlockSpec (r t : ℕ) (ht : 1 ≤ t) (htr : t ≤ r) :
    fiedlerStullRegularBlock r t 0 = 1 ∧ fiedlerStullRegularBlock r t (r/t+1) = r ∧
    ∀ j : ℕ, 1 ≤ fiedlerStullRegularBlock r t j ∧
      fiedlerStullRegularBlock r t j ≤ fiedlerStullRegularBlock r t (j+1) ∧
      fiedlerStullRegularBlock r t (j+1) ≤ r ∧
      t ≤ fiedlerStullRegularBlock r t (j+1) ∧
      fiedlerStullRegularBlock r t (j+1)-fiedlerStullRegularBlock r t j ≤ t := by
  have hr : 1 ≤ r := ht.trans htr
  have hdiv := Nat.div_add_mod r t
  have hmod := Nat.mod_lt r (by omega : 0 < t)
  rw [Nat.mul_comm t (r/t)] at hdiv
  have hend : r ≤ 1+(r/t+1)*t := by
    rw [Nat.add_mul,one_mul]
    omega
  refine ⟨?_,min_eq_left hend,?_⟩
  · change min r (1+0*t) = 1
    simp only [zero_mul,add_zero,min_eq_right hr]
  intro j
  have hinc : 1+j*t ≤ 1+(j+1)*t := by
    rw [Nat.add_mul,one_mul]
    omega
  have hwide : t ≤ 1+(j+1)*t := by
    rw [Nat.add_mul,one_mul]
    omega
  refine ⟨le_min hr (by omega),min_le_min_left _ hinc,min_le_left _ _,
    le_min htr hwide,?_⟩
  unfold fiedlerStullRegularBlock
  by_cases hj : 1+j*t ≤ r
  · rw [min_eq_right hj]
    have h := min_le_right r (1+(j+1)*t)
    have hmul : (j+1)*t = j*t+t := by rw [Nat.add_mul,one_mul]
    omega
  · have hj' : r ≤ 1+j*t := by omega
    rw [min_eq_left hj',min_eq_left (hj'.trans hinc)]
    omega

/-- Local finite-conditioned recovery on a regular point, for a
direction that has sufficient ordinary information through the block
width. Fiedler--Stull, Proposition 23, using Lemma 11. -/
theorem fiedlerStull_regularLocalInformation
    (A O : Set ℕ) (hAO : charOracle A ≤ᵀ charOracle O)
    (x e : PlanePoint) (he : ‖e‖ = 1)
    (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (α D R s C : ℝ) (hReg : IsADRegularPoint A x α D)
    (hR : 0 ≤ R) (hs : 0 < s) (hsα : s ≤ α) (hC : 0 ≤ C)
    (hRet : ∀ b : ℕ, finiteFibrePointCost A x b-R*finiteFibreAllowance b ≤
      finiteFibrePointCost O x b) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (a b t : ℕ),
      1 ≤ a → a ≤ b → t ≤ b → b-a ≤ t →
      (∀ u : ℕ, u ≤ t →
        s*(u : ℝ)-C*finiteFibreAllowance t ≤ finiteFibrePointCost A e u) →
      stullProjectionCanonicalLocalInformation A x e b a ≤
        finiteFibrePointCost A x b-finiteFibrePointCost A x a-
          s*((b : ℝ)-(a : ℝ))+H*finiteFibreAllowance b := by
  obtain ⟨P,hP,hSym⟩ := conditionalPrecisionComplexityNat_pointOracle_symmetry
    A O hAO e x heO
  obtain ⟨q,hChain⟩ := precisionComplexity_le_coarse_add_conditional 2 (by decide) A
  obtain ⟨J,hJ,hSelf⟩ := finiteFibre_self_chain_lower A x
  let E := C+R+P+2*D+|q|
  have hE : 0 ≤ E := by
    dsimp only [E]
    have hD := hReg.1
    positivity
  obtain ⟨F,hF,hLocal⟩ := finiteFibre_yellow_teal_log A x s E hs hE
  obtain ⟨G,hG,hGrid⟩ := stullProjection_canonicalLocalInformation_le_fibre A
  refine ⟨J+F+G,by positivity,?_⟩
  intro a b t ha hab htb hwidth hDir
  let U := finiteFibreAllowance b
  let L := finiteConditionedLog b
  have hU : 0 ≤ U := regularAllowance_nonneg b
  have hU1 : 1 ≤ U := regularAllowance_one b
  have hDir' : ∀ u : ℕ, u ≤ b-a →
      s*(u : ℝ)-E*U ≤ finiteFibreConditionCost A e x u b := by
    intro u hu
    have hSym' := hSym u b (hu.trans (Nat.sub_le _ _))
    change finiteFibrePointCost A e u+finiteFibrePointCost O x b ≤
      finiteFibrePointCost A x b+finiteFibreConditionCost A e x u b+P*L+P at hSym'
    have hDir'' := hDir u (hu.trans hwidth)
    have hmul := mul_le_mul_of_nonneg_left (regularAllowance_mono htb) hC
    have hD := hReg.1
    have hExtra := mul_nonneg (show 0 ≤ 2*D+|q| by positivity) hU
    have hUL : U=L+1 := rfl
    dsimp only [E]
    nlinarith only [hSym',hDir'',hRet b,hmul,hExtra,hUL]
  have hYellow : ∀ u : ℕ, a ≤ u → u ≤ b →
      s*((u-a : ℕ) : ℝ)-E*U ≤ finiteFibreConditionCost A x x u a := by
    intro u hau hub
    have hg := adRegularPoint_interval_growth_euclidean A x α D hReg a u b hau hub
    change α*((u : ℝ)-(a : ℝ))-(2*D*L+2*D) ≤
      finiteFibrePointCost A x u-finiteFibrePointCost A x a at hg
    have hch := hChain x u a
    change finiteFibrePointCost A x u ≤
      finiteFibrePointCost A x a+finiteFibreConditionCost A x x u a+q at hch
    have hq := mul_le_mul_of_nonneg_left hU1 (abs_nonneg q)
    have hslope := mul_le_mul_of_nonneg_right hsα (Nat.cast_nonneg (α := ℝ) (u-a))
    rw [Nat.cast_sub hau] at hslope ⊢
    have hExtra := mul_nonneg (show 0 ≤ C+R+P by positivity) hU
    have hUL : U=L+1 := rfl
    dsimp only [E]
    nlinarith only [hg,hch,hq,le_abs_self q,hslope,hExtra,hUL]
  have hF' := (hLocal e a b he ha hab hDir').1 hYellow
  have hJ' := hSelf a b hab
  have hG' := hGrid x e b a hab
  change _ ≤ (fibreConditionalComplexityNat A x e b a : ℝ)+G*L+G at hG'
  rw [Nat.cast_sub hab] at hF'
  have hUL : U=L+1 := rfl
  change _ ≤ _-s*((b : ℝ)-(a : ℝ))+(J+F+G)*U
  nlinarith only [hF',hJ',hG',hUL]

/-- The short-scale projection bound for an AD-regular point.
The number of pieces is at most r/t+1, and all logarithmic losses
are charged once per piece. Fiedler--Stull, Proposition 23. -/
theorem fiedlerStull_regularShortScale
    (A O : Set ℕ) (hAO : charOracle A ≤ᵀ charOracle O)
    (x e : PlanePoint) (he : ‖e‖ = 1)
    (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (α D R s C : ℝ) (hReg : IsADRegularPoint A x α D)
    (hR : 0 ≤ R) (hs : 0 < s) (hsα : s ≤ α) (hC : 0 ≤ C)
    (hRet : ∀ b : ℕ, finiteFibrePointCost A x b-R*finiteFibreAllowance b ≤
      finiteFibrePointCost O x b) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (r t : ℕ), 1 ≤ t → t ≤ r →
      (∀ u : ℕ, u ≤ t →
        s*(u : ℝ)-C*finiteFibreAllowance t ≤ finiteFibrePointCost A e u) →
      s*(r : ℝ)-H*((r : ℝ)/(t : ℝ)+3)*finiteFibreAllowance r ≤
        (precisionComplexityNat realPresentation O
          (projectionScalar e x) (dyadicRadius r) : ℝ) := by
  obtain ⟨J,hJ,hLocal⟩ := fiedlerStull_regularLocalInformation
    A O hAO x e he heO α D R s C hReg hR hs hsα hC hRet
  obtain ⟨P,hP,hSum⟩ := fiedlerStull_projection_sumGrowingBlocks A J hJ
  obtain ⟨Q,hQ,hPay⟩ := fiedlerStull_projection_information_payment A O hAO x e heO
  let H := P+Q+R+s
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  refine ⟨H,hH,?_⟩
  intro r t ht htr hDir
  let m := r/t+1
  let p := fiedlerStullRegularBlock r t
  obtain ⟨hleft,hright,hblock⟩ := fiedlerStullRegularBlockSpec r t ht htr
  have hsum := hSum x e m 1 r p s (ht.trans htr) hleft hright
    (fun j _ => (hblock j).2.2.1) (by
      intro j _
      obtain ⟨ha,hab,hbr,htb,hw⟩ := hblock j
      have h := hLocal (p j) (p (j+1)) t ha hab htb hw hDir
      have herr := mul_le_mul_of_nonneg_left (regularAllowance_mono hbr) hJ
      linarith only [h,herr])
  have hpay := hPay r
  have hU : 0 ≤ finiteFibreAllowance r := regularAllowance_nonneg r
  have hU1 : 1 ≤ finiteFibreAllowance r := regularAllowance_one r
  have htpos : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hdiv : ((r/t : ℕ) : ℝ) ≤ (r : ℝ)/(t : ℝ) := by
    apply (le_div_iff₀ htpos).2
    exact_mod_cast Nat.div_mul_le_self r t
  have hfactor : (m : ℝ)+1 ≤ (r : ℝ)/(t : ℝ)+3 := by
    dsimp only [m]
    push_cast
    linarith
  have hF1 : 1 ≤ (r : ℝ)/(t : ℝ)+3 := by
    have h := div_nonneg (Nat.cast_nonneg (α := ℝ) r) htpos.le
    linarith
  have hblockPay := mul_le_mul_of_nonneg_right hfactor (mul_nonneg hP hU)
  have hExtra := mul_le_mul_of_nonneg_right hF1 (mul_nonneg (add_nonneg hQ hR) hU)
  have hStart := mul_le_mul_of_nonneg_left hU1 hs.le
  have hStart' := mul_le_mul_of_nonneg_right hF1 (mul_nonneg hs.le hU)
  push_cast at hsum
  dsimp only [H]
  nlinarith only [hsum,hpay,hRet r,hblockPay,hExtra,hStart,hStart']

end

end Kolmogorov.PointToSet
