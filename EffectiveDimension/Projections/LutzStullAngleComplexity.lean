/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.LutzStullSingleScaleChain
import EffectiveDimension.Euclidean.BiLipschitzInvariance
import EffectiveDimension.Projections.OptimalOracleProjectionAngle
import EffectiveDimension.Distance.EffectiveSigmaTwo
import EffectiveDimension.Distance.CholakProjectionDecoder
import EffectiveDimension.OuterMeasure.ComputableFiniteSearch
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Complexity of the planar direction `(cos θ, sin θ)` versus the angle `θ`

* Taylor polynomials give a rationally computable, 1-Lipschitz version of
  `t ↦ π (cos t, sin t)` (clamped to `[-4, 4]`, shifted, coordinates permuted).
* Relative to `C ⊕ θ` (the canonical point oracle of `θ`) every permutation of
  `(cos θ, sin θ)` is described with `O(log r)` bits at precision `r`
  (`ss_angle_logKnown`).
* For `θ ∈ [0, π]`, `K_r(θ) ≤ K_r(π (cos θ, sin θ)) + O(log r)`
  (`ss_angle_precision_le`), via a grid search that inverts the map on the
  cube `[-2, 2]`, where it is antilipschitz with constant 4
  (`RationallyComputableMap.precision_le_of_localAntilipschitz`, a local
  version of the library's bi-Lipschitz inversion).
-/

namespace Kolmogorov.PointToSet
open scoped Computability NNReal

def ssExpStep (q : ℚ) (k : ℕ) (s : (ℚ × ℚ) × (ℚ × ℚ)) : (ℚ × ℚ) × (ℚ × ℚ) :=
  (((-(s.1.2 * q)) * ((k : ℚ) + 1)⁻¹, (s.1.1 * q) * ((k : ℚ) + 1)⁻¹),
   (s.2.1 + s.1.1, s.2.2 + s.1.2))

def ssExpTaylor (q : ℚ) : ℕ → (ℚ × ℚ) × (ℚ × ℚ)
  | 0 => ((1, 0), (0, 0))
  | k + 1 => ssExpStep q k (ssExpTaylor q k)

theorem ssExpTaylor_spec (q : ℚ) (k : ℕ) :
    (((ssExpTaylor q k).1.1 : ℂ) + ((ssExpTaylor q k).1.2 : ℂ) * Complex.I =
        ((q : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) ∧
    (((ssExpTaylor q k).2.1 : ℂ) + ((ssExpTaylor q k).2.2 : ℂ) * Complex.I =
        ∑ m ∈ Finset.range k, ((q : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)) := by
  induction k with
  | zero => simp [ssExpTaylor]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have hk : ((k : ℂ) + 1) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero k
    constructor
    · have key : ((q : ℂ) * Complex.I) ^ (k+1) / ((k+1).factorial : ℂ) =
          (((q : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) * ((q : ℂ) * Complex.I) /
            ((k : ℂ) + 1) := by
        rw [pow_succ, Nat.factorial_succ]
        push_cast
        have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
        field_simp
      rw [key, ← h1]
      simp only [ssExpTaylor, ssExpStep]
      push_cast
      field_simp
      linear_combination (-1 : ℂ) * ((ssExpTaylor q k).1.2 : ℂ) * (q : ℂ) * Complex.I_sq
    · rw [Finset.sum_range_succ, ← h1, ← h2]
      simp only [ssExpTaylor, ssExpStep]
      push_cast
      ring

theorem ssExpTaylor_computable :
    Computable (fun x : ℚ × ℕ => ssExpTaylor x.1 x.2) := by
  have hstep : Computable₂ (fun (x : ℚ × ℕ) (p : ℕ × ((ℚ × ℚ) × (ℚ × ℚ))) =>
      ssExpStep x.1 p.1 p.2) := by
    have hq : Computable (fun z : (ℚ × ℕ) × (ℕ × ((ℚ × ℚ) × (ℚ × ℚ))) => z.1.1) :=
      Computable.fst.comp Computable.fst
    have hk : Computable (fun z : (ℚ × ℕ) × (ℕ × ((ℚ × ℚ) × (ℚ × ℚ))) => z.2.1) :=
      Computable.fst.comp Computable.snd
    have hs : Computable (fun z : (ℚ × ℕ) × (ℕ × ((ℚ × ℚ) × (ℚ × ℚ))) => z.2.2) :=
      Computable.snd.comp Computable.snd
    have ha := Computable.fst.comp (Computable.fst.comp hs)
    have hb := Computable.snd.comp (Computable.fst.comp hs)
    have hs1 := Computable.fst.comp (Computable.snd.comp hs)
    have hs2 := Computable.snd.comp (Computable.snd.comp hs)
    have hkq := computable_nat_to_rat.comp hk
    have hk1 := computable₂_ratAdd.comp hkq (Computable.const (1 : ℚ))
    have hinv := Cholak.computable_ratInv.comp hk1
    have hbq := computable₂_ratMul.comp hb hq
    have hnbq := computable₂_ratSub.comp (Computable.const (0 : ℚ)) hbq
    have ht1 := computable₂_ratMul.comp hnbq hinv
    have haq := computable₂_ratMul.comp ha hq
    have ht2 := computable₂_ratMul.comp haq hinv
    have hu1 := computable₂_ratAdd.comp hs1 ha
    have hu2 := computable₂_ratAdd.comp hs2 hb
    exact ((ht1.pair ht2).pair (hu1.pair hu2)).of_eq fun z => by
      simp [ssExpStep]
  have h := Computable.nat_rec (f := fun x : ℚ × ℕ => x.2)
    (g := fun _ => (((1 : ℚ), (0 : ℚ)), ((0 : ℚ), (0 : ℚ))))
    Computable.snd (Computable.const _) hstep
  refine h.of_eq fun x => ?_
  obtain ⟨q, n⟩ := x
  simp only
  induction n with
  | zero => rfl
  | succ n ih => simp only [ssExpTaylor] at ih ⊢; rw [← ih]

theorem ss_four_pow_div_factorial (k : ℕ) :
    (4 : ℝ) ^ (k + 16) / ((k + 16).factorial : ℝ) * 2 ≤ dyadicRadius (k + 3) := by
  have h8 := Real.pow_div_factorial_le_exp (x := 8) (by norm_num) (k + 16)
  have he : Real.exp 8 < 4096 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 8 = Real.exp 1 ^ 8 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    have h3 : Real.exp 1 ^ 8 < (2.7182818286 : ℝ) ^ 8 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    have h4 : (2.7182818286 : ℝ) ^ 8 < 4096 := by norm_num
    linarith
  have hsplit : (4 : ℝ) ^ (k + 16) = (8 : ℝ) ^ (k + 16) * (1/2) ^ (k + 16) := by
    rw [← mul_pow]; norm_num
  have hf : (0 : ℝ) < ((k + 16).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hh : (0 : ℝ) < (1/2) ^ (k + 16) := by positivity
  rw [hsplit, mul_div_right_comm]
  have hle : (8 : ℝ) ^ (k + 16) / ((k + 16).factorial : ℝ) * (1/2) ^ (k + 16) * 2 ≤
      4096 * (1/2) ^ (k + 16) * 2 := by
    gcongr
    linarith
  refine hle.trans (le_of_eq ?_)
  simp only [dyadicRadius, pow_add]
  norm_num
  ring

theorem ssExp_err (q : ℚ) (hq : |(q : ℝ)| ≤ 4) (k : ℕ) :
    |Real.cos q - ((ssExpTaylor q (k+16)).2.1 : ℝ)| ≤ dyadicRadius (k+3) ∧
    |Real.sin q - ((ssExpTaylor q (k+16)).2.2 : ℝ)| ≤ dyadicRadius (k+3) := by
  set n := k + 16 with hn
  set x : ℂ := ((q : ℝ) : ℂ) * Complex.I with hx
  have hxn : ‖x‖ = |(q : ℝ)| := by
    simp [hx]
  have hb := Complex.exp_bound' (x := x) (n := n) (by
    rw [hxn]
    have h0 : (0 : ℝ) ≤ |(q : ℝ)| := abs_nonneg _
    rw [div_le_iff₀ (by positivity)]
    have : (17 : ℝ) ≤ (n.succ : ℝ) := by
      simp only [hn, Nat.succ_eq_add_one]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith)
  have hS := (ssExpTaylor_spec q n).2
  have hqx : ((q : ℂ) * Complex.I) = x := by simp [hx]
  rw [hqx] at hS
  rw [← hS] at hb
  have hexp : Complex.exp x = ((Real.cos q : ℝ) : ℂ) + ((Real.sin q : ℝ) : ℂ) * Complex.I := by
    rw [hx, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  set s1 := (ssExpTaylor q n).2.1
  set s2 := (ssExpTaylor q n).2.2
  have hw : Complex.exp x - ((s1 : ℂ) + (s2 : ℂ) * Complex.I) =
      ((Real.cos q - s1 : ℝ) : ℂ) + ((Real.sin q - s2 : ℝ) : ℂ) * Complex.I := by
    rw [hexp]; push_cast; ring
  rw [hw] at hb
  have hpow : ‖x‖ ^ n / (n.factorial : ℝ) * 2 ≤ (4 : ℝ) ^ n / (n.factorial : ℝ) * 2 := by
    have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    gcongr
    rw [hxn]; exact hq
  have hfin := hb.trans (hpow.trans (ss_four_pow_div_factorial k))
  set w : ℂ := ((Real.cos q - s1 : ℝ) : ℂ) + ((Real.sin q - s2 : ℝ) : ℂ) * Complex.I with hwdef
  have hre : w.re = Real.cos q - s1 := by
    simp only [hwdef, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
      mul_zero, add_zero]
  have him : w.im = Real.sin q - s2 := by
    simp only [hwdef, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im,
      mul_one, zero_add]
  constructor
  · have h := Complex.abs_re_le_norm w
    rw [hre] at h
    exact h.trans hfin
  · have h := Complex.abs_im_le_norm w
    rw [him] at h
    exact h.trans hfin

/-! ### Clamping -/

noncomputable def ssClampR (x : ℝ) : ℝ := max (-4) (min 4 x)

def ssClampQ (q : ℚ) : ℚ := max (-4) (min 4 q)

theorem ssClamp_cast (q : ℚ) : ((ssClampQ q : ℚ) : ℝ) = ssClampR q := by
  simp [ssClampQ, ssClampR]

theorem ssClampR_abs (x : ℝ) : |ssClampR x| ≤ 4 := by
  unfold ssClampR
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem ssClampR_of_mem {x : ℝ} (hx : x ∈ Set.Icc (-4 : ℝ) 4) : ssClampR x = x := by
  unfold ssClampR
  rw [min_eq_right hx.2, max_eq_right hx.1]

theorem ssClampR_lip (x y : ℝ) : |ssClampR x - ssClampR y| ≤ |x - y| := by
  unfold ssClampR
  have hxy := le_abs_self (x - y)
  have hyx := neg_abs_le (x - y)
  rw [abs_le]
  constructor <;>
  · simp only [max_def, min_def]
    split_ifs <;> linarith

/-! ### The angle map and its approximations -/

theorem ss_dist_fin1 (t t' : EuclideanSpace ℝ (Fin 1)) : dist t t' = |t 0 - t' 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_abs]

theorem ss_dist_fin2_le (a b : EuclideanSpace ℝ (Fin 2)) :
    dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [abs_nonneg (a 0 - b 0), abs_nonneg (a 1 - b 1), sq_abs (a 0 - b 0),
    sq_abs (a 1 - b 1)]

theorem ss_angle_dist_sq (a b : ℝ) :
    dist (stullProjectionAngle a) (stullProjectionAngle b) ^ 2 =
      4 * (Real.sin ((a-b)/2)) ^ 2 := by
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
  have hc := Real.cos_two_mul ((a-b)/2)
  rw [show 2*((a-b)/2)=a-b by ring, Real.cos_sub] at hc
  simp [stullProjectionAngle, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith only [hc, Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b,
    Real.sin_sq_add_cos_sq ((a-b)/2)]

theorem ss_angle_dist (a b : ℝ) :
    dist (stullProjectionAngle a) (stullProjectionAngle b) = 2 * |Real.sin ((a-b)/2)| := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).1
  rw [ss_angle_dist_sq, mul_pow, sq_abs]
  norm_num

theorem ss_angle_lip (a b : ℝ) :
    dist (stullProjectionAngle a) (stullProjectionAngle b) ≤ |a - b| := by
  rw [ss_angle_dist]
  have h := Real.abs_sin_le_abs (x := (a-b)/2)
  rw [abs_div, abs_two] at h
  linarith

theorem ss_abs_le_four_abs_sin {x : ℝ} (hx : |x| ≤ 2) : |x| ≤ 4 * |Real.sin x| := by
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ 2 → y ≤ 4 * Real.sin y := by
    intro y hy0 hy2
    have hpi3 := Real.pi_gt_three
    have hpi := Real.pi_lt_d2
    have hs := Real.mul_le_sin (x := y/2) (by linarith) (by linarith)
    have hcos1 : Real.cos (y/2) ≥ Real.cos 1 :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have hb := Real.cos_bound (x := 1) (by norm_num)
    rw [abs_le] at hb
    have hcos : Real.cos 1 ≥ 43/96 := by norm_num at hb; linarith [hb.1]
    have h2 : Real.sin y = 2 * Real.sin (y/2) * Real.cos (y/2) := by
      rw [← Real.sin_two_mul]; ring_nf
    have hdiv : 2 / Real.pi * (y/2) ≥ y / 3.15 := by
      rw [ge_iff_le, div_le_iff₀ (by norm_num)]
      have : 2 / Real.pi * (y / 2) * 3.15 = y * (3.15 / Real.pi) := by ring
      rw [this]
      have h1 : 1 ≤ 3.15 / Real.pi := by rw [le_div_iff₀ (by linarith)]; linarith
      nlinarith
    have hsin2 : Real.sin (y/2) ≥ y / 3.15 := le_trans hdiv hs
    have hy315 : 0 ≤ y / 3.15 := by positivity
    have hprod : y / 3.15 * (43 / 96) ≤ Real.sin (y / 2) * Real.cos (y / 2) :=
      mul_le_mul hsin2 (le_trans hcos hcos1) (by norm_num) (by linarith)
    rw [h2]
    have : y ≤ 8 * (y / 3.15 * (43 / 96)) := by
      rw [show 8 * (y / 3.15 * (43 / 96)) = y * (8 * 43 / (3.15 * 96)) by ring]
      have : (1 : ℝ) ≤ 8 * 43 / (3.15 * 96) := by norm_num
      nlinarith
    linarith
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx ⊢
    have := key x h0 hx
    have hsin : 0 ≤ Real.sin x := by linarith
    rw [abs_of_nonneg hsin]; exact this
  · rw [abs_of_nonpos h0] at hx ⊢
    have := key (-x) (by linarith) hx
    rw [Real.sin_neg] at this
    have hsin : Real.sin x ≤ 0 := by linarith
    rw [abs_of_nonpos hsin]; linarith

/-- The (clamped, shifted, permuted) angle map `t ↦ π (cos, sin) (clamp (t + s))`. -/
noncomputable def ssAngleMap (s : ℚ) (π : Equiv.Perm (Fin 2))
    (t : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π
    (stullProjectionAngle (ssClampR (t 0 + s)))

theorem ssAngleMap_lipschitz (s : ℚ) (π : Equiv.Perm (Fin 2)) :
    LipschitzWith 1 (ssAngleMap s π) := by
  apply LipschitzWith.of_dist_le_mul
  intro t t'
  simp only [ssAngleMap, LinearIsometryEquiv.dist_map, NNReal.coe_one, one_mul]
  refine (ss_angle_lip _ _).trans ?_
  refine (ssClampR_lip _ _).trans ?_
  rw [ss_dist_fin1]
  apply le_of_eq
  congr 1
  ring

theorem ssAngleMap_euclideanOne (s : ℚ) (π : Equiv.Perm (Fin 2)) (θ : ℝ)
    (hθ : θ + s ∈ Set.Icc (-4 : ℝ) 4) :
    ssAngleMap s π (euclideanOne θ) =
      LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π (stullProjectionAngle (θ + s)) := by
  simp only [ssAngleMap, euclideanOne, PiLp.toLp_apply]
  rw [ssClampR_of_mem hθ]

def ssPermVec (π : Equiv.Perm (Fin 2)) (v : ℚ × ℚ) : Fin 2 → ℚ :=
  fun i => if π.symm i = 0 then v.1 else v.2

theorem ssPermVec_primrec (π : Equiv.Perm (Fin 2)) : Primrec (ssPermVec π) := by
  rw [Primrec.fin_curry]
  have hc : PrimrecPred (fun z : (ℚ × ℚ) × Fin 2 => π.symm z.2 = 0) :=
    Primrec.eq.comp ((Primrec.dom_finite (fun i : Fin 2 => π.symm i)).comp Primrec.snd)
      (Primrec.const 0)
  exact (Primrec.ite hc (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)).of_eq
    fun z => rfl

def ssAngleApprox (s : ℚ) (π : Equiv.Perm (Fin 2)) (x : (Fin 1 → ℚ) × ℕ) : Fin 2 → ℚ :=
  ssPermVec π ((ssExpTaylor (ssClampQ (x.1 0 + s)) (x.2 + 16)).2)

theorem ssAngleApprox_computable (s : ℚ) (π : Equiv.Perm (Fin 2)) :
    Computable (ssAngleApprox s π) := by
  have h0 : Computable (fun x : (Fin 1 → ℚ) × ℕ => x.1 0) :=
    Computable.fin_app.comp Computable.fst (Computable.const 0)
  have hs := computable₂_ratAdd.comp h0 (Computable.const s)
  have hmin := computable_ratMin.comp (Computable.const (4 : ℚ)) hs
  have hcl := computable_ratMax.comp (Computable.const (-4 : ℚ)) hmin
  have hk : Computable (fun x : (Fin 1 → ℚ) × ℕ => x.2 + 16) :=
    (Primrec.nat_add.comp Primrec.id (Primrec.const 16)).to_comp.comp Computable.snd
  have ht := ssExpTaylor_computable.comp (hcl.pair hk)
  have hv := Computable.snd.comp ht
  exact ((ssPermVec_primrec π).to_comp.comp hv).of_eq fun x => rfl

theorem ssAngleMap_rationallyComputable (s : ℚ) (π : Equiv.Perm (Fin 2)) :
    RationallyComputableMap 1 2 (ssAngleMap s π) := by
  refine ⟨ssAngleApprox s π, ssAngleApprox_computable s π, fun p k => ?_⟩
  set q := ssClampQ (p 0 + s) with hq
  have hqabs : |(q : ℝ)| ≤ 4 := by
    rw [hq, ssClamp_cast]; exact ssClampR_abs _
  obtain ⟨hc, hsn⟩ := ssExp_err q hqabs k
  have hpt : rationalEuclideanPoint (ssAngleApprox s π (p, k)) =
      LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π
        (rationalEuclideanPoint ![(ssExpTaylor q (k + 16)).2.1, (ssExpTaylor q (k + 16)).2.2]) := by
    ext i
    simp only [rationalEuclideanPoint_apply, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply, ssAngleApprox, ssPermVec]
    rw [← hq]
    rcases Fin.exists_fin_two.mp ⟨π.symm i, rfl⟩ with h | h <;> simp [h]
  have hmap : ssAngleMap s π (rationalEuclideanPoint p) =
      LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π (stullProjectionAngle (q : ℝ)) := by
    simp only [ssAngleMap, rationalEuclideanPoint_apply]
    rw [hq, ssClamp_cast]
    push_cast
    rfl
  rw [hpt, hmap, LinearIsometryEquiv.dist_map]
  refine (ss_dist_fin2_le _ _).trans_lt ?_
  simp only [rationalEuclideanPoint_apply, stullProjectionAngle, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [abs_sub_comm, abs_sub_comm ((((ssExpTaylor q (k + 16)).2.2 : ℚ) : ℝ))]
  have h3 : dyadicRadius (k + 3) * 2 < dyadicRadius k := by
    simp only [dyadicRadius, pow_add]
    have := dyadicRadius_pos k
    simp only [dyadicRadius] at this
    nlinarith
  linarith

/-! ### Shifts -/

noncomputable def ssShiftMap (s : ℚ) (t : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  euclideanOne (t 0 + s)

theorem ssShiftMap_lipschitz (s : ℚ) : LipschitzWith 1 (ssShiftMap s) := by
  apply LipschitzWith.of_dist_le_mul
  intro t t'
  rw [ss_dist_fin1, ss_dist_fin1]
  simp only [ssShiftMap, euclideanOne, PiLp.toLp_apply, NNReal.coe_one, one_mul]
  apply le_of_eq
  congr 1
  ring

theorem ssShiftMap_rationallyComputable (s : ℚ) :
    RationallyComputableMap 1 1 (ssShiftMap s) := by
  let g : (Fin 1 → ℚ) × ℕ → (Fin 1 → ℚ) := fun x _ => x.1 0 + s
  have hconst : Primrec (fun q : ℚ => (fun _ : Fin 1 => q)) := by
    rw [Primrec.fin_curry]
    exact Primrec.fst
  have h0 : Computable (fun x : (Fin 1 → ℚ) × ℕ => x.1 0) :=
    Computable.fin_app.comp Computable.fst (Computable.const 0)
  have hs := computable₂_ratAdd.comp h0 (Computable.const s)
  refine ⟨g, (hconst.to_comp.comp hs).of_eq fun x => rfl, fun p k => ?_⟩
  have heq : rationalEuclideanPoint (g (p, k)) = ssShiftMap s (rationalEuclideanPoint p) := by
    ext i
    simp [g, ssShiftMap, euclideanOne, rationalEuclideanPoint_apply]
  rw [heq, dist_self]
  exact dyadicRadius_pos k

/-! ### A local version of the bi-Lipschitz inversion -/

private theorem la_decode_canonical_center (d i : ℕ) :
    rationalEuclideanPoint
        (rationalEuclideanVectorDecode d
          (natBits (euclideanCanonicalIndex d i))) =
      (euclideanPresentation d).ι i := by
  calc
    rationalEuclideanPoint
        (rationalEuclideanVectorDecode d
          (natBits (euclideanCanonicalIndex d i))) =
        (euclideanPresentation d).ι (euclideanCanonicalIndex d i) := by
          rw [euclideanPresentation_center_rationalVector]
          have hm : decodeBits (natBits (euclideanCanonicalIndex d i)) =
              euclideanCanonicalIndex d i := decodeBits_natBits _
          simp only [rationalEuclideanVectorDecode, hm]
          rfl
    _ = (euclideanPresentation d).ι i :=
      euclideanCanonicalIndex_center d i

private theorem la_exists_le_two_pow (L : ℝ≥0) : ∃ c : ℕ, (L : ℝ) ≤ 2 ^ c := by
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (L : ℝ) (by norm_num : (1 : ℝ) < 2)
  exact ⟨c, hc.le⟩

private theorem la_dyadicRadius_add (a b : ℕ) :
    dyadicRadius (a + b) = dyadicRadius a * dyadicRadius b := by
  simp only [dyadicRadius, pow_add]

private theorem la_two_pow_mul_dyadicRadius (c : ℕ) :
    (2 : ℝ) ^ c * dyadicRadius c = 1 := by
  simp only [dyadicRadius, ← mul_pow]
  norm_num

/-! ### Rational squared distances -/

private def laTail {n : ℕ} (q : Fin (n + 1) → ℚ) : Fin n → ℚ :=
  fun i => q i.succ

private theorem laTail_computable (n : ℕ) :
    Computable (@laTail n) := by
  apply Primrec.to_comp
  rw [Primrec.fin_curry]
  exact Primrec.fin_app.comp Primrec.fst
    ((Primrec.dom_finite (fun i : Fin n => i.succ)).comp Primrec.snd)

private def laSqDist :
    {n : ℕ} → (Fin n → ℚ) → (Fin n → ℚ) → ℚ
  | 0, _, _ => 0
  | _ + 1, q, r =>
      (q 0 - r 0) * (q 0 - r 0) + laSqDist (laTail q) (laTail r)

private theorem laSqDist_computable (n : ℕ) :
    Computable (fun qr : (Fin n → ℚ) × (Fin n → ℚ) =>
      laSqDist qr.1 qr.2) := by
  induction n with
  | zero =>
      exact (Computable.const (0 : ℚ)).of_eq fun qr => by
        simp [laSqDist]
  | succ n ih =>
      have hf : Computable
          (fun qr : (Fin (n + 1) → ℚ) × (Fin (n + 1) → ℚ) =>
            qr.1) := Computable.fst
      have hg : Computable
          (fun qr : (Fin (n + 1) → ℚ) × (Fin (n + 1) → ℚ) =>
            qr.2) := Computable.snd
      have hz : Computable
          (fun _ : (Fin (n + 1) → ℚ) × (Fin (n + 1) → ℚ) =>
            (0 : Fin (n + 1))) := Computable.const 0
      have hq := Primrec.fin_app.to_comp.comp hf hz
      have hr := Primrec.fin_app.to_comp.comp hg hz
      have htq := (laTail_computable n).comp hf
      have htr := (laTail_computable n).comp hg
      have hdiff := computable₂_ratSub.comp hq hr
      have hsq := computable₂_ratMul.comp hdiff hdiff
      have htail := ih.comp (htq.pair htr)
      have h := computable₂_ratAdd.comp hsq htail
      exact h.of_eq fun qr => by
        simp only [laSqDist]
        rfl

private theorem laSqDist_cast {n : ℕ} (q r : Fin n → ℚ) :
    ((laSqDist q r : ℚ) : ℝ) =
      ∑ i : Fin n, ((q i : ℝ) - (r i : ℝ)) ^ 2 := by
  induction n with
  | zero => simp [laSqDist]
  | succ n ih =>
      rw [Fin.sum_univ_succ]
      simp only [laSqDist, Rat.cast_add, Rat.cast_mul, Rat.cast_sub]
      rw [ih (laTail q) (laTail r)]
      simp only [laTail]
      ring

private theorem la_dist_lt_iff {n : ℕ}
    (q r : Fin n → ℚ) {δ : ℚ} (hδ : 0 < δ) :
    dist (rationalEuclideanPoint q) (rationalEuclideanPoint r) < δ ↔
      laSqDist q r < δ * δ := by
  have hδr : (0 : ℝ) < δ := by exact_mod_cast hδ
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hδr]
  have hsum : ∑ i : Fin n,
      dist (rationalEuclideanPoint q i) (rationalEuclideanPoint r i) ^ 2 =
      ((laSqDist q r : ℚ) : ℝ) := by
    rw [laSqDist_cast]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rationalEuclideanPoint_apply, rationalEuclideanPoint_apply,
      Real.dist_eq, sq_abs]
  rw [hsum, pow_two]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

/-! ### Reverse direction: inverting by a grid search -/

/-- Grid points whose computed image is within `2^{-(n+a+1)}` of the
rational target `q'`. -/
private def laCandidates (m d B a b : ℕ)
    (g : (Fin m → ℚ) × ℕ → (Fin d → ℚ))
    (q' : Fin d → ℚ) (n : ℕ) : List (Fin m → ℚ) :=
  (rationalCubeGrid m B (n + a + b + 3 + dyadicGridShift m)).filter
    (fun p => decide (laSqDist (g (p, n + a + 3)) q' <
      halfPowQ (n + a + 1) * halfPowQ (n + a + 1)))

private def laReverseCode (m d B a b : ℕ)
    (g : (Fin m → ℚ) × ℕ → (Fin d → ℚ))
    (v : ((BitString × BitString) × ℕ) × ℕ) : BitString :=
  rationalEuclideanVectorCode m
    (laCandidates m d B a b g
      (rationalEuclideanVectorDecode d v.1.1.1) v.1.2).headI

private theorem laReverseCode_computable (m d B a b : ℕ)
    (g : (Fin m → ℚ) × ℕ → (Fin d → ℚ)) (hg : Computable g) :
    Computable (laReverseCode m d B a b g) := by
  have hs : Computable
      (fun v : ((BitString × BitString) × ℕ) × ℕ => v.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hn : Computable
      (fun v : ((BitString × BitString) × ℕ) × ℕ => v.1.2) :=
    Computable.snd.comp Computable.fst
  have hdec := (rationalEuclideanVectorDecode_computable d).comp hs
  -- the list of grid points
  have hprec : Computable (fun v : ((BitString × BitString) × ℕ) × ℕ =>
      v.1.2 + a + b + 3 + dyadicGridShift m) := by
    have h1 := Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp
        (Primrec.nat_add.comp Primrec.id (Primrec.const a))
        (Primrec.const b)) (Primrec.const 3))
      (Primrec.const (dyadicGridShift m))
    exact h1.to_comp.comp hn
  have hgrid := (rationalCubeGrid_computable m B).comp hprec
  -- the filter predicate
  let P : (((BitString × BitString) × ℕ) × ℕ) → (Fin m → ℚ) → Bool :=
    fun v p => decide (laSqDist
      (g (p, v.1.2 + a + 3)) (rationalEuclideanVectorDecode d v.1.1.1) <
        halfPowQ (v.1.2 + a + 1) * halfPowQ (v.1.2 + a + 1))
  have hP : Computable₂ P := by
    have hv : Computable (fun z : (((BitString × BitString) × ℕ) × ℕ) ×
        (Fin m → ℚ) => z.1) := Computable.fst
    have hp : Computable (fun z : (((BitString × BitString) × ℕ) × ℕ) ×
        (Fin m → ℚ) => z.2) := Computable.snd
    have hnz := hn.comp hv
    have hk : Computable (fun z : (((BitString × BitString) × ℕ) × ℕ) ×
        (Fin m → ℚ) => z.1.1.2 + a + 3) :=
      (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.id
        (Primrec.const a)) (Primrec.const 3)).to_comp.comp hnz
    have hk' : Computable (fun z : (((BitString × BitString) × ℕ) × ℕ) ×
        (Fin m → ℚ) => z.1.1.2 + a + 1) :=
      (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.id
        (Primrec.const a)) (Primrec.const 1)).to_comp.comp hnz
    have himg := hg.comp (hp.pair hk)
    have hq := hdec.comp hv
    have hsq := (laSqDist_computable d).comp (himg.pair hq)
    have hh := halfPowQ_computable.comp hk'
    have hthr := computable₂_ratMul.comp hh hh
    have h := ComputableReals.primrec_ratLt.decide.to_comp.comp hsq hthr
    exact h.to₂
  have hfilter := computable_list_filter hgrid hP
  have hhead := Primrec.list_headI.to_comp.comp hfilter
  exact ((rationalEuclideanVectorCode_computable m).comp hhead).of_eq
    fun _ => rfl

/-- A rationally computable bi-Lipschitz map does not decrease the
oracle-relative dyadic precision cost by more than a logarithmic term,
at each fixed point. N. Lutz (2017), Lemma 4. -/
theorem RationallyComputableMap.precision_le_of_localAntilipschitz
    {m d : ℕ} {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    (hf : RationallyComputableMap m d f) {L K : ℝ≥0}
    (hL : LipschitzWith L f) (B : ℕ)
    (hK : ∀ y w : EuclideanSpace ℝ (Fin m), (∀ i, y i ∈ Set.Icc (-(B : ℝ)) B) →
      (∀ i, w i ∈ Set.Icc (-(B : ℝ)) B) → dist y w ≤ (K : ℝ) * dist (f y) (f w))
    (A : Set ℕ) (x : EuclideanSpace ℝ (Fin m))
    (hB : ∀ i, x i ∈ Set.Icc (-(B : ℝ)) B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation m) A x
          (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation d) A (f x)
          (dyadicRadius r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨g, hg, hgf⟩ := hf
  obtain ⟨a, ha⟩ := la_exists_le_two_pow K
  obtain ⟨b, hb⟩ := la_exists_le_two_pow L
  obtain ⟨C₁, hC₁, hrec⟩ :=
    precisionComplexityNat_le_of_reconstruction A d m
      (laReverseCode m d B a b g)
      (laReverseCode_computable m d B a b g hg) 1
  obtain ⟨C₂, hC₂, hrefine⟩ := precisionComplexityNat_refine_const A d (a + 3)
  refine ⟨2 * C₁ + C₂, by positivity, fun r => ?_⟩
  have hLnn : (0 : ℝ) ≤ L := L.2
  have hKnn : (0 : ℝ) ≤ K := K.2
  have hstep := hrec (f x) x [] r (r + (a + 3)) r (by
    intro i hi
    refine ⟨0, Nat.one_pos, _, rfl, ?_⟩
    set q' : Fin d → ℚ := rationalEuclideanVectorDecode d
      (natBits (euclideanCanonicalIndex d i)) with hq'
    have hcenter : rationalEuclideanPoint q' = (euclideanPresentation d).ι i :=
      la_decode_canonical_center d i
    have hq'x : dist (rationalEuclideanPoint q') (f x) <
        dyadicRadius (r + a + 3) := by
      rw [hcenter]
      simpa [show r + (a + 3) = r + a + 3 by omega] using hi
    set cands := laCandidates m d B a b g q' r with hcands
    -- the grid point next to x passes the test
    set s : ℕ := r + a + b + 3 + dyadicGridShift m with hs
    set p₀ : Fin m → ℚ := realDyadicGrid x s with hp₀
    have hp₀grid : p₀ ∈ rationalCubeGrid m B s :=
      rationalCubeGrid_mem_of_coordinates m B s p₀ fun i =>
        realDyadicFloor_mem_rationalLineGrid B s (x i) (hB i)
    have hp₀x : dist (rationalEuclideanPoint p₀) x <
        dyadicRadius (r + a + b + 3) := by
      have h := realDyadicGrid_mem_ball x (r + a + b + 3)
      simpa [hs, hp₀] using h
    have hthr_pos : (0 : ℚ) < halfPowQ (r + a + 1) := by
      unfold halfPowQ
      positivity
    have hthr_cast : ((halfPowQ (r + a + 1) : ℚ) : ℝ) =
        dyadicRadius (r + a + 1) := halfPowQ_cast _
    have hquarter : dyadicRadius (r + a + 3) * 4 = dyadicRadius (r + a + 1) := by
      simp only [dyadicRadius, show r + a + 3 = (r + a + 1) + 2 by omega,
        pow_add]
      norm_num
      ring
    have hpass : p₀ ∈ cands := by
      rw [hcands, laCandidates, List.mem_filter]
      refine ⟨hp₀grid, ?_⟩
      rw [decide_eq_true_eq, ← la_dist_lt_iff _ _ hthr_pos,
        hthr_cast]
      have h1 := hgf p₀ (r + a + 3)
      have h2 : dist (f (rationalEuclideanPoint p₀)) (f x) ≤
          (L : ℝ) * dist (rationalEuclideanPoint p₀) x := hL.dist_le_mul _ _
      have h3 : (L : ℝ) * dist (rationalEuclideanPoint p₀) x ≤
          dyadicRadius (r + a + 3) := by
        have hsplit : dyadicRadius (r + a + b + 3) =
            dyadicRadius (r + a + 3) * dyadicRadius b := by
          rw [show r + a + b + 3 = (r + a + 3) + b by omega, la_dyadicRadius_add]
        calc (L : ℝ) * dist (rationalEuclideanPoint p₀) x
            ≤ (2 : ℝ) ^ b * dyadicRadius (r + a + b + 3) :=
              mul_le_mul hb hp₀x.le dist_nonneg (by positivity)
          _ = dyadicRadius (r + a + 3) := by
              rw [hsplit]
              calc (2 : ℝ) ^ b * (dyadicRadius (r + a + 3) * dyadicRadius b)
                  = dyadicRadius (r + a + 3) * ((2 : ℝ) ^ b * dyadicRadius b) := by
                    ring
                _ = dyadicRadius (r + a + 3) := by
                    rw [la_two_pow_mul_dyadicRadius, mul_one]
      have h4 := dist_triangle (rationalEuclideanPoint (g (p₀, r + a + 3)))
        (f (rationalEuclideanPoint p₀)) (rationalEuclideanPoint q')
      have h5 := dist_triangle (f (rationalEuclideanPoint p₀)) (f x)
        (rationalEuclideanPoint q')
      have h6 := dist_comm (rationalEuclideanPoint q') (f x)
      have hpos := dyadicRadius_pos (r + a + 3)
      linarith
    -- the chosen point is the head of the nonempty candidate list
    have hne : cands ≠ [] := List.ne_nil_of_mem hpass
    have hhead : cands.headI ∈ cands := by
      obtain ⟨p, l, hpl⟩ := List.exists_cons_of_ne_nil hne
      rw [hpl]
      exact List.mem_cons_self
    have hmemf : ∀ p ∈ cands, dist (rationalEuclideanPoint (g (p, r + a + 3)))
        (rationalEuclideanPoint q') < dyadicRadius (r + a + 1) := by
      intro p hpc
      rw [hcands, laCandidates, List.mem_filter, decide_eq_true_eq,
        ← la_dist_lt_iff _ _ hthr_pos, hthr_cast] at hpc
      exact hpc.2
    set p := (laCandidates m d B a b g q' r).headI with hp
    have htest : dist (rationalEuclideanPoint (g (p, r + a + 3)))
        (rationalEuclideanPoint q') < dyadicRadius (r + a + 1) :=
      hmemf p hhead
    have h1 := hgf p (r + a + 3)
    have h4 := dist_triangle (f (rationalEuclideanPoint p))
      (rationalEuclideanPoint (g (p, r + a + 3))) (f x)
    have h5 := dist_triangle (rationalEuclideanPoint (g (p, r + a + 3)))
      (rationalEuclideanPoint q') (f x)
    have h6 := dist_comm (rationalEuclideanPoint (g (p, r + a + 3)))
      (f (rationalEuclideanPoint p))
    have himg : dist (f (rationalEuclideanPoint p)) (f x) <
        6 * dyadicRadius (r + a + 3) := by
      have hpos := dyadicRadius_pos (r + a + 3)
      linarith
    have hpgrid : p ∈ rationalCubeGrid m B (r + a + b + 3 + dyadicGridShift m) := by
      have hh := hhead
      rw [hcands, laCandidates, List.mem_filter] at hh
      exact hh.1
    have hpbox : ∀ i, rationalEuclideanPoint p i ∈ Set.Icc (-(B : ℝ)) B := by
      intro i
      obtain ⟨h1, h2⟩ := rationalLineGrid_bounds
        (coordinates_of_mem_rationalCubeGrid m B _ p hpgrid i)
      rw [rationalEuclideanPoint_apply]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hanti : dist (rationalEuclideanPoint p) x ≤
        (K : ℝ) * dist (f (rationalEuclideanPoint p)) (f x) :=
      hK _ _ hpbox hB
    have hsplit : dyadicRadius (r + a + 3) =
        dyadicRadius r * dyadicRadius a * dyadicRadius 3 := by
      rw [show r + a + 3 = (r + a) + 3 by omega, la_dyadicRadius_add,
        la_dyadicRadius_add]
    have hthree : dyadicRadius 3 = 1 / 8 := by
      simp only [dyadicRadius]
      norm_num
    have hrpos := dyadicRadius_pos r
    have hapos := dyadicRadius_pos a
    have hKbound : (K : ℝ) * dist (f (rationalEuclideanPoint p)) (f x) ≤
        (2 : ℝ) ^ a * (6 * dyadicRadius (r + a + 3)) :=
      mul_le_mul ha himg.le dist_nonneg (by positivity)
    have hfinal : (2 : ℝ) ^ a * (6 * dyadicRadius (r + a + 3)) =
        (3 / 4) * dyadicRadius r := by
      rw [hsplit, hthree]
      have h2a := la_two_pow_mul_dyadicRadius a
      calc (2 : ℝ) ^ a * (6 * (dyadicRadius r * dyadicRadius a * (1 / 8)))
          = (3 / 4) * dyadicRadius r * ((2 : ℝ) ^ a * dyadicRadius a) := by ring
        _ = (3 / 4) * dyadicRadius r := by rw [h2a, mul_one]
    show dist (rationalEuclideanPoint
      (laCandidates m d B a b g
        (rationalEuclideanVectorDecode d
          (natBits (euclideanCanonicalIndex d i))) r).headI) x < dyadicRadius r
    rw [← hq', ← hp]
    linarith)
  have hr := hrefine (f x) r
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      linarith)
  simp only [List.length_nil, Nat.cast_zero, zero_add] at hstep
  have hlog2' : Real.logb 2 (2 : ℝ) = 1 := by simp
  rw [hlog2'] at hstep
  nlinarith



/-! ### Complexity of the direction and of the angle -/

/-- Relative to `C ⊕ θ`, every coordinate permutation of `(cos θ, sin θ)`
is described at precision `u` with `O(log u)` bits. -/
theorem ss_angle_logKnown (C : Set ℕ) (θ : ℝ) (hθ : θ ∈ Set.Icc (-4 : ℝ) 4)
    (π : Equiv.Perm (Fin 2)) :
    LogPrecisionKnown (oracleJoin C (pointOracle (euclideanOne θ)))
      (LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π (stullProjectionAngle θ)) := by
  set O := oracleJoin C (pointOracle (euclideanOne θ))
  have h1 : LogPrecisionKnown O (euclideanOne θ) :=
    (logPrecisionKnown_pointOracle _).mono (oracle_joins_right _ _)
  obtain ⟨c, hc⟩ := h1
  obtain ⟨K, hK, hlip⟩ := (ssAngleMap_rationallyComputable 0 π).precision_le_of_lipschitz
    (ssAngleMap_lipschitz 0 π) O
  have hmap := ssAngleMap_euclideanOne 0 π θ (by simpa using hθ)
  simp only [Rat.cast_zero, add_zero] at hmap
  refine ⟨c + K, fun r => ?_⟩
  have h := hlip (euclideanOne θ) r
  rw [hmap] at h
  have := hc r
  linarith

/-- For `θ ∈ [0, π]`, the angle costs at most the (permuted) direction plus
a logarithmic term. -/
theorem ss_angle_precision_le (B : Set ℕ) (θ : ℝ) (hθ : θ ∈ Set.Icc 0 Real.pi)
    (π : Equiv.Perm (Fin 2)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ u : ℕ,
      (precisionComplexityNat realPresentation B θ (dyadicRadius u) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) B
          (LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π (stullProjectionAngle θ))
          (dyadicRadius u) : ℝ) + c * Real.logb 2 ((u : ℝ) + 2) + c := by
  have hpi4 := Real.pi_lt_four
  obtain ⟨a, ha⟩ := precisionComplexityNat_real_euclideanOne_equiv B
  obtain ⟨c1, hc1, h1⟩ := (ssShiftMap_rationallyComputable 2).precision_le_of_lipschitz
    (ssShiftMap_lipschitz 2) B
  set x := euclideanOne (θ - 2) with hxdef
  have hx : ∀ i, x i ∈ Set.Icc (-((2 : ℕ) : ℝ)) ((2 : ℕ) : ℝ) := by
    intro i
    simp only [hxdef, euclideanOne, PiLp.toLp_apply, Nat.cast_ofNat, Set.mem_Icc]
    constructor <;> linarith [hθ.1, hθ.2]
  have hK : ∀ y w : EuclideanSpace ℝ (Fin 1),
      (∀ i, y i ∈ Set.Icc (-((2 : ℕ) : ℝ)) ((2 : ℕ) : ℝ)) →
      (∀ i, w i ∈ Set.Icc (-((2 : ℕ) : ℝ)) ((2 : ℕ) : ℝ)) →
      dist y w ≤ ((4 : ℝ≥0) : ℝ) * dist (ssAngleMap 2 π y) (ssAngleMap 2 π w) := by
    intro y w hy hw
    have hy0 := hy 0
    have hw0 := hw 0
    simp only [Nat.cast_ofNat, Set.mem_Icc] at hy0 hw0
    have hfy : ssAngleMap 2 π y =
        LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π (stullProjectionAngle (y 0 + 2)) := by
      simp only [ssAngleMap]
      rw [ssClampR_of_mem (by push_cast; constructor <;> linarith)]
      push_cast; rfl
    have hfw : ssAngleMap 2 π w =
        LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π (stullProjectionAngle (w 0 + 2)) := by
      simp only [ssAngleMap]
      rw [ssClampR_of_mem (by push_cast; constructor <;> linarith)]
      push_cast; rfl
    rw [hfy, hfw, LinearIsometryEquiv.dist_map, ss_angle_dist, ss_dist_fin1]
    have harg : (y 0 + 2 - (w 0 + 2)) / 2 = (y 0 - w 0) / 2 := by ring
    rw [harg]
    have hb : |(y 0 - w 0) / 2| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    have h4 := ss_abs_le_four_abs_sin hb
    rw [abs_div, abs_two] at h4
    push_cast
    linarith
  obtain ⟨c2, hc2, h2⟩ :=
    (ssAngleMap_rationallyComputable 2 π).precision_le_of_localAntilipschitz
      (K := 4) (ssAngleMap_lipschitz 2 π) 2 hK B x hx
  have hfx : ssAngleMap 2 π x =
      LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π (stullProjectionAngle θ) := by
    rw [hxdef, ssAngleMap_euclideanOne 2 π (θ - 2) (by
      push_cast; constructor <;> linarith [hθ.1, hθ.2])]
    push_cast
    ring_nf
  have hsx : ssShiftMap 2 x = euclideanOne θ := by
    simp only [hxdef, ssShiftMap, euclideanOne, PiLp.toLp_apply]
    push_cast
    ring_nf
  refine ⟨a + c1 + c2, by positivity, fun u => ?_⟩
  have e1 : (precisionComplexityNat realPresentation B θ (dyadicRadius u) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) B (euclideanOne θ)
        (dyadicRadius u) : ℝ) + a := by
    exact_mod_cast (ha θ u).1
  have e2 := h1 x u
  rw [hsx] at e2
  have e3 := h2 u
  rw [hfx] at e3
  have hL : 0 ≤ Real.logb 2 ((u : ℝ) + 2) := Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) u])
  nlinarith [Nat.cast_nonneg (α := ℝ) a]

end Kolmogorov.PointToSet
