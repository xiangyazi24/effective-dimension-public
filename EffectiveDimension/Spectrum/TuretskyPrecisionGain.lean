/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.SelfChainUniform
import EffectiveDimension.Kakeya.FiniteConditionTransfer
import EffectiveDimension.Projections.OracleBudgetCount
import EffectiveDimension.Spectrum.TuretskyPrecisionStability

/-!
# Local precision gain from radial levels

For Turetsky's connectedness theorem, cited as Theorem 1 in Stull,
arXiv:2102.00134. Distinct nearby radial levels force distinct fine rational
approximations. Their conditional complexities can be counted using one
coarse rational approximation common to every radial level.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

private theorem turetskyRadius_add (a b : ℕ) :
    dyadicRadius (a + b) = dyadicRadius a * dyadicRadius b := by
  unfold dyadicRadius
  exact pow_add _ _ _

private theorem turetskyRadius_one : dyadicRadius 1 = (1 : ℝ) / 2 := by
  norm_num [dyadicRadius]

private theorem turetskyRadius_le_one (r : ℕ) : dyadicRadius r ≤ 1 := by
  simpa only [dyadicRadius, pow_zero] using dyadicRadius_antitone (Nat.zero_le r)

private theorem commonCondition_cardinal_witness
    {n : ℕ} (hn : 0 < n) {Z : Set (EuclideanSpace ℝ (Fin n))}
    (p : EuclideanSpace ℝ (Fin n)) (l k : ℕ) (hk : 3 ≤ k)
    (hsphere : ∀ t : ℝ, 0 ≤ t → t ≤ dyadicRadius l →
      ∃ q ∈ Z, dist q p = t) :
    ∃ q ∈ Z, dist q p ≤ dyadicRadius l / 2 ∧
      k - 2 ≤ conditionalPrecisionComplexityNat n n hn hn ∅ q q (l + k) l := by
  classical
  let R := l + k
  let b := dyadicRadius R
  let N := 2 ^ (k - 2)
  let ρ : Fin N → ℝ := fun j => (2 * b) * (j.val : ℝ)
  have hb : 0 < b := dyadicRadius_pos R
  have hscale : (2 * b) * (N : ℝ) = dyadicRadius l / 2 := by
    have hk' : k = (k - 2) + 2 := by omega
    have hrad : b = dyadicRadius l / (2 : ℝ) ^ k := by
      dsimp only [b, R]
      rw [turetskyRadius_add]
      simp only [dyadicRadius, inv_pow, div_eq_mul_inv]
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 2) * 4 := by
      calc
        (2 : ℝ) ^ k = (2 : ℝ) ^ ((k - 2) + 2) := congrArg (fun m : ℕ => (2 : ℝ) ^ m) hk'
        _ = (2 : ℝ) ^ (k - 2) * 4 := by norm_num [pow_add]
    have hN : (N : ℝ) = (2 : ℝ) ^ (k - 2) := by norm_num [N]
    rw [hrad, hN, hpow]
    have hnonzero : (2 : ℝ) ^ (k - 2) ≠ 0 := by positivity
    field_simp [hnonzero]
    ring
  have hρ (j : Fin N) : 0 ≤ ρ j ∧ ρ j ≤ dyadicRadius l / 2 := by
    have hj : (j.val : ℝ) ≤ N := by exact_mod_cast j.isLt.le
    dsimp only [ρ]
    constructor
    · positivity
    · rw [← hscale]
      exact mul_le_mul_of_nonneg_left hj (by positivity)
  have hex (j : Fin N) : ∃ q ∈ Z, dist q p = ρ j :=
    hsphere (ρ j) (hρ j).1 ((hρ j).2.trans (by linarith [dyadicRadius_pos l]))
  choose z hz hdist using hex
  by_contra! hnone
  let c := euclideanPointIndex p (l + 1)
  have hc : dist ((euclideanPresentation n).ι c) p < dyadicRadius l / 2 := by
    have h := euclideanPointIndex_spec p (l + 1)
    rw [turetskyRadius_add, turetskyRadius_one] at h
    simpa only [one_div, div_eq_mul_inv, one_mul] using h
  have hcand (j : Fin N) : dist ((euclideanPresentation n).ι c) (z j) < dyadicRadius l := by
    have ht := dist_triangle ((euclideanPresentation n).ι c) p (z j)
    rw [dist_comm p (z j), hdist j] at ht
    linarith only [ht, hc, (hρ j).2]
  have hout (j : Fin N) := conditionalPrecisionComplexityNat_output_for_condition
    n n hn hn ∅ (z j) (z j) R l c (hcand j)
  choose i hi hcost using hout
  let code : Fin N → BitString := fun j => natBits (euclideanCanonicalIndex n (i j))
  have hinj : Function.Injective code := by
    intro a d had
    have hcodeIdx : euclideanCanonicalIndex n (i a) = euclideanCanonicalIndex n (i d) := by
      have hbits (x : ℕ) : decodeBits (natBits x) = x := decodeBits_natBits x
      have h := congrArg decodeBits had
      simpa only [code, hbits] using h
    have hcenters : (euclideanPresentation n).ι (i a) = (euclideanPresentation n).ι (i d) := by
      rw [← euclideanCanonicalIndex_center n (i a), ← euclideanCanonicalIndex_center n (i d), hcodeIdx]
    have hsep : dist (z a) (z d) < 2 * b := by
      have ht := dist_triangle (z a) ((euclideanPresentation n).ι (i a)) (z d)
      rw [dist_comm (z a) ((euclideanPresentation n).ι (i a))] at ht
      rw [hcenters] at ht
      have ha : dist ((euclideanPresentation n).ι (i a)) (z a) < b := hi a
      have hd : dist ((euclideanPresentation n).ι (i d)) (z d) < b := hi d
      rw [hcenters] at ha
      linarith only [ht, ha, hd]
    have hdif := (abs_dist_sub_le (z a) (z d) p).trans_lt hsep
    rw [hdist a, hdist d] at hdif
    change |(2 * b) * (a.val : ℝ) - (2 * b) * (d.val : ℝ)| < 2 * b at hdif
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * b)] at hdif
    have hgap : |(a.val : ℝ) - (d.val : ℝ)| < 1 :=
      (mul_lt_mul_iff_of_pos_left (by positivity : 0 < 2 * b)).mp
        (hdif.trans_eq (mul_one (2 * b)).symm)
    have ha : a.val < d.val + 1 := by
      exact_mod_cast (show (a.val : ℝ) < (d.val : ℝ) + 1 by linarith [(abs_lt.mp hgap).2])
    have hd : d.val < a.val + 1 := by
      exact_mod_cast (show (d.val : ℝ) < (a.val : ℝ) + 1 by linarith [(abs_lt.mp hgap).1])
    exact Fin.ext (by omega)
  let S := (Finset.univ : Finset (Fin N)).image code
  have hlow (w : BitString) (hw : w ∈ S) :
      oraclePrefixComplexity ∅ w (natBits (euclideanCanonicalIndex n c)) ≤
        ((k - 3 : ℕ) : ENat) := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    have hj : conditionalPrecisionComplexityNat n n hn hn ∅ (z j) (z j) (l + k) l <
        k - 2 := hnone _ (hz j) (by rw [hdist j]; exact (hρ j).2)
    have hNat : oraclePrefixComplexityNat ∅ (code j)
        (natBits (euclideanCanonicalIndex n c)) ≤ k - 3 := by
      have hj' := hcost j
      change oraclePrefixComplexityNat ∅ (code j) (natBits (euclideanCanonicalIndex n c)) ≤
        conditionalPrecisionComplexityNat n n hn hn ∅ (z j) (z j) (l + k) l at hj'
      omega
    rw [← oraclePrefixComplexity_coe]
    exact_mod_cast hNat
  have hcard : S.card = N := by
    rw [show S = Finset.univ.image code from rfl, Finset.card_image_of_injective _ hinj]
    rw [Finset.card_univ, Fintype.card_fin]
  have hcnt := oracleBudget_card_lt ∅ (natBits (euclideanCanonicalIndex n c)) (k - 3) S hlow
  rw [hcard, show k - 3 + 1 = k - 2 by omega] at hcnt
  exact (Nat.lt_irrefl N) hcnt

private theorem turetsky_norm_neighborhood
    {n : ℕ} (p₀ p q : EuclideanSpace ℝ (Fin n)) (l₀ l : ℕ)
    (hp : dist p p₀ ≤ 2 * dyadicRadius l₀)
    (hq : dist q p ≤ dyadicRadius l / 2) :
    ‖q‖ ≤ ‖p₀‖ + 3 := by
  have h₁ := dist_triangle q p 0
  have h₂ := dist_triangle p p₀ 0
  simp only [dist_zero_right] at h₁ h₂
  linarith only [h₁, h₂, hp, hq, turetskyRadius_le_one l₀, turetskyRadius_le_one l]

/-- If each eligible point admits nearby points at all radii, the gain premise of
the balancing sequence holds with one constant throughout that neighborhood. -/
theorem turetskyLocalGain_of_spheres
    {n : ℕ} (hn : 0 < n) {Z : Set (EuclideanSpace ℝ (Fin n))}
    {p₀ : EuclideanSpace ℝ (Fin n)} {l₀ : ℕ}
    (hsphere : ∀ p ∈ Z, dist p p₀ ≤ 2 * dyadicRadius l₀ →
      ∀ l ≥ l₀, ∀ t : ℝ, 0 ≤ t → t ≤ dyadicRadius l →
        ∃ q ∈ Z, dist q p = t) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ TuretskyLocalGain Z p₀ l₀ 1 Cg := by
  obtain ⟨Cs, hCs, hstable⟩ := turetskyPrecisionStability n hn
  obtain ⟨c, hchain⟩ := euclideanSelfChain_uniform n hn ∅
  let D := 2 * Real.logb 2 (Real.logb 2 (‖p₀‖ + 5) + 1)
  let Cg := Cs + |c| + |D| + 2
  have hC : 0 ≤ Cg := by dsimp [Cg]; positivity
  have hC2 : 2 ≤ Cg := by dsimp [Cg]; linarith [abs_nonneg c, abs_nonneg D]
  refine ⟨Cg, hC, ?_⟩
  intro p hp hp₀ l hl k _
  have hp' : dist p p₀ ≤ 2 * dyadicRadius l₀ := by simpa only [mul_one] using hp₀
  let R := l + k
  have hle : l ≤ R := Nat.le_add_right _ _
  have hlR := turetskyLog_mono hle
  have hL := turetskyLog_one_le R
  have hL0 : 0 ≤ turetskyLog R := by linarith
  by_cases hk : 3 ≤ k
  · obtain ⟨q, hq, hnear, hcount⟩ :=
      commonCondition_cardinal_witness hn p l k hk (hsphere p hp hp' l hl)
    have hdist : dist q p ≤ 1 * dyadicRadius l := by
      linarith only [hnear, dyadicRadius_pos l]
    refine ⟨q, hq, hdist, ?_⟩
    have hd : dist p q ≤ 2 * 1 * dyadicRadius l := by
      rw [dist_comm p q, mul_one]
      linarith only [hnear, dyadicRadius_pos l]
    have hstab := (abs_le.mp (hstable p q l hd)).2
    have hcR := mul_le_mul_of_nonneg_left hlR hCs
    have hnorm := turetsky_norm_neighborhood p₀ p q l₀ l hp' hnear
    have hinner : Real.logb 2 (‖q‖ + 2) ≤ Real.logb 2 (‖p₀‖ + 5) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith only [hnorm])
    have hinner_pos : 0 ≤ Real.logb 2 (‖q‖ + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith [norm_nonneg q])
    have hD : 2 * Real.logb 2 (Real.logb 2 (‖q‖ + 2) + 1) ≤ D := by
      exact mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith only [hinner]))
        (by norm_num)
    have hreflection := (hchain q R l hle).2
    have hcountR :
        (k : ℝ) - 2 ≤
          (conditionalPrecisionComplexityNat n n hn hn ∅ q q (l + k) l : ℝ) := by
      have hNat : k ≤ conditionalPrecisionComplexityNat n n hn hn ∅ q q (l + k) l + 2 := by
        omega
      have hReal : (k : ℝ) ≤
          (conditionalPrecisionComplexityNat n n hn hn ∅ q q (l + k) l : ℝ) + 2 := by
        exact_mod_cast hNat
      linarith only [hReal]
    have hclog := mul_le_mul_of_nonneg_right (le_abs_self c) hL0
    have hDlog := mul_le_mul_of_nonneg_left hL (abs_nonneg D)
    have htwo := mul_le_mul_of_nonneg_left hL (by norm_num : 0 ≤ (2 : ℝ))
    change (turetskyPrecision p l : ℝ) + (k : ℝ) ≤
      (turetskyPrecision q R : ℝ) + Cg * turetskyLog R
    dsimp only [Cg]
    have hreflection' : (turetskyPrecision q l : ℝ) +
          (conditionalPrecisionComplexityNat n n hn hn ∅ q q R l : ℝ) ≤
        (turetskyPrecision q R : ℝ) + c * turetskyLog R +
          2 * Real.logb 2 (Real.logb 2 (‖q‖ + 2) + 1) := by
      simp only [turetskyLog, mul_add, mul_one]
      linarith only [hreflection]
    simp only [add_mul]
    linarith only [hstab, hcR, hcountR, hreflection', hD, le_abs_self D, hclog, hDlog, htwo]
  · refine ⟨p, hp, by simpa only [dist_self, one_mul] using (dyadicRadius_pos l).le, ?_⟩
    have hm : (turetskyPrecision p l : ℝ) ≤ (turetskyPrecision p R : ℝ) := by
      exact_mod_cast euclideanPrecisionComplexityNat_scale_monotone n ∅ p l R hle
    have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast (by omega : k ≤ 2)
    have hallow : 2 ≤ Cg * turetskyLog R := by
      have h := mul_le_mul_of_nonneg_left hL hC
      linarith only [h, hC2]
    linarith only [hm, hk', hallow]

end Kolmogorov.PointToSet
