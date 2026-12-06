/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWHeavyGrid

/-! # Recover all-radius residual bounds after deleting heavy dyadic strips -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal

private theorem gridStrip_of_tube
    {G : Set (PlanePoint × (ℝ×ℝ))} {R A g W r c : ℝ}
    {k : ℕ} {i : ℤ} {x : PlanePoint} {y : ℝ×ℝ}
    (hxy : (x,y) ∈ G)
    (hx : |x.ofLp 0| ≤ R) (hy : |y.1| ≤ R) (hyA : |y.1| ≤ A)
    (hsep : g ≤ max |y.1-x.ofLp 0| |y.2-x.ofLp 1|)
    (hW : 1+2*R ≤ W) (hr : r ≤ (1/2:ℝ)^k)
    (hi : |c-oswGridSlope k i| ≤ (1/2:ℝ)^k)
    (ht : y ∈ oswThroughPinTube (x.ofLp 0,x.ofLp 1) c r) :
    (x,y) ∈ oswGridStrip G R A g W k i := by
  let d := (1/2:ℝ)^k
  let s := oswGridSlope k i
  refine ⟨hxy,hx,hy,hyA,hsep,?_⟩
  change |(y.2+s*y.1)-(x.ofLp 1+s*x.ofLp 0)| ≤ W*d
  have ht' : |(y.2+c*y.1)-(x.ofLp 1+c*x.ofLp 0)| ≤ r := ht
  have hs : |s-c| ≤ d := by rw [abs_sub_comm]; exact hi
  have hhor : |y.1-x.ofLp 0| ≤ 2*R :=
    (abs_sub _ _).trans (by rw [two_mul]; exact add_le_add hy hx)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  rw [show (y.2+s*y.1)-(x.ofLp 1+s*x.ofLp 0) =
    ((y.2+c*y.1)-(x.ofLp 1+c*x.ofLp 0))+(s-c)*(y.1-x.ofLp 0) by ring]
  calc
    _ ≤ |(y.2+c*y.1)-(x.ofLp 1+c*x.ofLp 0)|+|(s-c)*(y.1-x.ofLp 0)| :=
      abs_add_le _ _
    _ ≤ d+d*(2*R) := by
      rw [abs_mul]
      exact add_le_add (ht'.trans hr) (mul_le_mul hs hhor (abs_nonneg _) hd)
    _ = (1+2*R)*d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hW hd

/-- After deleting the heavy grid strips at all scales k≥N, every positive
radius in the signed chart obeys the improved power bound. Coarse radii
use only total target mass. The constant is independent of the relations. -/
theorem exists_oswThroughPinTube_le_after_heavyGrid
    (ν : Measure (ℝ×ℝ)) [IsFiniteMeasure ν]
    {R A g W b : ℝ} (hW : 1+2*R ≤ W) (hb : 0 ≤ b) (N : ℕ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ G G' : Set (PlanePoint × (ℝ×ℝ)),
      G' ⊆ G →
      (∀ x y, (x,y) ∈ G' → |x.ofLp 0| ≤ R ∧ |y.1| ≤ R ∧ |y.1| ≤ A ∧
        g ≤ max |y.1-x.ofLp 0| |y.2-x.ofLp 1|) →
      (∀ k ≥ N, ∀ i ∈ oswDyadicSlopeIndices k,
        Disjoint G' (oswHeavyGridStrip ν G R A g W k
          (ENNReal.ofReal (((1/2:ℝ)^k)^b)) i)) →
      ∀ x : PlanePoint, ∀ c : ℝ, |c| ≤ 1 → ∀ r : ℝ, 0 < r →
        (ν.restrict (Prod.mk x ⁻¹' G')) (oswThroughPinTube (x.ofLp 0,x.ofLp 1) c r) ≤
          C * ENNReal.ofReal (r^b) := by
  let t : ℝ := (1/2:ℝ)^N / 2
  let C := max (ENNReal.ofReal ((2:ℝ)^b))
    (ν univ * ENNReal.ofReal (t^(-b)))
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    have hq : (1/2:ℝ)^N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp [t]
    linarith
  refine ⟨C,max_lt ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top),?_⟩
  intro G G' hsub hgeom havoid x c hc r hr
  let U := oswThroughPinTube (x.ofLp 0,x.ofLp 1) c r
  have hU : MeasurableSet U := measurableSet_oswThroughPinTube _ _ _
  change (ν.restrict (Prod.mk x ⁻¹' G')) U ≤ _
  rw [Measure.restrict_apply hU]
  by_cases hsmall : r < t
  · obtain ⟨k, hk₁,hk₂⟩ := exists_oswDyadicScale_near r hr (hsmall.le.trans ht1)
    have hkN : N ≤ k := by
      by_contra! hNk
      have hpow : (1/2:ℝ)^N ≤ (1/2:ℝ)^k := by
        calc
          _ = (1/2:ℝ)^(N-k) * (1/2:ℝ)^k := by rw [← pow_add, Nat.sub_add_cancel hNk.le]
          _ ≤ 1 * (1/2:ℝ)^k := mul_le_mul_of_nonneg_right
            (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
          _ = _ := one_mul _
      dsimp [t] at hsmall
      linarith
    obtain ⟨i,hi,hic⟩ := exists_oswDyadicSlope_near k c hc
    let E := oswGridStrip G R A g W k i
    let h := ENNReal.ofReal (((1/2:ℝ)^k)^b)
    have hsec : U ∩ Prod.mk x ⁻¹' G' ⊆ Prod.mk x ⁻¹' E := by
      intro y hy
      obtain ⟨hx,hyR,hyA,hsep⟩ := hgeom x y hy.2
      exact gridStrip_of_tube (hsub hy.2) hx hyR hyA hsep hW hk₁ hic hy.1
    have hm : ν (U ∩ Prod.mk x ⁻¹' G') ≤ h := by
      by_cases hh : h ≤ stripSectionWeight ν E x
      · have hz : U ∩ Prod.mk x ⁻¹' G' = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro y hy
          exact Set.disjoint_left.mp (havoid k hkN i hi) hy.2 ⟨hsec hy,hh⟩
        simp [hz]
      · exact (measure_mono hsec).trans (le_of_lt (lt_of_not_ge hh))
    refine hm.trans ?_
    have hp : ((1/2:ℝ)^k)^b ≤ (2*r)^b :=
      Real.rpow_le_rpow (by positivity) hk₂.le hb
    refine (ENNReal.ofReal_le_ofReal hp).trans ?_
    rw [Real.mul_rpow (by norm_num) hr.le, ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    exact mul_le_mul' (le_max_left _ _) le_rfl
  · have htr : t ≤ r := le_of_not_gt hsmall
    have hpow : ENNReal.ofReal (t^b) ≤ ENNReal.ofReal (r^b) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht.le htr hb)
    have he : ENNReal.ofReal (t^(-b))*ENNReal.ofReal (t^b) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht, neg_add_cancel,
        Real.rpow_zero, ENNReal.ofReal_one]
    calc
      _ ≤ ν univ := measure_mono (subset_univ _)
      _ = (ν univ * ENNReal.ofReal (t^(-b))) * ENNReal.ofReal (t^b) := by
        rw [mul_assoc, he, mul_one]
      _ ≤ _ := mul_le_mul' (le_max_right _ _) hpow

end Kolmogorov.PointToSet
