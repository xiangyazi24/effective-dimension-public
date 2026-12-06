/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullHalfPartition
import EffectiveDimension.Projections.FiedlerStullRegularSparse

/-!
# Sparse directions and half the source dimension

Fiedler--Stull, Universal Sets for Projections, Proposition 25.
The same midpoint cap target is used in both scale regimes.
For the short regime the number of pieces grows with the ratio
of the terminal scale to the direction cutoff; for the long
regime one direction cutoff reaches the terminal scale.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology Computability

noncomputable section

private theorem halfAllowance_one (r : ℕ) : 1 ≤ finiteFibreAllowance r := by
  unfold finiteFibreAllowance
  have h := finiteConditionedLog_one_le r
  linarith only [h]

private theorem halfAllowance_mono {a b : ℕ} (h : a ≤ b) :
    finiteFibreAllowance a ≤ finiteFibreAllowance b := by
  have h' := fiedlerStull_log_mono h
  unfold finiteFibreAllowance
  linarith only [h']

/-- Logarithmic noninterference on a tail extends to every precision
with a larger point-dependent coefficient. Fiedler--Stull,
Proposition 25. -/
theorem fiedlerStull_retention_all_scales (A O : Set ℕ) (x : PlanePoint)
    (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ᶠ r : ℕ in atTop,
      finiteFibrePointCost A x r-R*finiteFibreAllowance r ≤ finiteFibrePointCost O x r) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ r : ℕ,
      finiteFibrePointCost A x r-S*finiteFibreAllowance r ≤ finiteFibrePointCost O x r := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let S := R+finiteFibrePointCost A x N
  have hF : 0 ≤ finiteFibrePointCost A x N := by unfold finiteFibrePointCost; positivity
  refine ⟨S,add_nonneg hR hF,?_⟩
  intro r
  have hU := halfAllowance_one r
  have hU0 : 0 ≤ finiteFibreAllowance r := (by norm_num : (0 : ℝ) ≤ 1).trans hU
  by_cases hr : N ≤ r
  · dsimp only [S]
    nlinarith only [hN r hr,mul_nonneg hF hU0]
  · have hmono : finiteFibrePointCost A x r ≤ finiteFibrePointCost A x N := by
      exact_mod_cast euclideanPrecisionComplexityNat_scale_monotone 2 A x r N
        (by omega)
    have hmul := mul_le_mul_of_nonneg_left hU hF
    have hnon : 0 ≤ finiteFibrePointCost O x r := by unfold finiteFibrePointCost; positivity
    dsimp only [S]
    nlinarith only [hmono,hmul,hnon,mul_nonneg hR hU0]

/-- Half-information recovery on an arbitrary cutoff partition
starting at precision one. Fiedler--Stull, Proposition 25. -/
theorem fiedlerStull_halfCutoff
    (A O : Set ℕ) (hAO : charOracle A ≤ᵀ charOracle O)
    (x e : PlanePoint) (he : ‖e‖ = 1)
    (heO : charOracle (pointOracle e) ≤ᵀ charOracle O) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r t : ℕ) (d q : ℝ), 1 ≤ t → t ≤ r → 0 ≤ d → 0 ≤ q →
        (∀ u : ℕ, u ≤ t → (u : ℝ)-d ≤ finiteFibrePointCost A e u) →
        (∀ u : ℕ, 1 ≤ u → u ≤ r →
          finiteFibrePointCost A x u-q ≤ finiteFibrePointCost O x u) →
        finiteFibrePointCost A x r/2-finiteFibrePointCost A x 1/2-
          (4*((r/t : ℕ) : ℝ)+4)*(d+q)-q-
          C*(((r/t : ℕ) : ℝ)+2)*finiteFibreAllowance r ≤
          (precisionComplexityNat realPresentation O
            (projectionScalar e x) (dyadicRadius r) : ℝ) := by
  obtain ⟨C,hC,hHalf⟩ := fiedlerStull_halfPartition A O hAO x e he heO
  refine ⟨C,hC,?_⟩
  intro r t d q ht htr hd hq hDir hRet
  obtain ⟨hleft,hright,hblock⟩ := fiedlerStullRegularBlockSpec r t ht htr
  have h := hHalf 1 r t (r/t+1) (fiedlerStullRegularBlock r t) d q
    le_rfl (ht.trans htr) hleft hright htr hd hq
    (fun j _ => ⟨(hblock j).1,(hblock j).2.1,(hblock j).2.2.1,
      (hblock j).2.2.2.2⟩) hDir hRet
  push_cast at h
  nlinarith only [h]

private theorem halfCutoff_log_power {r t : ℕ} (h : r ≤ t^4) :
    finiteFibreAllowance r ≤ 4*finiteFibreAllowance t := by
  have hR : (r : ℝ) ≤ (t : ℝ)^4 := by exact_mod_cast h
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have harg : (r : ℝ)+2 ≤ ((t : ℝ)+2)^4 := by
    nlinarith only [hR,ht0,sq_nonneg (t : ℝ),
      mul_nonneg (sq_nonneg (t : ℝ)) ht0]
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by linarith only [hr0] : 0 < (r : ℝ)+2) harg
  rw [Real.logb_pow] at hlog
  push_cast at hlog
  unfold finiteFibreAllowance finiteConditionedLog
  linarith only [hlog]

/-- Every sparse slope-one direction with quadratically bounded
erased endpoints and logarithmic retention recovers half of the
ordinary precision complexity, up to an arbitrarily small linear
error on a tail. Fiedler--Stull, Proposition 25. -/
theorem fiedlerStull_halfSparseScale
    (A O : Set ℕ) (hAO : charOracle A ≤ᵀ charOracle O)
    (x e : PlanePoint) (he : ‖e‖ = 1)
    (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (R : ℝ) (hR : 0 ≤ R)
    (hRet : ∀ᶠ r : ℕ in atTop,
      finiteFibrePointCost A x r-R*finiteFibreAllowance r ≤ finiteFibrePointCost O x r)
    (a b : ℕ → ℕ) (ha : StrictMono a)
    (hb : ∀ n, b n ≤ a n^2)
    (hDir : FiedlerStullSparseDirectionProfile A e 1 a b)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      finiteFibrePointCost A x r/2-ε*(r : ℝ) ≤
        (precisionComplexityNat realPresentation O
          (projectionScalar e x) (dyadicRadius r) : ℝ) := by
  obtain ⟨S,hS,hRet'⟩ := fiedlerStull_retention_all_scales A O x R hR hRet
  obtain ⟨D,hD,hprof⟩ := hDir
  obtain ⟨C,hC,hHalf⟩ := fiedlerStull_halfCutoff A O hAO x e he heO
  let F := finiteFibrePointCost A x
  let J := 4*(D+S)+S+C+F 1
  have hF : 0 ≤ F 1 := by dsimp only [F,finiteFibrePointCost]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  obtain ⟨Ns,hNs⟩ := fiedlerStullSparseLogSmall (16*J) ε hε
  obtain ⟨Nl,hNl⟩ := fiedlerStullSparseLogSmall (3*J) (ε/2) (by positivity)
  obtain ⟨Nt,hNt⟩ := exists_nat_gt (16/ε)
  let T := max 1 (max Ns (max Nl Nt))
  have hT : ∀ q : ℕ, T ≤ q → 1 ≤ q ∧ Ns ≤ q ∧ Nl ≤ q ∧ Nt ≤ q := by
    intro q hq
    dsimp only [T] at hq
    simpa only [max_le_iff] using hq
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (ha.tendsto_atTop.eventually (eventually_ge_atTop T))
  filter_upwards [eventually_ge_atTop (a N)] with r hr
  obtain ⟨n,hn,hnr,hrn⟩ := fiedlerStullSparseIndex a ha N r hr
  let t := a n
  have htT : T ≤ t := hN n hn
  obtain ⟨ht,htNs,_htNl,htNt⟩ := hT t htT
  obtain ⟨hr1,_hrNs,hrNl,_hrNt⟩ := hT r (htT.trans hnr)
  let U := finiteFibreAllowance r
  have hU : 1 ≤ U := halfAllowance_one r
  have hU0 : 0 ≤ U := (by norm_num : (0 : ℝ) ≤ 1).trans hU
  have htR : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have hRetAt : ∀ u : ℕ, 1 ≤ u → u ≤ r →
      F u-S*U ≤ finiteFibrePointCost O x u := by
    intro u _ hu
    have hh := mul_le_mul_of_nonneg_left (halfAllowance_mono hu) hS
    linarith only [hRet' u,hh]
  by_cases hshort : r ≤ t^4
  · have hdir : ∀ u : ℕ, u ≤ t →
        (u : ℝ)-D*U ≤ finiteFibrePointCost A e u := by
      intro u hu
      have hh := mul_le_mul_of_nonneg_left (halfAllowance_mono hnr) hD
      have h := (hprof n).1 u hu
      linarith only [h,hh]
    have h := hHalf r t (D*U) (S*U) ht hnr (mul_nonneg hD hU0)
      (mul_nonneg hS hU0) hdir hRetAt
    let m : ℝ := ((r/t : ℕ) : ℝ)
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have hmR : m ≤ (r : ℝ)/(t : ℝ) := by
      apply (le_div_iff₀ htR).2
      dsimp only [m]
      exact_mod_cast Nat.div_mul_le_self r t
    have hdiv : 1 ≤ (r : ℝ)/(t : ℝ) :=
      (one_le_div htR).2 (by exact_mod_cast hnr)
    have hcharge : F 1/2+(4*m+4)*(D*U+S*U)+S*U+C*(m+2)*U ≤
        J*(m+2)*U := by
      have h1 := mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (4 : ℝ))
        (add_nonneg hD hS)) hU0
      have h2 := mul_nonneg (mul_nonneg hS (add_nonneg hm (by norm_num : 0 ≤ (1 : ℝ)))) hU0
      have h3 := mul_le_mul_of_nonneg_left hU hF
      have h4 := mul_nonneg (mul_nonneg hF (add_nonneg hm (by norm_num : 0 ≤ (1 : ℝ)))) hU0
      dsimp only [J]
      nlinarith only [h1,h2,h3,h4,hF]
    have hfactor : m+2 ≤ 4*((r : ℝ)/(t : ℝ)) := by linarith
    have hbound : J*(m+2)*U ≤ ε*(r : ℝ) := by
      calc
        _ ≤ J*(4*((r : ℝ)/(t : ℝ)))*U :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfactor hJ) hU0
        _ ≤ J*(4*((r : ℝ)/(t : ℝ)))*(4*finiteFibreAllowance t) :=
          mul_le_mul_of_nonneg_left (halfCutoff_log_power hshort) (by positivity)
        _ = (16*J*finiteFibreAllowance t)*((r : ℝ)/(t : ℝ)) := by ring
        _ ≤ (ε*(t : ℝ))*((r : ℝ)/(t : ℝ)) :=
          mul_le_mul_of_nonneg_right (hNs t htNs) (div_nonneg hr0 htR.le)
        _ = ε*(r : ℝ) := by field_simp [htR.ne']
    change F r/2-F 1/2-(4*m+4)*(D*U+S*U)-S*U-C*(m+2)*U ≤ _ at h
    linarith only [h,hcharge,hbound]
  · have hdir : ∀ u : ℕ, u ≤ r →
        (u : ℝ)-((b n : ℝ)+D*U) ≤ finiteFibrePointCost A e u := by
      intro u hu
      have h := fiedlerStullSparseLongDirection A e 1 D a b
        le_rfl hD hprof n r hnr hrn u hu
      linarith only [h]
    have h := hHalf r r ((b n : ℝ)+D*U) (S*U) hr1 le_rfl
      (by positivity) (mul_nonneg hS hU0) hdir hRetAt
    have hrpos : 0 < r := by omega
    rw [Nat.div_self hrpos] at h
    push_cast at h
    have htNtR : (Nt : ℝ) ≤ (t : ℝ) := by exact_mod_cast htNt
    have hunit : 1 ≤ (ε/16)*(t : ℝ) := by
      have h' := (div_le_iff₀ hε).1 (hNt.le.trans htNtR)
      nlinarith only [h']
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hpow : (t : ℝ)^4 ≤ (r : ℝ) := by
      exact_mod_cast (show t^4 ≤ r by omega)
    have htsq : (t : ℝ)^2 ≤ (t : ℝ)^3 := by
      nlinarith only [mul_nonneg (sq_nonneg (t : ℝ)) (sub_nonneg.mpr ht1)]
    have hbloss : (b n : ℝ) ≤ (ε/16)*(r : ℝ) := by
      calc
        _ ≤ (t : ℝ)^2 := by exact_mod_cast hb n
        _ ≤ (t : ℝ)^3 := htsq
        _ ≤ (ε/16)*(t : ℝ)^4 := by
          have hh := mul_le_mul_of_nonneg_right hunit
            (show 0 ≤ (t : ℝ)^3 by positivity)
          nlinarith only [hh]
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    have hlog : 3*J*U ≤ (ε/2)*(r : ℝ) := hNl r hrNl
    have hcharge : F 1/2+8*(D*U+S*U)+S*U+3*C*U ≤ 3*J*U := by
      have h1 := mul_le_mul_of_nonneg_left hU hF
      dsimp only [J]
      nlinarith only [h1,hF,mul_nonneg hD hU0,mul_nonneg hS hU0]
    change F r/2-F 1/2-(4*(1 : ℝ)+4)*((b n : ℝ)+D*U+S*U)-
      S*U-C*(1+2)*U ≤ _ at h
    nlinarith only [h,hbloss,hlog,hcharge]

/-- Proposition 25 of Fiedler--Stull in the integer-precision model.
The assumption is the ordinary sparse direction profile, and the
retention hypothesis is only logarithmic on a tail. -/
theorem fiedlerStullPropositionTwentyFive
    (A O : Set ℕ) (hAO : charOracle A ≤ᵀ charOracle O)
    (x e : PlanePoint) (he : ‖e‖ = 1)
    (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (α R : ℝ) (hR : 0 ≤ R)
    (hDim : ENNReal.ofReal α ≤ (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hRet : ∀ᶠ r : ℕ in atTop,
      finiteFibrePointCost A x r-R*finiteFibreAllowance r ≤ finiteFibrePointCost O x r)
    (hDir : FiedlerStullZeroDensityDirection A e) :
    ENNReal.ofReal (α/2) ≤
      (staticPointDimensions realPresentation O (projectionScalar e x)).1 := by
  by_contra! h
  obtain ⟨β,hβ0,hβ,hβα⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hβα' : β < α/2 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hβ0).mp hβα
  obtain ⟨ν,hν,hνα⟩ := exists_between (show 2*β < α by linarith)
  have hν0 : 0 ≤ ν := by linarith
  have hνDim : ENNReal.ofReal ν < (staticPointDimensions (euclideanPresentation 2) A x).1 :=
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hν0).2 hνα).trans_le hDim
  obtain ⟨N,hN⟩ := pinnedDyadicEventually_of_dimension_gt
    (euclideanPresentation 2) A x hνDim
  let ε := (ν/2-β)/2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hscale := fiedlerStull_halfSparseScale A O hAO x e he heO R hR hRet
    fiedlerStullSparsePrecision fiedlerStullSparseEnd
    fiedlerStullSparsePrecision_strictMono
    fiedlerStullSparseEnd_le_square hDir ε hε
  have hEvent : ∀ᶠ r : ℕ in atTop,
      (ν/2-ε)*(r : ℝ) ≤
        (precisionComplexityNat realPresentation O
          (projectionScalar e x) (dyadicRadius r) : ℝ) := by
    filter_upwards [hscale,eventually_ge_atTop N] with r hr hNr
    linarith only [hr,hN r hNr]
  have hGap : β < ν/2-ε := by dsimp only [ε]; linarith
  have hLower := projectionScale_lower_dimension realPresentation O (projectionScalar e x)
    (C := 0) (D := 0) hGap (hEvent.mono fun r hr => by simpa using hr)
  exact hβ.not_ge hLower

end

end Kolmogorov.PointToSet
