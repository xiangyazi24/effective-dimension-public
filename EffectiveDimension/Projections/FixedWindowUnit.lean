/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
-- Explicit import checkpoints for the dependency branches. OSTheorem52QuasiProduct and
-- OSThm52Step are imported transitively through OSThm52Good; they need
-- not be independent direct-import targets of this downstream module.
import EffectiveDimension.Distance.OSKBounds
import EffectiveDimension.Distance.OSKNumeric
import EffectiveDimension.Distance.OSProp434Push
import EffectiveDimension.Distance.OSProp434BranchConfiguration
import EffectiveDimension.Distance.OSThm47
import EffectiveDimension.Distance.OSCor49
import EffectiveDimension.Geometry.OSThickCover
import EffectiveDimension.Geometry.OSNiceConfig
import EffectiveDimension.Geometry.OSInductionCoarse
import EffectiveDimension.Geometry.OSInductionFine
import EffectiveDimension.Geometry.OSInductionScales
import EffectiveDimension.Geometry.OSUnifTrim
import EffectiveDimension.Geometry.OSInductionCoarseU
import EffectiveDimension.Geometry.OSInductionScalesU
import EffectiveDimension.Geometry.OSKaufmanEnergy
import EffectiveDimension.Geometry.OSElementaryIncidence
import EffectiveDimension.Geometry.OSCellFrostman
import EffectiveDimension.Geometry.OSKaufmanAverage
import EffectiveDimension.Geometry.OSThmA1RescalingIncidence
import EffectiveDimension.Geometry.OSThmA1SlopeFibreEnergy
import EffectiveDimension.Geometry.OSThmA1Heavy
import EffectiveDimension.Distance.RenWangProp46SemiWellSpaced
import EffectiveDimension.Distance.RW47
import EffectiveDimension.Geometry.OSBranchDict
import EffectiveDimension.Geometry.RW64Decomp
import EffectiveDimension.Distance.RW66
import EffectiveDimension.Geometry.OSProp75
import EffectiveDimension.Distance.RW67
import EffectiveDimension.Distance.RW67Semi
import EffectiveDimension.Distance.RW67Reg
import EffectiveDimension.Distance.OSThm52Reg
import EffectiveDimension.Distance.OSKCells
import EffectiveDimension.Geometry.OSThm52Tubes
import EffectiveDimension.Distance.OSThm52Good
import EffectiveDimension.Distance.OSThm52Seq
import EffectiveDimension.Distance.OSThm52Iter
import EffectiveDimension.Distance.OSThm52MultiscaleIteration
import EffectiveDimension.Distance.OSThm52
import EffectiveDimension.Distance.RWThm61OS
import EffectiveDimension.Distance.RenWangTheorem41DyadicScales
import EffectiveDimension.Distance.RWPointRobust
import EffectiveDimension.Projections.FixedWindowConfiguration
import EffectiveDimension.Projections.FixedWindowFiniteGain
import EffectiveDimension.Projections.FixedWindowSuffixConditional
import EffectiveDimension.Projections.FixedWindowSuffixTransfer
import EffectiveDimension.Projections.LineIncidencePrecision

namespace Kolmogorov.PointToSet
open scoped Computability
noncomputable section

/-- A minimum of the conditional slope-prefix complexity minus a linear
rate occurs strictly before the prescribed window when every height in
that window exceeds the height at zero. Every later prefix then has the
corresponding lower increment. This is a finite existence statement,
not a computable selection of the minimizer. Csörnyei–Stull,
arXiv:2508.18228v4, Theorem 3.7, replacement proof of equation (14). -/
theorem fw_window_minimum
    (A : Set ℕ) (x ell : PlanePoint) (n : ℕ)
    (s0 eps : ℝ) (heps : 0 < eps)
    (hwin : ∀ m ≤ n, eps * (n : ℝ) ≤ (m : ℝ) →
      fwSlopeC A ell x 0 n <
        fwSlopeC A ell x m n - s0*(m : ℝ)) :
    ∃ k : ℕ, k ≤ n ∧ (k : ℝ) < eps*(n : ℝ) ∧
      ∀ j ≤ n-k, fwSlopeC A ell x k n+s0*(j : ℝ) ≤
        fwSlopeC A ell x (k+j) n := by
  classical
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := by omega
    subst n
    have h := hwin 0 (by omega) (by simp)
    simp at h
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let f : ℕ → ℝ := fun m =>
    fwSlopeC A ell x m n - s0*(m : ℝ)
  let S : Finset ℕ := (Finset.range (n+1)).filter
    (fun m => (m : ℝ) < eps*(n : ℝ))
  have hz : 0 ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    simpa only [Nat.cast_zero] using mul_pos heps hnR
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image S f ⟨0,hz⟩
  obtain ⟨hkRange,hkCut⟩ := Finset.mem_filter.mp hk
  have hkn : k ≤ n := by
    have h := Finset.mem_range.mp hkRange
    omega
  have hglobal (m : ℕ) (hm : m ≤ n) : f k ≤ f m := by
    by_cases hc : (m : ℝ) < eps*(n : ℝ)
    · exact hmin m (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),hc⟩)
    · have hzmin := hmin 0 hz
      have h := hwin m hm (le_of_not_gt hc)
      dsimp only [f] at hzmin ⊢
      simp only [Nat.cast_zero,mul_zero,sub_zero] at hzmin
      exact hzmin.trans h.le
  refine ⟨k,hkn,hkCut,?_⟩
  intro j hj
  have h := hglobal (k+j) (by omega)
  dsimp only [f] at h
  rw [Nat.cast_add] at h
  linarith only [h]

/-- Finite unit-square incidence gain on the fixed fractional window
`eps * n ≤ m ≤ n`: the same positive fraction eps determines the
lower-rate window and the
absolute linear loss 8*eps*n. The arbitrary fixed logarithmic point
deficit is allowed, and the error coefficient and threshold are uniform
over the incident pairs. The proof chooses a slope-prefix minimum,
normalizes its suffix, applies the all-level finite gain with one point
deficit, and pays both line-complexity transfer costs. This is the
unit-square finite form of Csörnyei–Stull, arXiv:2508.18228v4,
Theorem 3.7, equation (14), via the replacement proof. The transfer
to an arbitrary fixed graph and to oriented directions is separate. -/
theorem fw_unit_fixedWindow
    (A : Set ℕ) (s t eps D : ℝ)
    (hs : 0 < s) (ht : 0 < t) (ht2 : t ≤ 2)
    (heps : 0 < eps) (heps1 : eps ≤ 1) (hD : 0 ≤ D) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ N0 : ℕ, ∀ n ≥ N0,
      ∀ x ell : PlanePoint, InUnitSquare x → InUnitSquare ell →
      x 1 = ell 0*x 0+ell 1 →
      (∀ j ≤ n, t*(j : ℝ) - D*windowLog n ≤ fwK A x j) →
      (∀ m ≤ n, eps*(n : ℝ) ≤ (m : ℝ) →
        s*(m : ℝ) ≤ fwC A ell x m n) →
      fwC A ell x n n +
        (renWangExponent s t - 8*eps)*(n : ℝ) -
          c*windowLog n ≤ fwK A ell n := by
  have hlog1 (r : ℕ) : 1 ≤ windowLog r := by
    calc
      1 = windowLog 0 := by
        unfold windowLog
        rw [Nat.cast_zero, zero_add,
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      _ ≤ windowLog r := windowLog_mono (Nat.zero_le r)
  have hphi1 := renWangExponent_le_one s t
  by_cases hlarge : (1/2 : ℝ) ≤ eps
  · obtain ⟨c,hc,hIgnore⟩ := fw_ignore_condition A
    refine ⟨c,hc,0,?_⟩
    intro n _ x ell _ _ _ _ _
    have hgain : (renWangExponent s t - 8*eps)*(n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (by linarith only [hphi1,hlarge]) (Nat.cast_nonneg n)
    have hcost : c ≤ c*windowLog n := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hlog1 n) hc
    linarith only [hIgnore x ell n n,hgain,hcost]
  -- The internal rate is a positive rational strictly below min(s,1).
  let b : ℝ := min s 1
  have hb : 0 < b := lt_min hs (by norm_num)
  obtain ⟨q,hqLow,hqHigh⟩ := exists_rat_btwn
    (show max (b/2) (b-eps/4) < b by
      apply max_lt <;> linarith only [hb,heps])
  have hqPos : (0 : ℝ) < (q : ℝ) :=
    lt_of_lt_of_le (by linarith only [hb])
      ((le_max_left _ _).trans hqLow.le)
  have hqPosRat : (0 : ℚ) < q := by exact_mod_cast hqPos
  have hnum : (0 : ℤ) ≤ q.num := Rat.num_nonneg.mpr hqPosRat.le
  set u := q.num.toNat with huDef
  set v := q.den with hvDef
  let s0 : ℝ := (u : ℝ)/(v : ℝ)
  have hqrat : s0 = (q : ℝ) := by
    have hcast : ((u : ℤ) : ℝ) = (q.num : ℝ) := by
      rw [huDef, Int.toNat_of_nonneg hnum]
    dsimp only [s0]
    rw [Rat.cast_def, ← hcast, Int.cast_natCast, ← hvDef]
  have hs0Pos : 0 < s0 := hqrat.symm ▸ hqPos
  have hs0b : s0 < b := hqrat.symm ▸ hqHigh
  have hs0low : b - eps/4 ≤ s0 := by
    rw [hqrat]
    exact (le_max_right _ _).trans hqLow.le
  have hs0s : s0 < s := hs0b.trans_le (min_le_left s 1)
  have hs01 : s0 ≤ 1 := hs0b.le.trans (min_le_right s 1)
  have hv : 0 < v := by rw [hvDef]; exact q.pos
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have huR : 0 < (u : ℝ) := by
    by_contra hu
    have hle : (u : ℝ) ≤ 0 := le_of_not_gt hu
    have hz : s0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hvR.le
    exact (not_le_of_gt hs0Pos) hz
  have hu : 0 < u := by exact_mod_cast huR
  have huvR : (u : ℝ) ≤ (v : ℝ) := by
    have h := (div_le_iff₀ hvR).mp
      (show (u : ℝ)/(v : ℝ) ≤ 1 from hs01)
    simpa only [one_mul] using h
  have huv : u ≤ v := by exact_mod_cast huvR
  have hphiCap : renWangExponent s t ≤ renWangExponent b t :=
    renWangExponent_le_min_one s t
  have hphiPerturb :=
    renWangExponent_perturb (s := b) (t := t) (r := s0)
      (t' := t) (ε := eps) hs0low (by linarith only [heps]) heps
  have hrate : renWangExponent s t - eps/2 ≤
      renWangExponent s0 t - eps/4 := by
    linarith only [hphiCap,hphiPerturb]
  -- Every overhead and threshold is chosen before the pair and scale.
  obtain ⟨cLine,hcLine,hLine⟩ := fw_line_slope_cost A
  obtain ⟨cZero,_,hZero⟩ := fw_slope_zero A
  obtain ⟨cSuffix,hcSuffix,hSuffix⟩ := fw_suffix_conditional_chain A
  obtain ⟨cPoint,hcPoint,hInverse⟩ := fw_suffix_inverse_point_cost A
  obtain ⟨cTransfer,hcTransfer,hTransfer⟩ := fw_suffix_line_gain_transfer A
  obtain ⟨cGeom,hcGeom,Ngeom,hFinite⟩ :=
    fw_finite_gain_allLevels A u v hv hu huv
      (t := t) (loss := eps/4) (E := 2*cSuffix)
      ht ht2 (by positivity) (mul_nonneg (by norm_num) hcSuffix)
  have hgap : 0 < s-s0 := sub_pos.mpr hs0s
  obtain ⟨Nwin,hLog⟩ := eventually_log_add_le cLine cZero
    ((s-s0)*eps/2) hcLine
    (div_pos (mul_pos hgap heps) (by norm_num))
  refine ⟨D+cPoint+2*cTransfer+cGeom, by positivity,
    max Nwin (max 1 (2*Ngeom)), ?_⟩
  intro n hn x ell hx hell hon hpoint hwindow
  have hnWin : Nwin ≤ n := (le_max_left _ _).trans hn
  have hnRest : max 1 (2*Ngeom) ≤ n := (le_max_right _ _).trans hn
  have hnGeom : 2*Ngeom ≤ n := (le_max_right _ _).trans hnRest
  have hnR : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnPos : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hsmallLog : cLine*windowLog n+cZero ≤
      ((s-s0)*eps/2)*(n : ℝ) := hLog n hnWin
  have hgapPos : 0 < (s-s0)*eps*(n : ℝ) :=
    mul_pos (mul_pos hgap heps) hnPos
  have hHeight : ∀ m ≤ n, eps*(n : ℝ) ≤ (m : ℝ) →
      fwSlopeC A ell x 0 n <
        fwSlopeC A ell x m n - s0*(m : ℝ) := by
    intro m hm hmCut
    have hC := hwindow m hm hmCut
    have hL := hLine x ell m n hx hell hon hm
    have hZ := hZero x ell n hell
    have hGapM := mul_le_mul_of_nonneg_left hmCut hgap.le
    linarith only [hC,hL,hZ,hGapM,hsmallLog,hgapPos]
  obtain ⟨k,_,hkCut,hIncrement⟩ :=
    fw_window_minimum A x ell n s0 eps heps hHeight
  have hcutLe : eps*(n : ℝ) ≤ (n : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right heps1 hnR
  have hknR : (k : ℝ) ≤ (n : ℝ) := hkCut.le.trans hcutLe
  have hkn : k ≤ n := by exact_mod_cast hknR
  let N : ℕ := n-k
  have hNle : N ≤ n := Nat.sub_le _ _
  have hNsum : (N : ℝ)+(k : ℝ) = (n : ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel hkn)
  have hhalfCut := mul_le_mul_of_nonneg_right
    (le_of_lt (lt_of_not_ge hlarge)) hnR
  have hNhalf : (n : ℝ)/2 < (N : ℝ) := by
    linarith only [hkCut,hhalfCut,hNsum]
  have hnGeomR : 2*(Ngeom : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hnGeom
  have hNgeomR : (Ngeom : ℝ) ≤ (N : ℝ) := by
    linarith only [hNhalf,hnGeomR]
  have hNgeom : Ngeom ≤ N := by exact_mod_cast hNgeomR
  have hlogMono : windowLog N ≤ windowLog n := windowLog_mono hNle
  -- The tube deficit must be logarithmic at the suffix resolution,
  -- not merely logarithmic at an unrelated original resolution.
  have hlogScale : windowLog n ≤ 2*windowLog N := by
    have harg : (n : ℝ)+2 ≤ 2*((N : ℝ)+2) := by
      linarith only [hNhalf]
    have hlog := Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (n : ℝ)+2) harg
    rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0)
      (by positivity : (N : ℝ)+2 ≠ 0),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
    have hlog' : windowLog n ≤ 1+windowLog N := hlog
    linarith only [hlog',hlog1 N]
  have hlogSuffix : cSuffix*windowLog n ≤ (2*cSuffix)*windowLog N := by
    calc
      _ ≤ cSuffix*(2*windowLog N) :=
        mul_le_mul_of_nonneg_left hlogScale hcSuffix
      _ = _ := by ring
  let X := fwSuffixPoint k x ell
  let L := fwSuffixLine k x ell
  obtain ⟨hX,hL,hXL,_,_⟩ := fw_suffix_chart_unit k x ell hx hell hon
  -- Pay the inverse point cost once in the arbitrary point deficit.
  let HP : ℝ := 2*(k : ℝ)+(D+cPoint)*windowLog n
  have hHP : 0 ≤ HP :=
    add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k))
      (mul_nonneg (add_nonneg hD hcPoint) (windowLog_nonneg n))
  have hPointProfile : ∀ j ≤ N, t*(j : ℝ)-HP ≤ fwK A X j := by
    intro j hj
    have hP := hpoint j (hj.trans hNle)
    have hI := hInverse n k j x ell hkn hj hx hell hon
    change fwK A x j ≤ fwK A X j +
      2*(k : ℝ)+cPoint*windowLog n at hI
    dsimp only [HP]
    linarith only [hP,hI]
  have hTubeProfile : ∀ j ≤ N,
      s0*(j : ℝ)-(2*cSuffix)*windowLog N ≤ fwC A L X j N := by
    intro j hj
    have hInc := hIncrement j hj
    have hS := hSuffix n k j x ell hkn hj hx hell hon
    change fwSlopeC A ell x (k+j) n ≤
      fwSlopeC A ell x k n + fwC A L X j N +
        cSuffix*windowLog n at hS
    linarith only [hInc,hS,hlogSuffix]
  have hGain := hFinite N hNgeom X L HP hHP hX hL hXL
    hPointProfile hTubeProfile
  change fwC A L X N N +
    (renWangExponent s0 t-eps/4)*(N : ℝ) -
      HP-cGeom*windowLog N ≤ fwK A L N at hGain
  obtain ⟨hForward,hBackward⟩ := hTransfer n k x ell hkn hx hell hon
  change fwK A L N ≤ fwK A ell n+2*(k : ℝ)+
    cTransfer*windowLog n at hForward
  change fwC A ell x n n ≤ fwC A L X N N+2*(k : ℝ)+
    cTransfer*windowLog n at hBackward
  -- The three charges of 2k (point, forward line, conditional line)
  -- and the lost k levels cost at most 7k. Rate and geometry cost
  -- at most eps/2 of the original resolution.
  have hRateN := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg N)
  have hPhiK : renWangExponent s t*(k : ℝ) ≤ (k : ℝ) := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hphi1 (Nat.cast_nonneg k)
  have hNleR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNle
  have hEpsN := mul_le_mul_of_nonneg_left hNleR
    (show 0 ≤ eps/2 by positivity)
  have hsplit : renWangExponent s t*(n : ℝ) =
      renWangExponent s t*(N : ℝ)+renWangExponent s t*(k : ℝ) := by
    calc
      _ = renWangExponent s t*((N : ℝ)+(k : ℝ)) :=
        congrArg (fun z : ℝ => renWangExponent s t*z) hNsum.symm
      _ = _ := mul_add _ _ _
  have hEpsNonneg := mul_nonneg heps.le hnR
  have hLinear :
      (renWangExponent s t-8*eps)*(n : ℝ) ≤
        (renWangExponent s0 t-eps/4)*(N : ℝ)-6*(k : ℝ) := by
    linarith only [hRateN,hPhiK,hEpsN,hsplit,hkCut,hEpsNonneg]
  have hGeomLog := mul_le_mul_of_nonneg_left hlogMono hcGeom
  dsimp only [HP] at hGain
  linarith only [hGain,hForward,hBackward,hLinear,hGeomLog]

end
end Kolmogorov.PointToSet
