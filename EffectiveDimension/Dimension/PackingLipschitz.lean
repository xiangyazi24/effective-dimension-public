/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.PointToSet.Conformal.Classical.PackingPointDimension
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Packing dimension under Lipschitz maps

The specified-radius packing dimension agrees with countably modified upper box
dimension. Upper box dimension is computed from the dyadic external covering
numbers. Lipschitz maps transport covers with one constant change of radius;
a fixed shift in the dyadic scale does not change the limiting growth rate.

Reference: Falconer, *Fractal Geometry*, §§3.2–3.3.
-/

namespace Kolmogorov.PointToSet

open Filter TopologicalSpace
open scoped Topology ENNReal NNReal

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

private theorem coveringPressureRate_eq (q : ℕ → ℝ≥0∞) {n : ℕ}
    (hn : n ≠ 0) :
    (pressureRate q n).toENNReal =
      (ENNReal.log (q n)).toENNReal *
        ENNReal.ofReal (Real.log 2)⁻¹ * (n : ℝ≥0∞)⁻¹ := by
  have hn' : (0 : ℝ) < n :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [pressureRate, ite_eq_right hn, pressureLog,
    EReal.toENNReal_mul'
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn'.le)),
    EReal.toENNReal_mul'
      (EReal.coe_nonneg.mpr
        (inv_nonneg.mpr (Real.log_nonneg (by norm_num))))]
  simp [ENNReal.ofReal_inv_of_pos hn']

private theorem coveringPressureRate_shift_bound
    {q r : ℕ → ℝ≥0∞} (m n : ℕ)
    (hn : n ≠ 0) (hqr : q n ≤ r (n + m)) :
    (pressureRate q n).toENNReal ≤
      (pressureRate r (n + m)).toENNReal *
        (1 + (m : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) := by
  have hnm : n + m ≠ 0 := by omega
  rw [coveringPressureRate_eq q hn,
    coveringPressureRate_eq r hnm]
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnm0 : ((n + m : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr hnm
  have hfactor :
      (1 : ℝ≥0∞) + (m : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ =
        ((n + m : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ := by
    rw [Nat.cast_add, add_mul,
      ENNReal.mul_inv_cancel hn0 (ENNReal.natCast_ne_top n)]
  have hinv :
      (n : ℝ≥0∞)⁻¹ =
        ((n + m : ℕ) : ℝ≥0∞)⁻¹ *
          (1 + (m : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) := by
    rw [hfactor, ← mul_assoc,
      ENNReal.inv_mul_cancel hnm0
        (ENNReal.natCast_ne_top (n + m)), one_mul]
  calc
    (ENNReal.log (q n)).toENNReal *
        ENNReal.ofReal (Real.log 2)⁻¹ * (n : ℝ≥0∞)⁻¹
        ≤ (ENNReal.log (r (n + m))).toENNReal *
            ENNReal.ofReal (Real.log 2)⁻¹ *
              (n : ℝ≥0∞)⁻¹ :=
          mul_le_mul_left
            (mul_le_mul_left
              (EReal.toENNReal_le_toENNReal
                (ENNReal.log_le_log hqr)) _) _
    _ = (ENNReal.log (r (n + m))).toENNReal *
          ENNReal.ofReal (Real.log 2)⁻¹ *
            ((n + m : ℕ) : ℝ≥0∞)⁻¹ *
              (1 + (m : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) := by
          rw [mul_assoc _ _
            (1 + (m : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹), ← hinv]

private theorem coveringPressureRate_limsup_shift
    {q r : ℕ → ℝ≥0∞} (m : ℕ)
    (hqr : ∀ n, q n ≤ r (n + m)) :
    limsup (fun n => (pressureRate q n).toENNReal) atTop ≤
      limsup (fun n => (pressureRate r n).toENNReal) atTop := by
  let a : ℕ → ℝ≥0∞ :=
    fun n => (pressureRate r n).toENNReal
  let b : ℕ → ℝ≥0∞ :=
    fun n => (pressureRate q n).toENNReal
  let factor : ℕ → ℝ≥0∞ :=
    fun n => 1 + (m : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹
  have hbound :
      ∀ᶠ n : ℕ in atTop,
        b n ≤ a (n + m) * factor n := by
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    exact coveringPressureRate_shift_bound m n hn (hqr n)
  have hmul :
      Tendsto (fun n : ℕ =>
        (m : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (a := (m : ℝ≥0∞))
        ENNReal.tendsto_inv_nat_nhds_zero
        (Or.inr (ENNReal.natCast_ne_top m))
  have hfactor : Tendsto factor atTop (𝓝 1) := by
    simpa only [factor, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ≥0∞))).add hmul
  have hlim : limsup factor atTop = (1 : ℝ≥0∞) :=
    hfactor.limsup_eq
  change limsup b atTop ≤ limsup a atTop
  calc
    limsup b atTop ≤
        limsup (fun n => a (n + m) * factor n) atTop :=
      limsup_le_limsup hbound
        (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ limsup (fun n => a (n + m)) atTop *
          limsup factor atTop :=
      ENNReal.limsup_mul_le'
        (Or.inr (by rw [hlim]; exact ENNReal.one_ne_top))
        (Or.inr (by rw [hlim]; exact one_ne_zero))
    _ = limsup a atTop := by
      rw [hlim, mul_one]
      exact (limsup_comp a (· + m) atTop).trans
        (by rw [map_add_atTop_eq_nat])

private theorem upperBoxDimension_mono_of_subset
    {Z W : Set X} (hZW : Z ⊆ W) :
    upperBoxDimension Z ≤ upperBoxDimension W := by
  rw [packingEqModifiedUpperBox_coveringNumber Z,
    packingEqModifiedUpperBox_coveringNumber W]
  apply coveringPressureRate_limsup_shift 0
  intro n
  simpa only [Nat.add_zero] using
    (ENat.toENNReal_le.mpr
      (Metric.externalCoveringNumber_mono_set
        (ε := Real.toNNReal (dyadicRadius n)) hZW))

private theorem exists_dyadic_covering_factor (K : ℝ≥0) :
    ∃ m : ℕ, (2 : ℝ) * (K : ℝ) ≤ (2 : ℝ) ^ m := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 : ℝ) * (K : ℝ))
  have htwo (n : ℕ) : n ≤ 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]
      have hp : 0 < 2 ^ n := by positivity
      omega
  have hmreal : (m : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast htwo m
  exact ⟨m, hm.le.trans hmreal⟩

private theorem dyadic_covering_radius_le (K : ℝ≥0)
    (m n : ℕ)
    (hm : (2 : ℝ) * (K : ℝ) ≤ (2 : ℝ) ^ m) :
    K * (2 * Real.toNNReal (dyadicRadius (n + m))) ≤
      Real.toNNReal (dyadicRadius n) := by
  apply NNReal.coe_le_coe.mp
  change (K : ℝ) *
      (2 * (Real.toNNReal (dyadicRadius (n + m)) : ℝ)) ≤
        (Real.toNNReal (dyadicRadius n) : ℝ)
  rw [Real.coe_toNNReal _ (dyadicRadius_pos (n + m)).le,
    Real.coe_toNNReal _ (dyadicRadius_pos n).le]
  have hcancel : (2 : ℝ) ^ m * dyadicRadius m = 1 := by
    change (2 : ℝ) ^ m * ((2 : ℝ)⁻¹) ^ m = 1
    rw [← mul_pow]
    norm_num
  have hprod :
      dyadicRadius (n + m) = dyadicRadius n * dyadicRadius m := by
    simp only [dyadicRadius, pow_add]
  calc
    (K : ℝ) * (2 * dyadicRadius (n + m)) =
        (2 * (K : ℝ)) * dyadicRadius (n + m) := by ring
    _ ≤ (2 : ℝ) ^ m * dyadicRadius (n + m) :=
      mul_le_mul_of_nonneg_right hm (dyadicRadius_pos _).le
    _ = dyadicRadius n * ((2 : ℝ) ^ m * dyadicRadius m) := by
      rw [hprod]
      ring
    _ = dyadicRadius n := by rw [hcancel, mul_one]

private theorem externalCoveringNumber_image_le_of_lipschitzOn
    {f : X → Y} {K : ℝ≥0} {Z : Set X}
    (hf : LipschitzOnWith K f Z) (ε : ℝ≥0) :
    Metric.externalCoveringNumber (K * (2 * ε)) (f '' Z) ≤
      Metric.externalCoveringNumber ε Z := by
  calc
    Metric.externalCoveringNumber (K * (2 * ε)) (f '' Z)
        ≤ Metric.coveringNumber (2 * ε) Z := by
          unfold Metric.coveringNumber
          refine le_iInf fun C => le_iInf fun hCZ =>
            le_iInf fun hCover => ?_
          have hImage : Metric.IsCover (K * (2 * ε))
              (f '' Z) (f '' C) := by
            rintro _ ⟨x, hx, rfl⟩
            obtain ⟨c, hc, hxc⟩ := hCover hx
            refine ⟨f c, ⟨c, hc, rfl⟩, ?_⟩
            calc
              edist (f x) (f c) ≤
                  (K : ℝ≥0∞) * edist x c :=
                hf hx (hCZ hc)
              _ ≤ (K : ℝ≥0∞) *
                    ((2 * ε : ℝ≥0) : ℝ≥0∞) :=
                by gcongr; exact hxc
              _ = ((K * (2 * ε) : ℝ≥0) : ℝ≥0∞) := by
                norm_cast
          exact hImage.externalCoveringNumber_le_encard |>.trans
            (Set.encard_image_le f C)
    _ ≤ Metric.externalCoveringNumber ε Z :=
      Metric.coveringNumber_two_mul_le_externalCoveringNumber ε Z

private theorem upperBoxDimension_image_le_of_lipschitzOn
    {f : X → Y} {K : ℝ≥0} {Z : Set X}
    (hf : LipschitzOnWith K f Z) :
    upperBoxDimension (f '' Z) ≤ upperBoxDimension Z := by
  obtain ⟨m, hm⟩ := exists_dyadic_covering_factor K
  rw [packingEqModifiedUpperBox_coveringNumber (f '' Z),
    packingEqModifiedUpperBox_coveringNumber Z]
  apply coveringPressureRate_limsup_shift m
  intro n
  have hrad := dyadic_covering_radius_le K m n hm
  have hcover :
      Metric.externalCoveringNumber
          (Real.toNNReal (dyadicRadius n)) (f '' Z) ≤
        Metric.externalCoveringNumber
          (Real.toNNReal (dyadicRadius (n + m))) Z :=
    (Metric.externalCoveringNumber_anti hrad).trans
      (externalCoveringNumber_image_le_of_lipschitzOn
        hf (Real.toNNReal (dyadicRadius (n + m))))
  exact ENat.toENNReal_le.mpr hcover

private theorem modifiedUpperBoxDimension_image_le_of_lipschitzOn
    {f : X → Y} {K : ℝ≥0} {Z : Set X}
    (hf : LipschitzOnWith K f Z) :
    modifiedUpperBoxDimension (f '' Z) ≤ modifiedUpperBoxDimension Z := by
  change modifiedUpperBoxDimension (f '' Z) ≤
    (⨅ U : ℕ → Set X, ⨅ (_ : Z ⊆ ⋃ n, U n),
      ⨆ n, upperBoxDimension (U n))
  refine le_iInf fun U => le_iInf fun hU => ?_
  let V : ℕ → Set Y := fun n => f '' (U n ∩ Z)
  have hV : f '' Z ⊆ ⋃ n, V n := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hU hx)
    exact Set.mem_iUnion.mpr
      ⟨n, ⟨x, ⟨hxn, hx⟩, rfl⟩⟩
  calc
    modifiedUpperBoxDimension (f '' Z) ≤
        ⨆ n, upperBoxDimension (V n) := by
      unfold modifiedUpperBoxDimension
      exact iInf_le_of_le V (iInf_le_of_le hV le_rfl)
    _ ≤ ⨆ n, upperBoxDimension (U n) := by
      refine iSup_le fun n => ?_
      have hLocal : LipschitzOnWith K f (U n ∩ Z) :=
        hf.mono Set.inter_subset_right
      have hImage :=
        upperBoxDimension_image_le_of_lipschitzOn hLocal
      have hSubset :
          upperBoxDimension (U n ∩ Z) ≤
            upperBoxDimension (U n) :=
        upperBoxDimension_mono_of_subset Set.inter_subset_left
      exact (hImage.trans hSubset).trans
        (le_iSup (fun j => upperBoxDimension (U j)) n)

private theorem modifiedUpperBoxDimension_le_upperBoxDimension
    (Z : Set X) :
    modifiedUpperBoxDimension Z ≤ upperBoxDimension Z := by
  have hCover : Z ⊆ ⋃ _ : ℕ, Z := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨0, hz⟩
  calc
    modifiedUpperBoxDimension Z ≤
        ⨆ _ : ℕ, upperBoxDimension Z := by
      unfold modifiedUpperBoxDimension
      exact iInf_le_of_le (fun _ : ℕ => Z)
        (iInf_le_of_le hCover le_rfl)
    _ = upperBoxDimension Z := by simp only [iSup_const]

private theorem upperBoxDimension_empty :
    upperBoxDimension (∅ : Set X) = 0 := by
  rw [packingEqModifiedUpperBox_coveringNumber]
  let q : ℕ → ℝ≥0∞ :=
    fun k => (Metric.externalCoveringNumber
      (Real.toNNReal (dyadicRadius k)) (∅ : Set X) : ℝ≥0∞)
  have hq : q = fun _ : ℕ => (0 : ℝ≥0∞) := by
    funext k
    simp [q]
  change limsup (fun n => (pressureRate q n).toENNReal) atTop = 0
  rw [hq]
  simp only [pressureRate_zero, EReal.toENNReal_bot, limsup_const]

private theorem upperBoxDimension_singleton (x : X) :
    upperBoxDimension ({x} : Set X) = 0 := by
  rw [packingEqModifiedUpperBox_coveringNumber]
  simp [Metric.externalCoveringNumber_singleton, pressureRate, pressureLog]
  have hev : ∀ᶠ n : ℕ in atTop,
      ((if n = 0 then (⊥ : EReal) else 0).toENNReal) = (0 : ℝ≥0∞) :=
    eventually_atTop.2 ⟨1, fun n hn => by simp [Nat.one_le_iff_ne_zero.mp hn]⟩
  rw [limsup_congr hev, limsup_const]

section PackingDimension

variable [SeparableSpace X] [SeparableSpace Y]

/-- The packing dimension of a Lipschitz image of a set is at most the
packing dimension of the set, using modified upper box dimension.
Falconer, *Fractal Geometry*, §§3.2–3.3. -/
theorem metricPackingDimension_image_le_of_lipschitzOn
    {f : X → Y} {K : ℝ≥0} {Z : Set X}
    (hf : LipschitzOnWith K f Z) :
    metricPackingDimension (f '' Z) ≤ metricPackingDimension Z := by
  rw [packingEqModifiedUpperBox (f '' Z),
    packingEqModifiedUpperBox Z]
  exact modifiedUpperBoxDimension_image_le_of_lipschitzOn hf

/-- Lipschitz maps do not increase classical packing dimension.
Falconer, *Fractal Geometry*, §§3.2–3.3. -/
theorem metricPackingDimension_image_le_of_lipschitz
    {f : X → Y} {K : ℝ≥0}
    (hf : LipschitzWith K f) (Z : Set X) :
    metricPackingDimension (f '' Z) ≤ metricPackingDimension Z :=
  metricPackingDimension_image_le_of_lipschitzOn hf.lipschitzOnWith

private theorem metricPackingDimension_empty :
    metricPackingDimension (∅ : Set X) = 0 := by
  rw [packingEqModifiedUpperBox]
  exact le_antisymm
    ((modifiedUpperBoxDimension_le_upperBoxDimension (∅ : Set X)).trans
      upperBoxDimension_empty.le) bot_le

/-- An antilipschitz map does not decrease packing dimension, since its
inverse on its image is Lipschitz.
Falconer, *Fractal Geometry*, §§3.2–3.3. -/
theorem le_metricPackingDimension_image_of_antilipschitz
    {f : X → Y} {K : ℝ≥0}
    (hf : AntilipschitzWith K f) (Z : Set X) :
    metricPackingDimension Z ≤ metricPackingDimension (f '' Z) := by
  classical
  by_cases hZ : Z.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hZ
    let g : Y → X :=
      fun y => if h : y ∈ f '' Z then Classical.choose h else x₀
    have hspec (y : Y) (hy : y ∈ f '' Z) :
        g y ∈ Z ∧ f (g y) = y := by
      dsimp [g]
      rw [dite_eq_left hy]
      exact Classical.choose_spec hy
    have hgf (x : X) (hx : x ∈ Z) : g (f x) = x :=
      hf.injective (hspec (f x) ⟨x, hx, rfl⟩).2
    have hg : LipschitzOnWith K g (f '' Z) := by
      intro y hy z hz
      have hy' := (hspec y hy).2
      have hz' := (hspec z hz).2
      simpa only [hy', hz'] using (hf (g y) (g z))
    have himage : g '' (f '' Z) = Z := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (hspec y hy).1
      · intro hx
        exact ⟨f x, ⟨x, hx, rfl⟩, hgf x hx⟩
    simpa only [himage] using
      (metricPackingDimension_image_le_of_lipschitzOn hg)
  · have hEmpty : Z = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hZ
    subst Z
    simp only [Set.image_empty]
    rw [metricPackingDimension_empty (X := X),
      metricPackingDimension_empty (X := Y)]

/-- A map that is both Lipschitz and antilipschitz preserves
packing dimension of every set.
Falconer, *Fractal Geometry*, §§3.2–3.3. -/
theorem metricPackingDimension_image_eq_of_bilipschitz
    {f : X → Y} {K L : ℝ≥0}
    (hf : LipschitzWith K f)
    (hg : AntilipschitzWith L f) (Z : Set X) :
    metricPackingDimension (f '' Z) = metricPackingDimension Z :=
  le_antisymm
    (metricPackingDimension_image_le_of_lipschitz hf Z)
    (le_metricPackingDimension_image_of_antilipschitz hg Z)

end PackingDimension

/-- Isometries preserve packing dimension, by applying the
Lipschitz and antilipschitz image estimates.
Falconer, *Fractal Geometry*, §3.3. -/
theorem Isometry.metricPackingDimension_image
    [SeparableSpace X] [SeparableSpace Y]
    {f : X → Y} (hf : Isometry f) (Z : Set X) :
    metricPackingDimension (f '' Z) = metricPackingDimension Z :=
  metricPackingDimension_image_eq_of_bilipschitz
    hf.lipschitzWith hf.antilipschitzWith Z

namespace ContinuousLinearEquiv

variable {𝕜 E F : Type*}
variable [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeparableSpace E] [SeparableSpace F]

/-- Continuous linear equivalences of separable normed spaces
preserve packing dimension.
Falconer, *Fractal Geometry*, §3.3. -/
@[simp] theorem metricPackingDimension_image
    (e : E ≃L[𝕜] F) (Z : Set E) :
    metricPackingDimension (e '' Z) = metricPackingDimension Z := by
  apply le_antisymm
  · exact metricPackingDimension_image_le_of_lipschitz
      e.lipschitzWith Z
  · simpa only [e.symm_image_image] using
      (metricPackingDimension_image_le_of_lipschitz
        e.symm.lipschitzWith (e '' Z))

end ContinuousLinearEquiv

private theorem metricPackingDimension_singleton_real (x : ℝ) :
    metricPackingDimension ({x} : Set ℝ) = 0 := by
  rw [packingEqModifiedUpperBox]
  exact le_antisymm
    ((modifiedUpperBoxDimension_le_upperBoxDimension ({x} : Set ℝ)).trans
      (upperBoxDimension_singleton x).le) bot_le

example (x : ℝ) :
    metricPackingDimension ((fun t : ℝ => 2 * t) '' ({x} : Set ℝ)) = 0 := by
  have hImage :
      (fun t : ℝ => 2 * t) '' ({x} : Set ℝ) = {2 * x} := by
    simp
  rw [hImage]
  exact metricPackingDimension_singleton_real (2 * x)

example (Z : Set ℝ) :
    metricPackingDimension ((fun t : ℝ => 2 * t) '' Z) =
      metricPackingDimension Z := by
  have hdist (x y : ℝ) :
      dist (2 * x) (2 * y) = 2 * dist x y := by
    simp [Real.dist_eq, ← mul_sub, abs_mul]
  have hLip : LipschitzWith 2 (fun t : ℝ => 2 * t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [hdist]
    simp
  have hAnti : AntilipschitzWith 1 (fun t : ℝ => 2 * t) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [hdist]
    simp only [NNReal.coe_one, one_mul]
    have hNonneg : (0 : ℝ) ≤ dist x y := dist_nonneg
    linarith
  exact metricPackingDimension_image_eq_of_bilipschitz hLip hAnti Z

end Kolmogorov.PointToSet
