/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWThinSeed
import EffectiveDimension.Geometry.OSWThm27

/-! # Chart tubes for the Orponen–Shmerkin–Wang bootstrap

The finite tube families of OSW, arXiv:2209.00348v1, proof of Lemma 2.8 (the family `T^r` below (2.11)), taken
as the chart tubes of `osw_thm_27`: at level `n` (`δ = 2⁻ⁿ`) a tube is `τ = (c, (a, b))` and
`U(τ) = {z : |ch₁ z − aδ ch₀ z − bδ| < 4δ}`, where `ch` is the identity chart (`c = false`) or the coordinate
swap (`c = true`). Here:

* (F1) every pin tube of width `δ` through `x ∈ [0,1)²` lies, on `[0,1)²`, in some `U(τ) ∋ x`;
* (F2) a strip through `x` lies in the pin tube through `x` of twice its vertical half-width;
* (F3) two points at distance `d ≥ 32δ` lie in at most `18 (64/d + 1)` common tubes (OSW (2.12)). -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- First chart coordinate. -/
def oswCh0 (c : Bool) (z : PlanePoint) : ℝ := if c then z.ofLp 1 else z.ofLp 0

/-- Second chart coordinate. -/
def oswCh1 (c : Bool) (z : PlanePoint) : ℝ := if c then z.ofLp 0 else z.ofLp 1

theorem oswCh0_sub (c : Bool) (u v : PlanePoint) : oswCh0 c (u - v) = oswCh0 c u - oswCh0 c v := by
  cases c <;> simp [oswCh0]

theorem oswCh1_sub (c : Bool) (u v : PlanePoint) : oswCh1 c (u - v) = oswCh1 c u - oswCh1 c v := by
  cases c <;> simp [oswCh1]

theorem oswCh_norm_sq (c : Bool) (u : PlanePoint) : ‖u‖ ^ 2 = oswCh0 c u ^ 2 + oswCh1 c u ^ 2 := by
  rw [plane_norm_sq]; cases c <;> simp [oswCh0, oswCh1]; ring

theorem abs_oswChCross (c : Bool) (u v : PlanePoint) :
    |oswCh0 c u * oswCh1 c v - oswCh1 c u * oswCh0 c v| = |planeCross u v| := by
  cases c
  · simp [oswCh0, oswCh1, planeCross]
  · simp only [oswCh0, oswCh1, planeCross, ite_true]
    rw [← abs_neg]; ring_nf

theorem measurable_oswCh0 (c : Bool) : Measurable (oswCh0 c) := by
  unfold oswCh0; cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

theorem measurable_oswCh1 (c : Bool) : Measurable (oswCh1 c) := by
  unfold oswCh1; cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

theorem continuous_oswCh0 (c : Bool) : Continuous (oswCh0 c) := by
  unfold oswCh0; cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

theorem continuous_oswCh1 (c : Bool) : Continuous (oswCh1 c) := by
  unfold oswCh1; cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

theorem mem_oswUnitSq_ch {z : PlanePoint} (hz : z ∈ oswUnitSq) (c : Bool) :
    0 ≤ oswCh0 c z ∧ oswCh0 c z < 1 ∧ 0 ≤ oswCh1 c z ∧ oswCh1 c z < 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := hz
  cases c <;> simp [oswCh0, oswCh1] <;> exact ⟨by assumption, by assumption, by assumption, by assumption⟩

/-- The chart strip `|ch₁ z − α ch₀ z − β| < w`. -/
def chartStrip (c : Bool) (α β w : ℝ) : Set PlanePoint :=
  {z | |oswCh1 c z - α * oswCh0 c z - β| < w}

theorem isOpen_chartStrip (c : Bool) (α β w : ℝ) : IsOpen (chartStrip c α β w) :=
  isOpen_lt (by have := continuous_oswCh0 c; have := continuous_oswCh1 c; fun_prop) continuous_const

theorem measurableSet_chartStrip (c : Bool) (α β w : ℝ) : MeasurableSet (chartStrip c α β w) :=
  (isOpen_chartStrip c α β w).measurableSet

/-- The level-`n` chart tube `U(τ)`. -/
def oswTube (n : ℕ) (τ : Bool × (ℤ × ℤ)) : Set PlanePoint :=
  chartStrip τ.1 (τ.2.1 * FrostmanDyadic.side n) (τ.2.2 * FrostmanDyadic.side n) (4 * FrostmanDyadic.side n)

theorem measurableSet_oswTube (n : ℕ) (τ : Bool × (ℤ × ℤ)) : MeasurableSet (oswTube n τ) :=
  measurableSet_chartStrip _ _ _ _

/-- The level-`n` tube indices: slopes in `[−1, 1)`, intercepts in `[−4, 4)`. -/
def oswTubeIdx (n : ℕ) : Finset (Bool × (ℤ × ℤ)) :=
  (Finset.univ : Finset Bool) ×ˢ (Finset.Ico (-(2 : ℤ) ^ n) (2 ^ n) ×ˢ
    Finset.Ico (-4 * (2 : ℤ) ^ n) (4 * 2 ^ n))

/-- The unit direction of slope `α` in chart `c`. -/
noncomputable def chartDir (c : Bool) (α : ℝ) : PlanePoint :=
  if c then !₂[α / Real.sqrt (1 + α ^ 2), 1 / Real.sqrt (1 + α ^ 2)]
  else !₂[1 / Real.sqrt (1 + α ^ 2), α / Real.sqrt (1 + α ^ 2)]

theorem oswCh0_chartDir (c : Bool) (α : ℝ) : oswCh0 c (chartDir c α) = 1 / Real.sqrt (1 + α ^ 2) := by
  cases c <;> simp [oswCh0, chartDir]

theorem oswCh1_chartDir (c : Bool) (α : ℝ) : oswCh1 c (chartDir c α) = α / Real.sqrt (1 + α ^ 2) := by
  cases c <;> simp [oswCh1, chartDir]

theorem norm_chartDir (c : Bool) (α : ℝ) : ‖chartDir c α‖ = 1 := by
  have hL : 0 < Real.sqrt (1 + α ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hL2 : Real.sqrt (1 + α ^ 2) ^ 2 = 1 + α ^ 2 := Real.sq_sqrt (by positivity)
  have h := oswCh_norm_sq c (chartDir c α)
  rw [oswCh0_chartDir, oswCh1_chartDir, div_pow, div_pow, hL2] at h
  have h1 : ‖chartDir c α‖ ^ 2 = 1 := by
    rw [h]; field_simp
  have := norm_nonneg (chartDir c α)
  nlinarith

/-- (F2) A strip through `x` lies in the pin tube through `x` of twice its vertical half-width. -/
theorem chartStrip_subset_pinLineTube {c : Bool} {α β w : ℝ} {x : PlanePoint}
    (hx : x ∈ chartStrip c α β w) :
    chartStrip c α β w ⊆ pinLineTube x (chartDir c α) (2 * w) := by
  intro z hz
  rw [mem_pinLineTube_iff (norm_chartDir c α), ← abs_oswChCross c, oswCh0_sub, oswCh1_sub,
    oswCh0_chartDir, oswCh1_chartDir]
  have hL : 0 < Real.sqrt (1 + α ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hL1 : 1 ≤ Real.sqrt (1 + α ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  have key : (oswCh0 c z - oswCh0 c x) * (α / Real.sqrt (1 + α ^ 2)) -
      (oswCh1 c z - oswCh1 c x) * (1 / Real.sqrt (1 + α ^ 2)) =
      -((oswCh1 c z - α * oswCh0 c z - β) - (oswCh1 c x - α * oswCh0 c x - β)) /
        Real.sqrt (1 + α ^ 2) := by
    field_simp; ring
  rw [key, abs_div, abs_neg, abs_of_pos hL, div_lt_iff₀ hL]
  have h1 : |(oswCh1 c z - α * oswCh0 c z - β) - (oswCh1 c x - α * oswCh0 c x - β)| < 2 * w :=
    (abs_sub _ _).trans_lt (by have := hz.out; have := hx.out; linarith)
  have hw : 0 ≤ w := (abs_nonneg _).trans hx.out.le
  nlinarith

/-- (F2) for tubes. -/
theorem oswTube_subset_pinLineTube {n : ℕ} {τ : Bool × (ℤ × ℤ)} {x : PlanePoint} (hx : x ∈ oswTube n τ) :
    oswTube n τ ⊆ pinLineTube x (chartDir τ.1 (τ.2.1 * FrostmanDyadic.side n))
      (8 * FrostmanDyadic.side n) := by
  have := chartStrip_subset_pinLineTube hx
  rwa [show 2 * (4 * FrostmanDyadic.side n) = 8 * FrostmanDyadic.side n by ring] at this

/-- Integers in a window of half-length `L`. -/
theorem card_Icc_ceil_floor_le (u L : ℝ) (hL : 0 ≤ L) :
    ((Finset.Icc ⌈u - L⌉ ⌊u + L⌋).card : ℝ) ≤ 2 * L + 1 := by
  rw [Int.card_Icc]
  have h1 := Int.floor_le (u + L)
  have h2 := Int.le_ceil (u - L)
  have : (((⌊u + L⌋ + 1 - ⌈u - L⌉).toNat : ℤ) : ℝ) ≤ 2 * L + 1 := by
    rw [Int.toNat_eq_max]; push_cast; exact max_le (by linarith) (by linarith)
  exact_mod_cast this

theorem mem_Icc_ceil_floor {u L : ℝ} {a : ℤ} (h : |(a : ℝ) - u| < L) :
    a ∈ Finset.Icc ⌈u - L⌉ ⌊u + L⌋ := by
  rw [abs_lt] at h
  exact Finset.mem_Icc.2 ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩

/-- (F1) A pin tube of width at most `δ` through a point of `[0,1)²` lies, on `[0,1)²`, in one level-`n`
chart tube through that point. -/
theorem exists_oswTube_cover {n : ℕ} {x e : PlanePoint} (hx : x ∈ oswUnitSq) (he : ‖e‖ = 1)
    {ρ : ℝ} (hρ : ρ ≤ FrostmanDyadic.side n) :
    ∃ τ ∈ oswTubeIdx n, x ∈ oswTube n τ ∧ pinLineTube x e ρ ∩ oswUnitSq ⊆ oswTube n τ := by
  set δ := FrostmanDyadic.side n with hδdef
  have hδ0 : 0 < δ := FrostmanDyadic.side_pos n
  have hδN : δ * (2 : ℝ) ^ n = 1 := osSide_mul_two_pow n
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  set c : Bool := decide (|e.ofLp 0| < |e.ofLp 1|) with hc
  set E0 := oswCh0 c e
  set E1 := oswCh1 c e
  have hE01 : |E1| ≤ |E0| := by
    by_cases h : |e.ofLp 0| < |e.ofLp 1|
    · have : c = true := by rw [hc]; exact decide_eq_true h
      simp only [E0, E1, this, oswCh0, oswCh1, ite_true]; exact h.le
    · have : c = false := by rw [hc]; exact decide_eq_false h
      simp only [E0, E1, this, oswCh0, oswCh1, Bool.false_eq_true, ite_false]; exact not_lt.1 h
  have hEn : E0 ^ 2 + E1 ^ 2 = 1 := by rw [← oswCh_norm_sq c e, he, one_pow]
  have hE0sq : 1 / 2 ≤ E0 ^ 2 := by
    have : E1 ^ 2 ≤ E0 ^ 2 := by rw [← sq_abs E1, ← sq_abs E0]; exact pow_le_pow_left₀ (abs_nonneg _) hE01 2
    linarith
  have hE0 : 2 / 3 ≤ |E0| := by
    have : (2 / 3 : ℝ) ^ 2 ≤ |E0| ^ 2 := by rw [sq_abs]; linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) (abs_nonneg _) (by norm_num)).1 this
  have hE0ne : E0 ≠ 0 := by intro h; rw [h, abs_zero] at hE0; linarith
  set m := E1 / E0 with hm
  have hm1 : |m| ≤ 1 := by
    rw [hm, abs_div]; exact div_le_one_of_le₀ hE01 (abs_nonneg _)
  obtain ⟨hm1l, hm1u⟩ := abs_le.1 hm1
  set a : ℤ := min ⌊m * 2 ^ n⌋ (2 ^ n - 1) with ha
  have hfl : ((-(2 : ℤ) ^ n : ℤ) : ℝ) ≤ m * 2 ^ n := by push_cast; nlinarith
  have ha_lo : -(2 : ℤ) ^ n ≤ a := le_min (Int.le_floor.2 hfl) (by
    have : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num); linarith)
  have ha_hi : a < 2 ^ n := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have haδ : (a : ℝ) * δ ≤ m := by
    have h1' : a ≤ ⌊m * (2 : ℝ) ^ n⌋ := min_le_left _ _
    have h1 : (a : ℝ) ≤ (⌊m * (2 : ℝ) ^ n⌋ : ℝ) := Int.cast_le.2 h1'
    have h2 := Int.floor_le (m * 2 ^ n)
    have : (a : ℝ) * δ ≤ m * 2 ^ n * δ := mul_le_mul_of_nonneg_right (h1.trans h2) hδ0.le
    rwa [mul_assoc, mul_comm ((2 : ℝ) ^ n), hδN, mul_one] at this
  have hmaδ : m - a * δ ≤ δ := by
    rcases le_total ⌊m * 2 ^ n⌋ (2 ^ n - 1) with h | h
    · rw [ha, min_eq_left h]
      have h2 := Int.lt_floor_add_one (m * 2 ^ n)
      have : m * 2 ^ n * δ < (⌊m * 2 ^ n⌋ + 1) * δ := mul_lt_mul_of_pos_right h2 hδ0
      rw [mul_assoc, mul_comm ((2 : ℝ) ^ n), hδN, mul_one] at this
      linarith
    · rw [ha, min_eq_right h]
      push_cast
      have : ((2 : ℝ) ^ n - 1) * δ = 1 - δ := by rw [sub_mul, mul_comm, hδN, one_mul]
      linarith
  obtain ⟨hx0, hx1, hx2, hx3⟩ := mem_oswUnitSq_ch hx c
  set X0 := oswCh0 c x
  set X1 := oswCh1 c x
  set B := X1 - m * X0 with hB
  have hmX : |m * X0| < 1 := by
    rw [abs_mul, abs_of_nonneg hx0]
    calc |m| * X0 ≤ 1 * X0 := mul_le_mul_of_nonneg_right hm1 hx0
      _ < 1 := by linarith
  set b : ℤ := ⌊B * 2 ^ n⌋ with hb
  have hbδ : (b : ℝ) * δ ≤ B := by
    have h2 := Int.floor_le (B * 2 ^ n)
    have : (b : ℝ) * δ ≤ B * 2 ^ n * δ := mul_le_mul_of_nonneg_right h2 hδ0.le
    rwa [mul_assoc, mul_comm ((2 : ℝ) ^ n), hδN, mul_one] at this
  have hBbδ : B - b * δ < δ := by
    have h2 := Int.lt_floor_add_one (B * 2 ^ n)
    have : B * 2 ^ n * δ < (b + 1) * δ := mul_lt_mul_of_pos_right h2 hδ0
    rw [mul_assoc, mul_comm ((2 : ℝ) ^ n), hδN, mul_one] at this
    linarith
  obtain ⟨hmXl, hmXu⟩ := abs_lt.1 hmX
  have hb_lo : -4 * (2 : ℤ) ^ n ≤ b := by
    refine Int.le_floor.2 ?_
    push_cast
    nlinarith
  have hb_hi : b < 4 * 2 ^ n := by
    have : (b : ℝ) < 4 * 2 ^ n := by
      have h2 := Int.floor_le (B * 2 ^ n)
      nlinarith
    exact_mod_cast this
  refine ⟨(c, (a, b)), ?_, ?_, ?_⟩
  · simp only [oswTubeIdx, Finset.mem_product, Finset.mem_univ, Finset.mem_Ico, true_and]
    exact ⟨⟨ha_lo, ha_hi⟩, hb_lo, hb_hi⟩
  · show |X1 - a * δ * X0 - b * δ| < 4 * δ
    have : X1 - a * δ * X0 - b * δ = (m - a * δ) * X0 + (B - b * δ) := by rw [hB]; ring
    rw [this, abs_lt]
    constructor <;> nlinarith
  · rintro z ⟨hz, hzS⟩
    obtain ⟨hz0, hz1, hz2, hz3⟩ := mem_oswUnitSq_ch hzS c
    rw [mem_pinLineTube_iff he, ← abs_oswChCross c, oswCh0_sub, oswCh1_sub] at hz
    show |oswCh1 c z - a * δ * oswCh0 c z - b * δ| < 4 * δ
    set Z0 := oswCh0 c z
    set Z1 := oswCh1 c z
    have hW : |(Z1 - X1) - m * (Z0 - X0)| * |E0| < ρ := by
      rw [← abs_mul]
      have : ((Z1 - X1) - m * (Z0 - X0)) * E0 = -((Z0 - X0) * E1 - (Z1 - X1) * E0) := by
        rw [hm]; field_simp; ring
      rw [this, abs_neg]; exact hz
    have hW' : |(Z1 - X1) - m * (Z0 - X0)| < 3 / 2 * ρ := by
      have h0 := abs_nonneg ((Z1 - X1) - m * (Z0 - X0))
      nlinarith
    have : Z1 - a * δ * Z0 - b * δ = ((Z1 - X1) - m * (Z0 - X0)) + (m - a * δ) * Z0 + (B - b * δ) := by
      rw [hB]; ring
    rw [this]
    obtain ⟨hWl, hWu⟩ := abs_lt.1 hW'
    have hp0 : 0 ≤ (m - a * δ) * Z0 := mul_nonneg (by linarith) hz0
    have hp1 : (m - a * δ) * Z0 ≤ δ :=
      (mul_le_of_le_one_right (by linarith) hz1.le).trans hmaδ
    rw [abs_lt]
    constructor <;> linarith

/-- The slope window for two far apart points of one strip (behind OSW (2.12)). -/
theorem pair_slope_window {δ d α β Y₀ Y₁ Z₀ Z₁ : ℝ} (hδ : 0 < δ) (hd : 32 * δ ≤ d) (hα : |α| ≤ 1)
    (hY : |Y₁ - α * Y₀ - β| < 4 * δ) (hZ : |Z₁ - α * Z₀ - β| < 4 * δ)
    (hdist : d ^ 2 ≤ (Z₀ - Y₀) ^ 2 + (Z₁ - Y₁) ^ 2) :
    d / 4 ≤ |Z₀ - Y₀| ∧ |α / δ - (Z₁ - Y₁) / (δ * (Z₀ - Y₀))| < 32 / d := by
  have hdiff : |(Z₁ - Y₁) - α * (Z₀ - Y₀)| < 8 * δ := by
    have : (Z₁ - Y₁) - α * (Z₀ - Y₀) = (Z₁ - α * Z₀ - β) - (Y₁ - α * Y₀ - β) := by ring
    rw [this]; exact (abs_sub _ _).trans_lt (by linarith)
  have hd0 : 0 < d := by linarith
  have hD0 : d / 4 ≤ |Z₀ - Y₀| := by
    by_contra h
    push Not at h
    have h1 : |Z₁ - Y₁| < d / 2 := by
      have : |α * (Z₀ - Y₀)| ≤ |Z₀ - Y₀| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hα
      have := abs_sub_abs_le_abs_sub (Z₁ - Y₁) (α * (Z₀ - Y₀))
      linarith
    have h2 : (Z₁ - Y₁) ^ 2 < (d / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ h1 (abs_nonneg _) (by norm_num)
    have h3 : (Z₀ - Y₀) ^ 2 < (d / 4) ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ h (abs_nonneg _) (by norm_num)
    nlinarith
  refine ⟨hD0, ?_⟩
  have hpos : 0 < |Z₀ - Y₀| := by linarith
  have hne : Z₀ - Y₀ ≠ 0 := abs_pos.1 hpos
  have : α / δ - (Z₁ - Y₁) / (δ * (Z₀ - Y₀)) = -((Z₁ - Y₁) - α * (Z₀ - Y₀)) / (δ * (Z₀ - Y₀)) := by
    field_simp; ring
  rw [this, abs_div, abs_neg, abs_mul, abs_of_pos hδ, div_lt_iff₀ (by positivity)]
  calc |(Z₁ - Y₁) - α * (Z₀ - Y₀)| < 8 * δ := hdiff
    _ = 32 / d * (δ * (d / 4)) := by field_simp; ring
    _ ≤ 32 / d * (δ * |Z₀ - Y₀|) := by gcongr

open Classical in
/-- (F3) Two points at distance at least `d ≥ 32δ` lie in at most `18 (64/d + 1)` common level-`n` tubes. -/
theorem card_oswTube_pair_le {n : ℕ} {y₁ y₂ : PlanePoint} {d : ℝ}
    (hd : 32 * FrostmanDyadic.side n ≤ d) (hdist : d ≤ ‖y₂ - y₁‖) :
    (((oswTubeIdx n).filter fun τ => y₁ ∈ oswTube n τ ∧ y₂ ∈ oswTube n τ).card : ℝ) ≤
      18 * (64 / d + 1) := by
  classical
  set δ := FrostmanDyadic.side n with hδdef
  have hδ0 : 0 < δ := FrostmanDyadic.side_pos n
  have hδN : δ * (2 : ℝ) ^ n = 1 := osSide_mul_two_pow n
  have hd0 : 0 < d := by linarith
  let u : Bool → ℝ := fun c =>
    (oswCh1 c y₂ - oswCh1 c y₁) / (δ * (oswCh0 c y₂ - oswCh0 c y₁))
  let v : Bool → ℤ → ℝ := fun c a => (oswCh1 c y₁ - a * δ * oswCh0 c y₁) / δ
  let A : Bool → Finset ℤ := fun c => Finset.Icc ⌈u c - 32 / d⌉ ⌊u c + 32 / d⌋
  let Bs : Bool → ℤ → Finset ℤ := fun c a => Finset.Icc ⌈v c a - 4⌉ ⌊v c a + 4⌋
  let T : Finset (Bool × (ℤ × ℤ)) := (Finset.univ : Finset Bool).biUnion fun c =>
    (A c).biUnion fun a => (Bs c a).image fun b => (c, (a, b))
  have hsub : ((oswTubeIdx n).filter fun τ => y₁ ∈ oswTube n τ ∧ y₂ ∈ oswTube n τ) ⊆ T := by
    rintro ⟨c, a, b⟩ hτ
    simp only [Finset.mem_filter, oswTubeIdx, Finset.mem_product, Finset.mem_univ, Finset.mem_Ico,
      true_and] at hτ
    obtain ⟨⟨⟨ha1, ha2⟩, _⟩, h₁, h₂⟩ := hτ
    have hα : |(a : ℝ) * δ| ≤ 1 := by
      have h1 : ((-(2 : ℤ) ^ n : ℤ) : ℝ) ≤ a := by exact_mod_cast ha1
      have h2 : (a : ℝ) < ((2 ^ n : ℤ) : ℝ) := by exact_mod_cast ha2
      push_cast at h1 h2
      rw [abs_le]; constructor <;> nlinarith
    have hdist2 : d ^ 2 ≤ (oswCh0 c y₂ - oswCh0 c y₁) ^ 2 + (oswCh1 c y₂ - oswCh1 c y₁) ^ 2 := by
      rw [← oswCh0_sub, ← oswCh1_sub, ← oswCh_norm_sq]
      exact pow_le_pow_left₀ hd0.le hdist 2
    obtain ⟨_, hwin⟩ := pair_slope_window hδ0 hd hα h₁.out h₂.out hdist2
    rw [mul_div_cancel_right₀ _ hδ0.ne'] at hwin
    simp only [T, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨c, a, mem_Icc_ceil_floor hwin, b, mem_Icc_ceil_floor ?_, rfl⟩
    have h1 : |oswCh1 c y₁ - a * δ * oswCh0 c y₁ - b * δ| < 4 * δ := h₁.out
    have : (b : ℝ) - v c a = -(oswCh1 c y₁ - a * δ * oswCh0 c y₁ - b * δ) / δ := by
      simp only [v]; field_simp; ring
    rw [this, abs_div, abs_neg, abs_of_pos hδ0, div_lt_iff₀ hδ0]
    linarith
  have hA : ∀ c, ((A c).card : ℝ) ≤ 64 / d + 1 := fun c => by
    have := card_Icc_ceil_floor_le (u c) (32 / d) (by positivity)
    exact this.trans (le_of_eq (by ring))
  have hB : ∀ c a, ((Bs c a).card : ℝ) ≤ 9 := fun c a => by
    have := card_Icc_ceil_floor_le (v c a) 4 (by norm_num)
    exact this.trans (by norm_num)
  have hT : (T.card : ℝ) ≤ ∑ c : Bool, ∑ a ∈ A c, ((Bs c a).card : ℝ) := by
    have h1 : T.card ≤ ∑ c : Bool, ∑ a ∈ A c, (Bs c a).card := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ => ?_)
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => Finset.card_image_le)
    exact_mod_cast h1
  calc _ ≤ (T.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ c : Bool, ∑ a ∈ A c, ((Bs c a).card : ℝ) := hT
    _ ≤ ∑ c : Bool, ((A c).card : ℝ) * 9 := by
        refine Finset.sum_le_sum fun c _ => ?_
        calc ∑ a ∈ A c, ((Bs c a).card : ℝ) ≤ ∑ _a ∈ A c, (9 : ℝ) := Finset.sum_le_sum fun a _ => hB c a
          _ = ((A c).card : ℝ) * 9 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _c : Bool, (64 / d + 1) * 9 := Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_right (hA c) (by norm_num)
    _ = 18 * (64 / d + 1) := by simp; ring

/-- The chart cell of a point. -/
theorem osChartPt_label (c : Bool) (n : ℕ) (x : PlanePoint) :
    osChartPt c (FrostmanDyadic.label n x) =
      (⌊oswCh0 c x / FrostmanDyadic.side n⌋, ⌊oswCh1 c x / FrostmanDyadic.side n⌋) := by
  cases c <;> rfl

/-- (F4) A point of a level-`n` tube lies in a cell that is `osNear` the tube with `K = 6`. -/
theorem osNear_of_mem_oswTube {n : ℕ} {τ : Bool × (ℤ × ℤ)} (hτ : τ ∈ oswTubeIdx n) {x : PlanePoint}
    (hx : x ∈ oswTube n τ) : osNear n 6 (osChartPt τ.1 (FrostmanDyadic.label n x)) τ.2 := by
  obtain ⟨c, a, b⟩ := τ
  simp only [oswTubeIdx, Finset.mem_product, Finset.mem_univ, Finset.mem_Ico, true_and] at hτ
  obtain ⟨⟨ha1, ha2⟩, _⟩ := hτ
  set δ := FrostmanDyadic.side n with hδdef
  have hδ0 : 0 < δ := FrostmanDyadic.side_pos n
  have hδN : δ * (2 : ℝ) ^ n = 1 := osSide_mul_two_pow n
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hα : |(a : ℝ) * δ| ≤ 1 := by
    have h1 : ((-(2 : ℤ) ^ n : ℤ) : ℝ) ≤ a := by exact_mod_cast ha1
    have h2 : (a : ℝ) < ((2 ^ n : ℤ) : ℝ) := by exact_mod_cast ha2
    push_cast at h1 h2
    rw [abs_le]; constructor <;> nlinarith
  have hxe : |oswCh1 c x - a * δ * oswCh0 c x - b * δ| < 4 * δ := hx
  rw [osChartPt_label]
  set X0 := oswCh0 c x
  set X1 := oswCh1 c x
  set P0 : ℤ := ⌊X0 / δ⌋
  set P1 : ℤ := ⌊X1 / δ⌋
  have hP0a : (P0 : ℝ) * δ ≤ X0 := by
    have := Int.floor_le (X0 / δ); rwa [le_div_iff₀ hδ0] at this
  have hP0b : X0 < (P0 : ℝ) * δ + δ := by
    have := Int.lt_floor_add_one (X0 / δ); rw [div_lt_iff₀ hδ0] at this; linarith
  have hP1a : (P1 : ℝ) * δ ≤ X1 := by
    have := Int.floor_le (X1 / δ); rwa [le_div_iff₀ hδ0] at this
  have hP1b : X1 < (P1 : ℝ) * δ + δ := by
    have := Int.lt_floor_add_one (X1 / δ); rw [div_lt_iff₀ hδ0] at this; linarith
  set V : ℝ := a * P0 + b * 2 ^ n - P1 * 2 ^ n
  have hV : V * δ * δ = -(X1 - a * δ * X0 - b * δ) + (X1 - P1 * δ) - a * δ * (X0 - P0 * δ) := by
    simp only [V]; linear_combination (b * δ - P1 * δ) * hδN
  have hprod : |a * δ * (X0 - P0 * δ)| ≤ δ := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ X0 - P0 * δ)]
    calc |(a : ℝ) * δ| * (X0 - P0 * δ) ≤ 1 * δ :=
          mul_le_mul hα (by linarith) (by linarith) zero_le_one
      _ = δ := one_mul δ
  have hVδ : |V| * δ * δ < 6 * δ := by
    rw [← abs_of_pos hδ0, ← abs_mul, ← abs_mul, abs_of_pos hδ0, hV]
    have := abs_add_three (-(X1 - a * δ * X0 - b * δ)) (X1 - P1 * δ) (-(a * δ * (X0 - P0 * δ)))
    rw [abs_neg, abs_neg, abs_of_nonneg (by linarith : 0 ≤ X1 - P1 * δ)] at this
    rw [sub_eq_add_neg]
    linarith
  have hV6 : |V| < 6 * 2 ^ n := by
    have h1 : |V| * δ < 6 := lt_of_mul_lt_mul_right (by linarith : |V| * δ * δ < 6 * δ) hδ0.le
    have : |V| = |V| * δ * 2 ^ n := by rw [mul_assoc, hδN, mul_one]
    rw [this]; exact mul_lt_mul_of_pos_right h1 hN
  unfold osNear
  have : ((|a * P0 + b * 2 ^ n - P1 * 2 ^ n| : ℤ) : ℝ) < (((6 : ℕ) : ℤ) * 2 ^ n : ℤ) := by
    push_cast; exact hV6
  exact_mod_cast this.le

theorem side_eq_side_mul_two_pow {m n : ℕ} (hmn : m ≤ n) :
    FrostmanDyadic.side m = FrostmanDyadic.side n * (2 : ℝ) ^ (n - m) := by
  have h1 := osSide_mul_two_pow n
  have h2 := osSide_mul_two_pow m
  have e : (2 : ℝ) ^ n = 2 ^ m * 2 ^ (n - m) := by rw [← pow_add]; congr 1; omega
  have hm : (0 : ℝ) < 2 ^ m := by positivity
  have : FrostmanDyadic.side m * 2 ^ m = FrostmanDyadic.side n * 2 ^ (n - m) * 2 ^ m := by
    rw [h2, mul_assoc, mul_comm ((2 : ℝ) ^ (n - m)), ← e, h1]
  exact mul_right_cancel₀ hm.ne' this

/-- (F5) Level-`n` tubes in one chart with a common level-`m` ancestor all lie, on `[0,1)²`, in the pin tube of
width `12·2⁻ᵐ` through any point of one of them. -/
theorem oswTube_ancestor_subset {m n : ℕ} (hmn : m ≤ n) {τ τ' : Bool × (ℤ × ℤ)} (hc : τ'.1 = τ.1)
    (hanc : dyadicAncestor m n τ'.2 = dyadicAncestor m n τ.2) {x : PlanePoint} (hx : x ∈ oswTube n τ) :
    oswTube n τ' ∩ oswUnitSq ⊆
      pinLineTube x (chartDir τ.1 (τ.2.1 * FrostmanDyadic.side n)) (12 * FrostmanDyadic.side m) := by
  obtain ⟨c, a, b⟩ := τ
  obtain ⟨c', a', b'⟩ := τ'
  simp only at hc
  subst c'
  rw [os_dyadicAncestor_eq, os_dyadicAncestor_eq, Prod.mk.injEq] at hanc
  set δ := FrostmanDyadic.side n
  set δm := FrostmanDyadic.side m
  have hδ0 : 0 < δ := FrostmanDyadic.side_pos n
  have hK : (0 : ℤ) < 2 ^ (n - m) := by positivity
  have hKδ : (((2 : ℤ) ^ (n - m) : ℤ) : ℝ) * δ = δm := by
    push_cast; rw [mul_comm]; exact (side_eq_side_mul_two_pow hmn).symm
  have hδm : δ ≤ δm := by
    rw [← hKδ]
    have : (1 : ℝ) ≤ (((2 : ℤ) ^ (n - m) : ℤ) : ℝ) := by exact_mod_cast hK
    nlinarith
  have hda : |((a' : ℝ) - a) * δ| < δm := by
    have h := abs_sub_lt_of_ediv_eq hK hanc.1
    have : (|a' - a| : ℝ) < (((2 : ℤ) ^ (n - m) : ℤ) : ℝ) := by exact_mod_cast h
    rw [abs_mul, abs_of_pos hδ0, ← hKδ]
    exact mul_lt_mul_of_pos_right this hδ0
  have hdb : |((b' : ℝ) - b) * δ| < δm := by
    have h := abs_sub_lt_of_ediv_eq hK hanc.2
    have : (|b' - b| : ℝ) < (((2 : ℤ) ^ (n - m) : ℤ) : ℝ) := by exact_mod_cast h
    rw [abs_mul, abs_of_pos hδ0, ← hKδ]
    exact mul_lt_mul_of_pos_right this hδ0
  have hxs : x ∈ chartStrip c (a * δ) (b * δ) (6 * δm) := by
    have : |oswCh1 c x - a * δ * oswCh0 c x - b * δ| < 4 * δ := hx
    show |oswCh1 c x - a * δ * oswCh0 c x - b * δ| < 6 * δm
    linarith
  have hsub := chartStrip_subset_pinLineTube hxs
  rw [show 12 * δm = 2 * (6 * δm) by ring]
  rintro z ⟨hz, hzS⟩
  refine hsub ?_
  obtain ⟨hz0, hz1, -, -⟩ := mem_oswUnitSq_ch hzS c
  have hz' : |oswCh1 c z - a' * δ * oswCh0 c z - b' * δ| < 4 * δ := hz
  show |oswCh1 c z - a * δ * oswCh0 c z - b * δ| < 6 * δm
  have e : oswCh1 c z - a * δ * oswCh0 c z - b * δ = (oswCh1 c z - a' * δ * oswCh0 c z - b' * δ) +
      ((a' - a) * δ) * oswCh0 c z + (b' - b) * δ := by ring
  have hp : |((a' : ℝ) - a) * δ * oswCh0 c z| ≤ |((a' : ℝ) - a) * δ| := by
    rw [abs_mul, abs_of_nonneg hz0]; exact mul_le_of_le_one_right (abs_nonneg _) hz1.le
  rw [e]
  calc _ ≤ |oswCh1 c z - a' * δ * oswCh0 c z - b' * δ| + |((a' : ℝ) - a) * δ * oswCh0 c z| +
        |((b' : ℝ) - b) * δ| := abs_add_three _ _ _
    _ < 6 * δm := by linarith

end Kolmogorov.PointToSet
