/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSProp37Smooth

/-!
# Orponen–Shmerkin, Proposition 3.7: the discretised expansion estimate

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, Proposition 3.7 (text l. 770–776) and the end of its
proof.

`os_prop_37`: given `s, t ∈ (0, 1]` and `σ ∈ [0, min(s + t, 1))` there are `ε > 0` and `δ₀ > 0` such that for
`δ ∈ (0, δ₀]`, `(δ, s, δ^{-ε})`-sets `A₁, A₂ ⊆ δℤ ∩ [−2, 2]`, `(δ, t, δ^{-ε})`-sets `B₁, B₂ ⊆ δℤ ∩ [−2, 2]` and a
`(δ, s + t, δ^{-ε})`-set `P ⊆ δℤ² ∩ [−2, 2]²`, all but `δ^ε |A₁||A₂||B₁||B₂|` quadruples
`(a₁, a₂, b₁, b₂)` satisfy

  `N_δ({(a₁ − a₂) u + (b₁ − b₂) v : (u, v) ∈ X}) ≥ δ^{-σ}`   for every `X ⊆ P` with `|X| ≥ δ^ε |P|`.

This is the paper's estimate (3.8) with the `−` sign and the coordinates of `X` swapped (`(u, v) = (b, a)`);
since `P ↦ {(b, a) : (a, b) ∈ P}` preserves `(δ, s + t, C)`-sets and `A₂ ↦ −A₂` preserves `(δ, s, C)`-sets,
both signs of the paper follow. Sets are finite sets of integers standing for their multiples by `δ`, and
`N_δ` is `deltaCount`, the number of cells `[kδ, (k+1)δ)` met.

The proof is the paper's: suppose the bad set is larger than `δ^ε |A₁||A₂||B₁||B₂|`. Its preimage under the
cell index map has measure `> δ^ε` for the product of the smoothed measures (`smoothMeasure`), which are
`(·, 2δ^{-ε})`-Frostman at every scale. `os_prop_37_measures` with `M = 4δ^{-ε}` gives a point in it whose
continuous form expands by `δ^{2ε - κ}/Φ(M) ≥ δ^{2ε - κ + Lε}/B'`, while the discrete form of its cell index
is within `20δ` of it and expands by less than `δ^{-σ}`. With `κ = σ + (min(s+t,1) − σ)/3` and
`ε(L + 2) = (κ − σ)/2` this is impossible for small `δ`.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal

variable {δ : ℝ}

/-! ### Moving a set by at most `Rδ` -/

/-- **Near sets have comparable `δ`-counts.** If every point of `Y'` is within `Rδ` of `Y`, then
`N_δ(Y') ≤ (2R + 1) N_δ(Y)`. -/
theorem deltaCount_le_of_near (hδ : 0 < δ) {R : ℕ} {Y Y' : Set ℝ} (hY : (deltaCells δ Y).Finite)
    (h : ∀ y' ∈ Y', ∃ y ∈ Y, |y' - y| ≤ R * δ) :
    (deltaCount δ Y' : ℝ) ≤ (2 * R + 1) * deltaCount δ Y := by
  classical
  set T := hY.toFinset
  set B := T.biUnion fun k => Finset.Icc (k - R) (k + R)
  have hsub : deltaCells δ Y' ⊆ (B : Set ℤ) := by
    rintro j ⟨y', hy', rfl⟩
    obtain ⟨y, hy, hyy⟩ := h y' hy'
    have hk : ⌊y / δ⌋ ∈ T := hY.mem_toFinset.2 ⟨y, hy, rfl⟩
    rw [Finset.coe_biUnion]
    refine mem_iUnion₂.2 ⟨_, hk, ?_⟩
    have h2 : |y' / δ - y / δ| ≤ R := by
      rw [← sub_div, abs_div, abs_of_pos hδ, div_le_iff₀ hδ]; exact hyy
    rw [Finset.mem_coe, Finset.mem_Icc]
    have ha1 := Int.floor_le (y / δ)
    have ha2 := Int.lt_floor_add_one (y / δ)
    have hb1 := Int.floor_le (y' / δ)
    have hb2 := Int.lt_floor_add_one (y' / δ)
    rw [abs_le] at h2
    have u1 : ((⌊y / δ⌋ - ⌊y' / δ⌋ : ℤ) : ℝ) < ((R : ℤ) : ℝ) + 1 := by push_cast; linarith
    have u2 : ((⌊y' / δ⌋ - ⌊y / δ⌋ : ℤ) : ℝ) < ((R : ℤ) : ℝ) + 1 := by push_cast; linarith
    have v1 : ⌊y / δ⌋ - ⌊y' / δ⌋ < (R : ℤ) + 1 := by exact_mod_cast u1
    have v2 : ⌊y' / δ⌋ - ⌊y / δ⌋ < (R : ℤ) + 1 := by exact_mod_cast u2
    show _ ≤ ⌊y' / δ⌋ ∧ ⌊y' / δ⌋ ≤ _
    constructor <;> omega
  have hcard : B.card ≤ T.card * (2 * R + 1) := by
    refine Finset.card_biUnion_le_card_mul _ _ _ fun k _ => ?_
    rw [Int.card_Icc]
    have : k + (R : ℤ) + 1 - (k - R) = ((2 * R + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have h1 : deltaCount δ Y' ≤ B.card := by
    rw [deltaCount, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  have hT : deltaCount δ Y = T.card := by rw [deltaCount, Set.ncard_eq_toFinset_card _ hY]
  have : deltaCount δ Y' ≤ deltaCount δ Y * (2 * R + 1) := by rw [hT]; exact h1.trans hcard
  calc (deltaCount δ Y' : ℝ) ≤ ((deltaCount δ Y * (2 * R + 1) : ℕ) : ℝ) := by exact_mod_cast this
    _ = (2 * R + 1) * deltaCount δ Y := by push_cast; ring

theorem abs_mul_sub_mul_le {d D u v e : ℝ} (h1 : |d - D| ≤ 2 * e) (h2 : |u| ≤ 3) (h3 : |D| ≤ 4)
    (h4 : |u - v| ≤ e) : |d * u - D * v| ≤ 10 * e := by
  have he : 0 ≤ e := (abs_nonneg _).trans h4
  calc |d * u - D * v| = |(d - D) * u + D * (u - v)| := by ring_nf
    _ ≤ |d - D| * |u| + |D| * |u - v| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ 2 * e * 3 + 4 * e :=
        add_le_add (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
          (mul_le_mul h3 h4 (abs_nonneg _) (by norm_num))
    _ = 10 * e := by ring

/-! ### `(δ, β, C)`-sets in `δℤ²` -/

/-- `δP ⊆ δℤ²` is a `(δ, β, C)`-set: `|{a ∈ P : |δa − x|_∞ < r}| ≤ C r^β |P|` for `r ∈ [δ, 1]`. -/
def IsDeltaSetZ2 (δ β C : ℝ) (P : Finset (ℤ × ℤ)) : Prop :=
  P.Nonempty ∧ ∀ (x : ℝ × ℝ) (r : ℝ), δ ≤ r → r ≤ 1 →
    ((P.filter fun a => dist (corner2 δ a) x < r).card : ℝ) ≤ C * r ^ β * P.card

theorem dist_corner2_le (hδ : 0 ≤ δ) {a : ℤ × ℤ} {y : ℝ × ℝ} (hy : y ∈ cell2 δ a) :
    dist (corner2 δ a) y ≤ δ := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hy
  rw [Prod.dist_eq]
  refine max_le ?_ ?_ <;> rw [Real.dist_eq, abs_le] <;> simp only [corner2] <;> constructor <;> linarith

/-- **Cell sets of `(δ, β, C)`-sets are volume non-concentrated.** -/
theorem IsDeltaSetZ2.volume_ball_le (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) {β C : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 2)
    (hC : 1 ≤ C) {P : Finset (ℤ × ℤ)} (hP : IsDeltaSetZ2 δ β C P) (x : ℝ × ℝ) {r : ℝ} (hr : δ ≤ r) :
    volume (cellUnion2 δ P ∩ ball x r) ≤ ENNReal.ofReal (4 * C * r ^ β) * volume (cellUnion2 δ P) := by
  classical
  set F := P.filter fun a => dist (corner2 δ a) x < r + δ
  have hsub : cellUnion2 δ P ∩ ball x r ⊆ cellUnion2 δ F := by
    rintro y ⟨hy, hyx⟩
    obtain ⟨a, ha, hya⟩ := mem_cellUnion2.1 hy
    refine mem_cellUnion2.2 ⟨a, Finset.mem_filter.2 ⟨ha, ?_⟩, hya⟩
    have := dist_triangle (corner2 δ a) y x
    have := dist_corner2_le hδ.le hya
    rw [mem_ball] at hyx
    linarith
  have hr0 : 0 < r := hδ.trans_le hr
  have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hcount : (F.card : ℝ) ≤ 4 * C * r ^ β * P.card := by
    rcases le_or_gt (r + δ) 1 with h | h
    · refine (hP.2 x (r + δ) (by linarith) h).trans ?_
      have e1 : (r + δ) ^ β ≤ (2 * r) ^ β := Real.rpow_le_rpow (by linarith) (by linarith) hβ
      have e2 : (2 : ℝ) ^ β ≤ 4 := by
        calc (2 : ℝ) ^ β ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ2
          _ = 4 := by norm_num
      rw [Real.mul_rpow (by norm_num) hr0.le] at e1
      have : 0 ≤ r ^ β := Real.rpow_nonneg hr0.le _
      have e3 : (r + δ) ^ β ≤ 4 * r ^ β := e1.trans (by nlinarith)
      calc C * (r + δ) ^ β * P.card ≤ C * (4 * r ^ β) * P.card := by gcongr
        _ = _ := by ring
    · have hF : (F.card : ℝ) ≤ P.card := by exact_mod_cast Finset.card_filter_le _ _
      have e1 : (1 / 2 : ℝ) ^ β ≤ r ^ β := Real.rpow_le_rpow (by norm_num) (by linarith) hβ
      have e2 : (1 / 2 : ℝ) ^ (2 : ℝ) ≤ (1 / 2) ^ β :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hβ2
      have e3 : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by norm_num
      have : 1 ≤ 4 * C * r ^ β := by nlinarith
      nlinarith
  calc volume (cellUnion2 δ P ∩ ball x r) ≤ volume (cellUnion2 δ F) := measure_mono hsub
    _ = ENNReal.ofReal (δ ^ 2 * F.card) := volume_cellUnion2 hδ F
    _ ≤ ENNReal.ofReal (4 * C * r ^ β * (δ ^ 2 * P.card)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc δ ^ 2 * F.card ≤ δ ^ 2 * (4 * C * r ^ β * P.card) := by gcongr
          _ = _ := by ring
    _ = ENNReal.ofReal (4 * C * r ^ β) * volume (cellUnion2 δ P) := by
        rw [volume_cellUnion2 hδ, ENNReal.ofReal_mul (by positivity)]

/-! ### Cell indices of configurations -/

/-- The cell index `(a₁, a₂, b₁, b₂)` of a pair `x = (a₂, b₂)`, `z = (a₁, b₁)`. -/
noncomputable def os37Idx (δ : ℝ) (p : PlanePoint × PlanePoint) : ℤ × ℤ × ℤ × ℤ :=
  (⌊p.2.ofLp 0 / δ⌋, ⌊p.1.ofLp 0 / δ⌋, ⌊p.2.ofLp 1 / δ⌋, ⌊p.1.ofLp 1 / δ⌋)

/-- The discrete form `(a₁ − a₂)δ · uδ + (b₁ − b₂)δ · vδ` at `q = (a₁, a₂, b₁, b₂)` and `w = (u, v)`. -/
noncomputable def os37Form (δ : ℝ) (q : ℤ × ℤ × ℤ × ℤ) (w : ℤ × ℤ) : ℝ :=
  ((q.1 : ℝ) - q.2.1) * δ * (w.1 * δ) + ((q.2.2.1 : ℝ) - q.2.2.2) * δ * (w.2 * δ)

/-- The square `{w : ⌊w₀/δ⌋ = a, ⌊w₁/δ⌋ = b}`. -/
def planeCell (δ : ℝ) (a b : ℤ) : Set PlanePoint := {w | w.ofLp 0 ∈ lineCell δ a ∧ w.ofLp 1 ∈ lineCell δ b}

theorem measurableSet_planeCell (δ : ℝ) (a b : ℤ) : MeasurableSet (planeCell δ a b) :=
  (measurable_ofLp_zero (measurableSet_lineCell δ a)).inter (measurable_ofLp_one (measurableSet_lineCell δ b))

theorem os37Idx_preimage_singleton (δ : ℝ) (q : ℤ × ℤ × ℤ × ℤ) :
    os37Idx δ ⁻¹' {q} = planeCell δ q.2.1 q.2.2.2 ×ˢ planeCell δ q.1 q.2.2.1 := by
  ext p
  simp only [mem_preimage, mem_singleton_iff, os37Idx, planeCell, lineCell, mem_prod, mem_ofPred_eq,
    Prod.ext_iff]
  tauto

theorem prodPlane_planeCell (μ ν : Measure ℝ) [SFinite ν] (a b : ℤ) :
    prodPlane μ ν (planeCell δ a b) = μ (lineCell δ a) * ν (lineCell δ b) := by
  rw [prodPlane_apply μ ν (measurableSet_planeCell δ a b)]
  have : (fun p : ℝ × ℝ => pt2 p.1 p.2) ⁻¹' planeCell δ a b = lineCell δ a ×ˢ lineCell δ b := by
    ext p; simp only [mem_preimage, planeCell, mem_ofPred_eq, pt2_ofLp_zero, pt2_ofLp_one, mem_prod]
  rw [this, Measure.prod_prod]

theorem measurable_os37Idx (δ : ℝ) : Measurable (os37Idx δ) := by
  have h : ∀ f : PlanePoint × PlanePoint → ℝ, Measurable f → Measurable fun p => ⌊f p / δ⌋ :=
    fun f hf => Int.measurable_floor.comp (hf.div_const δ)
  exact (h _ (measurable_ofLp_zero.comp measurable_snd)).prodMk
    ((h _ (measurable_ofLp_zero.comp measurable_fst)).prodMk
      ((h _ (measurable_ofLp_one.comp measurable_snd)).prodMk (h _ (measurable_ofLp_one.comp measurable_fst))))

/-- **The smoothed product measure of a set of cell indices.** -/
theorem os37_measure_preimage (hδ : 0 < δ) {A₁ A₂ B₁ B₂ : Finset ℤ} (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty)
    (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) {Bad : Finset (ℤ × ℤ × ℤ × ℤ)}
    (hBad : Bad ⊆ A₁ ×ˢ A₂ ×ˢ B₁ ×ˢ B₂) :
    ((prodPlane (smoothMeasure δ A₂) (smoothMeasure δ B₂)).prod
        (prodPlane (smoothMeasure δ A₁) (smoothMeasure δ B₁))) (os37Idx δ ⁻¹' ↑Bad) =
      ENNReal.ofReal (Bad.card / ((A₁.card : ℝ) * A₂.card * B₁.card * B₂.card)) := by
  classical
  have := isProbabilityMeasure_smoothMeasure hδ hA₁
  have := isProbabilityMeasure_smoothMeasure hδ hA₂
  have := isProbabilityMeasure_smoothMeasure hδ hB₁
  have := isProbabilityMeasure_smoothMeasure hδ hB₂
  have hc : ∀ {A : Finset ℤ}, A.Nonempty → (A.card : ℝ≥0∞)⁻¹ = ENNReal.ofReal (A.card : ℝ)⁻¹ := by
    intro A hA
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hA.card_pos), ENNReal.ofReal_natCast]
  have hterm : ∀ q ∈ Bad, ((prodPlane (smoothMeasure δ A₂) (smoothMeasure δ B₂)).prod
      (prodPlane (smoothMeasure δ A₁) (smoothMeasure δ B₁))) (os37Idx δ ⁻¹' {q}) =
      ENNReal.ofReal (1 / ((A₁.card : ℝ) * A₂.card * B₁.card * B₂.card)) := by
    intro q hq
    obtain ⟨h1, h2, h3, h4⟩ : q.1 ∈ A₁ ∧ q.2.1 ∈ A₂ ∧ q.2.2.1 ∈ B₁ ∧ q.2.2.2 ∈ B₂ := by
      have := hBad hq; simp only [Finset.mem_product] at this; exact this
    rw [os37Idx_preimage_singleton, Measure.prod_prod, prodPlane_planeCell, prodPlane_planeCell,
      smoothMeasure_lineCell hδ h1, smoothMeasure_lineCell hδ h2, smoothMeasure_lineCell hδ h3,
      smoothMeasure_lineCell hδ h4, hc hA₁, hc hA₂, hc hB₁, hc hB₂, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [← Finset.set_biUnion_preimage_singleton, measure_biUnion_finset]
  · rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  · intro a _ b _ hab
    exact (Set.disjoint_singleton.2 hab).preimage _
  · intro q _
    rw [os37Idx_preimage_singleton]
    exact (measurableSet_planeCell δ _ _).prod (measurableSet_planeCell δ _ _)

/-- **Perturbation.** The continuous form of a configuration is within `20δ` of the discrete form of its cell
index, so its image has at most `41` times as many `δ`-cells. -/
theorem os37_deltaCount_le (hδ : 0 < δ) (hδ1 : δ ≤ 1) {q : ℤ × ℤ × ℤ × ℤ}
    (hq : |(q.1 : ℝ) * δ| ≤ 2 ∧ |(q.2.1 : ℝ) * δ| ≤ 2 ∧ |(q.2.2.1 : ℝ) * δ| ≤ 2 ∧ |(q.2.2.2 : ℝ) * δ| ≤ 2)
    {p : PlanePoint × PlanePoint} (hp : os37Idx δ p = q) {Q : Finset (ℤ × ℤ)}
    (hQ : ∀ a ∈ Q, |(a.1 : ℝ) * δ| ≤ 2 ∧ |(a.2 : ℝ) * δ| ≤ 2) :
    (deltaCount δ (configForm p '' cellUnion2 δ Q) : ℝ) ≤ 41 * deltaCount δ (os37Form δ q '' ↑Q) := by
  have hfin : (deltaCells δ (os37Form δ q '' ↑Q)).Finite := (Q.finite_toSet.image _).image _
  have := deltaCount_le_of_near (R := 20) (Y' := configForm p '' cellUnion2 δ Q) hδ hfin ?_
  · norm_num at this; exact this
  rintro y' ⟨w, hw, rfl⟩
  obtain ⟨a, ha, hwa⟩ := mem_cellUnion2.1 hw
  refine ⟨os37Form δ q a, ⟨a, ha, rfl⟩, ?_⟩
  have hp' : p ∈ os37Idx δ ⁻¹' {q} := hp
  rw [os37Idx_preimage_singleton] at hp'
  obtain ⟨⟨hx0, hx1⟩, ⟨hz0, hz1⟩⟩ := hp'
  have ex0 := abs_sub_lt_of_mem_lineCell hδ hx0
  have ex1 := abs_sub_lt_of_mem_lineCell hδ hx1
  have ez0 := abs_sub_lt_of_mem_lineCell hδ hz0
  have ez1 := abs_sub_lt_of_mem_lineCell hδ hz1
  obtain ⟨⟨hw1, hw2⟩, ⟨hw3, hw4⟩⟩ := hwa
  obtain ⟨ha1, ha2⟩ := hQ a ha
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hq
  have k1 : |(p.2.ofLp 0 - p.1.ofLp 0) * w.1 - ((q.1 : ℝ) - q.2.1) * δ * (a.1 * δ)| ≤ 10 * δ := by
    refine abs_mul_sub_mul_le ?_ ?_ ?_ ?_
    · rw [abs_lt] at ex0 ez0; rw [abs_le]; constructor <;> nlinarith
    · rw [abs_le] at ha1 ⊢; constructor <;> nlinarith
    · rw [abs_le] at hq1 hq2 ⊢; constructor <;> nlinarith
    · rw [abs_le]; constructor <;> nlinarith
  have k2 : |(p.2.ofLp 1 - p.1.ofLp 1) * w.2 - ((q.2.2.1 : ℝ) - q.2.2.2) * δ * (a.2 * δ)| ≤ 10 * δ := by
    refine abs_mul_sub_mul_le ?_ ?_ ?_ ?_
    · rw [abs_lt] at ex1 ez1; rw [abs_le]; constructor <;> nlinarith
    · rw [abs_le] at ha2 ⊢; constructor <;> nlinarith
    · rw [abs_le] at hq3 hq4 ⊢; constructor <;> nlinarith
    · rw [abs_le]; constructor <;> nlinarith
  simp only [configForm, os37Form]
  calc _ = |((p.2.ofLp 0 - p.1.ofLp 0) * w.1 - ((q.1 : ℝ) - q.2.1) * δ * (a.1 * δ)) +
        ((p.2.ofLp 1 - p.1.ofLp 1) * w.2 - ((q.2.2.1 : ℝ) - q.2.2.2) * δ * (a.2 * δ))| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by push_cast; linarith)

/-! ### Proposition 3.7 -/

/-- **Orponen–Shmerkin, Proposition 3.7.** -/
theorem os_prop_37 {s t σ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) (hσ : 0 ≤ σ)
    (hσst : σ < min (s + t) 1) :
    ∃ ε > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
      ∀ {A₁ A₂ B₁ B₂ : Finset ℤ} {P : Finset (ℤ × ℤ)},
      IsDeltaSetZ δ s (δ ^ (-ε)) A₁ → IsDeltaSetZ δ s (δ ^ (-ε)) A₂ →
      IsDeltaSetZ δ t (δ ^ (-ε)) B₁ → IsDeltaSetZ δ t (δ ^ (-ε)) B₂ → IsDeltaSetZ2 δ (s + t) (δ ^ (-ε)) P →
      (∀ k ∈ A₁, |(k : ℝ) * δ| ≤ 2) → (∀ k ∈ A₂, |(k : ℝ) * δ| ≤ 2) →
      (∀ k ∈ B₁, |(k : ℝ) * δ| ≤ 2) → (∀ k ∈ B₂, |(k : ℝ) * δ| ≤ 2) →
      (∀ a ∈ P, |(a.1 : ℝ) * δ| ≤ 2 ∧ |(a.2 : ℝ) * δ| ≤ 2) →
      ∃ G ⊆ A₁ ×ˢ A₂ ×ˢ B₁ ×ˢ B₂,
        ((((A₁ ×ˢ A₂ ×ˢ B₁ ×ˢ B₂) \ G).card : ℝ) ≤ δ ^ ε * (A₁.card * A₂.card * B₁.card * B₂.card)) ∧
        ∀ q ∈ G, ∀ Q ⊆ P, δ ^ ε * P.card ≤ Q.card → δ ^ (-σ) ≤ deltaCount δ (os37Form δ q '' ↑Q) := by
  set m := min (s + t) 1 with hm
  have hmσ : 0 < m - σ := by linarith
  set κ := σ + (m - σ) / 3 with hκdef
  set σ₀ := σ + 2 * (m - σ) / 3 with hσ₀def
  have hκ : 0 < κ := by linarith
  have hκσ₀ : κ < σ₀ := by linarith
  have hσ₀ : 0 < σ₀ := by linarith
  have hσ₀m : σ₀ < m := by linarith
  obtain ⟨Φ, ⟨B, L, hL, hΦ⟩, hcore⟩ := os_prop_37_measures hs hs1 ht ht1 hσ₀ hσ₀m hκ hκσ₀
  have hB := PolyBd.B_nonneg hΦ
  set c := (κ - σ) / 2 with hcdef
  have hc : 0 < c := by linarith
  have hc2 : 2 * c = κ - σ := by rw [hcdef]; ring
  have hL2 : 0 < L + 2 := by linarith
  set ε := c / (L + 2) with hεdef
  have hε : 0 < ε := div_pos hc hL2
  have hεL : ε * (L + 2) = c := by rw [hεdef]; field_simp
  set K := 41 * B * 4 ^ L + 1 with hKdef
  have hK : 0 < K := by
    have : 0 ≤ 41 * B * 4 ^ L := mul_nonneg (mul_nonneg (by norm_num) hB) (Real.rpow_nonneg (by norm_num) _)
    linarith
  refine ⟨ε, hε, min (1 / 2) (K ^ (-1 / c)), lt_min (by norm_num) (Real.rpow_pos_of_pos hK _), ?_⟩
  intro δ hδ hδ0 A₁ A₂ B₁ B₂ P hA₁ hA₂ hB₁ hB₂ hP hA₁b hA₂b hB₁b hB₂b hPb
  classical
  have hδ12 : δ ≤ 1 / 2 := hδ0.trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := by linarith
  have hC : 1 ≤ δ ^ (-ε) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  set S := A₁ ×ˢ A₂ ×ˢ B₁ ×ˢ B₂ with hS
  refine ⟨S.filter fun q => ∀ Q ⊆ P, δ ^ ε * P.card ≤ Q.card → δ ^ (-σ) ≤ deltaCount δ (os37Form δ q '' ↑Q),
    Finset.filter_subset _ _, ?_, fun q hq => (Finset.mem_filter.1 hq).2⟩
  rw [← Finset.filter_not]
  set Bad := S.filter fun q =>
    ¬ ∀ Q ⊆ P, δ ^ ε * P.card ≤ Q.card → δ ^ (-σ) ≤ deltaCount δ (os37Form δ q '' ↑Q) with hBad
  by_contra hbad
  push Not at hbad
  have := isProbabilityMeasure_smoothMeasure hδ hA₁.1
  have := isProbabilityMeasure_smoothMeasure hδ hA₂.1
  have := isProbabilityMeasure_smoothMeasure hδ hB₁.1
  have := isProbabilityMeasure_smoothMeasure hδ hB₂.1
  set M := 4 * δ ^ (-ε) with hMdef
  have hM : 1 ≤ M := by linarith
  obtain ⟨hΦpos, hcoreM⟩ := hcore M hM
  have hFr : ∀ {u : ℝ} {A : Finset ℤ}, 0 < u → u ≤ 1 → IsDeltaSetZ δ u (δ ^ (-ε)) A →
      ∀ x r : ℝ, 0 < r → smoothMeasure δ A (ball x r) ≤ ENNReal.ofReal (M * r ^ u) := by
    intro u A hu hu1 hA x r hr
    refine (smoothMeasure_ball_le hδ hδ1 hu hu1 hC hA x r hr).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ r ^ u := Real.rpow_nonneg hr.le _
    rw [hMdef]; nlinarith
  have c₁ : (0 : ℝ) < A₁.card := by exact_mod_cast hA₁.1.card_pos
  have c₂ : (0 : ℝ) < A₂.card := by exact_mod_cast hA₂.1.card_pos
  have c₃ : (0 : ℝ) < B₁.card := by exact_mod_cast hB₁.1.card_pos
  have c₄ : (0 : ℝ) < B₂.card := by exact_mod_cast hB₂.1.card_pos
  have hcard : 0 < (A₁.card : ℝ) * A₂.card * B₁.card * B₂.card :=
    mul_pos (mul_pos (mul_pos c₁ c₂) c₃) c₄
  have hΩ : ENNReal.ofReal (1 / M) ≤ ((prodPlane (smoothMeasure δ A₂) (smoothMeasure δ B₂)).prod
      (prodPlane (smoothMeasure δ A₁) (smoothMeasure δ B₁))) (os37Idx δ ⁻¹' ↑Bad) := by
    rw [os37_measure_preimage hδ hA₁.1 hA₂.1 hB₁.1 hB₂.1 (Finset.filter_subset _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_div_iff₀ (by linarith) hcard]
    have h1 : δ ^ ε * δ ^ (-ε) = 1 := by rw [← Real.rpow_add hδ]; simp
    have h0 : (0 : ℝ) ≤ Bad.card := Nat.cast_nonneg _
    calc 1 * ((A₁.card : ℝ) * A₂.card * B₁.card * B₂.card)
        = δ ^ (-ε) * (δ ^ ε * (A₁.card * A₂.card * B₁.card * B₂.card)) := by rw [← h1]; ring
      _ ≤ δ ^ (-ε) * Bad.card := by gcongr
      _ ≤ Bad.card * M := by rw [hMdef]; nlinarith
  obtain ⟨p, hpE, hp⟩ := hcoreM hδ (smoothMeasure δ A₁) (smoothMeasure δ A₂) (smoothMeasure δ B₁)
    (smoothMeasure δ B₂) (smoothMeasure_compl_null hδ hδ1 hA₁b) (smoothMeasure_compl_null hδ hδ1 hA₂b)
    (smoothMeasure_compl_null hδ hδ1 hB₁b) (smoothMeasure_compl_null hδ hδ1 hB₂b)
    (hFr hs hs1 hA₁) (hFr hs hs1 hA₂) (hFr ht ht1 hB₁) (hFr ht ht1 hB₂) hP.1
    (fun x _ r hr => hP.volume_ball_le hδ hδ12 (by linarith) (by linarith) hC x hr)
    (measurable_os37Idx δ Bad.finite_toSet.measurableSet) hΩ
  have hqBad : os37Idx δ p ∈ Bad := hpE
  obtain ⟨hqS, hqbad⟩ := Finset.mem_filter.1 hqBad
  push Not at hqbad
  obtain ⟨Q, hQP, hQcard, hQlt⟩ := hqbad
  have hPpos : (0 : ℝ) < P.card := by exact_mod_cast hP.1.card_pos
  have hQne : Q.Nonempty := by
    have : (0 : ℝ) < Q.card := lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hδ _) hPpos) hQcard
    exact Finset.card_pos.1 (by exact_mod_cast this)
  have h1 := hp Q hQP hQne (δ ^ ε) (Real.rpow_pos_of_pos hδ _) hQcard
  have hqb : |((os37Idx δ p).1 : ℝ) * δ| ≤ 2 ∧ |((os37Idx δ p).2.1 : ℝ) * δ| ≤ 2 ∧
      |((os37Idx δ p).2.2.1 : ℝ) * δ| ≤ 2 ∧ |((os37Idx δ p).2.2.2 : ℝ) * δ| ≤ 2 := by
    simp only [hS, Finset.mem_product] at hqS
    exact ⟨hA₁b _ hqS.1, hA₂b _ hqS.2.1, hB₁b _ hqS.2.2.1, hB₂b _ hqS.2.2.2⟩
  have h2 := os37_deltaCount_le hδ hδ1 hqb rfl fun a ha => hPb a (hQP ha)
  have hΦM : Φ M ≤ B * M ^ L := (hΦ M hM).2
  have hlt : (δ ^ ε) ^ 2 * δ ^ (-κ) < 41 * (B * M ^ L) * δ ^ (-σ) := by
    have : (δ ^ ε) ^ 2 * δ ^ (-κ) / Φ M < 41 * δ ^ (-σ) := by linarith
    rw [div_lt_iff₀ hΦpos] at this
    calc _ < 41 * δ ^ (-σ) * Φ M := this
      _ ≤ 41 * δ ^ (-σ) * (B * M ^ L) := by gcongr
      _ = _ := by ring
  have hML : M ^ L = 4 ^ L * δ ^ (-ε * L) := by
    rw [hMdef, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le]
  have e1 : (δ ^ ε) ^ 2 * δ ^ (-κ) * (δ ^ (ε * L) * δ ^ σ) = δ ^ (-c) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le, ← Real.rpow_add hδ, ← Real.rpow_add hδ,
      ← Real.rpow_add hδ]
    congr 1
    push_cast
    linear_combination hεL + hc2
  have e2 : 41 * (B * M ^ L) * δ ^ (-σ) * (δ ^ (ε * L) * δ ^ σ) = 41 * B * 4 ^ L := by
    have f1 : δ ^ (-ε * L) * δ ^ (ε * L) = 1 := by rw [← Real.rpow_add hδ]; simp
    have f2 : δ ^ (-σ) * δ ^ σ = 1 := by rw [← Real.rpow_add hδ]; simp
    rw [hML]
    calc 41 * (B * (4 ^ L * δ ^ (-ε * L))) * δ ^ (-σ) * (δ ^ (ε * L) * δ ^ σ)
        = 41 * B * 4 ^ L * (δ ^ (-ε * L) * δ ^ (ε * L)) * (δ ^ (-σ) * δ ^ σ) := by ring
      _ = _ := by rw [f1, f2]; ring
  have hpos : 0 < δ ^ (ε * L) * δ ^ σ := by positivity
  have hlt' : δ ^ (-c) < K := by
    have := mul_lt_mul_of_pos_right hlt hpos
    rw [e1, e2] at this; linarith
  have hδK : δ ≤ K ^ (-1 / c) := hδ0.trans (min_le_right _ _)
  have hge : K ≤ δ ^ (-c) := by
    have h3 : δ ^ c ≤ (K ^ (-1 / c)) ^ c := Real.rpow_le_rpow hδ.le hδK hc.le
    rw [← Real.rpow_mul hK.le, show -1 / c * c = -1 by field_simp, Real.rpow_neg_one] at h3
    rw [Real.rpow_neg hδ.le]
    calc K = (K⁻¹)⁻¹ := (inv_inv K).symm
      _ ≤ (δ ^ c)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hδ _) h3
  linarith

end Kolmogorov.PointToSet
