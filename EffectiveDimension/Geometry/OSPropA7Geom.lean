/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSPropA7Combin
import EffectiveDimension.Geometry.RobustProjectionTheorem13

/-!
# Orponen–Shmerkin, Proposition A.7: the projections of the rows

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, proof of Proposition A.7, (A.37)–(A.38). A tube
`(a, b)` (the line `X = aδ Y + bδ`) is placed as the cell with index `(b, a)` at scale `δ' = δ/8`, so that
`π_t(u, v) = u + t v` (`bourgainProj`) evaluated on it is `≈ (b + a t) δ'`. For `t ∈ [yδ, yδ + δ)` and a tube
near-incident to `(x, y)` this is within `(c₀ + 4) δ'` of `x δ'`, so the projection of a row is covered by
`|X_y|` intervals of length `2(c₀ + 4)δ'` ((A.38)).
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset MeasureTheory Set

/-- Nonconcentration is invariant under swapping the coordinates. -/
theorem IsDyadicNonconcentrated.swap {n : ℕ} {s C : ℝ} {E : Finset (ℤ × ℤ)}
    (hE : IsDyadicNonconcentrated n s C E) : IsDyadicNonconcentrated n s C (E.image Prod.swap) := by
  classical
  obtain ⟨hne, hs, hC, hd⟩ := hE
  refine ⟨hne.image _, hs, hC, fun m hm Q => ?_⟩
  have e : dyadicDescendants m n (E.image Prod.swap) Q =
      (dyadicDescendants m n E Q.swap).image Prod.swap := by
    unfold dyadicDescendants
    rw [Finset.filter_image]
    congr 1
    refine Finset.filter_congr fun q _ => ?_
    simp only [os_dyadicAncestor_eq, Prod.swap, Prod.ext_iff]
    tauto
  rw [e, Finset.card_image_of_injective _ Prod.swap_injective,
    Finset.card_image_of_injective _ Prod.swap_injective]
  exact hd m hm Q.swap

/-- **(A.38)**: the projection of cells near-incident to points of `X` is covered by intervals. -/
theorem projVol_le_of_near {δ' w t : ℝ} (hw : 0 ≤ w) (G : Finset (ℤ × ℤ)) (X : Finset ℤ)
    (h : ∀ p ∈ cellUnion2 δ' G, ∃ x ∈ X, |bourgainProj t p - x * δ'| ≤ w) :
    projVol δ' G t ≤ X.card * (2 * w) := by
  classical
  have hsub : bourgainProj t '' cellUnion2 δ' G ⊆ ⋃ x ∈ X, Icc ((x : ℝ) * δ' - w) (x * δ' + w) := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨x, hx, hpx⟩ := h p hp
    rw [abs_le] at hpx
    exact mem_iUnion₂.mpr ⟨x, hx, mem_Icc.mpr ⟨by linarith, by linarith⟩⟩
  have hvol : volume (bourgainProj t '' cellUnion2 δ' G) ≤ ENNReal.ofReal (X.card * (2 * w)) := by
    calc volume (bourgainProj t '' cellUnion2 δ' G)
        ≤ volume (⋃ x ∈ X, Icc ((x : ℝ) * δ' - w) (x * δ' + w)) := measure_mono hsub
      _ ≤ ∑ x ∈ X, volume (Icc ((x : ℝ) * δ' - w) (x * δ' + w)) := measure_biUnion_finset_le _ _
      _ = ∑ _x ∈ X, ENNReal.ofReal (2 * w) := by
          refine sum_congr rfl fun x _ => ?_
          rw [Real.volume_Icc]; congr 1; ring
      _ = ENNReal.ofReal (X.card * (2 * w)) := by
          rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  unfold projVol
  calc (volume (bourgainProj t '' cellUnion2 δ' G)).toReal
      ≤ (ENNReal.ofReal (X.card * (2 * w))).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
    _ = X.card * (2 * w) := ENNReal.toReal_ofReal (by positivity)

/-- **(A.37)** in cell form: a tube `(a, b)` near-incident to `(x, y)`, placed as the cell `(b, a)` at
scale `δ' = δ/8`, projects within `(c₀ + 4)δ'` of `xδ'` for every `t ∈ [yδ, yδ + δ)`. -/
theorem bourgainProj_near {k : ℕ} {a b x y c₀ : ℤ} (hy0 : 0 ≤ y) (hy1 : y < 2 ^ k)
    (ha : |a| ≤ 2 ^ k) (hinc : |a * y + b * 2 ^ k - x * 2 ^ k| ≤ c₀ * 2 ^ k) {t : ℝ}
    (ht1 : (y : ℝ) * FrostmanDyadic.side k ≤ t) (ht2 : t < y * FrostmanDyadic.side k + FrostmanDyadic.side k)
    {p : ℝ × ℝ} (hp : p ∈ cell2 (FrostmanDyadic.side k / 8) (b, a)) :
    |bourgainProj t p - x * (FrostmanDyadic.side k / 8)| ≤ (c₀ + 4) * (FrostmanDyadic.side k / 8) := by
  set δ := FrostmanDyadic.side k with hδ
  have hδ0 : 0 < δ := FrostmanDyadic.side_pos k
  have hδk : δ * (2 : ℝ) ^ k = 1 := by
    rw [hδ, FrostmanDyadic.side, ← mul_pow]; norm_num
  obtain ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩ := hp
  simp only at hu1 hu2 hv1 hv2
  -- real forms of the hypotheses
  have hinc' : |(a : ℝ) * y * δ + b - x| ≤ c₀ := by
    have h1 : |((a * y + b * 2 ^ k - x * 2 ^ k : ℤ) : ℝ)| ≤ ((c₀ * 2 ^ k : ℤ) : ℝ) := by
      exact_mod_cast hinc
    push_cast at h1
    have e : (a : ℝ) * y * δ + b - x = ((a : ℝ) * y + b * 2 ^ k - x * 2 ^ k) * δ := by
      have : (b : ℝ) = b * 2 ^ k * δ := by rw [mul_assoc, mul_comm ((2 : ℝ) ^ k), hδk, mul_one]
      have : (x : ℝ) = x * 2 ^ k * δ := by rw [mul_assoc, mul_comm ((2 : ℝ) ^ k), hδk, mul_one]
      linear_combination (b : ℝ) * hδk.symm - (x : ℝ) * hδk.symm + (0 : ℝ) * this
    rw [e, abs_mul, abs_of_pos hδ0]
    have h2 : |(a : ℝ) * y + b * 2 ^ k - x * 2 ^ k| * δ ≤ c₀ * 2 ^ k * δ :=
      mul_le_mul_of_nonneg_right h1 hδ0.le
    rwa [mul_assoc, mul_comm ((2 : ℝ) ^ k), hδk, mul_one] at h2
  have ha' : |(a : ℝ)| * δ ≤ 1 := by
    have : |(a : ℝ)| ≤ 2 ^ k := by exact_mod_cast ha
    calc |(a : ℝ)| * δ ≤ 2 ^ k * δ := mul_le_mul_of_nonneg_right this hδ0.le
      _ = 1 := by rw [mul_comm]; exact hδk
  have hy' : (y : ℝ) * δ < 1 := by
    have : (y : ℝ) < 2 ^ k := by exact_mod_cast hy1
    calc (y : ℝ) * δ < 2 ^ k * δ := mul_lt_mul_of_pos_right this hδ0
      _ = 1 := by rw [mul_comm]; exact hδk
  have hy0' : (0 : ℝ) ≤ y := by exact_mod_cast hy0
  have ht0 : 0 ≤ t := le_trans (by positivity) ht1
  have hδ1 : δ ≤ 1 := by
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have ht2' : t ≤ 2 := by linarith
  -- `t = yδ + θδ` with `0 ≤ θ < 1`
  set θ := t - y * δ with hθ
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ ≤ δ := by linarith
  set δ' := δ / 8 with hδ'
  have hδ'0 : 0 < δ' := by positivity
  set u := p.1; set v := p.2
  -- decomposition
  have e : bourgainProj t p - x * δ' = (u - b * δ') + δ' * ((a : ℝ) * y * δ + b - x) +
      θ * a * δ' + t * (v - a * δ') := by
    simp only [bourgainProj]; rw [hθ]; ring
  rw [e]
  have h1 : |u - b * δ'| ≤ δ' := by rw [abs_le]; constructor <;> nlinarith
  have h2 : |δ' * ((a : ℝ) * y * δ + b - x)| ≤ c₀ * δ' := by
    rw [abs_mul, abs_of_pos hδ'0, mul_comm]; exact mul_le_mul_of_nonneg_right hinc' hδ'0.le
  have h3 : |θ * a * δ'| ≤ δ' := by
    rw [abs_mul, abs_mul, abs_of_nonneg hθ0, abs_of_pos hδ'0]
    have : θ * |(a : ℝ)| ≤ 1 := by
      calc θ * |(a : ℝ)| ≤ δ * |(a : ℝ)| := mul_le_mul_of_nonneg_right hθ1 (abs_nonneg _)
        _ ≤ 1 := by rw [mul_comm]; exact ha'
    nlinarith
  have h4 : |t * (v - a * δ')| ≤ 2 * δ' := by
    rw [abs_mul, abs_of_nonneg ht0]
    have : |v - a * δ'| ≤ δ' := by rw [abs_le]; constructor <;> nlinarith
    nlinarith [abs_nonneg (v - a * δ')]
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

end

end Kolmogorov.PointToSet
