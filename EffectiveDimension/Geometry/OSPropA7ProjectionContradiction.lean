/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSPropA7Geom
import EffectiveDimension.Geometry.OSCellFrostman

/-!
# Orponen–Shmerkin, Proposition A.7: the contradiction with the projection theorem

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, proof of Proposition A.7, last paragraph (text
l. 2930–2947). After the refinement, the tubes `E` (a `(δ, 2s)`-set of size `≤ δ^{-2s-η}`) and the parameters
`Y'` (a `(δ, τ)`-set) are such that for every `y ∈ Y'` a large part `H ⊆ E` projects, under `π_t` for every
`t ∈ [yδ, yδ + δ)`, into `|X_y| ≲ δ^{-s}` intervals of length `≈ δ`. With `E` placed as cells at scale
`δ' = δ/8` and `ν` the normalised Lebesgue measure on the intervals of `Y'`, all of `ν` lies in the bad set
of `robust_projection` (He's refinement of Bourgain's projection theorem), which has measure `≤ δ'^ε < 1`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset MeasureTheory Set Metric

/-- The arithmetic of (A.38) against the threshold of `robust_projection`. -/
theorem A7_threshold_ineq {X N c δ' B E H C₁ σ : ℝ} (hX0 : 0 ≤ X) (hσ : 0 < σ)
    (hXσ : X * σ ≤ N) (hH1 : 1 ≤ C₁ * σ ^ 2 * H) (hH0 : 0 ≤ H) (hHE : H ≤ E)
    (hK : 4 * N ^ 2 * c ^ 2 * C₁ ≤ B ^ 2) : (X * (2 * (c * δ'))) ^ 2 ≤ B ^ 2 * (δ' ^ 2 * E) := by
  have hC₁ : 0 ≤ C₁ := by
    by_contra h; push Not at h
    have : C₁ * σ ^ 2 * H ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h.le (by positivity)) hH0
    linarith
  have hXσ0 : 0 ≤ X * σ := by positivity
  have hsq : (X * σ) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hXσ0 hXσ 2
  have hE1 : 1 ≤ C₁ * σ ^ 2 * E := hH1.trans (mul_le_mul_of_nonneg_left hHE (by positivity))
  have hq : 0 ≤ 4 * c ^ 2 * δ' ^ 2 := by positivity
  have lhs : (X * (2 * (c * δ'))) ^ 2 * σ ^ 2 ≤ N ^ 2 * (4 * c ^ 2 * δ' ^ 2) := by
    have e : (X * (2 * (c * δ'))) ^ 2 * σ ^ 2 = (X * σ) ^ 2 * (4 * c ^ 2 * δ' ^ 2) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hsq hq
  have rhs : N ^ 2 * (4 * c ^ 2 * δ' ^ 2) ≤ B ^ 2 * (δ' ^ 2 * E) * σ ^ 2 := by
    have h0 : 0 ≤ N ^ 2 * (4 * c ^ 2 * δ' ^ 2) := by positivity
    calc N ^ 2 * (4 * c ^ 2 * δ' ^ 2) ≤ N ^ 2 * (4 * c ^ 2 * δ' ^ 2) * (C₁ * σ ^ 2 * E) :=
          le_mul_of_one_le_right h0 hE1
      _ = (4 * N ^ 2 * c ^ 2 * C₁) * (δ' ^ 2 * σ ^ 2 * E) := by ring
      _ ≤ B ^ 2 * (δ' ^ 2 * σ ^ 2 * E) := by
          refine mul_le_mul_of_nonneg_right hK ?_
          have : 0 ≤ E := hH0.trans hHE
          positivity
      _ = B ^ 2 * (δ' ^ 2 * E) * σ ^ 2 := by ring
  exact le_of_mul_le_mul_right (lhs.trans rhs) (by positivity)

/-- **The last step of Proposition A.7.** The hypothesis `hR` is the conclusion of `robust_projection`
with `κ = τ`, `β = 2s`, `a = 1 - s`; the constants are the ones produced by the refinement. -/
theorem os_prop_A7_projectionContradiction {s τ ε ηR δ₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hε : 0 < ε) (hεη : ε ≤ ηR)
    (hR : ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (E : Finset (ℤ × ℤ)) (ν : Measure ℝ) [IsProbabilityMeasure ν],
        (∀ z ∈ cellUnion2 δ E, |z.1| ≤ 1 ∧ |z.2| ≤ 1) → δ ^ 2 * E.card ≤ δ ^ (1 - s) →
        (∀ x ∈ cellUnion2 δ E, ∀ r : ℝ, δ ≤ r → volume (cellUnion2 δ E ∩ ball x r) ≤
          ENNReal.ofReal (δ ^ (-ε) * r ^ (2 * s)) * volume (cellUnion2 δ E)) →
        ν (Icc (-1) 1)ᶜ = 0 →
        (∀ x r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (δ ^ (-ε) * r ^ τ)) →
        ν (robustBad δ E (δ ^ ε) (δ ^ (-ηR) * Real.sqrt (δ ^ 2 * E.card))) ≤
          ENNReal.ofReal (δ ^ ε))
    {k : ℕ} (hk : FrostmanDyadic.side k < δ₀) {c₀ : ℕ} {η N CE CY C₁ C₃ : ℝ}
    (hηs : η ≤ 1 - s) (E : Finset (ℤ × ℤ)) (Y' : Finset ℤ) (hY'ne : Y'.Nonempty)
    (hY'01 : ∀ y ∈ Y', 0 ≤ y ∧ y < 2 ^ k)
    (hY' : IsDyadicNonconcentrated k τ CY (Y'.image fun y => (y, (0 : ℤ)))) (hCY : 1 ≤ CY)
    (hE : IsDyadicNonconcentrated k (2 * s) CE E) (hCE : 1 ≤ CE)
    (hEbox : ∀ T ∈ E, |T.1| ≤ 2 ^ k ∧ |T.2| ≤ 6 * 2 ^ k)
    (hEcard : (E.card : ℝ) ≤ FrostmanDyadic.side k ^ (-(2 * s + η)))
    (hrow : ∀ y ∈ Y', ∃ H ⊆ E, 1 ≤ C₁ * FrostmanDyadic.side k ^ (2 * s) * H.card ∧
      (E.card : ℝ) ≤ C₃ * H.card ∧ ∃ Xy : Finset ℤ, (Xy.card : ℝ) * FrostmanDyadic.side k ^ s ≤ N ∧
        ∀ T ∈ H, ∃ x ∈ Xy, |T.1 * y + T.2 * 2 ^ k - x * 2 ^ k| ≤ (c₀ : ℤ) * 2 ^ k)
    (h1 : 9216 * CE ≤ (FrostmanDyadic.side k / 8) ^ (-ε))
    (h2 : 12 * CY ≤ (FrostmanDyadic.side k / 8) ^ (-ε))
    (h3 : C₃ * (FrostmanDyadic.side k / 8) ^ ε < 1)
    (h4 : 4 * N ^ 2 * (c₀ + 4) ^ 2 * C₁ ≤ (FrostmanDyadic.side k / 8) ^ (-ε)) : False := by
  classical
  set δ := FrostmanDyadic.side k with hδdef
  have hδ0 : 0 < δ := FrostmanDyadic.side_pos k
  have hδP : δ * (2 : ℝ) ^ k = 1 := side_mul_two_pow k
  have hP1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hδ1 : δ ≤ 1 := by nlinarith
  set δ' := δ / 8 with hδ'def
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' < 1 := by rw [hδ'def]; linarith
  have hδ'P : δ' * (2 : ℝ) ^ k = 1 / 8 := by rw [hδ'def, div_mul_eq_mul_div, hδP]
  set E' := E.image Prod.swap with hE'
  have hE'card : E'.card = E.card := Finset.card_image_of_injective _ Prod.swap_injective
  have : IsProbabilityMeasure (gridMeasure δ Y') := gridMeasure_isProb hδ0 hY'ne
  -- (i) the cells lie in `[-1, 1]²`
  have hbox : ∀ z ∈ cellUnion2 δ' E', |z.1| ≤ 1 ∧ |z.2| ≤ 1 := by
    intro z hz
    obtain ⟨q, hq, hzq⟩ := mem_cellUnion2.mp hz
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hq
    obtain ⟨ha, hb⟩ := hEbox T hT
    have ha' : |(T.1 : ℝ)| ≤ 2 ^ k := by exact_mod_cast ha
    have hb' : |(T.2 : ℝ)| ≤ 6 * 2 ^ k := by exact_mod_cast hb
    rw [abs_le] at ha' hb'
    obtain ⟨⟨z1a, z1b⟩, ⟨z2a, z2b⟩⟩ := hzq
    simp only [Prod.fst_swap, Prod.snd_swap] at z1a z1b z2a z2b
    have e1 : (T.2 : ℝ) * δ' ≥ -(6 * 2 ^ k) * δ' := mul_le_mul_of_nonneg_right hb'.1 hδ'0.le
    have e2 : (T.2 : ℝ) * δ' ≤ (6 * 2 ^ k) * δ' := mul_le_mul_of_nonneg_right hb'.2 hδ'0.le
    have e3 : (T.1 : ℝ) * δ' ≥ -(2 ^ k) * δ' := mul_le_mul_of_nonneg_right ha'.1 hδ'0.le
    have e4 : (T.1 : ℝ) * δ' ≤ (2 ^ k) * δ' := mul_le_mul_of_nonneg_right ha'.2 hδ'0.le
    constructor <;> rw [abs_le] <;> constructor <;> nlinarith
  -- (ii) the size condition `δ'²|E'| ≤ δ'^{1-s}`
  have hvol : δ' ^ 2 * (E'.card : ℝ) ≤ δ' ^ (1 - s) := by
    rw [hE'card]
    have e : δ ^ 2 * δ ^ (-(2 * s + η)) = δ ^ (1 - s) * δ ^ (1 - s - η) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hδ0, ← Real.rpow_add hδ0]; congr 1; push_cast; ring
    have hsmall : δ ^ (1 - s - η) ≤ 1 := Real.rpow_le_one hδ0.le hδ1 (by linarith)
    have h8 : (8 : ℝ) ^ (1 - s) ≤ 8 := by
      calc (8 : ℝ) ^ (1 - s) ≤ 8 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 8 := Real.rpow_one 8
    have h8pos : 0 < (8 : ℝ) ^ (1 - s) := by positivity
    have hpow : 0 ≤ δ ^ (1 - s) := by positivity
    rw [hδ'def, Real.div_rpow hδ0.le (by norm_num)]
    calc (δ / 8) ^ 2 * (E.card : ℝ) ≤ (δ / 8) ^ 2 * δ ^ (-(2 * s + η)) :=
          mul_le_mul_of_nonneg_left hEcard (by positivity)
      _ = δ ^ (1 - s) * δ ^ (1 - s - η) / 64 := by rw [div_pow, div_mul_eq_mul_div, e]; norm_num
      _ ≤ δ ^ (1 - s) / 8 := by nlinarith
      _ ≤ δ ^ (1 - s) / 8 ^ (1 - s) := div_le_div_of_nonneg_left hpow h8pos h8
  -- (iii) the cell Frostman bound
  have hfrost : ∀ x ∈ cellUnion2 δ' E', ∀ r : ℝ, δ' ≤ r → volume (cellUnion2 δ' E' ∩ ball x r) ≤
      ENNReal.ofReal (δ' ^ (-ε) * r ^ (2 * s)) * volume (cellUnion2 δ' E') := by
    intro x _ r hr
    refine (cell_ball_frostman (by linarith) (by linarith) hCE hE.swap hδ'0 x hr).trans ?_
    gcongr ENNReal.ofReal ?_ * _
    have hr0 : 0 < r := hδ'0.trans_le hr
    have e : r / (δ' * 2 ^ k) = 8 * r := by rw [hδ'P]; field_simp
    rw [e, Real.mul_rpow (by norm_num) hr0.le]
    have h64 : (8 : ℝ) ^ (2 * s) ≤ 64 := by
      calc (8 : ℝ) ^ (2 * s) ≤ 8 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 64 := by norm_num
    have hrs : 0 ≤ r ^ (2 * s) := by positivity
    calc 144 * CE * ((8 : ℝ) ^ (2 * s) * r ^ (2 * s)) ≤ 144 * CE * (64 * r ^ (2 * s)) := by gcongr
      _ = 9216 * CE * r ^ (2 * s) := by ring
      _ ≤ δ' ^ (-ε) * r ^ (2 * s) := mul_le_mul_of_nonneg_right h1 hrs
  -- (iv) the measure
  have hνI : gridMeasure δ Y' (Icc (-1) 1)ᶜ = 0 := gridMeasure_compl hY'01
  have hν : ∀ x r : ℝ, 0 < r → gridMeasure δ Y' (ball x r) ≤ ENNReal.ofReal (δ' ^ (-ε) * r ^ τ) := by
    intro x r hr
    refine (gridMeasure_frostman hτ0 hτ1 hCY hY' x hr).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ r ^ τ := by positivity
    exact mul_le_mul_of_nonneg_right h2 this
  have key := hR δ' hδ'0 ((div_lt_self hδ0 (by norm_num)).trans hk) E' (gridMeasure δ Y') hbox hvol
    hfrost hνI hν
  -- (v) every parameter of `Y'` is bad
  have hsub : gridIntervals δ Y' ⊆
      robustBad δ' E' (δ' ^ ε) (δ' ^ (-ηR) * Real.sqrt (δ' ^ 2 * E'.card)) := by
    intro t ht
    obtain ⟨y, hy, ht⟩ := mem_iUnion₂.mp ht
    obtain ⟨ht1, ht2⟩ := ht
    obtain ⟨H, hHE, hH1, hEH, Xy, hXy, hnear⟩ := hrow y hy
    have hHcard : ((H.image Prod.swap).card : ℝ) = H.card := by
      rw [Finset.card_image_of_injective _ Prod.swap_injective]
    have hσ0 : 0 < δ ^ s := Real.rpow_pos_of_pos hδ0 s
    have h2s : δ ^ (2 * s) = (δ ^ s) ^ 2 := rpow_two_mul_eq hδ0.le s
    rw [h2s] at hH1
    have hHpos : (0 : ℝ) < H.card := by
      rcases (Nat.cast_nonneg H.card : (0 : ℝ) ≤ H.card).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at hH1; linarith
    have hC₁ : 0 < C₁ := by
      by_contra hc; push Not at hc
      have : C₁ * (δ ^ s) ^ 2 * H.card ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc (by positivity)) hHpos.le
      linarith
    refine ⟨H.image Prod.swap, image_subset_image hHE, ?_, ?_⟩
    · rw [hHcard, hE'card]
      have hθ : 0 < δ' ^ ε := Real.rpow_pos_of_pos hδ'0 ε
      calc δ' ^ ε * (E.card : ℝ) ≤ δ' ^ ε * (C₃ * H.card) := mul_le_mul_of_nonneg_left hEH hθ.le
        _ = (C₃ * δ' ^ ε) * H.card := by ring
        _ < 1 * H.card := mul_lt_mul_of_pos_right h3 hHpos
        _ = H.card := one_mul _
    · have hw : 0 ≤ ((c₀ : ℝ) + 4) * δ' := by positivity
      refine (projVol_le_of_near hw _ Xy fun p hp => ?_).trans ?_
      · obtain ⟨q, hq, hpq⟩ := mem_cellUnion2.mp hp
        obtain ⟨T, hT, rfl⟩ := mem_image.mp hq
        obtain ⟨x, hx, hinc⟩ := hnear T hT
        refine ⟨x, hx, ?_⟩
        have := bourgainProj_near (hY'01 y hy).1 (hY'01 y hy).2 (hEbox T (hHE hT)).1 hinc ht1 ht2
          (p := p) hpq
        simpa using this
      · -- `|X_y| · 2(c₀+4)δ' ≤ δ'^{-ηR} √(δ'² |E'|)`
        rw [hE'card]
        have hB : 0 ≤ δ' ^ (-ηR) := by positivity
        rw [show δ' ^ (-ηR) * Real.sqrt (δ' ^ 2 * E.card) =
            Real.sqrt ((δ' ^ (-ηR)) ^ 2 * (δ' ^ 2 * E.card)) by
          rw [Real.sqrt_mul (sq_nonneg (δ' ^ (-ηR))) (δ' ^ 2 * E.card), Real.sqrt_sq hB]]
        refine Real.le_sqrt_of_sq_le ?_
        have hB2 : δ' ^ (-ε) ≤ (δ' ^ (-ηR)) ^ 2 := by
          rw [rpow_pow_eq hδ'0]
          exact Real.rpow_le_rpow_of_exponent_ge hδ'0 hδ'1.le (by push_cast; linarith)
        have hHE' : (H.card : ℝ) ≤ E.card := by exact_mod_cast Finset.card_le_card hHE
        exact A7_threshold_ineq (Nat.cast_nonneg _) hσ0 hXy hH1 (Nat.cast_nonneg _) hHE'
          (h4.trans hB2)
  rw [gridMeasure_eq_one hδ0 hY'ne hsub, ENNReal.one_le_ofReal] at key
  have : δ' ^ ε < 1 := Real.rpow_lt_one hδ'0.le hδ'1 hε
  linarith

end

end Kolmogorov.PointToSet
