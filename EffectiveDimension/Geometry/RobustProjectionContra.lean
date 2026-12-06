/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RobustProjectionRingExpansion

/-!
# O'Regan–Shmerkin–Wang, Proposition 5.2: the contradiction

Source: W. O'Regan, P. Shmerkin, H. Wang, arXiv:2511.21656, proof of Proposition 5.2. The bad set
of the configuration's cell set `F` is split into the two regions `|k||t − t₁| ≤ |t − t₂|` and its mirror
(`regionA_union`), and each region into the two signs of the Möbius parameter. A piece of measure
`≥ m₀` feeds `robustProjection_ringExpansion_direction`. With the configuration bound `|A' + B'|⁵ (T/δ) ≤ Ξ⁶⁰ |A'|² |B'|² |F|`, the
outcome is

`(δ/2)^{-c} θ ≤ 96 · 23⁴ · Ξ⁶⁰ / ρ⁹`,

which the parameter choice of Proposition 5.2 makes false.
-/

open MeasureTheory Set Metric
open scoped Pointwise ENNReal

namespace Kolmogorov.PointToSet

variable {δ : ℝ}

theorem cellSpan_le (c : ℝ × ℝ) : (cellSpan c : ℝ) ≤ 4 * formWidth c + 7 := by
  have h0 := cellWidth_nonneg c
  have hc : (cellWidth c : ℝ) ≤ 2 * formWidth c + 3 := by
    unfold cellWidth; push_cast
    have := Int.ceil_lt_add_one (2 * formWidth c + 1); linarith
  have hz : ((cellSpan c : ℕ) : ℤ) = 2 * cellWidth c + 1 := by
    unfold cellSpan; rw [Int.card_Icc]; omega
  have : (cellSpan c : ℝ) = 2 * cellWidth c + 1 := by exact_mod_cast hz
  linarith

theorem cellSpan_coordC_le {ρ t₁ t₂ t₃ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ht₁ : t₁ ∈ Icc (-1 : ℝ) 1) (ht₂ : t₂ ∈ Icc (-1 : ℝ) 1) (ht₃ : t₃ ∈ Icc (-1 : ℝ) 1)
    (h12 : ρ ≤ |t₂ - t₁|) (h23 : ρ ≤ |t₃ - t₂|) :
    (cellSpan (coordC t₁ t₂ t₃) : ℝ) ≤ 23 / ρ := by
  have h1 := cellSpan_le (coordC t₁ t₂ t₃)
  have h2 := formWidth_coordC_le hρ ht₁ ht₂ ht₃ h12 h23
  have h3 : (7 : ℝ) ≤ 7 / ρ := by rw [le_div_iff₀ hρ]; linarith
  have : 4 * (4 / ρ) + 7 / ρ = 23 / ρ := by ring
  linarith

/-- **The endgame on one region**, both signs of the Möbius parameter. -/
theorem endgame_region {κR σ c ε δ₀ : ℝ}
    (hring : ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (A : Set ℝ) (μ : Measure ℝ), A.Nonempty →
        IsDeltaKappaSet δ κR (δ ^ (-ε)) A → volume A ≤ ENNReal.ofReal (δ ^ (1 - σ)) →
        IsKappaMeasure κR (δ ^ (-ε)) μ → μ (Icc 0 1)ᶜ = 0 →
        ∃ x ∈ μ.support, δ ^ (-c) * vol A < vol (A + x • A))
    (hδ : 0 < δ) (hδ₀ : δ / 2 < δ₀) {ρ t₁ t₂ t₃ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ht₁ : t₁ ∈ Icc (-1 : ℝ) 1) (ht₂ : t₂ ∈ Icc (-1 : ℝ) 1) (ht₃ : t₃ ∈ Icc (-1 : ℝ) 1)
    (h12 : ρ ≤ |t₂ - t₁|) (h13 : ρ ≤ |t₃ - t₁|) (h23 : ρ ≤ |t₃ - t₂|)
    {S₁ S₂ : Finset ℤ} {P Q F : Finset (ℤ × ℤ)} {A' B' : Finset ℤ}
    (hFU : F ⊆ meetCells δ (linForm (coordC t₁ t₂ t₃)) S₁ P)
    (hFV : F ⊆ meetCells δ (linForm (coordC t₂ t₁ t₃)) S₂ Q)
    (hAB : ∀ a ∈ F, meetIdx δ (linForm (coordC t₁ t₂ t₃)) S₁ a ∈ A' ∧
      meetIdx δ (linForm (coordC t₂ t₁ t₃)) S₂ a ∈ B')
    (hA' : A'.Nonempty) (hB' : B'.Nonempty)
    (hset : IsDeltaKappaSet (δ / 2) κR ((δ / 2) ^ (-ε)) (cellUnion δ A'))
    (hvol : δ * A'.card ≤ (δ / 2) ^ (1 - σ))
    {ν : Measure ℝ} [IsFiniteMeasure ν] {Cν κ : ℝ} (hCν : 0 ≤ Cν) (hκR : 0 < κR) (hκRκ : κR ≤ κ)
    (hν : ∀ x r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (Cν * r ^ κ))
    {θ T m₀ : ℝ} (hT : 0 ≤ T) (hm₀ : 0 < m₀)
    (hνR : ENNReal.ofReal (2 * m₀) ≤ ν (robustBad δ F θ T ∩ regionA t₁ t₂ t₃))
    (hC : m₀⁻¹ * Cν * (16 / ρ ^ 2) ^ κ + 1 ≤ (δ / 2) ^ (-ε)) :
    |formDet (coordC t₁ t₂ t₃) (coordC t₂ t₁ t₃)| * θ * (δ / 2) ^ (-c) *
        ((A'.card : ℝ) ^ 2 * (B'.card : ℝ) ^ 2 * F.card) ≤
      4 * ((cellSpan (coordC t₁ t₂ t₃) : ℝ) ^ 3 * cellSpan (coordC t₂ t₁ t₃)) * (T / δ) *
        ((A' + B').card : ℝ) ^ 5 / (ρ ^ 2 / 6) := by
  have n12 : t₁ ≠ t₂ := fun h => by rw [h, sub_self, abs_zero] at h12; linarith
  have n13 : t₃ ≠ t₁ := fun h => by rw [h, sub_self, abs_zero] at h13; linarith
  have n23 : t₃ ≠ t₂ := fun h => by rw [h, sub_self, abs_zero] at h23; linarith
  have hBad : IsClosed (robustBad δ F θ T) := isClosed_robustBad hδ.le F θ T
  have hunion : robustBad δ F θ T ∩ regionA t₁ t₂ t₃ ⊆
      (robustBad δ F θ T ∩ (regionA t₁ t₂ t₃ ∩ mobX t₁ t₂ t₃ ⁻¹' Ici 0)) ∪
        (robustBad δ F θ T ∩ (regionA t₁ t₂ t₃ ∩ mobX t₁ t₂ t₃ ⁻¹' Iic 0)) := by
    rintro t ⟨hb, hr⟩
    rcases le_total 0 (mobX t₁ t₂ t₃ t) with h | h
    · exact Or.inl ⟨hb, hr, h⟩
    · exact Or.inr ⟨hb, hr, h⟩
  have hpiece : ENNReal.ofReal m₀ ≤ ν (robustBad δ F θ T ∩ (regionA t₁ t₂ t₃ ∩ mobX t₁ t₂ t₃ ⁻¹' Ici 0)) ∨
      ENNReal.ofReal m₀ ≤ ν (robustBad δ F θ T ∩ (regionA t₁ t₂ t₃ ∩ mobX t₁ t₂ t₃ ⁻¹' Iic 0)) := by
    by_contra hcon
    push Not at hcon
    have h1 : ν (robustBad δ F θ T ∩ regionA t₁ t₂ t₃) < ENNReal.ofReal (2 * m₀) := by
      calc ν (robustBad δ F θ T ∩ regionA t₁ t₂ t₃)
          ≤ ν (robustBad δ F θ T ∩ (regionA t₁ t₂ t₃ ∩ mobX t₁ t₂ t₃ ⁻¹' Ici 0)) +
            ν (robustBad δ F θ T ∩ (regionA t₁ t₂ t₃ ∩ mobX t₁ t₂ t₃ ⁻¹' Iic 0)) :=
            (measure_mono hunion).trans (measure_union_le _ _)
        _ < ENNReal.ofReal m₀ + ENNReal.ofReal m₀ := ENNReal.add_lt_add hcon.1 hcon.2
        _ = ENNReal.ofReal (2 * m₀) := by rw [← ENNReal.ofReal_add hm₀.le hm₀.le]; ring_nf
    exact absurd hνR (not_le.2 h1)
  have hL := mobLip_ge hρ ht₁ ht₃ h12 n13 h23
  have hL0 : 0 < |mobK t₁ t₂ t₃| * |t₁ - t₂| / 4 := lt_of_lt_of_le (by positivity) hL
  have hRne : regionA t₁ t₂ t₃ ⊆ {t | t ≠ t₂} := fun t ht => ne_of_mem_regionA n12 n13 n23 ht
  have hLip : ∀ t ∈ regionA t₁ t₂ t₃, ∀ s ∈ regionA t₁ t₂ t₃,
      |mobK t₁ t₂ t₃| * |t₁ - t₂| / 4 * |t - s| ≤ |mobX t₁ t₂ t₃ t - mobX t₁ t₂ t₃ s| :=
    fun t ht s hs => le_abs_mobX_sub n12 ht₂ ht.1 hs.1 (hRne ht) (hRne hs)
  have hXc : ContinuousOn (mobX t₁ t₂ t₃) (regionA t₁ t₂ t₃) := (continuousOn_mobX t₁ t₂ t₃).mono hRne
  have hXI : ∀ t ∈ regionA t₁ t₂ t₃, |mobX t₁ t₂ t₃ t| ≤ 1 := fun t ht => abs_mobX_le_one n12 n13 n23 ht
  have hκ0 : 0 ≤ κ := hκR.le.trans hκRκ
  have hCL : ∀ {S : Set ℝ}, ENNReal.ofReal m₀ ≤ ν S →
      (ν S).toReal⁻¹ * Cν * (2 / (|mobK t₁ t₂ t₃| * |t₁ - t₂| / 4)) ^ κ + 1 ≤ (δ / 2) ^ (-ε) := by
    intro S hS
    have h1 : m₀ ≤ (ν S).toReal := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν S)).1 hS
    have h2 : (ν S).toReal⁻¹ ≤ m₀⁻¹ := inv_anti₀ hm₀ h1
    have h3 : (2 / (|mobK t₁ t₂ t₃| * |t₁ - t₂| / 4)) ^ κ ≤ (16 / ρ ^ 2) ^ κ := by
      apply Real.rpow_le_rpow (by positivity) _ hκ0
      rw [div_le_div_iff₀ hL0 (by positivity)]; nlinarith
    have h4 : (ν S).toReal⁻¹ * Cν * (2 / (|mobK t₁ t₂ t₃| * |t₁ - t₂| / 4)) ^ κ ≤
        m₀⁻¹ * Cν * (16 / ρ ^ 2) ^ κ := by
      have : 0 ≤ (ν S).toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
      have : 0 ≤ (2 / (|mobK t₁ t₂ t₃| * |t₁ - t₂| / 4)) ^ κ := Real.rpow_nonneg (by positivity) _
      calc (ν S).toReal⁻¹ * Cν * (2 / (|mobK t₁ t₂ t₃| * |t₁ - t₂| / 4)) ^ κ
          ≤ m₀⁻¹ * Cν * (2 / (|mobK t₁ t₂ t₃| * |t₁ - t₂| / 4)) ^ κ := by gcongr
        _ ≤ m₀⁻¹ * Cν * (16 / ρ ^ 2) ^ κ := by gcongr
    linarith
  have hmob : ∀ t ∈ regionA t₁ t₂ t₃, ρ ^ 2 / 6 ≤ |mobM t₂ t₃ t| := fun t ht =>
    abs_mobM_ge hρ hρ1 ht₁ ht₂ ht₃ h12 h13 h23 ht
  have hμ₀ : (0 : ℝ) < ρ ^ 2 / 6 := by positivity
  have hpos : ∀ {S : Set ℝ}, ENNReal.ofReal m₀ ≤ ν S → ν S ≠ 0 := fun hS h => by
    rw [h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hS; linarith
  rcases hpiece with hp | hn
  · refine robustProjection_ringExpansion_direction hring hδ hδ₀ hFU hFV hAB hA' hB' hset hvol
      (isCompact_regionA_piece n12 n13 n23 hBad isClosed_Ici) (hpos hp) (f := mobX t₁ t₂ t₃)
      (hXc.mono fun t ht => ht.2.1) ?_ hL0 (fun t ht s hs => hLip t ht.2.1 s hs.2.1) hCν hκR hκRκ hν
      (hCL hp) hT hμ₀ (fun t ht => ht.1) (sgn := 1) (Or.inl rfl) ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨ht.2.2, (abs_le.1 (hXI t ht.2.1)).2⟩
    · intro t ht
      exact ⟨mobM t₂ t₃ t, hmob t ht.2.1, bourgainProj_eq_mob_linForm n12 n13 n23 (hRne ht.2.1)⟩
  · refine robustProjection_ringExpansion_direction hring hδ hδ₀ hFU hFV hAB hA' hB' hset hvol
      (isCompact_regionA_piece n12 n13 n23 hBad isClosed_Iic) (hpos hn)
      (f := fun t => -mobX t₁ t₂ t₃ t) ((hXc.mono fun t ht => ht.2.1).neg) ?_ hL0 ?_ hCν hκR hκRκ hν
      (hCL hn) hT hμ₀ (fun t ht => ht.1) (sgn := -1) (Or.inr rfl) ?_
    · rintro _ ⟨t, ht, rfl⟩
      have h1 := abs_le.1 (hXI t ht.2.1)
      have h2 : mobX t₁ t₂ t₃ t ≤ 0 := ht.2.2
      exact ⟨by linarith, by linarith⟩
    · intro t ht s hs
      rw [neg_sub_neg, abs_sub_comm (mobX t₁ t₂ t₃ s)]
      exact hLip t ht.2.1 s hs.2.1
    · intro t ht
      exact ⟨mobM t₂ t₃ t, hmob t ht.2.1, bourgainProj_eq_mob_linForm_neg n12 n13 n23 (hRne ht.2.1)⟩

theorem contra_arith {D θ X N Tδ s5 W Ξ ρ : ℝ} (hW : 0 < W) (hX : 0 ≤ X) (hθ : 0 ≤ θ) (hρ : 0 < ρ)
    (hN0 : 0 ≤ N) (hN : N ≤ (23 / ρ) ^ 4) (hD : ρ ^ 3 / 4 ≤ D) (hTδ : 0 ≤ Tδ) (hs5 : 0 ≤ s5)
    (h : D * θ * X * W ≤ 4 * N * Tδ * s5 / (ρ ^ 2 / 6)) (ho : s5 * Tδ ≤ Ξ * W) :
    X * θ ≤ 96 * 23 ^ 4 * Ξ / ρ ^ 9 := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hΞ : 0 ≤ Ξ := by
    have : 0 ≤ Ξ * W := (mul_nonneg hs5 hTδ).trans ho
    exact nonneg_of_mul_nonneg_left this hW
  have h1 : D * θ * X * W ≤ 24 * N * Ξ / ρ ^ 2 * W := by
    calc D * θ * X * W ≤ 4 * N * Tδ * s5 / (ρ ^ 2 / 6) := h
      _ = 24 * N * (s5 * Tδ) / ρ ^ 2 := by field_simp; ring
      _ ≤ 24 * N * (Ξ * W) / ρ ^ 2 := by gcongr
      _ = 24 * N * Ξ / ρ ^ 2 * W := by ring
  have h2 : D * θ * X ≤ 24 * N * Ξ / ρ ^ 2 := le_of_mul_le_mul_right h1 hW
  have h3 : 24 * N * Ξ / ρ ^ 2 ≤ 24 * (23 / ρ) ^ 4 * Ξ / ρ ^ 2 := by gcongr
  have h4 : ρ ^ 3 / 4 * (X * θ) ≤ D * θ * X := by
    calc ρ ^ 3 / 4 * (X * θ) ≤ D * (X * θ) := mul_le_mul_of_nonneg_right hD (mul_nonneg hX hθ)
      _ = D * θ * X := by ring
  have hρ3 : 0 < ρ ^ 3 / 4 := by positivity
  have e : 96 * 23 ^ 4 * Ξ / ρ ^ 9 = (24 * (23 / ρ) ^ 4 * Ξ / ρ ^ 2) / (ρ ^ 3 / 4) := by
    field_simp; ring
  rw [e, le_div_iff₀ hρ3]
  linarith

theorem abs_formDet_swap (cU cV : ℝ × ℝ) : |formDet cV cU| = |formDet cU cV| := by
  rw [← abs_neg]; congr 1; simp only [formDet]; ring

/-- **The contradiction inequality** of Proposition 5.2: the configuration together with a bad set of measure
`≥ 4 m₀` for its cell set `F` forces `(δ/2)^{-c} θ ≤ 96 · 23⁴ · Ξ / ρ⁹`. -/
theorem configuration_contra {κR σ c ε δ₀ : ℝ}
    (hring : ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (A : Set ℝ) (μ : Measure ℝ), A.Nonempty →
        IsDeltaKappaSet δ κR (δ ^ (-ε)) A → volume A ≤ ENNReal.ofReal (δ ^ (1 - σ)) →
        IsKappaMeasure κR (δ ^ (-ε)) μ → μ (Icc 0 1)ᶜ = 0 →
        ∃ x ∈ μ.support, δ ^ (-c) * vol A < vol (A + x • A))
    (hδ : 0 < δ) (hδ₀ : δ / 2 < δ₀) {ρ t₁ t₂ t₃ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ht₁ : t₁ ∈ Icc (-1 : ℝ) 1) (ht₂ : t₂ ∈ Icc (-1 : ℝ) 1) (ht₃ : t₃ ∈ Icc (-1 : ℝ) 1)
    (h12 : ρ ≤ |t₂ - t₁|) (h13 : ρ ≤ |t₃ - t₁|) (h23 : ρ ≤ |t₃ - t₂|)
    {S₁ S₂ : Finset ℤ} {P Q F : Finset (ℤ × ℤ)} {A' B' : Finset ℤ}
    (hFU : F ⊆ meetCells δ (linForm (coordC t₁ t₂ t₃)) S₁ P)
    (hFV : F ⊆ meetCells δ (linForm (coordC t₂ t₁ t₃)) S₂ Q)
    (hAB : ∀ a ∈ F, meetIdx δ (linForm (coordC t₁ t₂ t₃)) S₁ a ∈ A' ∧
      meetIdx δ (linForm (coordC t₂ t₁ t₃)) S₂ a ∈ B')
    (hA' : A'.Nonempty) (hB' : B'.Nonempty) (hF : F.Nonempty)
    (hset₁ : IsDeltaKappaSet (δ / 2) κR ((δ / 2) ^ (-ε)) (cellUnion δ A'))
    (hvol₁ : δ * A'.card ≤ (δ / 2) ^ (1 - σ))
    (hset₂ : IsDeltaKappaSet (δ / 2) κR ((δ / 2) ^ (-ε)) (cellUnion δ B'))
    (hvol₂ : δ * B'.card ≤ (δ / 2) ^ (1 - σ))
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hνI : ν (Icc (-1) 1)ᶜ = 0) {Cν κ : ℝ} (hCν : 0 ≤ Cν)
    (hκR : 0 < κR) (hκRκ : κR ≤ κ)
    (hν : ∀ x r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (Cν * r ^ κ))
    {θ T m₀ Ξ : ℝ} (hθ : 0 ≤ θ) (hT : 0 ≤ T) (hm₀ : 0 < m₀)
    (hbad : ENNReal.ofReal (4 * m₀) ≤ ν (robustBad δ F θ T))
    (hC : m₀⁻¹ * Cν * (16 / ρ ^ 2) ^ κ + 1 ≤ (δ / 2) ^ (-ε))
    (ho : ((A' + B').card : ℝ) ^ 5 * (T / δ) ≤ Ξ * ((A'.card : ℝ) ^ 2 * B'.card ^ 2 * F.card)) :
    (δ / 2) ^ (-c) * θ ≤ 96 * 23 ^ 4 * Ξ / ρ ^ 9 := by
  have n13 : t₃ ≠ t₁ := fun h => by rw [h, sub_self, abs_zero] at h13; linarith
  have n23 : t₃ ≠ t₂ := fun h => by rw [h, sub_self, abs_zero] at h23; linarith
  have h21 : ρ ≤ |t₁ - t₂| := by rwa [abs_sub_comm]
  have hsplit : robustBad δ F θ T ⊆
      (robustBad δ F θ T ∩ regionA t₁ t₂ t₃ ∪ robustBad δ F θ T ∩ regionA t₂ t₁ t₃) ∪
        (Icc (-1 : ℝ) 1)ᶜ := by
    intro t ht
    by_cases hI : t ∈ Icc (-1 : ℝ) 1
    · rw [← regionA_union n13 n23] at hI
      rcases hI with h | h
      · exact Or.inl (Or.inl ⟨ht, h⟩)
      · exact Or.inl (Or.inr ⟨ht, h⟩)
    · exact Or.inr hI
  have hcase : ENNReal.ofReal (2 * m₀) ≤ ν (robustBad δ F θ T ∩ regionA t₁ t₂ t₃) ∨
      ENNReal.ofReal (2 * m₀) ≤ ν (robustBad δ F θ T ∩ regionA t₂ t₁ t₃) := by
    by_contra hcon
    push Not at hcon
    have : ν (robustBad δ F θ T) < ENNReal.ofReal (4 * m₀) := by
      calc ν (robustBad δ F θ T)
          ≤ ν (robustBad δ F θ T ∩ regionA t₁ t₂ t₃) + ν (robustBad δ F θ T ∩ regionA t₂ t₁ t₃) +
            ν (Icc (-1 : ℝ) 1)ᶜ :=
            (measure_mono hsplit).trans ((measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _))
        _ < ENNReal.ofReal (2 * m₀) + ENNReal.ofReal (2 * m₀) + 0 := by
            rw [hνI, add_zero, add_zero]
            exact ENNReal.add_lt_add hcon.1 hcon.2
        _ = ENNReal.ofReal (4 * m₀) := by
            rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    exact absurd hbad (not_le.2 this)
  have hW : 0 < (A'.card : ℝ) ^ 2 * B'.card ^ 2 * F.card := by
    have a := hA'.card_pos; have b := hB'.card_pos; have f := hF.card_pos
    positivity
  have hX : 0 ≤ (δ / 2) ^ (-c) := Real.rpow_nonneg (by positivity) _
  have hD := (fibreRad_coordC_le hρ hρ1 ht₁ ht₂ ht₃ h12 h13 h23).1
  have cU := cellSpan_coordC_le hρ hρ1 ht₁ ht₂ ht₃ h12 h23
  have cV := cellSpan_coordC_le hρ hρ1 ht₂ ht₁ ht₃ h21 h13
  have h23ρ : (0 : ℝ) ≤ 23 / ρ := by positivity
  have hN : ((cellSpan (coordC t₁ t₂ t₃) : ℝ) ^ 3 * cellSpan (coordC t₂ t₁ t₃)) ≤ (23 / ρ) ^ 4 := by
    calc ((cellSpan (coordC t₁ t₂ t₃) : ℝ) ^ 3 * cellSpan (coordC t₂ t₁ t₃))
        ≤ (23 / ρ) ^ 3 * (23 / ρ) := by gcongr
      _ = (23 / ρ) ^ 4 := by ring
  have hN' : ((cellSpan (coordC t₂ t₁ t₃) : ℝ) ^ 3 * cellSpan (coordC t₁ t₂ t₃)) ≤ (23 / ρ) ^ 4 := by
    calc ((cellSpan (coordC t₂ t₁ t₃) : ℝ) ^ 3 * cellSpan (coordC t₁ t₂ t₃))
        ≤ (23 / ρ) ^ 3 * (23 / ρ) := by gcongr
      _ = (23 / ρ) ^ 4 := by ring
  have hTδ : 0 ≤ T / δ := div_nonneg hT hδ.le
  have hs5 : (0 : ℝ) ≤ ((A' + B').card : ℝ) ^ 5 := by positivity
  rcases hcase with h1 | h2
  · have h := endgame_region hring hδ hδ₀ hρ hρ1 ht₁ ht₂ ht₃ h12 h13 h23 hFU hFV hAB hA' hB' hset₁ hvol₁
      hCν hκR hκRκ hν hT hm₀ h1 hC
    have := contra_arith hW hX hθ hρ (by positivity) hN hD hTδ hs5 h ho
    linarith
  · have h := endgame_region hring hδ hδ₀ hρ hρ1 ht₂ ht₁ ht₃ h21 h23 h13 hFV hFU
      (fun a ha => ⟨(hAB a ha).2, (hAB a ha).1⟩) hB' hA' hset₂ hvol₂ hCν hκR hκRκ hν hT hm₀ h2 hC
    rw [abs_formDet_swap, add_comm B' A',
      show (B'.card : ℝ) ^ 2 * (A'.card : ℝ) ^ 2 * F.card = (A'.card : ℝ) ^ 2 * B'.card ^ 2 * F.card by
        ring] at h
    have := contra_arith hW hX hθ hρ (by positivity) hN' hD hTδ hs5 h ho
    linarith

end Kolmogorov.PointToSet
