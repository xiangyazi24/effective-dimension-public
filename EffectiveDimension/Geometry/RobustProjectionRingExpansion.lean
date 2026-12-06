/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RobustProjectionAdditiveConfiguration
import EffectiveDimension.Geometry.DeltaRingExpansion

/-!
# O'Regan–Shmerkin–Wang, Proposition 5.2: the endgame

Source: W. O'Regan, P. Shmerkin, H. Wang, arXiv:2511.21656, proof of Proposition 5.2. After the
additive configuration (`exists_additive_configuration`), a set `S` of bad directions of positive `ν`-measure is
pushed forward under the Möbius parameter `x(t)` (or `−x(t)`) to a Frostman measure on `[0,1]`. Theorem 1.2
(`ring_expansion_delta`), applied at scale `δ/2` to the one-dimensional cell set `A = ⋃_{k ∈ A'} [kδ,(k+1)δ]`,
gives a direction `t ∈ S` with `|A + x(t) A| > (δ/2)^{-c} |A|`. Since `t` is bad, some `G ⊆ F` with
`|G| > θ |F|` has `|p_t(E_G)| ≤ T`; Lemma 5.1 on cells (`volume_mul_le_cells`, or its reflection when the sign
is negative) and the Ruzsa bounds then give

`|det| θ (δ/2)^{-c} |A'|² |B'|² |F| ≤ 4 n_U³ n_V (T/δ) |A' + B'|⁵ / μ₀`,

where `μ₀` bounds the Möbius factor `|m(t)|` from below. Combined with the configuration bound
`|A' + B'|⁵ (T/δ) ≤ Ξ⁶⁰ |A'|² |B'|² |F|` this contradicts the expansion for small `δ`.
-/

open MeasureTheory Set Metric
open scoped Pointwise ENNReal

namespace Kolmogorov.PointToSet

variable {δ : ℝ}

/-! ### One-dimensional cell sets as `(δ/2, κ)`-sets -/

theorem cellIcc_eq_closedBall (k : ℤ) :
    cellIcc δ k = closedBall (((k : ℝ) + 1 / 2) * δ) (δ / 2) := by
  rw [Real.closedBall_eq_Icc, cellIcc]
  congr 1 <;> ring

theorem cellUnion_eq_biUnion_closedBall (S : Finset ℤ) :
    cellUnion δ S = ⋃ c ∈ S.image (fun k : ℤ => ((k : ℝ) + 1 / 2) * δ), closedBall c (δ / 2) := by
  classical
  rw [Finset.set_biUnion_finset_image]
  simp only [cellUnion, cellIcc_eq_closedBall]

theorem cellUnion_nonempty {S : Finset ℤ} (hS : S.Nonempty) (hδ : 0 ≤ δ) : (cellUnion δ S).Nonempty := by
  obtain ⟨k, hk⟩ := hS
  refine ⟨k * δ, mem_iUnion₂.2 ⟨k, hk, ?_⟩⟩
  simp only [cellIcc, mem_Icc]
  constructor <;> nlinarith

/-- A sub-cell set of a Lebesgue non-concentrated cell set is a `(δ/2, κ, C)`-set, with the loss
`|S|/|A'|` in the constant. -/
theorem isDeltaKappaSet_cellUnion (hδ : 0 < δ) {A' S : Finset ℤ} (hAS : A' ⊆ S) {κ Cnc C : ℝ}
    (hC0 : 0 ≤ C)
    (hnc : ∀ y ∈ cellUnion δ S, ∀ r : ℝ, δ / 2 ≤ r →
      volume (cellUnion δ S ∩ ball y r) ≤ ENNReal.ofReal (Cnc * r ^ κ) * volume (cellUnion δ S))
    (hC : Cnc * S.card ≤ C * A'.card) :
    IsDeltaKappaSet (δ / 2) κ C (cellUnion δ A') := by
  classical
  refine ⟨⟨_, cellUnion_eq_biUnion_closedBall A'⟩, ?_⟩
  intro x hx r hr
  have hsub : cellUnion δ A' ⊆ cellUnion δ S := cellUnion_mono' hAS
  have hr0 : 0 ≤ r := by linarith
  have hrk : 0 ≤ r ^ κ := Real.rpow_nonneg hr0 κ
  calc volume (cellUnion δ A' ∩ ball x r) ≤ volume (cellUnion δ S ∩ ball x r) :=
        measure_mono (inter_subset_inter_left _ hsub)
    _ ≤ ENNReal.ofReal (Cnc * r ^ κ) * volume (cellUnion δ S) := hnc x (hsub hx) r hr
    _ ≤ ENNReal.ofReal (Cnc * r ^ κ * (δ * S.card)) := by
        rw [volume_cellUnion hδ, ← ENNReal.ofReal_mul' (show (0 : ℝ) ≤ δ * S.card by positivity)]
    _ ≤ ENNReal.ofReal (C * r ^ κ * (δ * A'.card)) := by
        apply ENNReal.ofReal_le_ofReal
        calc Cnc * r ^ κ * (δ * S.card) = (Cnc * S.card) * (r ^ κ * δ) := by ring
          _ ≤ (C * A'.card) * (r ^ κ * δ) := mul_le_mul_of_nonneg_right hC (by positivity)
          _ = _ := by ring
    _ = ENNReal.ofReal (C * r ^ κ) * volume (cellUnion δ A') := by
        rw [volume_cellUnion hδ, ← ENNReal.ofReal_mul (by positivity)]

theorem IsKappaMeasure.mono {κ C C' : ℝ} {μ : Measure ℝ} (h : IsKappaMeasure κ C μ) (hC : C ≤ C') :
    IsKappaMeasure κ C' μ := by
  refine ⟨h.1, fun x hx r hr => (h.2 x hx r hr).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hr.le κ)

/-! ### Theorem 1.2 at scale `δ/2` along a pushed-forward Frostman measure -/

/-- **A ring-expanding bad direction.** -/
theorem exists_ring_direction {κR σ c ε δ₀ : ℝ}
    (hring : ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (A : Set ℝ) (μ : Measure ℝ), A.Nonempty →
        IsDeltaKappaSet δ κR (δ ^ (-ε)) A → volume A ≤ ENNReal.ofReal (δ ^ (1 - σ)) →
        IsKappaMeasure κR (δ ^ (-ε)) μ → μ (Icc 0 1)ᶜ = 0 →
        ∃ x ∈ μ.support, δ ^ (-c) * vol A < vol (A + x • A))
    (hδ : 0 < δ) (hδ₀ : δ / 2 < δ₀) {A' : Finset ℤ} (hA' : A'.Nonempty)
    (hset : IsDeltaKappaSet (δ / 2) κR ((δ / 2) ^ (-ε)) (cellUnion δ A'))
    (hvol : δ * A'.card ≤ (δ / 2) ^ (1 - σ))
    {ν : Measure ℝ} [IsFiniteMeasure ν] {S : Set ℝ} (hS : IsCompact S) (hνS : ν S ≠ 0)
    {f : ℝ → ℝ} (hf : ContinuousOn f S) (hfS : f '' S ⊆ Icc 0 1) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ t ∈ S, ∀ s ∈ S, L * |t - s| ≤ |f t - f s|) {Cν κ : ℝ} (hCν : 0 ≤ Cν)
    (hκR : 0 < κR) (hκRκ : κR ≤ κ)
    (hν : ∀ x r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (Cν * r ^ κ))
    (hC : (ν S).toReal⁻¹ * Cν * (2 / L) ^ κ + 1 ≤ (δ / 2) ^ (-ε)) :
    ∃ t ∈ S, (δ / 2) ^ (-c) * vol (cellUnion δ A') < vol (cellUnion δ A' + f t • cellUnion δ A') := by
  obtain ⟨hμ, hμI, hsupp⟩ := isKappaMeasure_map hS hνS hf hfS hL hlip hCν hκR hκRκ hν
  have hvol' : volume (cellUnion δ A') ≤ ENNReal.ofReal ((δ / 2) ^ (1 - σ)) := by
    rw [volume_cellUnion hδ]; exact ENNReal.ofReal_le_ofReal hvol
  obtain ⟨x, hx, hlt⟩ := hring (δ / 2) (by positivity) hδ₀ _ _ (cellUnion_nonempty hA' hδ.le) hset
    hvol' (hμ.mono hC) hμI
  obtain ⟨t, ht, rfl⟩ := hsupp hx
  exact ⟨t, ht, hlt⟩

/-! ### Lemma 5.1 and Ruzsa: the endgame inequality -/

/-- The number of index shifts in the thickening `A' + [-W, W]`. -/
noncomputable def cellSpan (c : ℝ × ℝ) : ℕ := (Finset.Icc (-cellWidth c) (cellWidth c)).card

theorem robustProjection_ringRuzsa_arith {D X G a b f s d1 e N1 N2 T m θ : ℝ} (hδ : 0 < δ) (hD : 0 ≤ D) (hX : 0 ≤ X)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (hN1 : 0 ≤ N1) (hN2 : 0 ≤ N2)
    (hT : 0 ≤ T) (hm : 0 < m)
    (hmain : D * (δ ^ 2 * G) * (X * (δ * a)) ≤ 2 * δ * (d1 * N1) * (2 * δ * (e * N2)) * (T / m))
    (h1 : d1 * b ≤ s ^ 2) (h2 : e * a * b ≤ s ^ 3) (hG : θ * f ≤ G) :
    D * θ * X * (a ^ 2 * b ^ 2 * f) ≤ 4 * (N1 * N2) * (T / δ) * s ^ 5 / m := by
  have hTm : 0 ≤ T / m := div_nonneg hT hm.le
  have key : D * G * X * a * δ ≤ 4 * (d1 * N1) * (e * N2) * (T / m) := by
    have hδ2 : 0 < δ ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hδ2
    calc δ ^ 2 * (D * G * X * a * δ) = D * (δ ^ 2 * G) * (X * (δ * a)) := by ring
      _ ≤ _ := hmain
      _ = δ ^ 2 * (4 * (d1 * N1) * (e * N2) * (T / m)) := by ring
  have hDXa : 0 ≤ D * X * a := by positivity
  have hab : 0 ≤ a * b ^ 2 := by positivity
  have hK : 0 ≤ 4 * (N1 * N2) * (T / m) / δ := by positivity
  have hprod : d1 * b * (e * a * b) ≤ s ^ 2 * s ^ 3 :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  calc D * θ * X * (a ^ 2 * b ^ 2 * f) = (θ * f) * (D * X * a) * (a * b ^ 2) := by ring
    _ ≤ G * (D * X * a) * (a * b ^ 2) := by gcongr
    _ = (D * G * X * a * δ) * (a * b ^ 2) / δ := by rw [eq_div_iff hδ.ne']; ring
    _ ≤ (4 * (d1 * N1) * (e * N2) * (T / m)) * (a * b ^ 2) / δ := by gcongr
    _ = 4 * (N1 * N2) * (T / m) / δ * (d1 * b * (e * a * b)) := by ring
    _ ≤ 4 * (N1 * N2) * (T / m) / δ * (s ^ 2 * s ^ 3) := mul_le_mul_of_nonneg_left hprod hK
    _ = _ := by ring

section Bound

variable {cU cV : ℝ × ℝ} {S₁ S₂ : Finset ℤ} {P Q F Gs : Finset (ℤ × ℤ)} {A' B' : Finset ℤ}

theorem cellUnion_ringExpansion_volume_lower (hδ : 0 < δ) {c x : ℝ}
    (hring : (δ / 2) ^ (-c) * vol (cellUnion δ A') ≤ vol (cellUnion δ A' + x • cellUnion δ A')) :
    ENNReal.ofReal ((δ / 2) ^ (-c) * (δ * A'.card)) ≤ volume (cellUnion δ A' + x • cellUnion δ A') := by
  have hvolA : vol (cellUnion δ A') = δ * A'.card := by
    rw [vol, volume_cellUnion hδ, ENNReal.toReal_ofReal (by positivity)]
  rw [← hvolA]
  exact (ENNReal.ofReal_le_ofReal hring).trans ENNReal.ofReal_toReal_le

/-- **The endgame inequality**, positive sign. -/
theorem robustProjection_ringExpansion_bound (hδ : 0 < δ) (hFU : F ⊆ meetCells δ (linForm cU) S₁ P)
    (hFV : F ⊆ meetCells δ (linForm cV) S₂ Q)
    (hAB : ∀ a ∈ F, meetIdx δ (linForm cU) S₁ a ∈ A' ∧ meetIdx δ (linForm cV) S₂ a ∈ B')
    (hGF : Gs ⊆ F) {θ c x T m : ℝ} (hθ : θ * F.card ≤ Gs.card) (hT : 0 ≤ T) (hm : 0 < m)
    (hproj : volume (linForm (cU + x • cV) '' cellUnion2 δ Gs) ≤ ENNReal.ofReal (T / m))
    (hring : (δ / 2) ^ (-c) * vol (cellUnion δ A') ≤ vol (cellUnion δ A' + x • cellUnion δ A')) :
    |formDet cU cV| * θ * (δ / 2) ^ (-c) * ((A'.card : ℝ) ^ 2 * (B'.card : ℝ) ^ 2 * F.card) ≤
      4 * ((cellSpan cU : ℝ) ^ 3 * cellSpan cV) * (T / δ) * ((A' + B').card : ℝ) ^ 5 / m := by
  classical
  have h51 := volume_mul_le_cells hδ (hGF.trans hFU) (hGF.trans hFV)
    (fun a ha => (hAB a (hGF ha)).1) (fun a ha => (hAB a (hGF ha)).2) x
  rw [show (Finset.Icc (-cellWidth cU) (cellWidth cU)).card = cellSpan cU from rfl,
    show (Finset.Icc (-cellWidth cV) (cellWidth cV)).card = cellSpan cV from rfl] at h51
  have hX : 0 ≤ (δ / 2) ^ (-c) := Real.rpow_nonneg (by positivity) _
  have p1 : 0 ≤ |formDet cU cV| * (δ ^ 2 * Gs.card) := by positivity
  have pa : 0 ≤ 2 * δ * ((A' - A').card * ((cellSpan cU ^ 2 : ℕ) : ℝ)) := by positivity
  have pb : 0 ≤ 2 * δ * ((B' - A').card * ((cellSpan cV * cellSpan cU : ℕ) : ℝ)) := by positivity
  have hmain : ENNReal.ofReal (|formDet cU cV| * (δ ^ 2 * Gs.card) * ((δ / 2) ^ (-c) * (δ * A'.card))) ≤
      ENNReal.ofReal (2 * δ * ((A' - A').card * ((cellSpan cU ^ 2 : ℕ) : ℝ)) *
        (2 * δ * ((B' - A').card * ((cellSpan cV * cellSpan cU : ℕ) : ℝ))) * (T / m)) := by
    calc _ = ENNReal.ofReal (|formDet cU cV| * (δ ^ 2 * Gs.card)) *
          ENNReal.ofReal ((δ / 2) ^ (-c) * (δ * A'.card)) := ENNReal.ofReal_mul p1
      _ ≤ ENNReal.ofReal (|formDet cU cV| * (δ ^ 2 * Gs.card)) *
          volume (cellUnion δ A' + x • cellUnion δ A') := by gcongr; exact cellUnion_ringExpansion_volume_lower hδ hring
      _ ≤ _ := h51
      _ ≤ ENNReal.ofReal (2 * δ * ((A' - A').card * ((cellSpan cU ^ 2 : ℕ) : ℝ))) *
          ENNReal.ofReal (2 * δ * ((B' - A').card * ((cellSpan cV * cellSpan cU : ℕ) : ℝ))) *
          ENNReal.ofReal (T / m) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul pa, ← ENNReal.ofReal_mul (mul_nonneg pa pb)]
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hmain
  obtain ⟨r1, -, r3⟩ := ruzsa_index_bounds A' B'
  have := robustProjection_ringRuzsa_arith hδ (abs_nonneg _) hX (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hT hm hreal r1 r3 hθ
  refine this.trans (le_of_eq ?_)
  push_cast; ring

/-- **The endgame inequality**, negative sign (Ruzsa replaces `|B' - A'|` by `|A' + B'|`). -/
theorem robustProjection_ringExpansion_bound_neg (hδ : 0 < δ) (hFU : F ⊆ meetCells δ (linForm cU) S₁ P)
    (hFV : F ⊆ meetCells δ (linForm cV) S₂ Q)
    (hAB : ∀ a ∈ F, meetIdx δ (linForm cU) S₁ a ∈ A' ∧ meetIdx δ (linForm cV) S₂ a ∈ B')
    (hA' : A'.Nonempty) (hB' : B'.Nonempty)
    (hGF : Gs ⊆ F) {θ c x T m : ℝ} (hθ : θ * F.card ≤ Gs.card) (hT : 0 ≤ T) (hm : 0 < m)
    (hproj : volume (linForm (cU - x • cV) '' cellUnion2 δ Gs) ≤ ENNReal.ofReal (T / m))
    (hring : (δ / 2) ^ (-c) * vol (cellUnion δ A') ≤ vol (cellUnion δ A' + x • cellUnion δ A')) :
    |formDet cU cV| * θ * (δ / 2) ^ (-c) * ((A'.card : ℝ) ^ 2 * (B'.card : ℝ) ^ 2 * F.card) ≤
      4 * ((cellSpan cU : ℝ) ^ 3 * cellSpan cV) * (T / δ) * ((A' + B').card : ℝ) ^ 5 / m := by
  classical
  have h51 := volume_mul_le_cells_neg hδ (hGF.trans hFU) (hGF.trans hFV)
    (fun a ha => (hAB a (hGF ha)).1) (fun a ha => (hAB a (hGF ha)).2) x
  rw [show (Finset.Icc (-cellWidth cU) (cellWidth cU)).card = cellSpan cU from rfl,
    show (Finset.Icc (-cellWidth cV) (cellWidth cV)).card = cellSpan cV from rfl] at h51
  have hX : 0 ≤ (δ / 2) ^ (-c) := Real.rpow_nonneg (by positivity) _
  have p1 : 0 ≤ |formDet cU cV| * (δ ^ 2 * Gs.card) := by positivity
  have pa : 0 ≤ 2 * δ * ((A' - A').card * ((cellSpan cU ^ 2 : ℕ) : ℝ)) := by positivity
  have pb : 0 ≤ 2 * δ * ((A' + B').card * ((cellSpan cU * cellSpan cV : ℕ) : ℝ)) := by positivity
  have hmain : ENNReal.ofReal (|formDet cU cV| * (δ ^ 2 * Gs.card) * ((δ / 2) ^ (-c) * (δ * A'.card))) ≤
      ENNReal.ofReal (2 * δ * ((A' - A').card * ((cellSpan cU ^ 2 : ℕ) : ℝ)) *
        (2 * δ * ((A' + B').card * ((cellSpan cU * cellSpan cV : ℕ) : ℝ))) * (T / m)) := by
    calc _ = ENNReal.ofReal (|formDet cU cV| * (δ ^ 2 * Gs.card)) *
          ENNReal.ofReal ((δ / 2) ^ (-c) * (δ * A'.card)) := ENNReal.ofReal_mul p1
      _ ≤ ENNReal.ofReal (|formDet cU cV| * (δ ^ 2 * Gs.card)) *
          volume (cellUnion δ A' + x • cellUnion δ A') := by gcongr; exact cellUnion_ringExpansion_volume_lower hδ hring
      _ ≤ _ := h51
      _ ≤ ENNReal.ofReal (2 * δ * ((A' - A').card * ((cellSpan cU ^ 2 : ℕ) : ℝ))) *
          ENNReal.ofReal (2 * δ * ((A' + B').card * ((cellSpan cU * cellSpan cV : ℕ) : ℝ))) *
          ENNReal.ofReal (T / m) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul pa, ← ENNReal.ofReal_mul (mul_nonneg pa pb)]
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hmain
  obtain ⟨r1, -, -⟩ := ruzsa_index_bounds A' B'
  have hsA : (A'.card : ℝ) ≤ (A' + B').card := by exact_mod_cast Finset.card_le_card_add_right hB'
  have hsB : (B'.card : ℝ) ≤ (A' + B').card := by exact_mod_cast Finset.card_le_card_add_left hA'
  have r3 : ((A' + B').card : ℝ) * A'.card * B'.card ≤ ((A' + B').card : ℝ) ^ 3 := by
    calc ((A' + B').card : ℝ) * A'.card * B'.card ≤ (A' + B').card * (A' + B').card * (A' + B').card := by
          gcongr
      _ = _ := by ring
  have := robustProjection_ringRuzsa_arith hδ (abs_nonneg _) hX (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hT hm hreal r1 r3 hθ
  refine this.trans (le_of_eq ?_)
  push_cast; ring

end Bound

/-! ### Reading the bad direction through the Möbius factor -/

theorem volume_linForm_le_of_projVol {c : ℝ × ℝ} {m t T : ℝ} (hm : m ≠ 0)
    (hc : bourgainProj t = linForm (m • c)) {G : Finset (ℤ × ℤ)} (hG : projVol δ G t ≤ T) :
    volume (linForm c '' cellUnion2 δ G) ≤ ENNReal.ofReal (T / |m|) := by
  have hm' : 0 < |m| := abs_pos.2 hm
  have hi : 0 ≤ |m|⁻¹ := inv_nonneg.2 hm'.le
  have h1 : volume (bourgainProj t '' cellUnion2 δ G) =
      ENNReal.ofReal |m| * volume (linForm c '' cellUnion2 δ G) := by
    rw [hc, volume_linForm_smul_image]
  calc volume (linForm c '' cellUnion2 δ G)
      = ENNReal.ofReal (|m|⁻¹ * |m|) * volume (linForm c '' cellUnion2 δ G) := by
        rw [inv_mul_cancel₀ hm'.ne', ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal |m|⁻¹ * ENNReal.ofReal (projVol δ G t) := by
        rw [ENNReal.ofReal_mul hi, mul_assoc, ← h1, ofReal_projVol]
    _ ≤ ENNReal.ofReal |m|⁻¹ * ENNReal.ofReal T := by gcongr
    _ = ENNReal.ofReal (T / |m|) := by rw [← ENNReal.ofReal_mul hi, div_eq_inv_mul]

/-- **One case of the endgame**: a compact set `S` of bad directions, pushed forward by `f` (the Möbius
parameter or its negative), yields the endgame inequality. -/
theorem robustProjection_ringExpansion_direction {κR σ c ε δ₀ : ℝ}
    (hring : ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (A : Set ℝ) (μ : Measure ℝ), A.Nonempty →
        IsDeltaKappaSet δ κR (δ ^ (-ε)) A → volume A ≤ ENNReal.ofReal (δ ^ (1 - σ)) →
        IsKappaMeasure κR (δ ^ (-ε)) μ → μ (Icc 0 1)ᶜ = 0 →
        ∃ x ∈ μ.support, δ ^ (-c) * vol A < vol (A + x • A))
    (hδ : 0 < δ) (hδ₀ : δ / 2 < δ₀)
    {cU cV : ℝ × ℝ} {S₁ S₂ : Finset ℤ} {P Q F : Finset (ℤ × ℤ)} {A' B' : Finset ℤ}
    (hFU : F ⊆ meetCells δ (linForm cU) S₁ P) (hFV : F ⊆ meetCells δ (linForm cV) S₂ Q)
    (hAB : ∀ a ∈ F, meetIdx δ (linForm cU) S₁ a ∈ A' ∧ meetIdx δ (linForm cV) S₂ a ∈ B')
    (hA' : A'.Nonempty) (hB' : B'.Nonempty)
    (hset : IsDeltaKappaSet (δ / 2) κR ((δ / 2) ^ (-ε)) (cellUnion δ A'))
    (hvol : δ * A'.card ≤ (δ / 2) ^ (1 - σ))
    {ν : Measure ℝ} [IsFiniteMeasure ν] {S : Set ℝ} (hS : IsCompact S) (hνS : ν S ≠ 0)
    {f : ℝ → ℝ} (hf : ContinuousOn f S) (hfS : f '' S ⊆ Icc 0 1) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ t ∈ S, ∀ s ∈ S, L * |t - s| ≤ |f t - f s|) {Cν κ : ℝ} (hCν : 0 ≤ Cν)
    (hκR : 0 < κR) (hκRκ : κR ≤ κ)
    (hν : ∀ x r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (Cν * r ^ κ))
    (hC : (ν S).toReal⁻¹ * Cν * (2 / L) ^ κ + 1 ≤ (δ / 2) ^ (-ε))
    {θ T μ₀ : ℝ} (hT : 0 ≤ T) (hμ₀ : 0 < μ₀) (hSbad : S ⊆ robustBad δ F θ T)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hproj : ∀ t ∈ S, ∃ m : ℝ, μ₀ ≤ |m| ∧ bourgainProj t = linForm (m • (cU + (sgn * f t) • cV))) :
    |formDet cU cV| * θ * (δ / 2) ^ (-c) * ((A'.card : ℝ) ^ 2 * (B'.card : ℝ) ^ 2 * F.card) ≤
      4 * ((cellSpan cU : ℝ) ^ 3 * cellSpan cV) * (T / δ) * ((A' + B').card : ℝ) ^ 5 / μ₀ := by
  obtain ⟨t, ht, hexp⟩ := exists_ring_direction hring hδ hδ₀ hA' hset hvol hS hνS hf hfS hL hlip hCν
    hκR hκRκ hν hC
  obtain ⟨Gs, hGF, hθ, hGT⟩ := hSbad ht
  obtain ⟨m, hm, hpm⟩ := hproj t ht
  have hm0 : m ≠ 0 := fun h => by rw [h, abs_zero] at hm; linarith
  have hvolG := volume_linForm_le_of_projVol hm0 hpm hGT
  have hmpos : 0 < |m| := abs_pos.2 hm0
  have hbound : |formDet cU cV| * θ * (δ / 2) ^ (-c) * ((A'.card : ℝ) ^ 2 * (B'.card : ℝ) ^ 2 * F.card) ≤
      4 * ((cellSpan cU : ℝ) ^ 3 * cellSpan cV) * (T / δ) * ((A' + B').card : ℝ) ^ 5 / |m| := by
    rcases hsgn with rfl | rfl
    · rw [one_mul] at hvolG
      exact robustProjection_ringExpansion_bound hδ hFU hFV hAB hGF hθ.le hT hmpos hvolG hexp.le
    · rw [neg_one_mul, neg_smul, ← sub_eq_add_neg] at hvolG
      exact robustProjection_ringExpansion_bound_neg hδ hFU hFV hAB hA' hB' hGF hθ.le hT hmpos hvolG hexp.le
  refine hbound.trans (div_le_div_of_nonneg_left ?_ hμ₀ hm)
  positivity

/-! ### The Möbius pieces -/

section Mobius

variable {t₁ t₂ t₃ : ℝ}

theorem bourgainProj_eq_mob_linForm (h12 : t₁ ≠ t₂) (h13 : t₃ ≠ t₁) (h23 : t₃ ≠ t₂) {t : ℝ}
    (ht : t ≠ t₂) :
    bourgainProj t =
      linForm (mobM t₂ t₃ t • (coordC t₁ t₂ t₃ + (1 * mobX t₁ t₂ t₃ t) • coordC t₂ t₁ t₃)) := by
  funext z
  rw [proj_eq_mob h12 h13 h23 ht z, coordU_eq_linForm, coordU_eq_linForm]
  simp only [linForm, coordC, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  ring

theorem bourgainProj_eq_mob_linForm_neg (h12 : t₁ ≠ t₂) (h13 : t₃ ≠ t₁) (h23 : t₃ ≠ t₂) {t : ℝ}
    (ht : t ≠ t₂) :
    bourgainProj t =
      linForm (mobM t₂ t₃ t • (coordC t₁ t₂ t₃ + (-1 * -mobX t₁ t₂ t₃ t) • coordC t₂ t₁ t₃)) := by
  rw [neg_one_mul, neg_neg, ← one_mul (mobX t₁ t₂ t₃ t)]
  exact bourgainProj_eq_mob_linForm h12 h13 h23 ht

theorem abs_mobK_ge {ρ : ℝ} (ht₁ : t₁ ∈ Icc (-1 : ℝ) 1) (ht₃ : t₃ ∈ Icc (-1 : ℝ) 1) (h13 : t₃ ≠ t₁)
    (h23 : ρ ≤ |t₃ - t₂|) : ρ / 2 ≤ |mobK t₁ t₂ t₃| := by
  have hpos : 0 < |t₃ - t₁| := abs_pos.2 (sub_ne_zero.2 h13)
  have a31 : |t₃ - t₁| ≤ 2 := by rw [abs_le]; constructor <;> linarith [ht₁.1, ht₁.2, ht₃.1, ht₃.2]
  rw [mobK, abs_div, le_div_iff₀ hpos]
  rcases le_or_gt 0 ρ with h | h
  · nlinarith [mul_le_mul_of_nonneg_left a31 (show 0 ≤ ρ / 2 by linarith)]
  · nlinarith [abs_nonneg (t₃ - t₂), abs_nonneg (t₃ - t₁)]

/-- The Möbius factor `m(t) = (t − t₂)/(t₃ − t₂)` is bounded below on the first region. -/
theorem abs_mobM_ge {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ht₁ : t₁ ∈ Icc (-1 : ℝ) 1)
    (ht₂ : t₂ ∈ Icc (-1 : ℝ) 1) (ht₃ : t₃ ∈ Icc (-1 : ℝ) 1) (h12 : ρ ≤ |t₂ - t₁|)
    (h13 : ρ ≤ |t₃ - t₁|) (h23 : ρ ≤ |t₃ - t₂|) {t : ℝ} (ht : t ∈ regionA t₁ t₂ t₃) :
    ρ ^ 2 / 6 ≤ |mobM t₂ t₃ t| := by
  have n13 : t₃ ≠ t₁ := fun h => by rw [h, sub_self, abs_zero] at h13; linarith
  have n23 : t₃ ≠ t₂ := fun h => by rw [h, sub_self, abs_zero] at h23; linarith
  have hk := abs_mobK_ge ht₁ ht₃ n13 h23
  have hlow := le_abs_sub_of_mem_regionA n13 n23 ht
  set k := |mobK t₁ t₂ t₃|
  have hk0 : 0 < k := by linarith [show 0 < ρ / 2 by positivity]
  have h12' : ρ ≤ |t₁ - t₂| := by rwa [abs_sub_comm]
  have hk3 : ρ / 3 ≤ k / (1 + k) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have htt : ρ ^ 2 / 3 ≤ |t - t₂| := by
    calc ρ ^ 2 / 3 = ρ / 3 * ρ := by ring
      _ ≤ k / (1 + k) * |t₁ - t₂| := mul_le_mul hk3 h12' hρ.le (by positivity)
      _ = k * |t₁ - t₂| / (1 + k) := by ring
      _ ≤ |t - t₂| := hlow
  have hpos : 0 < |t₃ - t₂| := hρ.trans_le h23
  have a32 : |t₃ - t₂| ≤ 2 := by rw [abs_le]; constructor <;> linarith [ht₂.1, ht₂.2, ht₃.1, ht₃.2]
  rw [mobM, abs_div, le_div_iff₀ hpos]
  have : ρ ^ 2 / 6 * |t₃ - t₂| ≤ ρ ^ 2 / 6 * 2 := mul_le_mul_of_nonneg_left a32 (by positivity)
  linarith

/-- The expansion constant of the Möbius parameter on `[−1,1]`. -/
theorem mobLip_ge {ρ : ℝ} (hρ : 0 < ρ) (ht₁ : t₁ ∈ Icc (-1 : ℝ) 1) (ht₃ : t₃ ∈ Icc (-1 : ℝ) 1)
    (h12 : ρ ≤ |t₂ - t₁|) (h13 : t₃ ≠ t₁) (h23 : ρ ≤ |t₃ - t₂|) :
    ρ ^ 2 / 8 ≤ |mobK t₁ t₂ t₃| * |t₁ - t₂| / 4 := by
  have hk := abs_mobK_ge ht₁ ht₃ h13 h23
  have h12' : ρ ≤ |t₁ - t₂| := by rwa [abs_sub_comm]
  have : ρ / 2 * ρ ≤ |mobK t₁ t₂ t₃| * |t₁ - t₂| := mul_le_mul hk h12' hρ.le (by positivity)
  linarith

theorem isCompact_regionA_piece (h12 : t₁ ≠ t₂) (h13 : t₃ ≠ t₁) (h23 : t₃ ≠ t₂) {B J : Set ℝ}
    (hB : IsClosed B) (hJ : IsClosed J) :
    IsCompact (B ∩ (regionA t₁ t₂ t₃ ∩ mobX t₁ t₂ t₃ ⁻¹' J)) := by
  have hsub : regionA t₁ t₂ t₃ ⊆ {t | t ≠ t₂} := fun t ht => ne_of_mem_regionA h12 h13 h23 ht
  have hc : IsClosed (regionA t₁ t₂ t₃ ∩ mobX t₁ t₂ t₃ ⁻¹' J) :=
    ((continuousOn_mobX t₁ t₂ t₃).mono hsub).preimage_isClosed_of_isClosed
      (isClosed_regionA _ _ _) hJ
  exact (isCompact_regionA t₁ t₂ t₃).of_isClosed_subset (hB.inter hc) fun t ht => ht.2.1

end Mobius

end Kolmogorov.PointToSet
