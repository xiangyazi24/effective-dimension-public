/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSPropA7ProjectionContradiction

/-!
# Orponen–Shmerkin, Proposition A.7

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Proposition A.7 (text l. 2855–2947).

Statement (near-incidence form, level `k`, `δ = 2⁻ᵏ`). Given `0 < s < 1` and `0 < τ ≤ 1` and an incidence
slack `c₀`, there is `η > 0` such that for all `k` large: if `Y ⊆ [0, 2ᵏ)` is a `(δ, τ, δ^{-η})`-set, each
`X_y ⊆ [0, 4·2ᵏ)` is a `(δ, s, δ^{-η})`-set, and each `T(x, y)` is a `(δ, s, δ^{-η})`-set of tubes `(a, b)`
(the line `X = aδ Y + bδ`, `|a| ≤ 2ᵏ`, `|b| ≤ 6·2ᵏ`) near-incident to `(x, y)` in the sense of (A.37),
`|a y + b 2ᵏ − x 2ᵏ| ≤ c₀ 2ᵏ`, then the union of all `T(x, y)` has more than `δ^{-2s-η}` tubes.

Proof as printed: by contradiction; Lemma 2.7 (`exists_small_nonconc_subset`) trims every `X_y` and `T(x, y)`
to size `≈ δ^{-s}`; the rows `T(y)` are `(δ, 2s)`-sets of size `≈ δ^{-2s}` (`row_union_nonconc`); the refinement
`E`, `Y'` (`exists_refinement`); and the contradiction with He's projection theorem (`robust_projection`,
through `os_prop_A7_projectionContradiction`). The constants are polynomials in `δ^{-η}` of degree `≤ 10`, absorbed by choosing
`η ≤ ε/20`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

theorem exists_side_lt {δ : ℝ} (hδ : 0 < δ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, FrostmanDyadic.side k < δ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨n, fun k hk => lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) hn⟩

theorem ediv_box {k : ℕ} {v : ℤ} (h : |v| ≤ 6 * 2 ^ k) : -6 ≤ v / 2 ^ k ∧ v / 2 ^ k ≤ 6 := by
  have hD : (0 : ℤ) < 2 ^ k := by positivity
  rw [abs_le] at h
  constructor
  · have := Int.ediv_le_ediv hD (show -6 * 2 ^ k ≤ v by linarith)
    rwa [Int.mul_ediv_cancel _ hD.ne'] at this
  · have := Int.ediv_le_ediv hD h.2
    rwa [Int.mul_ediv_cancel _ hD.ne'] at this

/-- A set in the box `[-6·2ᵏ, 6·2ᵏ]²` meets at most `169` unit cells. -/
theorem card_anc0_le {k : ℕ} {P : Finset (ℤ × ℤ)}
    (hP : ∀ p ∈ P, |p.1| ≤ 6 * 2 ^ k ∧ |p.2| ≤ 6 * 2 ^ k) : ((P.image (osAnc 0 k)).card : ℝ) ≤ 169 := by
  have hsub : P.image (osAnc 0 k) ⊆ Finset.Icc (-6 : ℤ) 6 ×ˢ Finset.Icc (-6 : ℤ) 6 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    rw [osAnc_eq_div (Nat.sub_zero k) p, mem_product, mem_Icc, mem_Icc]
    exact ⟨ediv_box (hP p hp).1, ediv_box (hP p hp).2⟩
  have h := card_le_card hsub
  rw [card_product, Int.card_Icc] at h
  have : (P.image (osAnc 0 k)).card ≤ 169 := by simpa using h
  exact_mod_cast this

theorem nonconc_of_le_const {n : ℕ} {s C C' : ℝ} {S : Finset (ℤ × ℤ)}
    (hS : IsDyadicNonconcentrated n s C S) (hCC' : C ≤ C') : IsDyadicNonconcentrated n s C' S := by
  obtain ⟨hne, hs, hC, hcount⟩ := hS
  refine ⟨hne, hs, hC.trans hCC', fun l hl Q => (hcount l hl Q).trans ?_⟩
  have := Real.rpow_nonneg (FrostmanDyadic.side_pos l).le s
  gcongr

/-- `a D^m ≤ b D^n` for `1 ≤ D`, `0 ≤ a ≤ b`, `m ≤ n`. -/
theorem mul_pow_le_mul_pow {a b D : ℝ} (hD : 1 ≤ D) (ha : 0 ≤ a) (hab : a ≤ b) {m n : ℕ} (hmn : m ≤ n) :
    a * D ^ m ≤ b * D ^ n :=
  mul_le_mul hab (pow_le_pow_right₀ hD hmn) (by positivity) (ha.trans hab)

/-- **Orponen–Shmerkin, Proposition A.7** (near-incidence form). -/
theorem os_prop_A7 {s τ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (c₀ : ℕ) :
    ∃ η > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (Y : Finset ℤ) (X : ℤ → Finset ℤ) (Tz : ℤ × ℤ → Finset (ℤ × ℤ)),
      IsDyadicNonconcentrated k τ (FrostmanDyadic.side k ^ (-η)) (Y.image fun y => (y, (0 : ℤ))) →
      (∀ y ∈ Y, 0 ≤ y ∧ y < 2 ^ k) →
      (∀ y ∈ Y, IsDyadicNonconcentrated k s (FrostmanDyadic.side k ^ (-η))
          ((X y).image fun x => (x, (0 : ℤ))) ∧ ∀ x ∈ X y, 0 ≤ x ∧ x < 4 * 2 ^ k) →
      (∀ y ∈ Y, ∀ x ∈ X y, IsDyadicNonconcentrated k s (FrostmanDyadic.side k ^ (-η)) (Tz (x, y)) ∧
        ∀ T ∈ Tz (x, y), |T.1| ≤ 2 ^ k ∧ |T.2| ≤ 6 * 2 ^ k ∧
          |T.1 * y + T.2 * 2 ^ k - x * 2 ^ k| ≤ (c₀ : ℤ) * 2 ^ k) →
      FrostmanDyadic.side k ^ (-(2 * s + η)) <
        ((Y.biUnion fun y => (X y).biUnion fun x => Tz (x, y)).card : ℝ) := by
  classical
  obtain ⟨ε, ηR, δ₀, hε, hεη, -, hδ₀, -, hR⟩ :=
    robust_projection hτ0 hτ1 (by linarith : (0 : ℝ) < 2 * s) (by linarith : 2 * s ≤ 2)
      (by linarith : (0 : ℝ) < 1 - s) (by linarith : 1 - s ≤ 2)
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 2 * c₀ + 4 := ⟨_, rfl⟩
  have hW4 : 4 ≤ W := by rw [hW]; have : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _; linarith
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = 2 * 9216 * 2048 * W ^ 4 * 169 ^ 2 := ⟨_, rfl⟩
  obtain ⟨δ₁, hδ₁, -, hK⟩ := eventually_le_rpow_neg Kc (show 0 < ε / 2 by positivity)
  obtain ⟨k₀, hk₀⟩ := exists_side_lt (lt_min hδ₀ hδ₁)
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min (ε / 20) ((1 - s) / 2) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; exact lt_min (by positivity) (by linarith)
  have hηε : η ≤ ε / 20 := hηdef ▸ min_le_left _ _
  have hηs : η ≤ 1 - s := by have := hηdef ▸ min_le_right (ε / 20) ((1 - s) / 2); linarith
  refine ⟨η, hη, k₀, fun k hk Y X Tz hY hY01 hX hT => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = FrostmanDyadic.side k := ⟨_, rfl⟩
  rw [← hδdef] at hcon hY hX hT
  have hδ0 : 0 < δ := hδdef ▸ FrostmanDyadic.side_pos k
  have hδP : δ * (2 : ℝ) ^ k = 1 := hδdef ▸ side_mul_two_pow k
  have hδ1 : δ ≤ 1 := by have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num); nlinarith
  have hδlt : δ < min δ₀ δ₁ := hδdef ▸ hk₀ k hk
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = δ ^ (-η) := ⟨_, rfl⟩
  rw [← hDdef] at hY hX hT
  have hD1 : 1 ≤ D := hDdef ▸ one_le_rpow_neg hδ0 hδ1 hη.le
  have hD0 : 0 < D := by linarith
  -- the master inequality `Kc D^10 ≤ (δ/8)^{-ε}`
  have hmaster : Kc * D ^ 10 ≤ (δ / 8) ^ (-ε) := by
    have h10 : D ^ 10 ≤ δ ^ (-(ε / 2)) := by
      rw [hDdef, rpow_pow_eq hδ0]
      exact Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by push_cast; linarith)
    have hKc' : Kc ≤ δ ^ (-(ε / 2)) := hK δ hδ0 (hδlt.trans_le (min_le_right _ _))
    have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
    calc Kc * D ^ 10 ≤ δ ^ (-(ε / 2)) * δ ^ (-(ε / 2)) :=
          mul_le_mul hKc' h10 (by positivity) (by positivity)
      _ = δ ^ (-ε) := by rw [← Real.rpow_add hδ0]; congr 1; ring
      _ ≤ (δ / 8) ^ (-ε) := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  -- Lemma 2.7 on the `X_y` and the `T(x, y)`
  have hXs : ∀ y ∈ Y, ∃ K ⊆ (X y).image (fun x => (x, (0 : ℤ))), IsDyadicNonconcentrated k s (2 * D) K ∧
      (K.card : ℝ) * δ ^ s ≤ (((X y).image (fun x => (x, (0 : ℤ)))).image (osAnc 0 k)).card ∧
      1 ≤ 2 * D * δ ^ s * K.card := fun y hy => by
    have := exists_small_nonconc_subset (hX y hy).1; rwa [← hδdef] at this
  choose! KX hKXsub hKX using hXs
  have hTs : ∀ z : ℤ × ℤ, z.2 ∈ Y → z.1 ∈ X z.2 → ∃ K ⊆ Tz z, IsDyadicNonconcentrated k s (2 * D) K ∧
      (K.card : ℝ) * δ ^ s ≤ ((Tz z).image (osAnc 0 k)).card ∧ 1 ≤ 2 * D * δ ^ s * K.card :=
    fun z hy hx => by
      have := exists_small_nonconc_subset (hT z.2 hy z.1 hx).1; rwa [← hδdef] at this
  choose! KT hKTsub hKT using hTs
  obtain ⟨X', hX'⟩ : ∃ X' : ℤ → Finset ℤ, X' = fun y => (X y).filter fun x => (x, (0 : ℤ)) ∈ KX y :=
    ⟨_, rfl⟩
  have hmemX' : ∀ y x, x ∈ X' y ↔ x ∈ X y ∧ (x, (0 : ℤ)) ∈ KX y := fun y x => by
    rw [hX', mem_filter]
  have hinj : Function.Injective fun x : ℤ => (x, (0 : ℤ)) := fun a b h => (Prod.ext_iff.mp h).1
  have himg : ∀ y ∈ Y, ((X' y).image fun x => (x, (0 : ℤ))) = KX y := by
    intro y hy; ext p
    simp only [mem_image, hmemX']
    constructor
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩; exact hx
    · intro hp
      obtain ⟨x, hx, rfl⟩ := mem_image.mp (hKXsub y hy hp)
      exact ⟨x, ⟨hx, hp⟩, rfl⟩
  have hX'card : ∀ y ∈ Y, ((X' y).card : ℝ) = (KX y).card := fun y hy => by
    rw [← himg y hy, card_image_of_injective _ hinj]
  -- the box bounds give `≤ 169` unit cells
  have hNX : ∀ y ∈ Y, ((X' y).card : ℝ) * δ ^ s ≤ 169 := by
    intro y hy
    rw [hX'card y hy]
    refine (hKX y hy).2.1.trans (card_anc0_le fun p hp => ?_)
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    have := (hX y hy).2 x hx
    refine ⟨?_, by simp⟩
    rw [abs_of_nonneg this.1]; linarith
  have hNT : ∀ y ∈ Y, ∀ x ∈ X y, ((KT (x, y)).card : ℝ) * δ ^ s ≤ 169 := by
    intro y hy x hx
    refine (hKT (x, y) hy hx).2.1.trans (card_anc0_le fun p hp => ?_)
    obtain ⟨h1, h2, -⟩ := (hT y hy x hx).2 p hp
    exact ⟨h1.trans (by have : (0 : ℤ) ≤ 2 ^ k := by positivity
                        linarith), h2⟩
  -- the rows
  obtain ⟨G, hG⟩ : ∃ G : ℤ → Finset (ℤ × ℤ), G = fun y => (X' y).biUnion fun x => KT (x, y) := ⟨_, rfl⟩
  have hmemG : ∀ y T, T ∈ G y ↔ ∃ x ∈ X' y, T ∈ KT (x, y) := fun y T => by rw [hG, mem_biUnion]
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 4 * W * D ^ 2 := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = 16 * W ^ 2 * 169 ^ 2 * D ^ 4 := ⟨_, rfl⟩
  have hrowY : ∀ y ∈ Y, 1 ≤ C₁ * δ ^ (2 * s) * (G y).card ∧
      IsDyadicNonconcentrated k (2 * s) C₂ (G y) := by
    intro y hy
    have hX'nc : IsDyadicNonconcentrated k s (2 * D) ((X' y).image fun x => (x, (0 : ℤ))) := by
      rw [himg y hy]; exact (hKX y hy).1
    have hXlow : 1 ≤ 2 * D * δ ^ s * (X' y).card := by rw [hX'card y hy]; exact (hKX y hy).2.2
    have hr := row_union_nonconc (C := 2 * D) (N := 169) hs0.le (by positivity) (c₀ := c₀)
      (hY01 y hy).1 (hY01 y hy).2 hX'nc (by rwa [← hδdef]) (by rw [← hδdef]; exact hNX y hy)
      (fun x => KT (x, y)) (fun x hx => by
        have hx' := ((hmemX' y x).mp hx).1
        obtain ⟨h1, -, h3⟩ := hKT (x, y) hy hx'
        refine ⟨h1, by rwa [← hδdef], by rw [← hδdef]; exact hNT y hy x hx', fun T hT' => ?_⟩
        exact ((hT y hy x hx').2 T (hKTsub (x, y) hy hx' hT')).2.2)
    rw [← hδdef] at hr
    have hc : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
    rw [hG]
    refine ⟨hr.1.trans ?_, nonconc_of_le_const hr.2 ?_⟩
    · have : (2 * (c₀ : ℝ) + 1) * (2 * D) ^ 2 ≤ C₁ := by rw [hC₁, hW]; nlinarith [sq_nonneg D]
      have h0 : 0 ≤ δ ^ (2 * s) * ((X' y).biUnion fun x => KT (x, y)).card := by positivity
      nlinarith
    · rw [hC₂, hW]
      have hD4 : 0 ≤ D ^ 4 := by positivity
      have : (2 * (c₀ : ℝ) + 4) * (2 * c₀ + 1) * (2 * D) ^ 4 * 169 ^ 2 =
          ((2 * c₀ + 4) * (2 * c₀ + 1)) * (16 * 169 ^ 2 * D ^ 4) := by ring
      rw [this]
      have h1 : (2 * (c₀ : ℝ) + 4) * (2 * c₀ + 1) ≤ (2 * c₀ + 4) ^ 2 := by nlinarith
      calc ((2 * (c₀ : ℝ) + 4) * (2 * c₀ + 1)) * (16 * 169 ^ 2 * D ^ 4)
          ≤ (2 * c₀ + 4) ^ 2 * (16 * 169 ^ 2 * D ^ 4) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 16 * (2 * c₀ + 4) ^ 2 * 169 ^ 2 * D ^ 4 := by ring
  -- the refinement
  set Tall := Y.biUnion fun y => (X y).biUnion fun x => Tz (x, y) with hTall
  have hTallD : (Tall.card : ℝ) * δ ^ (2 * s) ≤ D := by
    calc (Tall.card : ℝ) * δ ^ (2 * s) ≤ δ ^ (-(2 * s + η)) * δ ^ (2 * s) :=
          mul_le_mul_of_nonneg_right hcon (by positivity)
      _ = D := by rw [hDdef, ← Real.rpow_add hδ0]; congr 1; ring
  have hGT : ∀ y ∈ Y, G y ⊆ Tall := by
    intro y hy T hT'
    obtain ⟨x, hx, hTx⟩ := (hmemG y T).mp hT'
    have hx' := ((hmemX' y x).mp hx).1
    exact mem_biUnion.mpr ⟨y, hy, mem_biUnion.mpr ⟨x, hx', hKTsub (x, y) hy hx' hTx⟩⟩
  have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  obtain ⟨E, hET, Y', hY'Y, hY'ne, hY'nc, hEnc, hY'row⟩ :=
    exists_refinement (C := D) (C₁ := C₁) (C₂ := C₂) hD0 hC₁0 hC₂0 hY Tall G
      (fun y hy => ⟨hGT y hy, (hrowY y hy).2, by rw [← hδdef]; exact (hrowY y hy).1⟩) (by rw [← hδdef]; exact hTallD)
  rw [← hδdef] at hY'row
  -- the box of the tubes
  have hTbox : ∀ T ∈ Tall, |T.1| ≤ 2 ^ k ∧ |T.2| ≤ 6 * 2 ^ k := by
    intro T hT'
    obtain ⟨y, hy, hT''⟩ := mem_biUnion.mp hT'
    obtain ⟨x, hx, hTx⟩ := mem_biUnion.mp hT''
    obtain ⟨h1, h2, -⟩ := (hT y hy x hx).2 T hTx
    exact ⟨h1, h2⟩
  -- constant bookkeeping
  have hW1 : 1 ≤ W := by linarith
  have hWW : ∀ i : ℕ, i ≤ 4 → W ^ i ≤ W ^ 4 := fun i hi => pow_le_pow_right₀ hW1 hi
  have hKcge : ∀ a : ℝ, 0 ≤ a → a ≤ 2 * 9216 * 2048 * 169 ^ 2 → ∀ i : ℕ, i ≤ 4 → a * W ^ i ≤ Kc := by
    intro a ha haK i hi
    rw [hKc]
    calc a * W ^ i ≤ (2 * 9216 * 2048 * 169 ^ 2) * W ^ 4 :=
          mul_le_mul haK (hWW i hi) (by positivity) (by positivity)
      _ = 2 * 9216 * 2048 * W ^ 4 * 169 ^ 2 := by ring
  have hbound : ∀ a : ℝ, 0 ≤ a → a ≤ 2 * 9216 * 2048 * 169 ^ 2 → ∀ i m : ℕ, i ≤ 4 → m ≤ 10 →
      a * W ^ i * D ^ m ≤ (δ / 8) ^ (-ε) := by
    intro a ha haK i m hi hm
    exact (mul_pow_le_mul_pow hD1 (by positivity) (hKcge a ha haK i hi) hm).trans hmaster
  refine os_prop_A7_projectionContradiction hs0 hs1 hτ0.le hτ1 hε hεη hR (hδdef ▸ hδlt.trans_le (min_le_left _ _))
    (c₀ := c₀) (η := η) (N := 169) (CE := 8 * D ^ 2 * C₁ ^ 2 * C₂) (CY := 4 * D * C₁ * D)
    (C₁ := 4 * C₁) (C₃ := 4 * D * C₁) hηs E Y' hY'ne (fun y hy => hY01 y (hY'Y hy)) hY'nc ?_ hEnc ?_
    (fun T hT' => hTbox T (hET hT')) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hC₁]
    have e : 4 * D * (4 * W * D ^ 2) * D = (16 * W) * D ^ 4 := by ring
    rw [e]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hD1)
  · rw [hC₁, hC₂]
    have : (1 : ℝ) ≤ D ^ 10 := one_le_pow₀ hD1
    have hW' : (1 : ℝ) ≤ W ^ 4 := one_le_pow₀ hW1
    have e : 8 * D ^ 2 * (4 * W * D ^ 2) ^ 2 * (16 * W ^ 2 * 169 ^ 2 * D ^ 4) =
        (2048 * 169 ^ 2) * W ^ 4 * D ^ 10 := by ring
    rw [e]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hW') this
  · rw [hδdef] at hcon
    calc (E.card : ℝ) ≤ Tall.card := by exact_mod_cast card_le_card hET
      _ ≤ _ := hcon
  · intro y hy
    obtain ⟨h1, h2⟩ := hY'row y hy
    refine ⟨E.filter fun T' => T' ∈ G y, filter_subset _ _, by rw [← hδdef]; linarith, by linarith,
      X' y, by rw [← hδdef]; exact hNX y (hY'Y hy), fun T hT' => ?_⟩
    obtain ⟨x, hx, hTx⟩ := (hmemG y T).mp (mem_filter.mp hT').2
    have hx' := ((hmemX' y x).mp hx).1
    exact ⟨x, hx, ((hT y (hY'Y hy) x hx').2 T (hKTsub (x, y) (hY'Y hy) hx' hTx)).2.2⟩
  · rw [← hδdef, hC₁, hC₂]
    have e : 9216 * (8 * D ^ 2 * (4 * W * D ^ 2) ^ 2 * (16 * W ^ 2 * 169 ^ 2 * D ^ 4)) =
        (9216 * 2048 * 169 ^ 2) * W ^ 4 * D ^ 10 := by ring
    rw [e]; exact hbound _ (by positivity) (by norm_num) 4 10 le_rfl le_rfl
  · rw [← hδdef, hC₁]
    have e : 12 * (4 * D * (4 * W * D ^ 2) * D) = 192 * W ^ 1 * D ^ 4 := by ring
    rw [e]; exact hbound _ (by positivity) (by norm_num) 1 4 (by norm_num) (by norm_num)
  · rw [← hδdef, hC₁]
    have e : 4 * D * (4 * W * D ^ 2) = 16 * W ^ 1 * D ^ 3 := by ring
    have hb := hbound (2 * 16) (by positivity) (by norm_num) 1 3 (by norm_num) (by norm_num)
    have hpos : 0 < (δ / 8) ^ ε := Real.rpow_pos_of_pos (by positivity) ε
    have hinv : (δ / 8) ^ (-ε) * (δ / 8) ^ ε = 1 := by
      rw [← Real.rpow_add (by positivity)]; simp
    rw [e]
    have : 2 * 16 * W ^ 1 * D ^ 3 * (δ / 8) ^ ε ≤ 1 := by
      calc 2 * 16 * W ^ 1 * D ^ 3 * (δ / 8) ^ ε ≤ (δ / 8) ^ (-ε) * (δ / 8) ^ ε :=
            mul_le_mul_of_nonneg_right hb hpos.le
        _ = 1 := hinv
    have h0 : 0 < 16 * W ^ 1 * D ^ 3 * (δ / 8) ^ ε := by positivity
    linarith
  · rw [← hδdef, hC₁]
    have hc : (c₀ : ℝ) + 4 ≤ W := by rw [hW]; have : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _; linarith
    have hc0 : (0 : ℝ) ≤ (c₀ : ℝ) + 4 := by positivity
    have e : 4 * (169 : ℝ) ^ 2 * ((c₀ : ℝ) + 4) ^ 2 * (4 * (4 * W * D ^ 2)) =
        (64 * 169 ^ 2) * (((c₀ : ℝ) + 4) ^ 2 * W) * D ^ 2 := by ring
    rw [e]
    have hcW : ((c₀ : ℝ) + 4) ^ 2 * W ≤ W ^ 3 := by
      have := pow_le_pow_left₀ hc0 hc 2
      calc ((c₀ : ℝ) + 4) ^ 2 * W ≤ W ^ 2 * W := mul_le_mul_of_nonneg_right this (by linarith)
        _ = W ^ 3 := by ring
    calc (64 * 169 ^ 2) * (((c₀ : ℝ) + 4) ^ 2 * W) * D ^ 2 ≤ (64 * 169 ^ 2) * W ^ 3 * D ^ 2 := by
          gcongr
      _ ≤ (δ / 8) ^ (-ε) := hbound _ (by positivity) (by norm_num) 3 2 (by norm_num) (by norm_num)

end

end Kolmogorov.PointToSet
