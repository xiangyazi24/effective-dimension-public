/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RW66
import EffectiveDimension.Distance.RW67
import EffectiveDimension.Distance.RW47

/-!
# Ren–Wang, §6: semi-well-spaced blocks in the multiscale induction

For the block family of `RW67Blocks`: the semi-well-spaced hypothesis `OSSemiSpaced` (from
`RW66`) together with a size lower bound `OSSizeLower` passes to the part of `P` in a cell and to
uniform subsets, and gives the coarse one-block bound through `rw_cor_47` (`rw67_coarse_semi`):
for the configuration `(P_Δ, T_Δ)` of OS Proposition 5.2 at a block of length `m`,

  `c 2^{-36 m / L₀} 2^{(s + t') m / 2} M_Δ ≤ |T_Δ|`, `t' = min(t, 2 - s)`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- Every level-`a` cell of `P` holds at least `2^{t (b - a)} / C` level-`b` cells of `P`. -/
def OSSizeLower (a b N : ℕ) (t C : ℝ) (P : Finset (ℤ × ℤ)) : Prop :=
  ∀ Q ∈ P.image (osAnc a N), (2 : ℝ) ^ (t * ((b - a : ℕ) : ℝ)) ≤ C * (osChildren a b N P Q).card

theorem OSSizeLower.filter {m a b N : ℕ} (hma : m ≤ a) (haN : a ≤ N) {t C : ℝ}
    {P : Finset (ℤ × ℤ)} (h : OSSizeLower a b N t C P) (R : ℤ × ℤ) :
    OSSizeLower a b N t C (P.filter fun p => osAnc m N p = R) := by
  intro Q hQ
  rw [osChildren_filter hma haN P R Q hQ]
  exact h Q (image_filter_subset _ _ _ _ _ hQ)

theorem OSSizeLower.of_uniform_subset {k Nf Nf'' : ℕ → ℕ} {r n N i : ℕ} {P P'' : Finset (ℤ × ℤ)}
    (hU : OSUniformOn k Nf r n N P) (hU'' : OSUniformOn k Nf'' r n N P'') (hsub : P'' ⊆ P)
    (hri : r ≤ i) (hin : i < n) {L t C : ℝ} (hC : 0 ≤ C) (hNf : (Nf i : ℝ) ≤ L * Nf'' i)
    (h : OSSizeLower (k i) (k (i + 1)) N t C P) : OSSizeLower (k i) (k (i + 1)) N t (L * C) P'' := by
  intro Q hQ
  have hQP := image_subset_image hsub hQ
  have h1 := h Q hQP
  rw [hU i hri hin Q hQP] at h1
  rw [hU'' i hri hin Q hQ]
  calc _ ≤ C * (Nf i : ℝ) := h1
    _ ≤ C * (L * Nf'' i) := mul_le_mul_of_nonneg_left hNf hC
    _ = _ := by ring

theorem OSSemiSpaced.of_uniform_subset {k Nf Nf'' : ℕ → ℕ} {r n N i : ℕ} {P P'' : Finset (ℤ × ℤ)}
    (hU : OSUniformOn k Nf r n N P) (hU'' : OSUniformOn k Nf'' r n N P'') (hsub : P'' ⊆ P)
    (hri : r ≤ i) (hin : i < n) {L s C : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hNf : (Nf i : ℝ) ≤ L * Nf'' i)
    (h : OSSemiSpaced (k i) (k (i + 1)) N s C P) :
    OSSemiSpaced (k i) (k (i + 1)) N s (L * C) P'' := by
  intro Q hQ l hl1 hl2 R'
  have hQP := image_subset_image hsub hQ
  have h1 := h Q hQP l hl1 hl2 R'
  have h2 : ((osChildren (k i) (k (i + 1)) N P'' Q).filter fun x => osAnc l (k (i + 1)) x = R') ⊆
      ((osChildren (k i) (k (i + 1)) N P Q).filter fun x => osAnc l (k (i + 1)) x = R') :=
    filter_subset_filter _ (osChildren_mono hsub _)
  rw [hU i hri hin Q hQP] at h1
  rw [hU'' i hri hin Q hQ]
  set a := FrostmanDyadic.side (l - k i) ^ (2 - s) with ha
  set b := FrostmanDyadic.side (l - k i) ^ s / FrostmanDyadic.side (k (i + 1) - k i) ^ s with hb
  have ha0 : 0 ≤ a := side_rpow_nonneg _ _
  have hb0 : 0 ≤ b := div_nonneg (side_rpow_nonneg _ _) (side_rpow_nonneg _ _)
  have hmax : max (a * Nf i) b ≤ L * max (a * Nf'' i) b := by
    rcases le_total (a * Nf'' i) b with hab | hab
    · rw [max_eq_right hab]
      refine max_le ?_ (le_mul_of_one_le_left hb0 hL)
      calc a * (Nf i : ℝ) ≤ a * (L * Nf'' i) := mul_le_mul_of_nonneg_left hNf ha0
        _ = L * (a * Nf'' i) := by ring
        _ ≤ L * b := mul_le_mul_of_nonneg_left hab (by linarith)
    · rw [max_eq_left hab]
      refine max_le ?_ ?_
      · calc a * (Nf i : ℝ) ≤ a * (L * Nf'' i) := mul_le_mul_of_nonneg_left hNf ha0
          _ = L * (a * Nf'' i) := by ring
      · calc b ≤ a * Nf'' i := hab
          _ ≤ L * (a * Nf'' i) := le_mul_of_one_le_left (by positivity) hL
  calc _ ≤ (((osChildren (k i) (k (i + 1)) N P Q).filter
        fun x => osAnc l (k (i + 1)) x = R').card : ℝ) := by exact_mod_cast card_le_card h2
    _ ≤ C * max (a * Nf i) b := h1
    _ ≤ C * (L * max (a * Nf'' i) b) := mul_le_mul_of_nonneg_left hmax hC
    _ = _ := by ring

private theorem coarse_constant_bounds {k CT C : ℝ}
    (hk : 1 ≤ k) (hCT : 1 ≤ CT) (hC : 1 ≤ C) :
    1 ≤ 64 * k ^ 5 * CT * C ∧
      C * (4 * k ^ 2) ≤ 64 * k ^ 5 * CT * C ∧
      16 * k ^ 3 * CT ≤ 64 * k ^ 5 * CT * C := by
  have hk5 : 1 ≤ k ^ 5 := one_le_pow₀ hk
  have hk25 : k ^ 2 ≤ k ^ 5 := pow_le_pow_right₀ hk (by norm_num)
  have hk35 : k ^ 3 ≤ k ^ 5 := pow_le_pow_right₀ hk (by norm_num)
  have hCT0 : 0 ≤ CT := zero_le_one.trans hCT
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hk50 : 0 ≤ k ^ 5 := zero_le_one.trans hk5
  have hbase : 64 * k ^ 5 ≤ 64 * k ^ 5 * CT :=
    le_mul_of_one_le_right (mul_nonneg (by norm_num) hk50) hCT
  refine ⟨?_, ?_, ?_⟩
  · have h : 1 ≤ 64 * k ^ 5 := by linarith only [hk5]
    exact (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h hCT) hC)
  · have h : 4 * k ^ 2 ≤ 64 * k ^ 5 := by linarith only [hk25, hk5]
    calc
      C * (4 * k ^ 2) ≤ C * (64 * k ^ 5 * CT) :=
        mul_le_mul_of_nonneg_left (h.trans hbase) hC0
      _ = _ := mul_comm _ _
  · have h : 16 * k ^ 3 ≤ 64 * k ^ 5 := by linarith only [hk35, hk5]
    exact (mul_le_mul_of_nonneg_right h hCT0).trans
      (le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by norm_num) hk50) hCT0) hC)

private theorem scaled_max_le {A B x y L : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hL : 1 ≤ L) (hxy : x ≤ L * y) :
    max (A * x) B ≤ L * max (A * y) B := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  refine max_le ?_ ((le_mul_of_one_le_left hB hL).trans
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hL0))
  calc
    A * x ≤ A * (L * y) := mul_le_mul_of_nonneg_left hxy hA
    _ = L * (A * y) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hL0

private theorem coarse_size_transfer {m : ℕ} {t tb C Ct L x y : ℝ}
    (ht : t ≤ tb) (hC : 0 ≤ C) (hy : 0 ≤ y)
    (hsize : (2 : ℝ) ^ (tb * (m : ℝ)) ≤ C * x)
    (hxy : x ≤ L * y) (hscale : C * L ≤ Ct) :
    (2 : ℝ) ^ (t * (m : ℝ)) ≤ Ct * y := by
  calc
    _ ≤ (2 : ℝ) ^ (tb * (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
    _ ≤ C * x := hsize
    _ ≤ C * (L * y) := mul_le_mul_of_nonneg_left hxy hC
    _ = (C * L) * y := (mul_assoc _ _ _).symm
    _ ≤ Ct * y := mul_le_mul_of_nonneg_right hscale hy

private theorem coarse_spacing_transfer {m : ℕ} {s C Ct L : ℝ}
    {P Q : Finset (ℤ × ℤ)} (hsub : Q ⊆ P)
    (hC : 0 ≤ C) (hL : 1 ≤ L) (hscale : C * L ≤ Ct)
    (hcard : (P.card : ℝ) ≤ L * Q.card)
    (hspace : ∀ r ≤ m, ∀ R, ((dyadicDescendants r m P R).card : ℝ) ≤
      C * max (FrostmanDyadic.side r ^ (2 - s) * P.card)
        (FrostmanDyadic.side r ^ s / FrostmanDyadic.side m ^ s)) :
    ∀ r ≤ m, ∀ R, ((dyadicDescendants r m Q R).card : ℝ) ≤
      Ct * max (FrostmanDyadic.side r ^ (2 - s) * Q.card)
        (FrostmanDyadic.side r ^ s / FrostmanDyadic.side m ^ s) := by
  intro r hr R
  let A := FrostmanDyadic.side r ^ (2 - s)
  let B := FrostmanDyadic.side r ^ s / FrostmanDyadic.side m ^ s
  have hA : 0 ≤ A := side_rpow_nonneg _ _
  have hB : 0 ≤ B := div_nonneg (side_rpow_nonneg _ _) (side_rpow_nonneg _ _)
  calc
    _ ≤ ((dyadicDescendants r m P R).card : ℝ) := by
      exact_mod_cast card_le_card (filter_subset_filter _ hsub)
    _ ≤ C * max (A * P.card) B := hspace r hr R
    _ ≤ C * (L * max (A * Q.card) B) :=
      mul_le_mul_of_nonneg_left (scaled_max_le hA hB hL hcard) hC
    _ = (C * L) * max (A * Q.card) B := (mul_assoc _ _ _).symm
    _ ≤ Ct * max (A * Q.card) B :=
      mul_le_mul_of_nonneg_right hscale (hB.trans (le_max_right _ _))

/-- **The coarse bound on a semi-well-spaced block**, through `rw_cor_47`. -/
theorem rw67_coarse_semi {L0 : ℕ} (hL0 : 2 ≤ L0) : ∃ c : ℝ, 0 < c ∧
    ∀ {K a b N : ℕ} {s tb CT C : ℝ} {P : Finset (ℤ × ℤ)} {R : ℤ × ℤ} {PΔ : Finset (ℤ × ℤ)}
      {TΔf : ℤ × ℤ → Finset (ℤ × ℤ)} {MΔ : ℕ},
      0 ≤ s → s ≤ 1 → s ≤ tb → 1 ≤ CT → 1 ≤ C → a ≤ b → P.Nonempty →
      (∀ p ∈ P, osAnc a N p = R) → OSSemiSpaced a b N s C P → OSSizeLower a b N tb C P →
      256 * ((K : ℝ) + 1) ^ 5 * CT * C ≤ (2 : ℝ) ^ (((b - a : ℕ) : ℝ) / L0 ^ 2) →
      PΔ ⊆ (P.image (osAnc b N)).image (osResc a b R) →
      ((((P.image (osAnc b N)).image (osResc a b R)).card : ℝ) ≤ 4 * ((K : ℝ) + 1) ^ 2 * PΔ.card) →
      PΔ.Nonempty → (∀ p ∈ PΔ, OSUnitCell (b - a) p) →
      (∀ p ∈ PΔ, (TΔf p).card = MΔ ∧
        IsDyadicNonconcentrated (b - a) s (16 * ((K : ℝ) + 1) ^ 3 * CT) (TΔf p) ∧
        ∀ U ∈ TΔf p, OSSlopeOK (b - a) U ∧ osMeets (b - a) p U) →
      c * (2 : ℝ) ^ (-(36 * ((b - a : ℕ) : ℝ)) / L0) *
          (2 : ℝ) ^ ((s + min tb (2 - s)) * ((b - a : ℕ) : ℝ) / 2) * MΔ ≤
        ((PΔ.biUnion TΔf).card : ℝ) := by
  classical
  obtain ⟨c, hc0, hcor⟩ := rw_cor_47 hL0
  refine ⟨c, hc0, ?_⟩
  intro K a b N s tb CT C P R PΔ TΔf MΔ hs hs1 hstb hCT hC hab hne hR hsp hsz hall hsub hPb hΔne
    hcell hT
  set m := b - a with hm
  set Pb := (P.image (osAnc b N)).image (osResc a b R) with hPbdef
  set K1 : ℝ := (K : ℝ) + 1 with hK1def
  have hK1 : 1 ≤ K1 := by have h := Nat.cast_nonneg (α := ℝ) K; linarith only [h]
  set Ct : ℝ := 64 * K1 ^ 5 * CT * C with hCt
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  obtain ⟨hCt1, hcc, htc⟩ := coarse_constant_bounds hK1 hCT hC
  have hL : 1 ≤ 4 * K1 ^ 2 := by
    have h : 1 ≤ K1 ^ 2 := one_le_pow₀ hK1
    linarith only [h]
  -- the cell `R` and the count of `P_b`
  obtain ⟨p0, hp0⟩ := hne
  have hRimg : R ∈ P.image (osAnc a N) := mem_image.mpr ⟨p0, hp0, hR p0 hp0⟩
  have hch := osChildren_root (b := b) hR
  have hPbc : Pb.card = (osChildren a b N P R).card := by
    rw [hPbdef, card_image_of_injective _ (osResc_injective a b R), hch]
  set t := min tb (2 - s) with ht
  have hst : s ≤ t := le_min hstb (by linarith only [hs1])
  have hst2 : s + t ≤ 2 := by have h := min_le_right tb (2 - s); linarith only [h]
  have httb : t ≤ tb := min_le_left _ _
  have hszR := hsz R hRimg
  rw [← hPbc] at hszR
  have hsize : (2 : ℝ) ^ (t * (m : ℝ)) ≤ Ct * PΔ.card :=
    coarse_size_transfer httb hC0 (Nat.cast_nonneg _) hszR hPb hcc
  have hspace : ∀ r ≤ m, ∀ Q, ((dyadicDescendants r m PΔ Q).card : ℝ) ≤
      Ct * max (FrostmanDyadic.side r ^ (2 - s) * PΔ.card)
        (FrostmanDyadic.side r ^ s / FrostmanDyadic.side m ^ s) :=
    coarse_spacing_transfer hsub hC0 hL hcc hPb (hsp.desc_resc hab hC0 hR)
  -- the tubes
  have hTnc : ∀ p ∈ PΔ, IsDyadicNonconcentrated m s Ct (TΔf p) ∧ (TΔf p).card = MΔ ∧
      ∀ U ∈ TΔf p, OSSlopeOK m U ∧ osMeets m p U := by
    intro p hp
    exact ⟨(hT p hp).2.1.mono_const htc, (hT p hp).1, (hT p hp).2.2⟩
  have hCtn : 4 * Ct ≤ (2 : ℝ) ^ ((m : ℝ) / L0 ^ 2) := by
    have e : 4 * Ct = 256 * K1 ^ 5 * CT * C := by rw [hCt]; ring
    rw [e]; exact hall
  have := hcor m s t Ct MΔ PΔ TΔf hs hs1 hst hst2 hCt1 hCtn hcell hΔne hTnc hsize hspace
  simpa only [mul_assoc] using this

end

end Kolmogorov.PointToSet
