/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RW67Semi

/-!
# Ren–Wang, §6: regular blocks and Theorem 6.1 as a predicate

RW Theorem 6.1 (text l. 1079–1118) is the Furstenberg estimate for (almost AD-)regular sets, taken
from Orponen–Shmerkin arXiv:2301.10199, Theorem 5.7, which is not in `papers/`. RW reduce their
Definition 1.4 to OS 2301.10199 Definition 4.2, which they quote as: `P` is a `(δ, t, C)`-set and
`|P ∩ p|_r ≤ C (R/r)^t` for `δ ≤ r ≤ R ≤ 1`, `p ∈ D_R(P)`. We state this dyadically (`OSRegular`)
and Theorem 6.1 at fixed parameters as the predicate `RWThm61 s ε η m₀`: RW Theorem 6.1 says that
for `0 < s ≤ 1` and `ε > 0` there are `η > 0` and `m₀` with `RWThm61 s ε η m₀`.

The block version `OSRegBlock` passes to the part of `P` in a cell and to uniform subsets, rescales to
`OSRegular`, and gives the coarse one-block bound `rw67_coarse_reg` from `RWThm61`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- OS 2301.10199 Definition 4.2, dyadic form: `P` (level-`m` cells) is an `(m, t, C)`-set and every
level-`l` cell holds at most `C 2^{t (l' - l)}` level-`l'` cells of `P`, `l ≤ l' ≤ m`. -/
def OSRegular (m : ℕ) (t C : ℝ) (P : Finset (ℤ × ℤ)) : Prop :=
  IsDyadicNonconcentrated m t C P ∧ ∀ l l', l ≤ l' → l' ≤ m → ∀ Q : ℤ × ℤ,
    ((((P.filter fun p => osAnc l m p = Q).image (osAnc l' m)).card : ℕ) : ℝ) ≤
      C * (2 : ℝ) ^ (t * ((l' - l : ℕ) : ℝ))

/-- **Ren–Wang, Theorem 6.1** at fixed parameters `s, ε, η, m₀` (`δ = 2^{-m}`, `δ^{-η} = 2^{ηm}`). -/
def RWThm61 (s ε η : ℝ) (m₀ : ℕ) : Prop :=
  ∀ t : ℝ, s ≤ t → t ≤ 2 - s → ∀ m : ℕ, m₀ ≤ m →
    ∀ (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (ℤ × ℤ)) (M : ℕ),
    (∀ p ∈ P, OSUnitCell m p) → OSRegular m t ((2 : ℝ) ^ (η * m)) P →
    (∀ p ∈ P, IsDyadicNonconcentrated m s ((2 : ℝ) ^ (η * m)) (Tf p) ∧ (Tf p).card = M ∧
      ∀ T ∈ Tf p, OSSlopeOK m T ∧ osMeets m p T) → 0 < M →
    (M : ℝ) * (2 : ℝ) ^ (((s + t) / 2 - ε) * m) ≤ ((P.biUnion Tf).card : ℝ)

/-- `OSRegular` between the levels `a ≤ b`, unrescaled. -/
def OSRegBlock (a b N : ℕ) (t C : ℝ) (P : Finset (ℤ × ℤ)) : Prop :=
  OSBetween a b N t C P ∧ ∀ Q ∈ P.image (osAnc a N), ∀ l l', a ≤ l → l ≤ l' → l' ≤ b →
    ∀ Q' : ℤ × ℤ, ((((osChildren a b N P Q).filter fun x => osAnc l b x = Q').image
      (osAnc l' b)).card : ℝ) ≤ C * (2 : ℝ) ^ (t * ((l' - l : ℕ) : ℝ))

theorem OSRegBlock.filter {m a b N : ℕ} (hma : m ≤ a) (haN : a ≤ N) {t C : ℝ}
    {P : Finset (ℤ × ℤ)} (h : OSRegBlock a b N t C P) (R : ℤ × ℤ) :
    OSRegBlock a b N t C (P.filter fun p => osAnc m N p = R) := by
  refine ⟨h.1.filter hma haN R, fun Q hQ l l' h1 h2 h3 Q' => ?_⟩
  rw [osChildren_filter hma haN P R Q hQ]
  exact h.2 Q (image_filter_subset _ _ _ _ _ hQ) l l' h1 h2 h3 Q'

theorem OSRegBlock.of_uniform_subset {k Nf Nf'' : ℕ → ℕ} {r n N i : ℕ} {P P'' : Finset (ℤ × ℤ)}
    (hU : OSUniformOn k Nf r n N P) (hU'' : OSUniformOn k Nf'' r n N P'') (hsub : P'' ⊆ P)
    (hri : r ≤ i) (hin : i < n) {L t C : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hNf : (Nf i : ℝ) ≤ L * Nf'' i) (h : OSRegBlock (k i) (k (i + 1)) N t C P) :
    OSRegBlock (k i) (k (i + 1)) N t (L * C) P'' := by
  refine ⟨h.1.of_uniform_subset hU hU'' hsub hri hin hC hNf, fun Q hQ l l' h1 h2 h3 Q' => ?_⟩
  have h4 := h.2 Q (image_subset_image hsub hQ) l l' h1 h2 h3 Q'
  have hs : 0 ≤ C * (2 : ℝ) ^ (t * ((l' - l : ℕ) : ℝ)) := by positivity
  calc _ ≤ ((((osChildren (k i) (k (i + 1)) N P Q).filter fun x => osAnc l (k (i + 1)) x = Q').image
        (osAnc l' (k (i + 1)))).card : ℝ) := by
        exact_mod_cast card_le_card (image_subset_image (filter_subset_filter _
          (osChildren_mono hsub _)))
    _ ≤ _ := h4
    _ ≤ L * (C * (2 : ℝ) ^ (t * ((l' - l : ℕ) : ℝ))) := le_mul_of_one_le_left hs hL
    _ = _ := by ring

/-- **Rescaling.** For `P` inside the level-`a` cell `R`, `S_R` of the level-`b` cells of `P` is
`OSRegular` at level `b - a`. -/
theorem OSRegBlock.regular_resc {a b N : ℕ} (hab : a ≤ b) {t C : ℝ} (ht : 0 ≤ t)
    (hC : 0 ≤ C) {P : Finset (ℤ × ℤ)} {R : ℤ × ℤ} (hR : ∀ p ∈ P, osAnc a N p = R)
    (hne : P.Nonempty) (h : OSRegBlock a b N t C P) :
    OSRegular (b - a) t C ((P.image (osAnc b N)).image (osResc a b R)) := by
  classical
  have hRimg : R ∈ P.image (osAnc a N) := by
    obtain ⟨p, hp⟩ := hne; exact mem_image.mpr ⟨p, hp, hR p hp⟩
  refine ⟨h.1.nonconc_resc hab ht hC hR hne, fun l l' hll' hl'm Q' => ?_⟩
  have hch := osChildren_root (b := b) hR
  have hinj := osResc_injective a b R
  have hcomm : ∀ (j : ℕ), j ≤ b - a → ∀ x, osAnc j (b - a) (osResc a b R x) =
      osResc a (a + j) R (osAnc (a + j) b x) := fun j hj x => osAnc_osResc (by omega) R x
  rw [filter_image, image_image]
  by_cases hex : ∃ x ∈ P.image (osAnc b N), osAnc l (b - a) (osResc a b R x) = Q'
  · obtain ⟨x0, -, hx0⟩ := hex
    have hfe : (P.image (osAnc b N)).filter (fun x => osAnc l (b - a) (osResc a b R x) = Q') =
        (P.image (osAnc b N)).filter (fun x => osAnc (a + l) b x = osAnc (a + l) b x0) := by
      apply filter_congr
      intro x _
      rw [hcomm l (hll'.trans hl'm), ← hx0, hcomm l (hll'.trans hl'm)]
      exact (osResc_injective a (a + l) R).eq_iff
    have him : ((P.image (osAnc b N)).filter
          (fun x => osAnc (a + l) b x = osAnc (a + l) b x0)).image
          (osAnc l' (b - a) ∘ osResc a b R) =
        (((P.image (osAnc b N)).filter
          (fun x => osAnc (a + l) b x = osAnc (a + l) b x0)).image
          (osAnc (a + l') b)).image (osResc a (a + l') R) := by
      rw [image_image]
      exact image_congr fun x _ => hcomm l' hl'm x
    rw [hfe, him, card_image_of_injective _ (osResc_injective _ _ R)]
    have := h.2 R hRimg (a + l) (a + l') (by omega) (by omega) (by omega) (osAnc (a + l) b x0)
    rw [hch] at this
    simpa only [show a + l' - (a + l) = l' - l by omega] using this
  · push Not at hex
    rw [filter_false_of_mem hex, image_empty, card_empty, Nat.cast_zero]
    positivity

theorem OSRegular.of_subset {m : ℕ} {t C L : ℝ} {P P' : Finset (ℤ × ℤ)} (h : OSRegular m t C P)
    (hsub : P' ⊆ P) (hne : P'.Nonempty) (hL : 1 ≤ L) (hcard : (P.card : ℝ) ≤ L * P'.card) :
    OSRegular m t (L * C) P' := by
  refine ⟨h.1.of_subset hsub hne hcard, fun l l' h1 h2 Q => ?_⟩
  have hC : 0 ≤ C := h.1.2.2.1
  have hs : 0 ≤ C * (2 : ℝ) ^ (t * ((l' - l : ℕ) : ℝ)) := by positivity
  calc _ ≤ ((((P.filter fun p => osAnc l m p = Q).image (osAnc l' m)).card : ℕ) : ℝ) := by
        exact_mod_cast card_le_card (image_subset_image (filter_subset_filter _ hsub))
    _ ≤ _ := h.2 l l' h1 h2 Q
    _ ≤ L * (C * (2 : ℝ) ^ (t * ((l' - l : ℕ) : ℝ))) := le_mul_of_one_le_left hs hL
    _ = _ := by ring

theorem OSRegular.mono_const {m : ℕ} {t C C' : ℝ} {P : Finset (ℤ × ℤ)} (h : OSRegular m t C P)
    (hCC' : C ≤ C') : OSRegular m t C' P := by
  refine ⟨h.1.mono_const hCC', fun l l' h1 h2 Q => (h.2 l l' h1 h2 Q).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hCC' (by positivity)

private theorem coarsePointConst_le {x C CT B : ℝ} (hx : 1 ≤ x) (hC : 1 ≤ C)
    (hCT : 1 ≤ CT) (hB : 64 * x ^ 5 * CT * C ≤ B) :
    4 * x ^ 2 * C ≤ B := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hpow : x ^ 2 ≤ x ^ 5 := pow_le_pow_right₀ hx (by norm_num)
  have hscale : 4 * x ^ 2 ≤ 64 * x ^ 5 :=
    mul_le_mul (by norm_num) hpow (pow_nonneg hx0 _) (by norm_num)
  calc
    4 * x ^ 2 * C ≤ 64 * x ^ 5 * C :=
      mul_le_mul_of_nonneg_right hscale (zero_le_one.trans hC)
    _ ≤ 64 * x ^ 5 * CT * C :=
      mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (mul_nonneg (by norm_num) (pow_nonneg hx0 _)) hCT)
        (zero_le_one.trans hC)
    _ ≤ B := hB

private theorem coarseTubeConst_le {x C CT B : ℝ} (hx : 1 ≤ x) (hC : 1 ≤ C)
    (hCT : 1 ≤ CT) (hB : 64 * x ^ 5 * CT * C ≤ B) :
    16 * x ^ 3 * CT ≤ B := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hpow : x ^ 3 ≤ x ^ 5 := pow_le_pow_right₀ hx (by norm_num)
  have hscale : 16 * x ^ 3 ≤ 64 * x ^ 5 :=
    mul_le_mul (by norm_num) hpow (pow_nonneg hx0 _) (by norm_num)
  calc
    16 * x ^ 3 * CT ≤ 64 * x ^ 5 * CT :=
      mul_le_mul_of_nonneg_right hscale (zero_le_one.trans hCT)
    _ ≤ 64 * x ^ 5 * CT * C :=
      le_mul_of_one_le_right
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hx0 _)) (zero_le_one.trans hCT)) hC
    _ ≤ B := hB

/-- **The coarse bound on a regular block**, from `RWThm61`. -/
theorem rw67_coarse_reg {s ε η : ℝ} {m₀ : ℕ} (h61 : RWThm61 s ε η m₀)
    {K a b N : ℕ} {tb CT C : ℝ} {P : Finset (ℤ × ℤ)} {R : ℤ × ℤ} {PΔ : Finset (ℤ × ℤ)}
    {TΔf : ℤ × ℤ → Finset (ℤ × ℤ)} {MΔ : ℕ}
    (hs : 0 ≤ s) (hstb : s ≤ tb) (htb : tb ≤ 2 - s) (hCT : 1 ≤ CT) (hC : 1 ≤ C) (hab : a ≤ b)
    (hm₀ : m₀ ≤ b - a) (hne : P.Nonempty) (hR : ∀ p ∈ P, osAnc a N p = R)
    (hreg : OSRegBlock a b N tb C P)
    (hall : 64 * ((K : ℝ) + 1) ^ 5 * CT * C ≤ (2 : ℝ) ^ (η * ((b - a : ℕ) : ℝ)))
    (hsub : PΔ ⊆ (P.image (osAnc b N)).image (osResc a b R))
    (hPb : ((((P.image (osAnc b N)).image (osResc a b R)).card : ℝ) ≤
      4 * ((K : ℝ) + 1) ^ 2 * PΔ.card)) (hΔne : PΔ.Nonempty)
    (hcell : ∀ p ∈ PΔ, OSUnitCell (b - a) p)
    (hT : ∀ p ∈ PΔ, (TΔf p).card = MΔ ∧
      IsDyadicNonconcentrated (b - a) s (16 * ((K : ℝ) + 1) ^ 3 * CT) (TΔf p) ∧
      ∀ U ∈ TΔf p, OSSlopeOK (b - a) U ∧ osMeets (b - a) p U) (hMΔ : 0 < MΔ) :
    (MΔ : ℝ) * (2 : ℝ) ^ (((s + tb) / 2 - ε) * ((b - a : ℕ) : ℝ)) ≤ ((PΔ.biUnion TΔf).card : ℝ) := by
  let K1 : ℝ := (K : ℝ) + 1
  have hK1 : 1 ≤ K1 := le_add_of_nonneg_left (Nat.cast_nonneg K)
  have hK12 : 1 ≤ 4 * K1 ^ 2 :=
    calc
      1 ≤ K1 ^ 2 := one_le_pow₀ hK1
      _ ≤ 4 * K1 ^ 2 :=
        le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hK1) _) (by norm_num)
  let m := b - a
  have hregb : OSRegular m tb C ((P.image (osAnc b N)).image (osResc a b R)) :=
    hreg.regular_resc hab (hs.trans hstb) (zero_le_one.trans hC) hR hne
  have hregΔ : OSRegular m tb ((2 : ℝ) ^ (η * m)) PΔ :=
    (hregb.of_subset hsub hΔne hK12 hPb).mono_const
      (coarsePointConst_le hK1 hC hCT hall)
  have hTη : 16 * K1 ^ 3 * CT ≤ (2 : ℝ) ^ (η * m) :=
    coarseTubeConst_le hK1 hC hCT hall
  exact h61 tb hstb htb m hm₀ PΔ TΔf MΔ hcell hregΔ (fun p hp =>
    ⟨(hT p hp).2.1.mono_const hTη, (hT p hp).1, (hT p hp).2.2⟩) hMΔ

end

end Kolmogorov.PointToSet
