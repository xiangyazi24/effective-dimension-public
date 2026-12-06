/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSThm91BlockScales
import EffectiveDimension.Geometry.OSThm62IncidenceCases
import EffectiveDimension.Geometry.OSInductionFine
import EffectiveDimension.Geometry.OSSmallSubset

/-!
# Orponen–Shmerkin, Theorem 1.3 (= Theorem 9.1)

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Theorem 1.3 / Theorem 9.1 (text l. 2093).

`os_thm_91`: for `0 < s < 1` and `s < t ≤ 2` there is `ε > 0` such that, for every small enough
dyadic `δ = 2^{-N}`, if `P` is a `(δ, t, δ^{-ε})`-set of `δ`-squares in `[0,1)²` and every `p ∈ P` is
met by a `(δ, s, δ^{-ε})`-set `T(p)` of dyadic `δ`-tubes, then `|⋃_p T(p)| ≥ δ^{-2s-ε}`.

The reductions of the paper's first paragraph of §9 are done here:
* the scale: `N` is rounded down to `N' = ℓ ⌊N/ℓ⌋` by passing to the ancestors at level `N'`
  (`IsDyadicNonconcentrated.image_anc`, `osMeets_ancestor`), at the cost `4^ℓ` in the constants;
* the multiplicity: the families `T(p)` are trimmed to a common size `M` (`os_equalize_tubes`).
Then `os_thm_91_blockScales` applies.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- **Ancestor images.** The level-`N'` ancestors of a `(N, s, C)`-set form an
`(N', s, 4^{N-N'} C)`-set. -/
theorem IsDyadicNonconcentrated.image_anc {N' N : ℕ} (hN'N : N' ≤ N) {s C : ℝ}
    {P : Finset (ℤ × ℤ)} (hP : IsDyadicNonconcentrated N s C P) :
    IsDyadicNonconcentrated N' s ((4 : ℝ) ^ (N - N') * C) (P.image (osAnc N' N)) := by
  obtain ⟨hne, hs, hC, hcount⟩ := hP
  have hfib : P.card ≤ 4 ^ (N - N') * (P.image (osAnc N' N)).card := by
    refine card_le_mul_card_image P _ fun q _ => ?_
    have e : (P.filter fun p => osAnc N' N p = q) = osChildren N' N N P q := by
      unfold osChildren
      rw [image_congr (g := id) (fun p _ => osAnc_self N p), image_id]
    rw [e]; exact card_osChildren_le hN'N le_rfl P q
  refine ⟨hne.image _, hs, by positivity, fun l hl Q => ?_⟩
  have hsub : dyadicDescendants l N' (P.image (osAnc N' N)) Q ⊆
      (dyadicDescendants l N P Q).image (osAnc N' N) := by
    intro q hq
    simp only [dyadicDescendants, mem_filter, mem_image] at hq
    obtain ⟨⟨p, hp, rfl⟩, hpQ⟩ := hq
    refine mem_image.mpr ⟨p, ?_, rfl⟩
    simp only [dyadicDescendants, mem_filter]
    refine ⟨hp, ?_⟩
    have := osAnc_comp hl hN'N p
    simp only [osAnc] at this
    rw [← this, hpQ]
  have h1 : ((dyadicDescendants l N' (P.image (osAnc N' N)) Q).card : ℝ) ≤
      (dyadicDescendants l N P Q).card := by
    exact_mod_cast (card_le_card hsub).trans card_image_le
  have h2 := hcount l (hl.trans hN'N) Q
  have h3 : (P.card : ℝ) ≤ (4 : ℝ) ^ (N - N') * (P.image (osAnc N' N)).card := by
    exact_mod_cast hfib
  have hside : 0 ≤ C * FrostmanDyadic.side l ^ s :=
    mul_nonneg hC (Real.rpow_nonneg (FrostmanDyadic.side_pos l).le _)
  calc ((dyadicDescendants l N' (P.image (osAnc N' N)) Q).card : ℝ)
      ≤ C * FrostmanDyadic.side l ^ s * P.card := h1.trans h2
    _ ≤ C * FrostmanDyadic.side l ^ s * ((4 : ℝ) ^ (N - N') * (P.image (osAnc N' N)).card) :=
        mul_le_mul_of_nonneg_left h3 hside
    _ = (4 : ℝ) ^ (N - N') * C * FrostmanDyadic.side l ^ s * (P.image (osAnc N' N)).card := by ring

private theorem os91_rounding_threshold {ε₀ s : ℝ} (hε₀ : 0 < ε₀) (ℓ : ℕ) :
    ∃ N₁ : ℕ, 2 ≤ N₁ ∧ ∀ k : ℕ, N₁ ≤ k →
      Real.logb 2 (40 * ((4 : ℝ) ^ ℓ) ^ 2 * (2 : ℝ) ^ (2 * (ε₀ / 8) * ℓ)) ≤
        3 * ε₀ / 4 * k ∧
      (2 * s + ε₀ / 8) * ℓ ≤ 7 * ε₀ / 8 * k := by
  let A : ℝ := 40 * ((4 : ℝ) ^ ℓ) ^ 2 * (2 : ℝ) ^ (2 * (ε₀ / 8) * ℓ)
  let B : ℝ := max (4 * Real.logb 2 A / (3 * ε₀))
    (8 * (2 * s + ε₀ / 8) * ℓ / (7 * ε₀))
  refine ⟨⌈B⌉₊ + 2, by omega, fun k hk => ?_⟩
  have hceil : ⌈B⌉₊ ≤ k := by omega
  have hB : B ≤ (k : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast hceil)
  change max (4 * Real.logb 2 A / (3 * ε₀))
    (8 * (2 * s + ε₀ / 8) * ℓ / (7 * ε₀)) ≤ (k : ℝ) at hB
  have hlog := (le_max_left _ _).trans hB
  have hfin := (le_max_right _ _).trans hB
  rw [div_le_iff₀ (by positivity)] at hlog
  rw [div_le_iff₀ (by positivity)] at hfin
  change Real.logb 2 A ≤ 3 * ε₀ / 4 * k ∧ _
  constructor
  · linarith only [hlog]
  · linarith only [hfin]

private theorem os91_rounded_constant {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {N N' ℓ : ℕ} (hNN' : N ≤ N' + ℓ)
    (hlogA : Real.logb 2 (40 * ((4 : ℝ) ^ ℓ) ^ 2 *
      (2 : ℝ) ^ (2 * (ε₀ / 8) * ℓ)) ≤ 3 * ε₀ / 4 * N') :
    40 * ((4 : ℝ) ^ ℓ * FrostmanDyadic.side N ^ (-(ε₀ / 8))) ^ 2 ≤
      FrostmanDyadic.side N' ^ (-ε₀) := by
  rw [side_neg_rpow_eq, side_neg_rpow_eq, mul_pow]
  have e1 : ((2 : ℝ) ^ (ε₀ / 8 * N)) ^ 2 = (2 : ℝ) ^ (2 * (ε₀ / 8) * N) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  rw [e1]
  have hNR : (N : ℝ) ≤ N' + ℓ := by exact_mod_cast hNN'
  have h1 : (2 : ℝ) ^ (2 * (ε₀ / 8) * N) ≤
      (2 : ℝ) ^ (2 * (ε₀ / 8) * ℓ) * (2 : ℝ) ^ (ε₀ / 4 * N') := by
    rw [← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hh := mul_le_mul_of_nonneg_left hNR (show 0 ≤ ε₀ / 4 by positivity)
    linarith only [hh]
  let A : ℝ := 40 * ((4 : ℝ) ^ ℓ) ^ 2 * (2 : ℝ) ^ (2 * (ε₀ / 8) * ℓ)
  have h2 : A ≤ (2 : ℝ) ^ (3 * ε₀ / 4 * N') := by
    calc A = (2 : ℝ) ^ (Real.logb 2 A) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by dsimp [A]; positivity)).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two hlogA
  calc 40 * (((4 : ℝ) ^ ℓ) ^ 2 * (2 : ℝ) ^ (2 * (ε₀ / 8) * N))
      ≤ 40 * (((4 : ℝ) ^ ℓ) ^ 2 *
        ((2 : ℝ) ^ (2 * (ε₀ / 8) * ℓ) * (2 : ℝ) ^ (ε₀ / 4 * N'))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by norm_num)
    _ = A * (2 : ℝ) ^ (ε₀ / 4 * N') := by dsimp [A]; ring
    _ ≤ (2 : ℝ) ^ (3 * ε₀ / 4 * N') * (2 : ℝ) ^ (ε₀ / 4 * N') :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (2 : ℝ) ^ (ε₀ * N') := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring

private theorem os91_ancestor_configuration {N' N : ℕ} (hN'N : N' ≤ N)
    {s t C D E : ℝ} {P : Finset (ℤ × ℤ)} {Tf : ℤ × ℤ → Finset (ℤ × ℤ)}
    (hd : (4 : ℝ) ^ (N - N') * C ≤ D) (hDE : D ≤ E)
    (hcell : ∀ p ∈ P, OSUnitCell N p)
    (hPnc : IsDyadicNonconcentrated N t C P)
    (hT : ∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK N T ∧ osMeets N p T)
    (hTnc : ∀ p ∈ P, IsDyadicNonconcentrated N s C (Tf p)) :
    ∃ Tf' : ℤ × ℤ → Finset (ℤ × ℤ),
      (∀ q ∈ P.image (osAnc N' N), OSUnitCell N' q) ∧
      IsDyadicNonconcentrated N' t E (P.image (osAnc N' N)) ∧
      (∀ q ∈ P.image (osAnc N' N), ∀ T ∈ Tf' q, OSSlopeOK N' T ∧ osMeets N' q T) ∧
      (∀ q ∈ P.image (osAnc N' N), IsDyadicNonconcentrated N' s D (Tf' q)) ∧
      ((P.image (osAnc N' N)).biUnion Tf').card ≤ (P.biUnion Tf).card := by
  let P' := P.image (osAnc N' N)
  have hP'nc : IsDyadicNonconcentrated N' t E P' :=
    ((hPnc.image_anc hN'N).mono_const hd).mono_const hDE
  have hcell' : ∀ q ∈ P', OSUnitCell N' q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact OSUnitCell_ancestor hN'N (hcell p hp)
  have hrep : ∀ q ∈ P', ∃ p ∈ P, osAnc N' N p = q := fun q hq => mem_image.mp hq
  choose! rep hrepP hrepq using hrep
  let Tf' : ℤ × ℤ → Finset (ℤ × ℤ) := fun q => (Tf (rep q)).image (osAnc N' N)
  have hT' : ∀ q ∈ P', ∀ T ∈ Tf' q, OSSlopeOK N' T ∧ osMeets N' q T := by
    intro q hq T hT''
    obtain ⟨T₀, hT₀, rfl⟩ := mem_image.mp hT''
    obtain ⟨h1, h2⟩ := hT (rep q) (hrepP q hq) T₀ hT₀
    refine ⟨OSSlopeOK_ancestor hN'N h1, ?_⟩
    have := osMeets_ancestor hN'N h2
    rwa [hrepq q hq] at this
  have hTnc' : ∀ q ∈ P', IsDyadicNonconcentrated N' s D (Tf' q) := fun q hq =>
    ((hTnc (rep q) (hrepP q hq)).image_anc hN'N).mono_const hd
  have hsub : P'.biUnion Tf' ⊆ (P.biUnion Tf).image (osAnc N' N) := by
    intro T hT''
    obtain ⟨q, hq, hTq⟩ := mem_biUnion.mp hT''
    obtain ⟨T₀, hT₀, rfl⟩ := mem_image.mp hTq
    exact mem_image_of_mem _ (mem_biUnion.mpr ⟨rep q, hrepP q hq, hT₀⟩)
  exact ⟨Tf', hcell', hP'nc, hT', hTnc', (card_le_card hsub).trans card_image_le⟩

private theorem os91_equalized_configuration {n : ℕ} (hn : 2 ≤ n) {s D E : ℝ}
    (hD : 1 ≤ D) (hbig : 40 * D ^ 2 ≤ E) {P : Finset (ℤ × ℤ)}
    {Tf : ℤ × ℤ → Finset (ℤ × ℤ)}
    (hcell : ∀ p ∈ P, OSUnitCell n p)
    (hT : ∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK n T ∧ osMeets n p T)
    (hTnc : ∀ p ∈ P, IsDyadicNonconcentrated n s D (Tf p)) :
    ∃ M : ℕ, OSNice n s E M P (P.biUnion Tf) ∧
      1 ≤ E * FrostmanDyadic.side n ^ s * M := by
  obtain ⟨M, -, hMlow, Tp, hTp⟩ := os_equalize_tubes hn hD hcell hT hTnc
  refine ⟨M, ?_, ?_⟩
  · intro q hq
    obtain ⟨h1, h2, h3⟩ := hTp q hq
    exact ⟨Tp q, h1.trans (subset_biUnion_of_mem _ hq), h3.mono_const hbig, h2,
      fun T hT'' => hT q hq T (h1 hT'')⟩
  · have h2C : 2 * D ≤ E := le_trans (by nlinarith only [hD]) hbig
    have hside : 0 ≤ FrostmanDyadic.side n ^ s * M :=
      mul_nonneg (Real.rpow_nonneg (FrostmanDyadic.side_pos _).le _) (Nat.cast_nonneg _)
    calc (1 : ℝ) ≤ 2 * D * FrostmanDyadic.side n ^ s * M := hMlow
      _ = 2 * D * (FrostmanDyadic.side n ^ s * M) := by ring
      _ ≤ E * (FrostmanDyadic.side n ^ s * M) := mul_le_mul_of_nonneg_right h2C hside
      _ = _ := by ring

private theorem os91_rounded_exponent {s ε₀ : ℝ} (hs0 : 0 < s) (hε₀ : 0 < ε₀)
    {N N' ℓ : ℕ} (hNN' : N ≤ N' + ℓ)
    (hfin : (2 * s + ε₀ / 8) * ℓ ≤ 7 * ε₀ / 8 * N') :
    FrostmanDyadic.side N ^ (-(2 * s + ε₀ / 8)) ≤
      FrostmanDyadic.side N' ^ (-(2 * s + ε₀)) := by
  rw [side_neg_rpow_eq, side_neg_rpow_eq]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have hNR : (N : ℝ) ≤ N' + ℓ := by exact_mod_cast hNN'
  have hh := mul_le_mul_of_nonneg_left hNR (show 0 ≤ 2 * s + ε₀ / 8 by positivity)
  linarith only [hh, hfin]

/-- **Orponen–Shmerkin, Theorem 1.3** (Furstenberg set estimate, `δ`-discretised). -/
theorem os_thm_91 {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t) (ht2 : t ≤ 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (ℤ × ℤ)),
      (∀ p ∈ P, OSUnitCell N p) →
      IsDyadicNonconcentrated N t (FrostmanDyadic.side N ^ (-ε)) P →
      (∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK N T ∧ osMeets N p T) →
      (∀ p ∈ P, IsDyadicNonconcentrated N s (FrostmanDyadic.side N ^ (-ε)) (Tf p)) →
      FrostmanDyadic.side N ^ (-(2 * s + ε)) ≤ ((P.biUnion Tf).card : ℝ) := by
  obtain ⟨ε₀, hε₀, ℓ, hℓ, m₀, hcore⟩ := os_thm_91_blockScales hs0 hs1 hst ht2
  obtain ⟨N₁, hN₁, hthreshold⟩ := os91_rounding_threshold (s := s) hε₀ ℓ
  refine ⟨ε₀ / 8, by positivity, max (N₁ + ℓ) (ℓ * m₀), fun N hN P Tf hcell hPnc hT hTnc => ?_⟩
  let m := N / ℓ
  let N' := ℓ * m
  have hN'N : N' ≤ N := by dsimp [N', m]; rw [mul_comm]; exact Nat.div_mul_le_self N ℓ
  have hNN' : N < N' + ℓ := by
    simpa only [N', m, mul_comm ℓ (N / ℓ)] using Nat.lt_div_mul_add (a := N) hℓ
  have hN'1 : N₁ ≤ N' := by have := le_of_max_le_left hN; omega
  have hm : m₀ ≤ m := (Nat.le_div_iff_mul_le hℓ).mpr (by
    rw [mul_comm]; exact le_of_max_le_right hN)
  have hN'2 : 2 ≤ N' := hN₁.trans hN'1
  obtain ⟨hlogA, hfin⟩ := hthreshold N' hN'1
  let C := FrostmanDyadic.side N ^ (-(ε₀ / 8))
  let D := (4 : ℝ) ^ ℓ * C
  let E := FrostmanDyadic.side N' ^ (-ε₀)
  have hC1 : 1 ≤ C := by
    dsimp [C]
    rw [side_neg_rpow_eq]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hC1
  have hd : (4 : ℝ) ^ (N - N') * C ≤ D :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have hbig : 40 * D ^ 2 ≤ E := os91_rounded_constant hε₀ hNN'.le hlogA
  have hDE : D ≤ E := le_trans (by nlinarith only [hD]) hbig
  obtain ⟨Tf', hcell', hP'nc, hT', hTnc', hcard⟩ :=
    os91_ancestor_configuration hN'N hd hDE hcell hPnc hT hTnc
  obtain ⟨M, hNice, hM⟩ := os91_equalized_configuration hN'2 hD hbig hcell' hT' hTnc'
  let P' := P.image (osAnc N' N)
  have hmain := hcore m hm P' (P'.biUnion Tf') M hP'nc.1 hcell' hP'nc hNice hM
  have hcardR : ((P'.biUnion Tf').card : ℝ) ≤ (P.biUnion Tf).card := by exact_mod_cast hcard
  exact (os91_rounded_exponent hs0 hε₀ hNN'.le hfin).trans (hmain.trans hcardR)

end

end Kolmogorov.PointToSet
