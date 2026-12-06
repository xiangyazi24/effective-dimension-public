/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RWFixedWindowDensity
import EffectiveDimension.Geometry.OSInductionScales
import EffectiveDimension.Distance.RenWangProp46SemiWellSpaced

namespace Kolmogorov.PointToSet
noncomputable section
open Finset

/-- A common polynomial majorant for the two-scale losses in
Orponen–Shmerkin, Proposition 5.2, as used in Ren–Wang, Proposition 6.7,
and Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7, equation (14). -/
def fwSplitLoss (N : ℕ) : ℝ := ((N : ℝ)+2)^100

/-- The terminal cells of the reference family in one level-`m` cell,
rescaled by its dyadic homothety to level `N-m`.
Orponen–Shmerkin, Proposition 5.2; Ren–Wang, Proposition 6.7;
Csörnyei–Stull, Theorem 3.7, equation (14). -/
def fwReferenceChild (m N : ℕ) (U : Finset DyadicCellAddress)
    (Q : DyadicCellAddress) : Finset DyadicCellAddress :=
  (U.filter (fun p => osAnc m N p = Q)).image (osResc m N Q)

-- The two density losses include the additional factor two from pruning.
-- All five coefficients are bounded by 10^8 (K+1)^5.
private theorem split_loss_bounds (N K : ℕ) (hN : 1 ≤ N)
    (hK : K = 3 * N + 4) :
    8 * ((K : ℝ) + 1)^2 ≤ fwSplitLoss N ∧
    128 * ((K : ℝ) + 1)^5 ≤ fwSplitLoss N ∧
    16 * ((K : ℝ) + 1)^3 ≤ fwSplitLoss N ∧
    98 * 4704 * 64 * ((K : ℝ) + 1)^4 ≤ fwSplitLoss N ∧
    46592 * ((K : ℝ) + 1)^4 ≤ fwSplitLoss N := by
  let x : ℝ := (N : ℝ) + 2
  let L : ℝ := (K : ℝ) + 1
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 3 ≤ x := by
    dsimp only [x]
    linarith only [hNr]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hKr : (K : ℝ) = 3 * (N : ℝ) + 4 := by exact_mod_cast hK
  have hL : 1 ≤ L := by
    dsimp only [L]
    have hKr0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    linarith only [hKr0]
  have hLx : L ≤ 3 * x := by
    dsimp only [L, x]
    linarith only [hKr]
  have hL2 : L^2 ≤ L^5 := pow_le_pow_right₀ hL (by decide)
  have hL3 : L^3 ≤ L^5 := pow_le_pow_right₀ hL (by decide)
  have hL4 : L^4 ≤ L^5 := pow_le_pow_right₀ hL (by decide)
  have hL5 : L^5 ≤ (3 * x)^5 := by gcongr
  have h30 : (3 : ℝ)^30 ≤ x^30 := by gcongr
  have hcoef : (100000000 : ℝ) * 3^5 ≤ x^30 :=
    (show (100000000 : ℝ) * 3^5 ≤ (3 : ℝ)^30 by norm_num).trans h30
  have hmajor : 100000000 * L^5 ≤ fwSplitLoss N := calc
    100000000 * L^5 ≤ 100000000 * (3*x)^5 :=
      mul_le_mul_of_nonneg_left hL5 (by norm_num)
    _ = (100000000 * 3^5) * x^5 := by ring
    _ ≤ x^30 * x^5 := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = x^35 := by ring
    _ ≤ fwSplitLoss N := by
      change x^35 ≤ x^100
      exact pow_le_pow_right₀ hx1 (by decide)
  change 8 * L^2 ≤ fwSplitLoss N ∧
    128 * L^5 ≤ fwSplitLoss N ∧
    16 * L^3 ≤ fwSplitLoss N ∧
    98 * 4704 * 64 * L^4 ≤ fwSplitLoss N ∧
    46592 * L^4 ≤ fwSplitLoss N
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc 8 * L^2 ≤ 100000000 * L^5 :=
          mul_le_mul (by norm_num) hL2 (by positivity) (by norm_num)
      _ ≤ _ := hmajor
  · calc 128 * L^5 ≤ 100000000 * L^5 :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ _ := hmajor
  · calc 16 * L^3 ≤ 100000000 * L^5 :=
          mul_le_mul (by norm_num) hL3 (by positivity) (by norm_num)
      _ ≤ _ := hmajor
  · calc 98 * 4704 * 64 * L^4 ≤ 100000000 * L^5 :=
          mul_le_mul (by norm_num) hL4 (by positivity) (by norm_num)
      _ ≤ _ := hmajor
  · calc 46592 * L^4 ≤ 100000000 * L^5 :=
          mul_le_mul (by norm_num) hL4 (by positivity) (by norm_num)
      _ ≤ _ := hmajor

/-- A dense subset of a reference family with equal terminal child masses
admits one two-scale incidence decomposition with a polynomial loss
independent of the reference density and the tube constant. The coarse
configuration retains a fraction of the reference ancestors, and the
chosen fine configuration retains a fraction of its original reference
child after rescaling. The product estimate uses the original containing
tube family. This is the density-preserving recursive step for
Orponen–Shmerkin, Proposition 5.2 (Ren–Wang, Proposition 6.7), in the
fixed-window proof of Csörnyei–Stull, Theorem 3.7, equation (14). -/
theorem fw_dense_incidence_split
    {m N M : ℕ} (hm : 0 < m) (hmN : m < N) (hM : 0 < M)
    {s C R : ℝ} (hs : s ≤ 1) (hC : 1 ≤ C) (hR : 1 ≤ R)
    (U V T : Finset DyadicCellAddress) (hne : U.Nonempty)
    (hunit : ∀ p ∈ U, OSUnitCell N p)
    (hsub : V ⊆ U) (hd : (U.card : ℝ) ≤ R * V.card)
    (hconst : ∃ F : ℕ, 0 < F ∧ ∀ Q ∈ U.image (osAnc m N),
      fwFineMass m N U Q = F)
    (hT : OSNice N s C M V T) :
    ∃ (Q : DyadicCellAddress) (P0 T0 V1 T1 : Finset DyadicCellAddress)
        (M0 M1 : ℕ),
      P0 ⊆ U.image (osAnc m N) ∧ Q ∈ P0 ∧
      V1 ⊆ fwReferenceChild m N U Q ∧ V1.Nonempty ∧
      (∀ p ∈ P0, OSUnitCell m p) ∧
      (∀ p ∈ V1, OSUnitCell (N-m) p) ∧
      0 < M0 ∧ 0 < M1 ∧
      ((U.image (osAnc m N)).card : ℝ) ≤
        R * fwSplitLoss N * P0.card ∧
      ((fwReferenceChild m N U Q).card : ℝ) ≤
        R * fwSplitLoss N * V1.card ∧
      OSNice m s (C * fwSplitLoss N) M0 P0 T0 ∧
      OSNice (N-m) s (C * fwSplitLoss N) M1 V1 T1 ∧
      (T0.card : ℝ) * (T1.card : ℝ) * (M : ℝ) ≤
        fwSplitLoss N * T.card * (M0 : ℝ) * M1 := by
  classical
  have hN : 1 ≤ N := by omega
  let K : ℕ := 3 * N + 4
  obtain ⟨hLcoarse, hLfine, hLcoarseTube, hLfineTube, hLproduct⟩ :=
    split_loss_bounds N K hN rfl
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hLoss0 : 0 ≤ fwSplitLoss N := by
    unfold fwSplitLoss
    positivity
  -- Prune the coarse cells using their mass in the original reference tree.
  obtain ⟨G, hGsub, hGne, hGcard, hGmass⟩ :=
    fw_dense_children hmN.le hne hsub hR hd hconst
  let W := V.filter (fun p => osAnc m N p ∈ G)
  have hWV : W ⊆ V := filter_subset _ _
  have hWU : W ⊆ U := hWV.trans hsub
  have hWimage : W.image (osAnc m N) = G := by
    ext q
    constructor
    · intro hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      exact (mem_filter.mp hp).2
    · intro hq
      obtain ⟨p, hp, hpq⟩ := mem_image.mp (hGsub hq)
      have hpG : osAnc m N p ∈ G := by
        rw [hpq]
        exact hq
      exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, hpG⟩, hpq⟩
  have hWne : W.Nonempty := by
    obtain ⟨q, hq⟩ := hGne
    have hqW : q ∈ W.image (osAnc m N) := by rwa [hWimage]
    obtain ⟨p, hp, -⟩ := mem_image.mp hqW
    exact ⟨p, hp⟩
  have hWunit : ∀ p ∈ W, OSUnitCell N p :=
    fun p hp => hunit p (hWU hp)
  -- Keep the same chosen tube fibres. Only their active union is used
  -- to obtain the uniform exponential cardinality bounds.
  unfold OSNice at hT
  choose! Tf hTfsub hTfconc hTfcard hTfgeom using hT
  let A := W.biUnion Tf
  have hAT : A ⊆ T := by
    intro t ht
    obtain ⟨p, hp, htp⟩ := mem_biUnion.mp ht
    exact hTfsub p (hWV hp) htp
  have hTfA : ∀ p ∈ W, Tf p ⊆ A := by
    intro p hp t ht
    exact mem_biUnion.mpr ⟨p, hp, ht⟩
  have hTfW : ∀ p ∈ W,
      IsDyadicNonconcentrated N s C (Tf p) ∧ (Tf p).card = M ∧
        ∀ t ∈ Tf p, OSSlopeOK N t ∧ osMeets N p t := by
    intro p hp
    exact ⟨hTfconc p (hWV hp), hTfcard p (hWV hp), hTfgeom p (hWV hp)⟩
  obtain ⟨hWK, hAK⟩ := rw46_cards_le hWunit hTfW
  obtain ⟨P, hPW, _, TΔf, TQ, MΔ, MQ, hPne, hcoarse, hfine,
      -, hMΔ, hcoarseNice, -, hfineNice, hproduct⟩ :=
    os_induction_scales (m := m) (n := N) (K := K) hmN.le hs hC hM
      W A hWne hWunit Tf (fun p hp => ⟨hTfA p hp, hTfW p hp⟩) hWK hAK
  let P0 := P.image (osAnc m N)
  let T0 := P0.biUnion TΔf
  have hPU : P ⊆ U := hPW.trans hWU
  have hP0G : P0 ⊆ G := by
    rw [← hWimage]
    exact image_subset_image hPW
  have hP0U : P0 ⊆ U.image (osAnc m N) := image_subset_image hPU
  obtain ⟨p, hp⟩ := hPne
  let Q := osAnc m N p
  have hQP0 : Q ∈ P0 := mem_image_of_mem _ hp
  have hQG : Q ∈ G := hP0G hQP0
  let V1 := (P.filter (fun p' => osAnc m N p' = Q)).image (osResc m N Q)
  let T1 := TQ Q
  let M1 := MQ Q
  have hChildSubset : V1 ⊆ fwReferenceChild m N U Q := by
    unfold fwReferenceChild
    exact image_subset_image (filter_subset_filter _ hPU)
  have hChildNonempty : V1.Nonempty := by
    exact ⟨osResc m N Q p, mem_image_of_mem _ (mem_filter.mpr ⟨hp, rfl⟩)⟩
  have hP0unit : ∀ q ∈ P0, OSUnitCell m q := by
    intro q hq
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hq
    exact OSUnitCell_ancestor hmN.le (hunit p' (hPU hp'))
  have hChildUnit : ∀ q ∈ V1, OSUnitCell (N-m) q := by
    intro q hq
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hq
    exact osResc_unitCell (mem_filter.mp hp').2
  -- The retained coarse cells occupy a definite fraction of the reference.
  have hcoarseR : (G.card : ℝ) ≤ 4 * ((K : ℝ)+1)^2 * P0.card := by
    rw [← hWimage]
    exact_mod_cast hcoarse
  have hP0card : ((U.image (osAnc m N)).card : ℝ) ≤
      R * fwSplitLoss N * P0.card := calc
    ((U.image (osAnc m N)).card : ℝ) ≤ 2 * R * G.card := hGcard
    _ ≤ 2 * R * (4 * ((K : ℝ)+1)^2 * P0.card) :=
      mul_le_mul_of_nonneg_left hcoarseR (by positivity)
    _ = R * (8 * ((K : ℝ)+1)^2) * P0.card := by ring
    _ ≤ R * fwSplitLoss N * P0.card :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLcoarse hR0)
        (Nat.cast_nonneg _)
  -- Pruning retains every point of V in the selected good child.
  have hWfiber : (W.filter (fun p' => osAnc m N p' = Q)) =
      V.filter (fun p' => osAnc m N p' = Q) := by
    ext p'
    simp only [W, mem_filter]
    constructor
    · rintro ⟨⟨hpV, -⟩, hpQ⟩
      exact ⟨hpV, hpQ⟩
    · rintro ⟨hpV, hpQ⟩
      refine ⟨⟨hpV, ?_⟩, hpQ⟩
      rw [hpQ]
      exact hQG
  -- A dyadic homothety is injective on integer addresses, so neither
  -- the reference cardinality nor the selected fine cardinality changes.
  have hRefcard : (fwReferenceChild m N U Q).card = fwFineMass m N U Q := by
    unfold fwReferenceChild fwFineMass osFib
    rw [card_image_of_injective _ (osResc_injective m N Q)]
  have hChildCard : V1.card = (P.filter (fun p' => osAnc m N p' = Q)).card :=
    card_image_of_injective _ (osResc_injective m N Q)
  have hFineR : (fwFineMass m N V Q : ℝ) ≤
      64 * ((K : ℝ)+1)^5 * V1.card := by
    have h := hfine Q hQP0
    rw [hWfiber] at h
    rw [hChildCard]
    change ((V.filter (fun p' => osAnc m N p' = Q)).card : ℝ) ≤
      64 * ((K : ℝ)+1)^5 * ((P.filter (fun p' => osAnc m N p' = Q)).card : ℝ)
    exact_mod_cast h
  have hChildDensity : ((fwReferenceChild m N U Q).card : ℝ) ≤
      R * fwSplitLoss N * V1.card := calc
    ((fwReferenceChild m N U Q).card : ℝ) =
        (fwFineMass m N U Q : ℝ) := by rw [hRefcard]
    _ ≤ 2 * R * fwFineMass m N V Q := hGmass Q hQG
    _ ≤ 2 * R * (64 * ((K : ℝ)+1)^5 * V1.card) :=
      mul_le_mul_of_nonneg_left hFineR (by positivity)
    _ = R * (128 * ((K : ℝ)+1)^5) * V1.card := by ring
    _ ≤ R * fwSplitLoss N * V1.card :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLfine hR0)
        (Nat.cast_nonneg _)
  -- The concentration bounds are enlarged only by the common polynomial.
  have hcoarseC : 16 * ((K : ℝ)+1)^3 * C ≤ C * fwSplitLoss N := calc
    _ ≤ fwSplitLoss N * C := mul_le_mul_of_nonneg_right hLcoarseTube hC0
    _ = _ := by ring
  have hfineC :
      98 * (4704 * (64 * ((K : ℝ)+1)^3) * ((K : ℝ)+1) * C) ≤
        C * fwSplitLoss N := calc
    _ = (98 * 4704 * 64 * ((K : ℝ)+1)^4) * C := by ring
    _ ≤ fwSplitLoss N * C := mul_le_mul_of_nonneg_right hLfineTube hC0
    _ = _ := by ring
  have hNice0 : OSNice m s (C * fwSplitLoss N) MΔ P0 T0 := by
    intro q hq
    obtain ⟨hc, hnc, hg⟩ := hcoarseNice q hq
    have hnc' : IsDyadicNonconcentrated m s
        (16 * ((K : ℝ)+1)^3 * C) (TΔf q) := by exact_mod_cast hnc
    refine ⟨TΔf q, ?_, hnc'.mono_const hcoarseC, hc, hg⟩
    intro t ht
    exact mem_biUnion.mpr ⟨q, hq, ht⟩
  obtain ⟨hM1, hniceFine⟩ := hfineNice Q hQP0
  have hNiceFine :
      OSNice (N-m) s (98 * (4704 * (64 * ((K : ℝ)+1)^3) *
        ((K : ℝ)+1) * C)) M1 V1 T1 := by
    exact_mod_cast hniceFine
  have hNice1 : OSNice (N-m) s (C * fwSplitLoss N) M1 V1 T1 := by
    intro q hq
    obtain ⟨F, hFT, hnc, hcard, hgeom⟩ := hNiceFine q hq
    exact ⟨F, hFT, hnc.mono_const hfineC, hcard, hgeom⟩
  -- Return to the original containing tube family in the product bound.
  have hAcard : (A.card : ℝ) ≤ T.card := by
    exact_mod_cast card_le_card hAT
  have hProdA : (T0.card : ℝ) * (T1.card : ℝ) * (M : ℝ) ≤
      46592 * ((K : ℝ)+1)^4 * A.card * (MΔ : ℝ) * M1 := by
    exact_mod_cast hproduct Q hQP0
  have hProd : (T0.card : ℝ) * (T1.card : ℝ) * (M : ℝ) ≤
      fwSplitLoss N * T.card * (MΔ : ℝ) * M1 := calc
    _ ≤ 46592 * ((K : ℝ)+1)^4 * A.card * (MΔ : ℝ) * M1 := hProdA
    _ ≤ fwSplitLoss N * T.card * (MΔ : ℝ) * M1 := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul hLproduct hAcard (Nat.cast_nonneg _) hLoss0
  exact ⟨Q, P0, T0, V1, T1, MΔ, M1, hP0U, hQP0, hChildSubset, hChildNonempty,
    hP0unit, hChildUnit, hMΔ, hM1, hP0card, hChildDensity, hNice0, hNice1, hProd⟩

end
end Kolmogorov.PointToSet
