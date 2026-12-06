/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSMultiscale

namespace Kolmogorov.PointToSet
noncomputable section
open Finset
open scoped BigOperators

/-- The terminal mass in a level-`m` cell of a family at level `N`.
This is the reference mass used in density pruning for the multiscale
decomposition of Ren–Wang, Proposition 6.7, in the fixed-window argument
for Csörnyei–Stull, Theorem 3.7, equation (14). -/
def fwFineMass (m N : ℕ) (U : Finset DyadicCellAddress)
    (Q : DyadicCellAddress) : ℕ :=
  osFib m N U Q

private theorem fineMass_eq_terminal_children {m N : ℕ} (hm : m ≤ N)
    (U : Finset DyadicCellAddress) (Q : DyadicCellAddress) :
    fwFineMass m N U Q = (osChildren m N N U Q).card := by
  classical
  unfold fwFineMass osFib
  rw [card_filter_split hm (le_refl N)]
  calc
    (∑ Q' ∈ osChildren m N N U Q,
        (U.filter fun p => osAnc N N p = Q').card) =
        ∑ Q' ∈ osChildren m N N U Q, (1 : ℕ) := by
      refine sum_congr rfl ?_
      intro Q' hQ'
      obtain ⟨-, p, hp, -, hpQ'⟩ := mem_osChildren hm (le_refl N) hQ'
      rw [osAnc_self] at hpQ'
      subst Q'
      have heq : (U.filter fun x => osAnc N N x = p) = {p} := by
        ext x
        simp only [mem_filter, mem_singleton, osAnc_self]
        constructor
        · exact fun h => h.2
        · rintro rfl
          exact ⟨hp, rfl⟩
      rw [heq, card_singleton]
    _ = _ := by simp

/-- High-density child pruning for the recursive use of Orponen–Shmerkin,
Proposition 5.2 (Ren–Wang, Proposition 6.7), in Csörnyei–Stull,
Theorem 3.7, equation (14). If the reference children have equal positive
terminal mass and a retained subset has density at least `1 / R`, then
there is a nonempty family of occupied children, comprising at least a
`1 / (2 * R)` fraction of the reference children, on each of which the
retained terminal density is at least `1 / (2 * R)`. -/
theorem fw_dense_children
    {m N : ℕ} (hm : m ≤ N)
    {U V : Finset DyadicCellAddress} (hne : U.Nonempty)
    (hsub : V ⊆ U)
    {R : ℝ} (hR : 1 ≤ R) (hd : (U.card : ℝ) ≤ R * V.card)
    (hconst : ∃ F : ℕ, 0 < F ∧ ∀ Q ∈ U.image (osAnc m N),
      fwFineMass m N U Q = F) :
    ∃ G ⊆ V.image (osAnc m N),
      G.Nonempty ∧
      (((U.image (osAnc m N)).card : ℕ) : ℝ) ≤
        2 * R * G.card ∧
      ∀ Q ∈ G, (fwFineMass m N U Q : ℝ) ≤
        2 * R * fwFineMass m N V Q := by
  classical
  obtain ⟨F, hF, hconst⟩ := hconst
  let A := U.image (osAnc m N)
  let G := A.filter fun Q => (F : ℝ) ≤ 2 * R * fwFineMass m N V Q
  have hFpos : (0 : ℝ) < F := by exact_mod_cast hF
  have hRpos : 0 < R := by linarith
  have hRtwo : 0 ≤ 2 * R := by positivity
  have hAne : A.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨osAnc m N p, mem_image_of_mem _ hp⟩
  have hsumU : (U.card : ℝ) = (A.card : ℝ) * F := by
    have hnat : U.card = A.card * F := calc
      U.card = ∑ Q ∈ A, fwFineMass m N U Q :=
        card_eq_sum_card_fiberwise (f := osAnc m N) (t := A)
          (fun p hp => mem_image_of_mem _ hp)
      _ = ∑ Q ∈ A, F :=
        sum_congr rfl (fun Q hQ => hconst Q hQ)
      _ = A.card * F := by rw [sum_const, smul_eq_mul]
    exact_mod_cast hnat
  have hsumV : (V.card : ℝ) = ∑ Q ∈ A, (fwFineMass m N V Q : ℝ) := by
    have hnat : V.card = ∑ Q ∈ A, fwFineMass m N V Q :=
      card_eq_sum_card_fiberwise (f := osAnc m N) (t := A)
        (fun p hp => mem_image_of_mem _ (hsub hp))
    simpa only [Nat.cast_sum] using congrArg (fun n : ℕ => (n : ℝ)) hnat
  have hmass_le : ∀ Q ∈ A, (fwFineMass m N V Q : ℝ) ≤ F := by
    intro Q hQ
    have hnat : fwFineMass m N V Q ≤ F := calc
      fwFineMass m N V Q = (osChildren m N N V Q).card :=
        fineMass_eq_terminal_children hm V Q
      _ ≤ (osChildren m N N U Q).card :=
        card_le_card (osChildren_mono hsub Q)
      _ = fwFineMass m N U Q :=
        (fineMass_eq_terminal_children hm U Q).symm
      _ = F := hconst Q hQ
    exact_mod_cast hnat
  have hGgood : ∀ Q ∈ G, (F : ℝ) ≤ 2 * R * fwFineMass m N V Q := by
    intro Q hQ
    exact (mem_filter.mp hQ).2
  -- Apply the existing weighted threshold estimate to all reference children.
  have hweighted :
      2 * R * (V.card : ℝ) ≤
        (A.card : ℝ) * F + (G.card : ℝ) * (2 * R * F) := calc
    2 * R * (V.card : ℝ) =
        ∑ Q ∈ A, 2 * R * (fwFineMass m N V Q : ℝ) := by
      rw [hsumV, mul_sum]
    _ ≤ (2 * R * (F : ℝ)) * (G.card : ℝ) + (F : ℝ) * (A.card : ℝ) :=
      sum_le_filter_add A (fun Q => 2 * R * (fwFineMass m N V Q : ℝ))
        (B := 2 * R * (F : ℝ)) (θ := (F : ℝ)) hFpos.le
        (fun Q hQ => mul_le_mul_of_nonneg_left (hmass_le Q hQ) hRtwo)
    _ = _ := by ring
  have hd' : (A.card : ℝ) * F ≤ R * V.card := hsumU ▸ hd
  have htwice :
      2 * ((A.card : ℝ) * F) ≤ 2 * R * V.card := calc
    2 * ((A.card : ℝ) * F) ≤ 2 * (R * V.card) :=
      mul_le_mul_of_nonneg_left hd' (by norm_num)
    _ = _ := by ring
  have hmassbound :
      (A.card : ℝ) * F ≤ (G.card : ℝ) * (2 * R * F) := by
    linarith only [htwice, hweighted]
  have hcard : (A.card : ℝ) ≤ 2 * R * G.card := by
    apply le_of_mul_le_mul_right _ hFpos
    calc
      (A.card : ℝ) * F ≤ (G.card : ℝ) * (2 * R * F) := hmassbound
      _ = (2 * R * G.card) * F := by ring
  have hGne : G.Nonempty := by
    have hApos : (0 : ℝ) < A.card := by exact_mod_cast hAne.card_pos
    have hGpos : (0 : ℝ) < G.card := by
      by_contra h
      exact (not_le_of_gt hApos)
        (hcard.trans (mul_nonpos_of_nonneg_of_nonpos hRtwo (le_of_not_gt h)))
    apply card_pos.mp
    exact_mod_cast hGpos
  have hGsub : G ⊆ V.image (osAnc m N) := by
    intro Q hQ
    have hpos : 0 < (fwFineMass m N V Q : ℝ) := by
      by_contra h
      exact (not_le_of_gt hFpos)
        ((hGgood Q hQ).trans
          (mul_nonpos_of_nonneg_of_nonpos hRtwo (le_of_not_gt h)))
    have hposN : 0 < fwFineMass m N V Q := by exact_mod_cast hpos
    change 0 < (V.filter fun p => osAnc m N p = Q).card at hposN
    obtain ⟨p, hp⟩ := card_pos.mp hposN
    exact mem_image.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  refine ⟨G, hGsub, hGne, hcard, ?_⟩
  intro Q hQ
  have hQA : Q ∈ A := (mem_filter.mp hQ).1
  rw [hconst Q hQA]
  exact hGgood Q hQ

end
end Kolmogorov.PointToSet
