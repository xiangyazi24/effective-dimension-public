/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicScaleConditioned

/-! Integer translation commutes with geometric dyadic ancestry in either address chart. -/
namespace Kolmogorov.PointToSet

/-- Translation by an integral coordinate vector in physical space,
encoded at precision n. The inverse uses the negative shift. -/
def dyadicAddressTranslation (v : DyadicCellCode) (n : ℕ) :
    DyadicCellCode ≃ DyadicCellCode where
  toFun p := fun i => p i + v i * (2 : ℤ)^n
  invFun p := fun i => p i - v i * (2 : ℤ)^n
  left_inv p := by funext i; simp
  right_inv p := by funext i; simp

/-- Taking the coarser ancestor address commutes with integer translation of dyadic cell codes. -/
theorem dyadicAncestorAddress_translation {m n : ℕ} (hmn : m ≤ n)
    (v p : DyadicCellCode) :
    dyadicAncestorAddress m n (dyadicAddressTranslation v n p) =
      dyadicAddressTranslation v m (dyadicAncestorAddress m n p) := by
  funext i
  change (p i + v i * (2 : ℤ)^n) / (2 : ℤ)^(n-m) =
     p i / (2 : ℤ)^(n-m) + v i * (2 : ℤ)^m
  have hn : n = m + (n-m) := by omega
  conv_lhs =>
    congr
    · congr
      · skip
      · rw [congrArg (fun k : ℕ => (2 : ℤ)^k) hn, pow_add, ← mul_assoc]
    · skip
  exact Int.add_mul_ediv_right _ _ (by positivity)

/-- Translating a family of addresses by an integer vector preserves its descendant counts, with the queried cell translated accordingly. -/
theorem dyadicDescendantCount_translation {m n : ℕ} (hmn : m ≤ n)
    (v Q : DyadicCellCode) (P : Finset DyadicCellCode) :
    dyadicDescendantCount
      (dyadicAddressFamily n (P.map (dyadicAddressTranslation v n).toEmbedding)) m
      (dyadicAddressTranslation v m Q) =
    dyadicDescendantCount (dyadicAddressFamily n P) m Q := by
  have h :
      ((P.filter fun p => dyadicCellInside (dyadicAddressFamily n P) m n p Q).map
        (dyadicAddressTranslation v n).toEmbedding) =
      ((P.map (dyadicAddressTranslation v n).toEmbedding).filter fun p =>
        dyadicCellInside (dyadicAddressFamily n (P.map (dyadicAddressTranslation v n).toEmbedding))
          m n p (dyadicAddressTranslation v m Q)) := by
    ext z
    simp only [Finset.mem_map, Finset.mem_filter, Equiv.toEmbedding_apply]
    simp only [dyadicCellInside, dyadicAddressFamily]
    constructor
    · rintro ⟨p, ⟨hp, hpQ⟩, rfl⟩
      exact ⟨⟨p,hp,rfl⟩, by rw [dyadicAncestorAddress_translation hmn, hpQ]⟩
    · rintro ⟨⟨p,hp,rfl⟩, hpQ⟩
      rw [dyadicAncestorAddress_translation hmn] at hpQ
      exact ⟨p,⟨hp,(dyadicAddressTranslation v m).injective hpQ⟩,rfl⟩
  have hc := (congrArg Finset.card h).symm
  simpa only [dyadicDescendantCount, dyadicAddressFamily, Finset.card_map] using hc

/-- Physical integral translation preserves the finite rational test
exactly, with the same exponent and the same constant. -/
theorem dyadicNonconcentratedRational_translation_iff
    (v : DyadicCellCode) (n a b : ℕ) (P : Finset DyadicCellCode) (C : ℚ) :
    IsDyadicNonconcentratedRational
      (dyadicAddressFamily n (P.map (dyadicAddressTranslation v n).toEmbedding)) a b C ↔
    IsDyadicNonconcentratedRational (dyadicAddressFamily n P) a b C := by
  rw [dyadicNonconcentratedRational_iff_all_cells, dyadicNonconcentratedRational_iff_all_cells]
  have he :
      (dyadicAddressFamily n (P.map (dyadicAddressTranslation v n).toEmbedding)).cells.card =
      (dyadicAddressFamily n P).cells.card := Finset.card_map _
  have hn :
      (dyadicAddressFamily n (P.map (dyadicAddressTranslation v n).toEmbedding)).cells.Nonempty ↔
      (dyadicAddressFamily n P).cells.Nonempty := by rw [← Finset.card_pos, he, Finset.card_pos]
  rw [hn, he]
  refine and_congr_right' (and_congr_right' (and_congr_right' ?_))
  constructor
  · intro h m hm Q
    have h' := h m hm (dyadicAddressTranslation v m Q)
    rwa [dyadicDescendantCount_translation hm] at h'
  · intro h m hm Q
    obtain ⟨q,rfl⟩ := (dyadicAddressTranslation v m).surjective Q
    rw [dyadicDescendantCount_translation hm]
    exact h m hm q


/-- Every finite signed family admits one integral shift into nonnegative
coordinates. The same physical translation can then be used at each
coarser scale; no signed-to-natural conversion occurs before this shift. -/
theorem exists_dyadicAddressTranslation_nonneg (n : ℕ) (P : Finset DyadicCellCode) :
    ∃ v : DyadicCellCode, ∀ p ∈ P, ∀ i, 0 ≤ dyadicAddressTranslation v n p i := by
  let S : Finset (DyadicCellCode × Fin 2) := P.product Finset.univ
  let K := S.sup (fun z => (z.1 z.2).natAbs)
  refine ⟨fun _ => K, ?_⟩
  intro p hp i
  have hK : (p i).natAbs ≤ K := Finset.le_sup (s := S)
    (f := fun z => (z.1 z.2).natAbs) (b := (p,i))
    (Finset.mem_product.mpr ⟨hp,Finset.mem_univ i⟩)
  have hi : -((K : ℕ) : ℤ) ≤ p i := by
    have hK' : (|(p i)| : ℤ) ≤ (K : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hK
    exact (neg_le_neg hK').trans (neg_abs_le _)
  have hscale : (1 : ℤ) ≤ 2^n := by
    exact one_le_pow₀ (by decide)
  change 0 ≤ p i + (K : ℤ) * (2 : ℤ)^n
  have hmul := mul_le_mul_of_nonneg_left hscale (Int.natCast_nonneg K)
  linarith

end Kolmogorov.PointToSet
