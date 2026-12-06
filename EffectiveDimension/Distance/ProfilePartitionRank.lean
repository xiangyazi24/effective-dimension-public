/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionInteger

namespace EffectiveDimension.Distance.ProfilePartitionInteger

noncomputable section

/-- The lexicographic rank of a closed gap. The second coordinate counts
the unit cells that meet its interior when both endpoints are ordered. -/
def gapRank (t a b : ℝ) : ℕ × ℕ :=
  (⌈(b - a) / t⌉₊, (⌈b⌉ - ⌊a⌋ : ℤ).toNat)

def GapLt (x y : ℕ × ℕ) : Prop :=
  Prod.Lex (· < ·) (· < ·) x y

private theorem gapWidth_nonneg {a b : ℝ} (hab : a ≤ b) :
    0 ≤ (⌈b⌉ - ⌊a⌋ : ℤ) := by
  have h : (↑⌊a⌋ : ℝ) ≤ (↑⌈b⌉ : ℝ) :=
    (Int.floor_le a).trans (hab.trans (Int.le_ceil b))
  exact sub_nonneg.mpr (by exact_mod_cast h)

private theorem gapRank_leading_mono {t a b c d : ℝ} (ht : 0 < t)
    (hac : a ≤ c) (hdb : d ≤ b) :
    (gapRank t c d).1 ≤ (gapRank t a b).1 := by
  exact Nat.ceil_mono ((div_le_div_iff_of_pos_right ht).mpr (by linarith))

/-- Removing a maximal-length piece decreases the first coordinate,
independently of the location of the chosen endpoints. -/
theorem gapRank_of_full_length {t a b c d : ℝ} (ht : 0 < t) (hcd : c ≤ d)
    (h : d - c + t ≤ b - a) : GapLt (gapRank t c d) (gapRank t a b) := by
  have hc : (d - c) / t + 1 ≤ (b - a) / t := by
    calc
      _ = (d - c + t) / t := by rw [add_div, div_self ht.ne']
      _ ≤ _ := (div_le_div_iff_of_pos_right ht).mpr h
  have h0 : 0 ≤ (d - c) / t := div_nonneg (sub_nonneg.mpr hcd) ht.le
  have hlt : (↑⌈(d - c) / t⌉₊ : ℝ) < ↑⌈(b - a) / t⌉₊ :=
    (Nat.ceil_lt_add_one h0).trans_le (hc.trans (Nat.le_ceil _))
  exact Prod.Lex.left _ _ (by exact_mod_cast hlt)

/-- A child contained in a parent and losing at least one unit cell
decreases the lexicographic rank even if rounded length is unchanged. -/
theorem gapRank_of_cell_loss {t a b c d : ℝ} (ht : 0 < t) (hac : a ≤ c)
    (hcd : c ≤ d) (hdb : d ≤ b) (hcell : (⌈d⌉ - ⌊c⌋ : ℤ) < ⌈b⌉ - ⌊a⌋) :
    GapLt (gapRank t c d) (gapRank t a b) := by
  have hm := gapRank_leading_mono ht hac hdb
  rcases lt_or_eq_of_le hm with h | h
  · exact Prod.Lex.left _ _ h
  · have hc := Int.toNat_of_nonneg (gapWidth_nonneg hcd)
    have hb := Int.toNat_of_nonneg (gapWidth_nonneg (hac.trans (hcd.trans hdb)))
    have hl : (gapRank t c d).2 < (gapRank t a b).2 := by
      change (⌈d⌉ - ⌊c⌋ : ℤ).toNat < (⌈b⌉ - ⌊a⌋ : ℤ).toNat
      exact_mod_cast (show (↑(⌈d⌉ - ⌊c⌋ : ℤ).toNat : ℤ) <
        ↑(⌈b⌉ - ⌊a⌋ : ℤ).toNat by rwa [hc, hb])
    change ⌈(d - c) / t⌉₊ = ⌈(b - a) / t⌉₊ at h
    simp only [gapRank] at hl ⊢
    rw [h]
    exact Prod.Lex.right _ hl

/-- A selected piece strictly crossing an integer knot removes a cell
from each nonempty child. -/
theorem gapRank_crossing {t a b c d : ℝ} (ht : 0 < t) (hac : a ≤ c) (hdb : d ≤ b)
    (k : ℤ) (hck : c < k) (hkd : (k : ℝ) < d) :
    GapLt (gapRank t a c) (gapRank t a b) ∧
    GapLt (gapRank t d b) (gapRank t a b) := by
  have hc : ⌈c⌉ ≤ k := Int.ceil_le.mpr hck.le
  have hd : k ≤ ⌊d⌋ := Int.le_floor.mpr hkd.le
  have hb : k < ⌈b⌉ := by exact_mod_cast hkd.trans_le (hdb.trans (Int.le_ceil b))
  have ha : ⌊a⌋ < k := by exact_mod_cast (Int.floor_le a).trans_lt (hac.trans_lt hck)
  have hcb := hck.le.trans (hkd.le.trans hdb)
  have had := hac.trans (hck.le.trans hkd.le)
  exact ⟨gapRank_of_cell_loss ht le_rfl hac hcb (by omega),
    gapRank_of_cell_loss ht had hdb le_rfl (by omega)⟩

/-- If a maximal piece consumes its entire unit-cell intersection,
every positive complementary gap loses that cell. -/
theorem gapRank_full_cell {t a b c d : ℝ} (ht : 0 < t)
    (k : ℤ) (hc : c = max a (k : ℝ)) (hd : d = min b ((k : ℝ) + 1))
    (hcd : c < d) :
    (a < c → GapLt (gapRank t a c) (gapRank t a b)) ∧
    (d < b → GapLt (gapRank t d b) (gapRank t a b)) := by
  have hac : a ≤ c := hc ▸ le_max_left _ _
  have hdb : d ≤ b := hd ▸ min_le_left _ _
  constructor
  · intro h
    have hck : c = (k : ℝ) := by
      rcases le_total a (k : ℝ) with hk | hk
      · simpa [max_eq_right hk] using hc
      · have : c = a := by simpa [max_eq_left hk] using hc
        linarith
    have hceil : ⌈c⌉ = k := by rw [hck]; simp
    have hbk : (k : ℝ) < b := by linarith
    have hbl : k < ⌈b⌉ := by exact_mod_cast hbk.trans_le (Int.le_ceil b)
    exact gapRank_of_cell_loss ht le_rfl hac (hcd.le.trans hdb) (by omega)
  · intro h
    have hdk : d = (k : ℝ) + 1 := by
      rcases le_total b ((k : ℝ) + 1) with hk | hk
      · have : d = b := by simpa [min_eq_left hk] using hd
        linarith
      · simpa [min_eq_right hk] using hd
    have hfloor : ⌊d⌋ = k + 1 := by
      have h' : d = ((k + 1 : ℤ) : ℝ) := by simpa using hdk
      rw [h']
      simp
    have hak : a < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
    have hal : ⌊a⌋ < k + 1 := by exact_mod_cast (Int.floor_le a).trans_lt hak
    exact gapRank_of_cell_loss ht (hac.trans hcd.le) hdb le_rfl (by omega)


end

end EffectiveDimension.Distance.ProfilePartitionInteger
