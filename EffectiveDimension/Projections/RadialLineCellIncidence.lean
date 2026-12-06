/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RenWangFromThm61
import EffectiveDimension.Distance.OSWLemma28MeasureSelection

/-!
# The dyadic cell of a joining line

Csörnyei–Stull, arXiv:2508.18228v4, Theorem 5.3. One address in the
slope-intercept plane is used for both endpoints of a pair and at every
ancestor scale. It gives an exact Ren–Wang incidence as well as membership
in the geometric strip used to count the overlap of tubes.
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

private theorem floor_div_side_bounds (n : ℕ) {a : ℝ} (l u : ℤ)
    (hl : (l : ℝ) ≤ a) (hu : a < (u : ℝ)) :
    l * 2^n ≤ ⌊a / FrostmanDyadic.side n⌋ ∧
      ⌊a / FrostmanDyadic.side n⌋ < u * 2^n := by
  have heq : a / FrostmanDyadic.side n = a * 2^n := by
    rw [div_eq_iff (FrostmanDyadic.side_pos n).ne', mul_assoc, mul_comm ((2:ℝ)^n),
      osSide_mul_two_pow, mul_one]
  rw [heq, Int.le_floor, Int.floor_lt]
  push_cast
  exact ⟨mul_le_mul_of_nonneg_right hl (by positivity), mul_lt_mul_of_pos_right hu (by positivity)⟩

/-- Every point of a line in the unit chart lies in the geometric tube of
its address and witnesses the Ren–Wang incidence at the same address. -/
theorem radial_line_cell_incidence (n : ℕ) {p : PlanePoint} (hp : p ∈ oswUnitSq)
    {a b : ℝ} (ha : -1 ≤ a ∧ a < 1) (heq : p 1 = a * p 0 + b) :
    let L := dyadicTubeLabel n (lineParameters a b)
    (false, L) ∈ oswTubeIdx n ∧ p ∈ oswTube n (false, L) ∧
      OSUnitCell n (dyadicPointLabel n p) ∧ OSSlopeOK n L ∧ osMeets n (dyadicPointLabel n p) L := by
  intro L
  obtain ⟨hx0,hx1,hy0,hy1⟩ := hp
  change 0 ≤ p 0 at hx0
  change p 0 < 1 at hx1
  change 0 ≤ p 1 at hy0
  change p 1 < 1 at hy1
  have habs : |a| ≤ 1 := abs_le.mpr ⟨ha.1,ha.2.le⟩
  have hax : |a * p 0| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hx0]
    exact (mul_le_mul_of_nonneg_right habs hx0).trans (by simpa only [one_mul] using hx1.le)
  have hb := abs_le.mp hax
  have hL0 : L.1 = ⌊a / FrostmanDyadic.side n⌋ := by
    simp [L, dyadicTubeLabel, FrostmanDyadic.label, FrostmanDyadic.coord]
  have hL1 : L.2 = ⌊b / FrostmanDyadic.side n⌋ := by
    simp [L, dyadicTubeLabel, FrostmanDyadic.label, FrostmanDyadic.coord]
  have hscale := floor_div_side_bounds n (-1) 1 (a := a) (by simpa using ha.1) (by simpa using ha.2)
  have hslope : OSSlopeOK n L := by
    unfold OSSlopeOK
    simpa only [hL0, neg_one_mul, one_mul] using hscale
  have hbscale := floor_div_side_bounds n (-4) 4 (a := b) (by norm_num; linarith) (by norm_num; linarith)
  have hidx : (false,L) ∈ oswTubeIdx n := by
    simp only [oswTubeIdx, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨hslope, by simpa only [hL1] using hbscale⟩
  have hinc : DyadicTubeMeetsPointCell n (dyadicPointLabel n p) L :=
    ⟨a, b, rfl, p, rfl, heq⟩
  refine ⟨hidx, ?_, label_unitCell n ⟨hx0,hx1,hy0,hy1⟩, hslope, osMeets_of_tubeMeets hinc⟩
  let δ := FrostmanDyadic.side n
  have hδ : 0 < δ := FrostmanDyadic.side_pos n
  have hsa : (L.1 : ℝ) * δ ≤ a ∧ a < ((L.1 : ℝ) + 1) * δ := by
    simpa only [hL0, δ, FrostmanDyadic.coord, lineParameters_zero] using
      FrostmanDyadic.coord_interval n (lineParameters a b) 0
  have hsb : (L.2 : ℝ) * δ ≤ b ∧ b < ((L.2 : ℝ) + 1) * δ := by
    simpa only [hL1, δ, FrostmanDyadic.coord, lineParameters_one] using
      FrostmanDyadic.coord_interval n (lineParameters a b) 1
  have hxlo : 0 ≤ (a - L.1 * δ) * p 0 := mul_nonneg (sub_nonneg.mpr hsa.1) hx0
  have hxhi : (a - L.1 * δ) * p 0 < δ := by
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hsa.1) hx1.le).trans_lt (by linarith only [hsa.2])
  change |p 1 - L.1 * δ * p 0 - L.2 * δ| < 4 * δ
  rw [heq, abs_lt]
  constructor <;> linarith only [hxlo,hxhi,hsb.1,hsb.2,hδ]

/-- Coarsening the address of a line agrees with taking its address at
the coarse scale, including on the boundaries of the dyadic cells. -/
theorem radial_line_cell_ancestor {m n : ℕ} (hmn : m ≤ n) (p : PlanePoint) :
    dyadicAncestor m n (dyadicTubeLabel n p) = dyadicTubeLabel m p :=
  (dyadicTubeCell_subset_ancestor m n hmn (dyadicTubeLabel n p) (show p ∈ _ from rfl)).symm

/-- The number of occupied unit-chart cells at scale `2⁻ᵏ` is at most `4^k`. -/
theorem card_radial_unitPointLabels_le (k : ℕ) (Xs : Finset PlanePoint)
    (hX : ∀ x ∈ Xs, x ∈ oswUnitSq) : (Xs.image (dyadicPointLabel k)).card ≤ 4 ^ k := by
  let I : Finset ℤ := Finset.Ico 0 (2 ^ k)
  have hsub : Xs.image (dyadicPointLabel k) ⊆ I ×ˢ I := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
    obtain ⟨h0, h1, h2, h3⟩ := label_unitCell k (hX x hx)
    exact mem_product.mpr ⟨mem_Ico.mpr ⟨h0, h1⟩, mem_Ico.mpr ⟨h2, h3⟩⟩
  have hI : I.card = (2 : ℕ) ^ k := by
    dsimp only [I]
    rw [Int.card_Ico, sub_zero, show (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) by push_cast; rfl,
      Int.toNat_natCast]
  calc
    _ ≤ (I ×ˢ I).card := card_le_card hsub
    _ = _ := by rw [card_product, hI, show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]

end

end Kolmogorov.PointToSet
