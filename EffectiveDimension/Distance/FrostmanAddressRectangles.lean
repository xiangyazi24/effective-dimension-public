/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanCompactRectangles
import EffectiveDimension.Distance.FrostmanAddressRank
import EffectiveDimension.Projections.StullOptimalOracleLemma12
import EffectiveDimension.Oracle.LSCCalculus

/-!
# Rational rectangles of planar quadtree addresses

Fiedler–Stull, arXiv:2309.11701, Lemma 39. Read a lexicographic quadtree
index as interleaved binary digits. With a fixed integer translation the
coordinate labels give closed rational rectangles, including their faces.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Kolmogorov.LSCCalculus Kolmogorov.ComputableReals Quadtree Set Filter
open scoped Computability Topology

private def frostmanAxisBit (j : Fin 2) (i : ℕ) : ℕ :=
  if j = 0 then (i % 4) / 2 else (i % 4) % 2

/-- The integer label of one axis of a lexicographically indexed dyadic square. -/
def frostmanAxisLabel (j : Fin 2) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, i => 2 * frostmanAxisLabel j n (i / 4) + frostmanAxisBit j i

private theorem frostmanAxisBit_computable (j : Fin 2) : Computable (frostmanAxisBit j) := by
  by_cases hj : j = 0
  · have hf : frostmanAxisBit j = fun i => (i % 4) / 2 :=
      funext fun i => by simp only [frostmanAxisBit, hj, ↓reduceIte]
    rw [hf]
    exact Primrec.nat_div.to_comp.comp (Primrec.nat_mod.to_comp.comp Computable.id (Computable.const 4))
      (Computable.const 2)
  · have hf : frostmanAxisBit j = fun i => (i % 4) % 2 :=
      funext fun i => by simp only [frostmanAxisBit, hj, ↓reduceIte]
    rw [hf]
    exact Primrec.nat_mod.to_comp.comp (Primrec.nat_mod.to_comp.comp Computable.id (Computable.const 4))
      (Computable.const 2)

/-- A finite base-four index uniformly computes its coordinate labels. -/
theorem frostmanAxisLabel_computable (j : Fin 2) : Computable₂ (frostmanAxisLabel j) := by
  let X := ℕ × ℕ
  let step (x : X) (s : ℕ × ℕ) :=
    2 * s.2 + frostmanAxisBit j (x.2 / 4 ^ (x.1 - (s.1 + 1)))
  have hc : Computable₂ step := by
    let P := X × (ℕ × ℕ)
    have hN : Computable (fun p : P => p.1.1) := Computable.fst.comp Computable.fst
    have hi : Computable (fun p : P => p.1.2) := Computable.snd.comp Computable.fst
    have ht : Computable (fun p : P => p.2.1) := Computable.fst.comp Computable.snd
    have hv : Computable (fun p : P => p.2.2) := Computable.snd.comp Computable.snd
    have hd := nat_pow_primrec₂.to_comp.comp (Computable.const 4)
      (Primrec.nat_sub.to_comp.comp hN (Computable.succ.comp ht))
    exact (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) hv)
      ((frostmanAxisBit_computable j).comp (Primrec.nat_div.to_comp.comp hi hd))).to₂
  let run (x : X) := Nat.rec (motive := fun _ => ℕ) 0 (fun t v => step x (t,v))
  have he (x : X) (t : ℕ) (ht : t ≤ x.1) :
      run x t = frostmanAxisLabel j t (x.2 / 4 ^ (x.1 - t)) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have hg : x.1 - t = (x.1 - (t+1)) + 1 := by omega
      change 2 * run x t + _ = 2 * frostmanAxisLabel j t _ + _
      rw [ih (by omega), Nat.div_div_eq_div_mul, ← pow_succ, ← hg]
  have h := Computable.nat_rec (Computable.fst : Computable (Prod.fst : X → ℕ))
    (Computable.const 0) hc
  exact (h.of_eq (g := fun x : X => frostmanAxisLabel j x.1 x.2) fun x => by
    simpa only [Nat.sub_self, pow_zero, Nat.div_one] using he x x.1 le_rfl).to₂

/-- The base-four prefix index recovers the binary coordinate prefix value. -/
theorem frostmanAxisLabel_rank (a : Address) (j : Fin 2) (n : ℕ) :
    frostmanAxisLabel j n (frostmanAddressRank a n) =
      prefixValue (fun k => digit (a k) j) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hd := (a n).isLt
    have hdiv : (4 * frostmanAddressRank a n + (a n).val) / 4 = frostmanAddressRank a n := by omega
    have hmod : (4 * frostmanAddressRank a n + (a n).val) % 4 = (a n).val := by omega
    simp only [frostmanAddressRank_succ, frostmanAxisLabel, hdiv, ih, prefixValue, frostmanAxisBit, hmod]
    by_cases hj : j = 0 <;> simp [digit, hj]

/-- The two coordinate labels determine a rank among the level's leaves. -/
theorem frostmanAxisLabel_injective (r : ℕ) {i j : ℕ} (hi : i < 4^r) (hj : j < 4^r)
    (h₀ : frostmanAxisLabel 0 r i = frostmanAxisLabel 0 r j)
    (h₁ : frostmanAxisLabel 1 r i = frostmanAxisLabel 1 r j) : i = j := by
  induction r generalizing i j with
  | zero => simp only [pow_zero] at hi hj; omega
  | succ n ih =>
    simp only [pow_succ] at hi hj
    have hi' : i / 4 < 4^n := (Nat.div_lt_iff_lt_mul (by decide)).mpr hi
    have hj' : j / 4 < 4^n := (Nat.div_lt_iff_lt_mul (by decide)).mpr hj
    simp [frostmanAxisLabel, frostmanAxisBit] at h₀ h₁
    have hq := ih hi' hj' (by omega) (by omega)
    omega

/-- Rational endpoints of the translated closed dyadic square. -/
def frostmanAddressBox (z : Fin 2 → ℤ) (w : ℕ × ℕ) : RationalRectangle :=
  (fun j => (z j : ℚ) + (frostmanAxisLabel j w.1 w.2 : ℚ) * ratOfDyadic 1 w.1,
   fun j => (z j : ℚ) + ((frostmanAxisLabel j w.1 w.2 : ℚ) + 1) * ratOfDyadic 1 w.1)

/-- Both rational corners are computable uniformly in the level and index. -/
theorem frostmanAddressBox_computable (z : Fin 2 → ℤ) : Computable (frostmanAddressBox z) := by
  have hq (j : Fin 2) := computable_nat_to_rat.comp
    ((frostmanAxisLabel_computable j).comp (Computable.fst : Computable (Prod.fst : ℕ × ℕ → ℕ)) Computable.snd)
  have hr := computable_dyadic.comp (Computable.fst : Computable (Prod.fst : ℕ × ℕ → ℕ))
  apply Computable.pair
  · apply computable_rational_coordinates
    intro j
    exact computable₂_ratAdd.comp (Computable.const (z j : ℚ)) (computable₂_ratMul.comp (hq j) hr)
  · apply computable_rational_coordinates
    intro j
    exact computable₂_ratAdd.comp (Computable.const (z j : ℚ))
      (computable₂_ratMul.comp (computable₂_ratAdd.comp (hq j) (Computable.const 1)) hr)

/-- The integer translation of the canonical quadtree map. -/
noncomputable def frostmanTranslatedPoint (z : Fin 2 → ℤ) (a : Address) : PlanePoint :=
  WithLp.toLp 2 (fun j => (z j : ℝ)) + coded a

/-- Every address, including a noncanonical boundary expansion, lies in its
own closed rectangle at every depth. -/
theorem frostmanTranslatedPoint_mem_box (z : Fin 2 → ℤ) (a : Address) (n : ℕ) :
    frostmanTranslatedPoint z a ∈ (frostmanAddressBox z (n, frostmanAddressRank a n)).carrier := by
  intro j
  have h := ofDigits_bounds (fun k => digit (a k) j) n
  change (↑((z j : ℚ) + _ * _) : ℝ) ≤ (z j : ℝ) + Real.ofDigits _ ∧
    (z j : ℝ) + Real.ofDigits _ ≤ (↑((z j : ℚ) + (_ + 1) * _) : ℝ)
  push_cast
  simp only [frostmanAxisLabel_rank, ratOfDyadic_one_cast]
  dsimp only [FrostmanDyadic.side] at h
  constructor <;> linarith [h.1, h.2]

/-- The diameter of a translated square is at most twice its side length. -/
theorem dist_le_of_mem_frostmanAddressBox (z : Fin 2 → ℤ) (w : ℕ × ℕ) {x y : PlanePoint}
    (hx : x ∈ (frostmanAddressBox z w).carrier) (hy : y ∈ (frostmanAddressBox z w).carrier) :
    dist x y ≤ 2 * FrostmanDyadic.side w.1 := by
  have hc (j : Fin 2) : |x j - y j| ≤ FrostmanDyadic.side w.1 := by
    obtain ⟨hx₀,hx₁⟩ := hx j
    obtain ⟨hy₀,hy₁⟩ := hy j
    simp only [frostmanAddressBox, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast,
      Rat.cast_natCast, Rat.cast_one, ratOfDyadic_one_cast] at hx₀ hx₁ hy₀ hy₁
    apply abs_le.mpr
    dsimp [FrostmanDyadic.side]
    constructor <;> nlinarith only [hx₀,hx₁,hy₀,hy₁]
  have h := PiLp.dist_sq_eq_of_L2 x y
  rw [Fin.sum_univ_two, Real.dist_eq, Real.dist_eq] at h
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (hc 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hc 1) 2
  nlinarith [FrostmanDyadic.side_pos w.1, dist_nonneg (x := x) (y := y)]

end Kolmogorov.PointToSet
