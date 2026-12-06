/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakGenericCap
import EffectiveDimension.Distance.CholakProjectionDecoder
import EffectiveDimension.Projections.RationalNormalReconstruction

/-!
# Objects of the distance argument for the repaired Theorem 3

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 3, §4, in repaired form. This module fixes the
finite rational objects of the proof and their computability:

* the upper dyadic approximation `rdist t v g` of the distance `|g − v|`;
* the distance condition stencil and the admission of a target by a program;
* a coordinate box test for targets and centres;
* the slope label `⌊2^q (g − v)_{i'} / (g − v)_i⌋` of a target seen from a centre.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped Computability

noncomputable section

/-! ## Rational differences and distances -/

/-- The difference of two rational planar vectors. -/
def sub2 (g h : Q2) : Q2 := fun k => g k - h k

theorem sub2_computable {α : Type*} [Primcodable α] {g h : α → Q2}
    (hg : Computable g) (hh : Computable h) : Computable (fun a => sub2 (g a) (h a)) :=
  computable_coords _ (fun k =>
    (ComputableReals.computable_ratSub.comp (computable_apply_coord hg k)
      (computable_apply_coord hh k)).of_eq (fun _ => rfl))

/-- The precision-`t` upper dyadic approximation of `|g − v|`. -/
def rdist (t : ℕ) (v g : Q2) : ℚ :=
  rationalDyadicSqrtUpper (dot (sub2 g v) (sub2 g v)) t

theorem rdist_computable {α : Type*} [Primcodable α] {t : α → ℕ} {v g : α → Q2}
    (ht : Computable t) (hv : Computable v) (hg : Computable g) :
    Computable (fun a => rdist (t a) (v a) (g a)) := by
  have hs := sub2_computable hg hv
  exact (rationalDyadicSqrtUpper_computable.comp ((dot_computable hs hs).pair ht)).of_eq
    (fun _ => rfl)

theorem dot_sub2_real (g v : Q2) :
    ((dot (sub2 g v) (sub2 g v) : ℚ) : ℝ) =
      dist (rationalEuclideanPoint g) (rationalEuclideanPoint v) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [dot, sub2, rationalEuclideanPoint_apply, Real.dist_eq, sq_abs]
  push_cast
  ring

theorem dot_sub2_nonneg (g v : Q2) : 0 ≤ dot (sub2 g v) (sub2 g v) := by
  unfold dot; nlinarith [sq_nonneg (sub2 g v 0), sq_nonneg (sub2 g v 1)]

/-- The rational distance proxy is within `2^{-t}` of the distance. -/
theorem rdist_close (t : ℕ) (v g : Q2) :
    |(rdist t v g : ℝ) - dist (rationalEuclideanPoint g) (rationalEuclideanPoint v)| ≤
      1 / 2 ^ t := by
  have h := rationalDyadicSqrtUpper_abs_error (dot_sub2_nonneg g v) t
  rw [dot_sub2_real, Real.sqrt_sq dist_nonneg, abs_sub_comm, zpow_neg, zpow_natCast] at h
  simpa [rdist, one_div] using h

/-! ## The distance condition stencil -/

/-- The `a`-th stencil value for the distance condition at precision `s`. -/
def condValueD (s K₀ : ℕ) (v g : Q2) (a : ℕ) : ℚ :=
  rationalDyadicFloor (rdist s v (grid g s)) s + (((a : ℤ) - K₀ : ℤ) : ℚ) / ((2 ^ s : ℕ) : ℚ)

/-- The one-dimensional code of a distance stencil value. -/
def condCodeD (s K₀ : ℕ) (v g : Q2) (a : ℕ) : BitString :=
  rationalEuclideanVectorCode 1 (fun _ => condValueD s K₀ v g a)

theorem condCodeD_computable {α : Type*} [Primcodable α] {s a : α → ℕ} {v g : α → Q2}
    (K₀ : ℕ) (hs : Computable s) (hv : Computable v) (hg : Computable g)
    (ha : Computable a) : Computable (fun x => condCodeD (s x) K₀ (v x) (g x) (a x)) := by
  have hfloor := rationalDyadicFloor_computable.comp
    ((rdist_computable hs hv (grid_computable hg hs)).pair hs)
  have hN : Computable (fun x => (a x : ℤ) + (-(K₀ : ℤ))) := by
    have hcast : Computable (fun x => (a x : ℤ)) :=
      ComputableReals.primrec_natCastInt.to_comp.comp ha
    exact ComputableReals.primrec_intAdd.to_comp.comp hcast (Computable.const _)
  have hD : Computable (fun x => 2 ^ s x) := comp_pow.comp hs
  have hq : Computable (fun x => (((a x : ℤ) - K₀ : ℤ) : ℚ) / ((2 ^ s x : ℕ) : ℚ)) :=
    computable_of_num_den hN hD (fun x => by positivity)
      (fun _ => by rw [sub_eq_add_neg])
  have hval : Computable (fun x => condValueD (s x) K₀ (v x) (g x) (a x)) :=
    computable₂_ratAdd.comp hfloor hq
  have hvec : Computable (fun x => (fun _ : Fin 1 => condValueD (s x) K₀ (v x) (g x) (a x))) := by
    have hv1 : Computable (fun x : α => List.Vector.ofFn
        (fun _ : Fin 1 => condValueD (s x) K₀ (v x) (g x) (a x))) :=
      Computable.vector_ofFn (fun _ => hval)
    exact (Primrec.vector_get'.to_comp.comp hv1).of_eq
      (fun x => by funext j; simp only [List.Vector.get_ofFn])
  exact (rationalEuclideanVectorCode_computable 1).comp hvec

/-! ## Admission of a target by a short program -/

/-- A program of length at most `m` maps one of the `2K₀+1` distance stencil
conditions of the target `g` to a scalar within `B 2^{-r}` of `rdist r v g`. -/
def AdmitsD (Ψ : BitString → BitString → Part BitString) (r s m K₀ B : ℕ) (v g : Q2) :
    Prop :=
  ∃ a : ℕ, ∃ π : BitString, (a ≤ 2 * K₀ ∧ π.length ≤ m) ∧
    ∃ out ∈ Ψ π (condCodeD s K₀ v g a),
      |outValue out - rdist r v g| ≤ (B : ℚ) / (2 : ℚ) ^ r

theorem isREIn_admitsD {κ : Type*} [Primcodable κ] (A : Set ℕ)
    (Ψ : κ × (BitString × BitString) →. BitString) (hΨ : PartrecIn {charOracle A} Ψ)
    {r s m : κ → ℕ} {v g : κ → Q2} (hr : Computable r) (hs : Computable s)
    (hm : Computable m) (hv : Computable v) (hg : Computable g) (K₀ B : ℕ) :
    IsREIn A (fun k => AdmitsD (fun π c => Ψ (k, (π, c))) (r k) (s k) (m k) K₀ B (v k) (g k)) := by
  have hk : Computable (fun x : κ × (ℕ × BitString) => x.1) := Computable.fst
  have ha : Computable (fun x : κ × (ℕ × BitString) => x.2.1) :=
    Computable.fst.comp Computable.snd
  have hπ : Computable (fun x : κ × (ℕ × BitString) => x.2.2) :=
    Computable.snd.comp Computable.snd
  have hcond := condCodeD_computable K₀ (hs.comp hk) (hv.comp hk) (hg.comp hk) ha
  have hf : PartrecIn {charOracle A} (fun x : κ × (ℕ × BitString) =>
      Ψ (x.1, (x.2.2, condCodeD (s x.1) K₀ (v x.1) (g x.1) x.2.1))) :=
    hΨ.comp (hk.pair (hπ.pair hcond)).computableIn
  let Q : κ × (ℕ × BitString) → BitString → Bool := fun x out =>
    decide (x.2.1 ≤ 2 * K₀) && decide (x.2.2.length ≤ m x.1) &&
      scalarClose (r x.1) B (outValue out) (rdist (r x.1) (v x.1) (g x.1))
  have hQ : Computable₂ Q := by
    have hx : Computable (fun p : (κ × (ℕ × BitString)) × BitString => p.1) := Computable.fst
    have ho : Computable (fun p : (κ × (ℕ × BitString)) × BitString => p.2) := Computable.snd
    have h1 : Computable (fun p : (κ × (ℕ × BitString)) × BitString =>
        decide (p.1.2.1 ≤ 2 * K₀)) :=
      (PrimrecRel.decide Primrec.nat_le).to_comp.comp (ha.comp hx) (Computable.const _)
    have h2 : Computable (fun p : (κ × (ℕ × BitString)) × BitString =>
        decide (p.1.2.2.length ≤ m p.1.1)) :=
      (PrimrecRel.decide Primrec.nat_le).to_comp.comp
        (Computable.list_length.comp (hπ.comp hx)) (hm.comp (hk.comp hx))
    have h3 := scalarClose_computable B (hr.comp (hk.comp hx)) (outValue_computable.comp ho)
      (rdist_computable (hr.comp (hk.comp hx)) (hv.comp (hk.comp hx)) (hg.comp (hk.comp hx)))
    exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp h1 h2) h3).to₂
  have hE := IsREIn.exists (β := ℕ × BitString) (isREIn_exists_mem A _ hf Q hQ)
  refine isREIn_of_iff hE ?_
  intro k
  constructor
  · rintro ⟨⟨a, π⟩, out, hout, hq⟩
    simp only [Q, Bool.and_eq_true, decide_eq_true_eq, scalarClose_iff] at hq
    exact ⟨a, π, ⟨hq.1.1, hq.1.2⟩, out, hout, hq.2⟩
  · rintro ⟨a, π, ⟨h1, h2⟩, out, hout, hc⟩
    refine ⟨(a, π), out, hout, ?_⟩
    simp only [Q, Bool.and_eq_true, decide_eq_true_eq, scalarClose_iff]
    exact ⟨⟨h1, h2⟩, hc⟩

/-! ## Boxes -/

/-- The closed coordinate box of half-width `w` around `c`. -/
def boxTest (c : Q2) (w : ℚ) (g : Q2) : Bool :=
  decide (g 0 - c 0 ≤ w) && decide (c 0 - g 0 ≤ w) &&
    (decide (g 1 - c 1 ≤ w) && decide (c 1 - g 1 ≤ w))

/-- Membership in the box. -/
def BoxOK (c : Q2) (w : ℚ) (g : Q2) : Prop := boxTest c w g = true

instance (c : Q2) (w : ℚ) (g : Q2) : Decidable (BoxOK c w g) :=
  inferInstanceAs (Decidable (boxTest c w g = true))

theorem boxOK_iff (c : Q2) (w : ℚ) (g : Q2) :
    BoxOK c w g ↔ ∀ k, |g k - c k| ≤ w := by
  simp only [BoxOK, boxTest, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩ k
    fin_cases k
    · exact abs_le.mpr ⟨by simp; linarith, by simpa using h1⟩
    · exact abs_le.mpr ⟨by simp; linarith, by simpa using h3⟩
  · intro h
    have h0 := abs_le.mp (h 0)
    have h1 := abs_le.mp (h 1)
    exact ⟨⟨h0.2, by linarith [h0.1]⟩, h1.2, by linarith [h1.1]⟩

theorem boxTest_computable {α : Type*} [Primcodable α] (c : Q2) (w : ℚ) {g : α → Q2}
    (hg : Computable g) : Computable (fun x => boxTest c w (g x)) := by
  have hle {f h : α → ℚ} (hf : Computable f) (hh : Computable h) :
      Computable (fun a => decide (f a ≤ h a)) :=
    ComputableReals.primrec_ratLe.decide.to_comp.comp hf hh
  have hco (k : Fin 2) := computable_apply_coord hg k
  have d1 := hle (ComputableReals.computable_ratSub.comp (hco 0) (Computable.const (c 0)))
    (Computable.const w)
  have d2 := hle (ComputableReals.computable_ratSub.comp (Computable.const (c 0)) (hco 0))
    (Computable.const w)
  have d3 := hle (ComputableReals.computable_ratSub.comp (hco 1) (Computable.const (c 1)))
    (Computable.const w)
  have d4 := hle (ComputableReals.computable_ratSub.comp (Computable.const (c 1)) (hco 1))
    (Computable.const w)
  exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp d1 d2)
    (Primrec.and.to_comp.comp d3 d4)).of_eq (fun _ => rfl)

theorem computable_zcode : Computable zcode :=
  (natBits_computable.comp Computable.encode).of_eq (fun _ => rfl)

/-! ## Slope labels -/

/-- The other coordinate. -/
def oth (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

theorem oth_ne (i : Fin 2) : oth i ≠ i := by fin_cases i <;> decide

/-- The slope of `g − v` in the chart with leading coordinate `i`. -/
def slope (i : Fin 2) (v g : Q2) : ℚ := sub2 g v (oth i) / sub2 g v i

/-- The precision-`q` slope label of the target `g` seen from the centre `v`. -/
def slopeLabel (i : Fin 2) (q : ℕ) (v g : Q2) : ℤ := ⌊(2 : ℚ) ^ q * slope i v g⌋

theorem computable_ratFloor : Computable (fun x : ℚ => ⌊x⌋) := by
  have h := ComputableReals.primrec_ratNum.to_comp.comp
    (rationalDyadicFloor_computable.comp (Computable.id.pair (Computable.const 0)))
  refine h.of_eq (fun x => ?_)
  simp [rationalDyadicFloor]

theorem slope_computable {α : Type*} [Primcodable α] (i : Fin 2) {v g : α → Q2}
    (hv : Computable v) (hg : Computable g) : Computable (fun a => slope i (v a) (g a)) := by
  have hs := sub2_computable hg hv
  exact (computable₂_ratMul.comp (computable_apply_coord hs (oth i))
    (computable_ratInv.comp (computable_apply_coord hs i))).of_eq (fun _ => by
      simp [slope, div_eq_mul_inv])

theorem slopeLabel_computable {α : Type*} [Primcodable α] (i : Fin 2) {q : α → ℕ}
    {v g : α → Q2} (hq : Computable q) (hv : Computable v) (hg : Computable g) :
    Computable (fun a => slopeLabel i (q a) (v a) (g a)) := by
  have hp : Computable (fun a => ((2 : ℚ) ^ q a)) := by
    have h : Computable (fun a => (((2 ^ q a : ℕ) : ℤ) : ℚ)) :=
      computable_of_num_den (N := fun a => ((2 ^ q a : ℕ) : ℤ)) (D := fun _ => 1)
        (ComputableReals.primrec_natCastInt.to_comp.comp (comp_pow.comp hq))
        (Computable.const 1) (fun _ => Nat.one_pos) (fun _ => by simp)
    exact h.of_eq (fun _ => by push_cast; rfl)
  exact computable_ratFloor.comp (computable₂_ratMul.comp hp (slope_computable i hv hg))

end

end Kolmogorov.PointToSet.Cholak
