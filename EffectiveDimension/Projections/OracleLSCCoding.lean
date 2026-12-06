/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.BillingsleyComputability
import KolmogorovMathlib.Oracle.KraftChaitin

/-!
# Coding theorem for lower semicomputable discrete semimeasures, relative to an oracle

If `p : β → ℝ` is nonnegative, summable and lower semicomputable relative to `A`, then
`K^A(b) ≤ log₂ (1 / p b) + O(1)` for every `b` with `p b > 0`, where `b` is coded by the
binary expansion of its `Encodable` index. This is the relativized coding theorem
(Levin; Li–Vitányi, Theorem 4.3.3) used by Stull, *Optimal oracles*, Lemma 12.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

variable {β : Type*} [Primcodable β]

/-- Binary codes of the points of positive weight. -/
def lscCodeDomain (p : β → ℝ) (x : BitString) : Prop :=
  ∃ b : β, 0 < p b ∧ natBits (Encodable.encode b) = x

theorem natBits_encode_injective : Function.Injective (fun b : β => natBits (Encodable.encode b)) := by
  intro a b h
  have h' : decodeBits (natBits (Encodable.encode a)) =
      decodeBits (natBits (Encodable.encode b)) := congrArg decodeBits h
  simp only [natBits, decodeBits_natBits] at h'
  exact Encodable.encode_injective h'

/-- The point coded by a member of the code domain. -/
noncomputable def lscCodePoint {p : β → ℝ} (x : Subtype (lscCodeDomain p)) : β :=
  Classical.choose x.property

theorem lscCodePoint_spec {p : β → ℝ} (x : Subtype (lscCodeDomain p)) :
    0 < p (lscCodePoint x) ∧ natBits (Encodable.encode (lscCodePoint x)) = x.val :=
  Classical.choose_spec x.property

/-- The coding cost `log₂ (1 / p b)`. -/
noncomputable def lscCodeCost (p : β → ℝ) (x : Subtype (lscCodeDomain p)) : ℝ :=
  Real.logb 2 (p (lscCodePoint x))⁻¹

theorem logb_inv_lt_iff {y : ℝ} (hy : 0 < y) (q : ℝ) :
    Real.logb 2 y⁻¹ < q ↔ (2 : ℝ) ^ (-q) < y := by
  rw [Real.logb_inv]
  constructor
  · intro h
    exact (Real.lt_logb_iff_rpow_lt (by norm_num) hy).mp (by linarith)
  · intro h
    have := (Real.lt_logb_iff_rpow_lt (by norm_num) hy).mpr h
    linarith

open Classical in
/-- The strict rational upper cut of `log₂ (1/p b)` is enumerable relative to `A`. -/
theorem lsc_logInv_upperCut (A : Set ℕ) (p : β → ℝ) (hlsc : IsLowerSemicomputableIn A p) :
    IsREIn A (fun bq : β × ℚ => (2 : ℝ) ^ (-(bq.2 : ℝ)) < p bq.1) := by
  let Z : Type _ := (β × ℚ) × ℚ
  let test : Z → Prop := fun z =>
    0 < z.2 ∧ (z.2 : ℝ) < p z.1.1 ∧ billingsleyTwoNegPowCut z.1.2 z.2
  change IsREIn A (fun xq : β × ℚ => (xq.2 : ℝ) < p xq.1) at hlsc
  have hfst : ComputableIn {charOracle A} (fun z : Z => z.1) := ComputableIn.fst
  have hsnd : ComputableIn {charOracle A} (fun z : Z => z.2) := ComputableIn.snd
  have hP' : IsREIn A (fun z : Z => (z.2 : ℝ) < p z.1.1) :=
    IsREIn.comp hlsc ((ComputableIn.fst.comp hfst).pair hsnd)
  have hposDec := computable₂_ratLt.computableIn₂.comp (ComputableIn.const (0 : ℚ)) hsnd
  have hpos : IsREIn A (fun z : Z => 0 < z.2) :=
    isREIn_of_computableIn_decide _ _ (hposDec.of_eq fun _ => rfl)
  have hcutDec := billingsleyTwoNegPowCut_computable.computableIn.comp
    ((ComputableIn.snd.comp hfst).pair hsnd)
  have hcut : IsREIn A (fun z : Z => billingsleyTwoNegPowCut z.1.2 z.2) :=
    isREIn_of_computableIn_decide _ _ (hcutDec.of_eq fun _ => rfl)
  have htest : IsREIn A test := by
    simpa [test, and_assoc] using (hpos.and hP').and hcut
  have hprojected : IsREIn A (fun xq : β × ℚ => ∃ r : ℚ, test (xq, r)) :=
    IsREIn.exists (A := A) (α := β × ℚ) (β := ℚ)
      (F := fun z : (β × ℚ) × ℚ => test z) htest
  have heq : (fun bq : β × ℚ => (2 : ℝ) ^ (-(bq.2 : ℝ)) < p bq.1) =
      (fun xq : β × ℚ => ∃ r : ℚ, test (xq, r)) := by
    funext xq
    apply propext
    constructor
    · intro hthreshold
      obtain ⟨r, hrlow, hrhigh⟩ := exists_rat_btwn hthreshold
      have hrposR : 0 < (r : ℝ) := (Real.rpow_pos_of_pos (by norm_num) _).trans hrlow
      have hrpos : 0 < r := by exact_mod_cast hrposR
      exact ⟨r, hrpos, hrhigh, (billingsleyTwoNegPowCut_iff hrpos).mpr hrlow⟩
    · rintro ⟨r, hrpos, hrhigh, hcut⟩
      exact ((billingsleyTwoNegPowCut_iff hrpos).mp hcut).trans hrhigh
  exact heq.symm ▸ hprojected

/-- The coding cost is upper semicomputable relative to `A` on the code domain. -/
theorem lscCodeCost_upperSemicomputable (A : Set ℕ) (p : β → ℝ)
    (hlsc : IsLowerSemicomputableIn A p) :
    IsUpperSemicomputableOnIn A (lscCodeDomain p) (lscCodeCost p) := by
  have hE := lsc_logInv_upperCut A p hlsc
  have hMap : Computable (fun bq : β × ℚ => (natBits (Encodable.encode bq.1), bq.2)) := by
    have h1 : Computable (fun b : β => natBits (Encodable.encode b)) :=
      natBits_computable.comp Computable.encode
    exact (h1.comp Computable.fst).pair Computable.snd
  refine ⟨fun xq : BitString × ℚ =>
      ∃ bq : β × ℚ, (2 : ℝ) ^ (-(bq.2 : ℝ)) < p bq.1 ∧
        (natBits (Encodable.encode bq.1), bq.2) = xq, hE.image hMap, ?_, ?_⟩
  · rintro x q ⟨⟨b, r⟩, hcost, hpair⟩
    have hx : natBits (Encodable.encode b) = x := congrArg Prod.fst hpair
    have hr : r = q := congrArg Prod.snd hpair
    subst hr
    have hpb : 0 < p b := (Real.rpow_pos_of_pos (by norm_num) _).trans hcost
    refine ⟨⟨b, hpb, hx⟩, ?_⟩
    have hdom : lscCodeDomain p x := ⟨b, hpb, hx⟩
    have hspec := lscCodePoint_spec (p := p) ⟨x, hdom⟩
    have hb : lscCodePoint (p := p) ⟨x, hdom⟩ = b :=
      natBits_encode_injective (hspec.2.trans hx.symm)
    show Real.logb 2 (p (lscCodePoint (p := p) ⟨x, hdom⟩))⁻¹ < (r : ℝ)
    rw [hb]
    exact (logb_inv_lt_iff hpb r).mpr hcost
  · intro x ε hε
    have hspec := lscCodePoint_spec x
    obtain ⟨q, hlow, hhigh⟩ :=
      exists_rat_btwn (lt_add_of_pos_right (lscCodeCost p x) hε)
    refine ⟨q, ⟨(lscCodePoint x, q), ?_, Prod.ext hspec.2 rfl⟩, hhigh⟩
    exact (logb_inv_lt_iff hspec.1 q).mp hlow

/-- **Relativized coding theorem.** A nonnegative, summable function that is lower
semicomputable relative to `A` bounds `K^A` by `log₂ (1/p) + O(1)` on its support. -/
theorem oracle_coding_of_lsc (A : Set ℕ) (p : β → ℝ) (hp0 : ∀ b, 0 ≤ p b)
    (hlsc : IsLowerSemicomputableIn A p) (hsum : Summable p) :
    ∃ c : ℕ, ∀ b : β, 0 < p b →
      (oracleComplexity A (natBits (Encodable.encode b)) : ℝ) ≤ Real.logb 2 (p b)⁻¹ + c := by
  have hupper := lscCodeCost_upperSemicomputable A p hlsc
  set M : ℝ≥0∞ := ENNReal.ofReal (∑' b, p b) with hM
  have hterm : ∀ x : Subtype (lscCodeDomain p),
      (2 : ℝ≥0∞) ^ (-lscCodeCost p x) = ENNReal.ofReal (p (lscCodePoint x)) := by
    intro x
    have hpos := (lscCodePoint_spec x).1
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [h2, ENNReal.ofReal_rpow_of_pos (by norm_num), lscCodeCost, Real.logb_inv,
      neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hpos]
  have hinj : Function.Injective (fun x : Subtype (lscCodeDomain p) => lscCodePoint x) := by
    intro x y hxy
    apply Subtype.ext
    rw [← (lscCodePoint_spec x).2, ← (lscCodePoint_spec y).2]
    exact congrArg (fun b : β => natBits (Encodable.encode b)) hxy
  have hmass : (∑' x : Subtype (lscCodeDomain p), (2 : ℝ≥0∞) ^ (-lscCodeCost p x)) ≤ M := by
    calc (∑' x : Subtype (lscCodeDomain p), (2 : ℝ≥0∞) ^ (-lscCodeCost p x))
        = ∑' x : Subtype (lscCodeDomain p),
            (fun b => ENNReal.ofReal (p b)) (lscCodePoint x) := by
          congr 1; funext x; exact hterm x
      _ ≤ ∑' b, ENNReal.ofReal (p b) :=
          ENNReal.tsum_comp_le_tsum_of_injective hinj (fun b => ENNReal.ofReal (p b))
      _ = M := by rw [hM, ENNReal.ofReal_tsum_of_nonneg hp0 hsum]
  obtain ⟨C, hC⟩ := oracle_coding_finite_mass A (lscCodeDomain p)
    (lscCodeCost p) hupper M hmass ENNReal.ofReal_lt_top
  refine ⟨C, fun b hb => ?_⟩
  have hdom : lscCodeDomain p (natBits (Encodable.encode b)) := ⟨b, hb, rfl⟩
  have h := hC ⟨_, hdom⟩
  have hpt : lscCodePoint (p := p) ⟨_, hdom⟩ = b :=
    natBits_encode_injective (lscCodePoint_spec (p := p) ⟨_, hdom⟩).2
  simpa only [lscCodeCost, hpt] using h

end Kolmogorov.PointToSet
