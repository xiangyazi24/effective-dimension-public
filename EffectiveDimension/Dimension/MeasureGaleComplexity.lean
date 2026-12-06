/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.MeasureGaleConstructive
import EffectiveDimension.Dimension.RelativeKaryCapitalLowerSemicomputable
import EffectiveDimension.Dimension.BillingsleyComputability
import EffectiveDimension.Dimension.BillingsleyCodingEffective
import KolmogorovMathlib.Oracle.KraftChaitin

/-!
# Lutz–Mayordomo, Theorem 4.1: dimensions of points by prefix complexity

Lutz and Mayordomo, *Dimensions of points in self-similar fractals*,
Theorem 4.1: if `ν` is a strongly positive computable probability measure on
`Σ^∞`, then for every `S ∈ Σ^∞`

* `dim^ν(S) = liminf_{m → ∞} K(S[0..m-1]) / I_ν(S[0..m-1])`,
* `Dim^ν(S) = limsup_{m → ∞} K(S[0..m-1]) / I_ν(S[0..m-1])`,

where `I_ν(w) = log₂ (1/ν(w))` is the Shannon self-information,
`dim^ν(S) = cdim^ν({S})`, `Dim^ν(S) = cDim^ν({S})` and `K` is prefix
complexity.  The alphabet is `Σ = {0, …, k-1}` with `k ≥ 2`; a word is fed to
the optimal binary prefix machine through the fixed-width injective encoding
`wordBits`.  The constructive dimensions `cdimNu`, `cDimNu` and the notion of
computable measure are those of `MeasureGaleConstructive`.

## Proof

Write `K(w)` for the complexity and `I(w)` for the information.  Strong
positivity gives `κ > 0` with `I(w) ≥ κ |w|`.

(`dim ≤ liminf`)  Let `liminf < s'' < s' = a/b`.  Let `m(w)` be the
`k`-ary prefix mass `∑_{w ⊑ v} 2^{-K(v)}`-type semimeasure of the optimal
machine; it satisfies `∑_a m(wa) ≤ m(w)`, `m(w) ≥ 2^{-K(w)}`, and is lower
semicomputable.  Then `d(w) = m(w) ν(w)^{-s'}` is a constructive
`ν`-`s'`-supergale.  Whenever `K(S[0..t-1]) < s'' I(S[0..t-1])`,
`d(S[0..t-1]) ≥ 2^{s' I - K} ≥ 2^{(s' - s'') κ t}`; this happens infinitely
often, so `d` succeeds on `S`, whence `dim^ν(S) ≤ s'`.

(`liminf ≤ dim`)  Let `d` be a constructive `ν`-`s`-supergale succeeding on
`S` and let `s'' > s` be rational.  The words with `d(w) > 1` form an
enumerable set, and on it `c(w) = s'' I(w)` is upper semicomputable.  The
mass `∑_{d(w)>1} 2^{-c(w)} = ∑_{d(w)>1} ν(w)^{s''} ≤ ∑_w d(w) ν(w)^{s''}` is
finite (`summable_weight`), so the Kraft–Chaitin coding theorem gives a
constant `C` with `K(w) ≤ s'' I(w) + C` whenever `d(w) > 1`.  Success gives
infinitely many such prefixes, and `C / I(S[0..t-1]) → 0`, so the liminf is at
most `s''`.  The strong forms use "eventually" in place of "infinitely often".
-/

open scoped ENNReal BigOperators Topology Computability
open Filter

namespace Kolmogorov
namespace LutzMayordomo

open Kolmogorov.LSCCalculus Kolmogorov.PointToSet

noncomputable section

/-! ### Information and the complexity rate -/

/-- Shannon self-information `I_ν(w) = log₂ (1/ν(w))`. -/
def nuInfo {α : Type*} (ν : List α → ℝ) (w : List α) : ℝ :=
  Real.logb 2 (ν w)⁻¹

/-- `K(S[0..m-1]) / I_ν(S[0..m-1])`, with value `0` at `m = 0`. -/
def nuComplexityRate {k : ℕ} (ν : List (Fin k) → ℝ) (S : ℕ → Fin k) (m : ℕ) : ℝ≥0∞ :=
  if m = 0 then 0 else
    (kAryWordComplexity k ∅ (seqPrefix S m) : ℝ≥0∞) /
      ENNReal.ofReal (nuInfo ν (seqPrefix S m))

namespace StronglyPositiveMeasure

variable {α : Type*} [Fintype α] (μ : StronglyPositiveMeasure α)

theorem two_rpow_nuInfo (w : List α) : (2 : ℝ) ^ nuInfo μ.ν w = (μ.ν w)⁻¹ :=
  Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr (μ.pos w))

/-- Information grows at least linearly with length. -/
theorem exists_nuInfo_linear [Nontrivial α] :
    ∃ κ : ℝ, 0 < κ ∧ ∀ w, κ * w.length ≤ nuInfo μ.ν w := by
  obtain ⟨δ, hδ, hδ1, hdec⟩ := μ.exists_decay
  have h1δ : 0 < 1 - δ := by linarith
  have hgt : 1 < (1 - δ)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) h1δ, inv_one]; linarith
  refine ⟨Real.logb 2 (1 - δ)⁻¹, Real.logb_pos (by norm_num) hgt, fun w => ?_⟩
  have hle : ((1 - δ)⁻¹) ^ w.length ≤ (μ.ν w)⁻¹ := by
    rw [inv_pow]
    exact inv_anti₀ (μ.pos w) (hdec w).2
  calc Real.logb 2 (1 - δ)⁻¹ * w.length = Real.logb 2 (((1 - δ)⁻¹) ^ w.length) := by
        rw [Real.logb_pow, mul_comm]
    _ ≤ nuInfo μ.ν w :=
        Real.logb_le_logb_of_le (by norm_num) (pow_pos (inv_pos.mpr h1δ) _) hle

/-- Information is a strict cut of the measure at a power of two. -/
theorem nuInfo_lt_iff (w : List α) (q : ℝ) :
    nuInfo μ.ν w < q ↔ (2 : ℝ) ^ (-q) < μ.ν w := by
  have hP := μ.pos w
  rw [nuInfo, Real.logb_inv]
  constructor
  · intro h
    exact (Real.lt_logb_iff_rpow_lt (by norm_num) hP).mp (by linarith)
  · intro h
    have := (Real.lt_logb_iff_rpow_lt (by norm_num) hP).mpr h
    linarith

/-- `2^{-s I(w)} = ν(w)^s`. -/
theorem two_rpow_neg_mul_nuInfo (s : ℝ) (w : List α) :
    (2 : ℝ) ^ (-(s * nuInfo μ.ν w)) = μ.ν w ^ s := by
  have h0 := μ.nonneg w
  rw [show -(s * nuInfo μ.ν w) = nuInfo μ.ν w * (-s) by ring,
    Real.rpow_mul (by norm_num), μ.two_rpow_nuInfo, Real.rpow_neg (inv_nonneg.mpr h0),
    Real.inv_rpow h0, inv_inv]

end StronglyPositiveMeasure

/-! ### Coding: large capital forces low complexity -/

section Coding

variable {k : ℕ}

/-- Binary codes of words of capital greater than one. -/
def nuCodeDomain (d : List (Fin k) → ℝ) (x : BitString) : Prop :=
  ∃ w : List (Fin k), 1 < d w ∧ wordBits (Fin k) w = x

/-- The coding cost `s · I_ν(w)` of the word coded by `x`. -/
def nuCodeCost (ν : List (Fin k) → ℝ) (s : ℚ) (d : List (Fin k) → ℝ)
    (x : Subtype (nuCodeDomain d)) : ℝ :=
  (s : ℝ) * nuInfo ν (billingsleyWordCodeDecode k x.val)

theorem nuCodeDomain_decode {d : List (Fin k) → ℝ} {x : BitString} (hx : nuCodeDomain d x) :
    wordBits (Fin k) (billingsleyWordCodeDecode k x) = x ∧
      1 < d (billingsleyWordCodeDecode k x) := by
  obtain ⟨w, hw, rfl⟩ := hx
  rw [billingsleyWordCodeDecode_wordBits]
  exact ⟨rfl, hw⟩

variable (μ : StronglyPositiveMeasure (Fin k))

open Classical in
/-- Strict rational upper cuts of the information are enumerable when the
measure is lower semicomputable. -/
theorem nuInfo_upperCut (hν : IsLowerSemicomputableIn (∅ : Set ℕ) μ.ν) :
    IsREIn (∅ : Set ℕ)
      (fun wq : List (Fin k) × ℚ => nuInfo μ.ν wq.1 < (wq.2 : ℝ)) := by
  let Z : Type := ((List (Fin k) × ℚ) × ℚ)
  let test : Z → Prop := fun z =>
    0 < z.2 ∧ (z.2 : ℝ) < μ.ν z.1.1 ∧ billingsleyTwoNegPowCut z.1.2 z.2
  change IsREIn (∅ : Set ℕ) (fun xq : List (Fin k) × ℚ => (xq.2 : ℝ) < μ.ν xq.1) at hν
  have hfst : ComputableIn {charOracle (∅ : Set ℕ)} (fun z : Z => z.1) := ComputableIn.fst
  have hsnd : ComputableIn {charOracle (∅ : Set ℕ)} (fun z : Z => z.2) := ComputableIn.snd
  have hP' : IsREIn (∅ : Set ℕ) (fun z : Z => (z.2 : ℝ) < μ.ν z.1.1) :=
    IsREIn.comp hν ((ComputableIn.fst.comp hfst).pair hsnd)
  have hposDec := computable₂_ratLt.computableIn₂.comp (ComputableIn.const (0 : ℚ)) hsnd
  have hpos : IsREIn (∅ : Set ℕ) (fun z : Z => 0 < z.2) :=
    isREIn_of_computableIn_decide _ _ (hposDec.of_eq fun _ => rfl)
  have hcutDec := billingsleyTwoNegPowCut_computable.computableIn.comp
    ((ComputableIn.snd.comp hfst).pair hsnd)
  have hcut : IsREIn (∅ : Set ℕ) (fun z : Z => billingsleyTwoNegPowCut z.1.2 z.2) :=
    isREIn_of_computableIn_decide _ _ (hcutDec.of_eq fun _ => rfl)
  have htest : IsREIn (∅ : Set ℕ) test := by
    simpa [test, and_assoc] using (hpos.and hP').and hcut
  have hprojected : IsREIn (∅ : Set ℕ)
      (fun xq : List (Fin k) × ℚ => ∃ r : ℚ, test (xq, r)) :=
    IsREIn.exists (A := (∅ : Set ℕ)) (α := List (Fin k) × ℚ) (β := ℚ)
      (F := fun z : (List (Fin k) × ℚ) × ℚ => test z) htest
  have heq : (fun xq : List (Fin k) × ℚ => nuInfo μ.ν xq.1 < (xq.2 : ℝ)) =
      (fun xq : List (Fin k) × ℚ => ∃ r : ℚ, test (xq, r)) := by
    funext xq
    apply propext
    constructor
    · intro hinfo
      have hthreshold := (μ.nuInfo_lt_iff xq.1 xq.2).mp hinfo
      obtain ⟨r, hrlow, hrhigh⟩ := exists_rat_btwn hthreshold
      have hrposR : 0 < (r : ℝ) := (Real.rpow_pos_of_pos (by norm_num) _).trans hrlow
      have hrpos : 0 < r := by exact_mod_cast hrposR
      exact ⟨r, hrpos, hrhigh, (billingsleyTwoNegPowCut_iff hrpos).mpr hrlow⟩
    · rintro ⟨r, hrpos, hrhigh, hcut⟩
      exact (μ.nuInfo_lt_iff xq.1 xq.2).mpr
        (((billingsleyTwoNegPowCut_iff hrpos).mp hcut).trans hrhigh)
  exact heq.symm ▸ hprojected

/-- Strict rational upper cuts of `s · I_ν` for a positive rational `s`. -/
theorem nuCost_upperCut (hν : IsLowerSemicomputableIn (∅ : Set ℕ) μ.ν)
    (s : ℚ) (hs : 0 < s) :
    IsREIn (∅ : Set ℕ)
      (fun wq : List (Fin k) × ℚ => (s : ℝ) * nuInfo μ.ν wq.1 < (wq.2 : ℝ)) := by
  have hmul := computable₂_ratMul.comp (Computable.snd : Computable
    (fun wq : List (Fin k) × ℚ => wq.2)) (Computable.const s⁻¹)
  have hmap := (Computable.fst : Computable (fun wq : List (Fin k) × ℚ => wq.1)).pair hmul
  have h := (nuInfo_upperCut μ hν).comp hmap.computableIn
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hEq (wq : List (Fin k) × ℚ) :
      nuInfo μ.ν wq.1 < (((wq.2 * s⁻¹ : ℚ)) : ℝ) ↔
        (s : ℝ) * nuInfo μ.ν wq.1 < (wq.2 : ℝ) := by
    rw [Rat.cast_mul, Rat.cast_inv, ← div_eq_mul_inv, lt_div_iff₀ hsR, mul_comm]
  simpa only [hEq] using h

/-- The words of capital greater than one are enumerable. -/
theorem active_isREIn {d : List (Fin k) → ℝ} (hdc : IsConstructive d) :
    IsREIn (∅ : Set ℕ) (fun w : List (Fin k) => 1 < d w) := by
  have h : IsREIn (∅ : Set ℕ) (fun wq : List (Fin k) × ℚ => (wq.2 : ℝ) < d wq.1) :=
    hdc.approx.lsc
  have hmap : Computable (fun w : List (Fin k) => (w, (1 : ℚ))) :=
    Computable.id.pair (Computable.const (1 : ℚ))
  simpa only [Rat.cast_one] using h.comp hmap.computableIn

/-- The coding cost is upper semicomputable on the code domain. -/
theorem nuCodeCost_upperSemicomputable (hc : IsComputableMeasure μ.ν) (s : ℚ) (hs : 0 < s)
    {d : List (Fin k) → ℝ} (hdc : IsConstructive d) :
    IsUpperSemicomputableOnIn (∅ : Set ℕ) (nuCodeDomain d) (nuCodeCost μ.ν s d) := by
  have hν : IsLowerSemicomputableIn (∅ : Set ℕ) μ.ν := hc.compReal.weak.lsc
  let E : List (Fin k) × ℚ → Prop := fun wq =>
    1 < d wq.1 ∧ (s : ℝ) * nuInfo μ.ν wq.1 < (wq.2 : ℝ)
  have hE : IsREIn (∅ : Set ℕ) E :=
    ((active_isREIn hdc).comp (Computable.fst : Computable
      (fun wq : List (Fin k) × ℚ => wq.1)).computableIn).and (nuCost_upperCut μ hν s hs)
  have hMap := ((wordBits_computable k).comp (Computable.fst : Computable
      (fun wq : List (Fin k) × ℚ => wq.1))).pair
    (Computable.snd : Computable (fun wq : List (Fin k) × ℚ => wq.2))
  have hImage := hE.image hMap
  refine ⟨fun xq : BitString × ℚ =>
      ∃ wq : List (Fin k) × ℚ, E wq ∧ (wordBits (Fin k) wq.1, wq.2) = xq, hImage, ?_, ?_⟩
  · rintro x q ⟨⟨w, r⟩, ⟨hw, hcost⟩, hpair⟩
    have hx : wordBits (Fin k) w = x := congrArg Prod.fst hpair
    have hr : r = q := congrArg Prod.snd hpair
    subst hr
    refine ⟨⟨w, hw, hx⟩, ?_⟩
    show (s : ℝ) * nuInfo μ.ν (billingsleyWordCodeDecode k x) < (r : ℝ)
    rw [← hx, billingsleyWordCodeDecode_wordBits]
    exact hcost
  · intro x ε hε
    obtain ⟨w, hw, hx⟩ := x.property
    obtain ⟨q, hlow, hhigh⟩ :=
      exists_rat_btwn (lt_add_of_pos_right ((s : ℝ) * nuInfo μ.ν w) hε)
    refine ⟨q, ⟨(w, q), ⟨hw, hlow⟩, Prod.ext hx rfl⟩, ?_⟩
    have hDecode : billingsleyWordCodeDecode k x.val = w := by
      rw [← hx, billingsleyWordCodeDecode_wordBits]
    simpa only [nuCodeCost, hDecode] using hhigh

/-- A constructive function with summable weights `d(w) ν(w)^s` has, at
every word of capital greater than one, complexity at most `s I_ν(w)` up to a
constant. -/
theorem nu_coding_bound (hc : IsComputableMeasure μ.ν) (s : ℚ) (hs : 0 < s)
    {d : List (Fin k) → ℝ} (hd0 : ∀ w, 0 ≤ d w) (hdc : IsConstructive d)
    (hsum : Summable (fun w => d w * μ.ν w ^ (s : ℝ))) :
    ∃ C : ℕ, ∀ w, 1 < d w →
      (kAryWordComplexity k ∅ w : ℝ) ≤ (s : ℝ) * nuInfo μ.ν w + C := by
  have hupper := nuCodeCost_upperSemicomputable μ hc s hs hdc
  set M : ℝ≥0∞ := ENNReal.ofReal (∑' w, d w * μ.ν w ^ (s : ℝ)) with hM
  have hterm : ∀ x : Subtype (nuCodeDomain d),
      (2 : ℝ≥0∞) ^ (-nuCodeCost μ.ν s d x) ≤
        ENNReal.ofReal (d (billingsleyWordCodeDecode k x.val) *
          μ.ν (billingsleyWordCodeDecode k x.val) ^ (s : ℝ)) := by
    intro x
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [h2, ENNReal.ofReal_rpow_of_pos (by norm_num), nuCodeCost,
      μ.two_rpow_neg_mul_nuInfo]
    refine ENNReal.ofReal_le_ofReal ?_
    exact le_mul_of_one_le_left (Real.rpow_nonneg (μ.nonneg _) _)
      (nuCodeDomain_decode x.property).2.le
  have hinj : Function.Injective
      (fun x : Subtype (nuCodeDomain d) => billingsleyWordCodeDecode k x.val) := by
    intro x y hxy
    apply Subtype.ext
    rw [← (nuCodeDomain_decode x.property).1, ← (nuCodeDomain_decode y.property).1]
    exact congrArg (wordBits (Fin k)) hxy
  have hmass : (∑' x : Subtype (nuCodeDomain d), (2 : ℝ≥0∞) ^ (-nuCodeCost μ.ν s d x)) ≤ M := by
    calc (∑' x : Subtype (nuCodeDomain d), (2 : ℝ≥0∞) ^ (-nuCodeCost μ.ν s d x))
        ≤ ∑' x : Subtype (nuCodeDomain d),
            (fun w => ENNReal.ofReal (d w * μ.ν w ^ (s : ℝ)))
              (billingsleyWordCodeDecode k x.val) := ENNReal.tsum_le_tsum hterm
      _ ≤ ∑' w, ENNReal.ofReal (d w * μ.ν w ^ (s : ℝ)) :=
          ENNReal.tsum_comp_le_tsum_of_injective hinj
            (fun w => ENNReal.ofReal (d w * μ.ν w ^ (s : ℝ)))
      _ = M := by
          rw [hM, ENNReal.ofReal_tsum_of_nonneg
            (fun w => mul_nonneg (hd0 w) (Real.rpow_nonneg (μ.nonneg w) _)) hsum]
  obtain ⟨C, hC⟩ := oracle_coding_finite_mass (∅ : Set ℕ) (nuCodeDomain d)
    (nuCodeCost μ.ν s d) hupper M hmass ENNReal.ofReal_lt_top
  refine ⟨C, fun w hw => ?_⟩
  have h := hC ⟨wordBits (Fin k) w, ⟨w, hw, rfl⟩⟩
  simpa only [kAryWordComplexity, nuCodeCost, billingsleyWordCodeDecode_wordBits] using h

end Coding

/-! ### The prefix-mass gale -/

section Gale

variable {k : ℕ} (μ : StronglyPositiveMeasure (Fin k))

/-- `d(w) = m(w) ν(w)^{-s}`, with `m` the `k`-ary prefix mass of the optimal
prefix machine. -/
def pmGale (s : ℝ) (w : List (Fin k)) : ℝ :=
  (kAryOraclePrefixMass k ∅ w).toReal * (μ.ν w)⁻¹ ^ s

theorem prefixMass_ne_top (w : List (Fin k)) : kAryOraclePrefixMass k ∅ w ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (kAryOraclePrefixMass_le_one k ∅ w)

theorem pmGale_nonneg (s : ℝ) (w : List (Fin k)) : 0 ≤ pmGale μ s w :=
  mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (inv_nonneg.mpr (μ.nonneg w)) _)

theorem pmGale_mul (s : ℝ) (w : List (Fin k)) :
    pmGale μ s w * μ.ν w ^ s = (kAryOraclePrefixMass k ∅ w).toReal := by
  unfold pmGale
  rw [Real.inv_rpow (μ.nonneg w), mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos (μ.pos w) _).ne', mul_one]

theorem pmGale_isSupergale (s : ℝ) : IsMeasureSupergale μ.ν s (pmGale μ s) := by
  refine ⟨pmGale_nonneg μ s, fun w => ?_⟩
  simp only [pmGale_mul]
  rw [← ENNReal.toReal_sum (fun a _ => prefixMass_ne_top _)]
  exact ENNReal.toReal_mono (prefixMass_ne_top w) (kAryOraclePrefixMass_children_le k ∅ w)

omit μ in
theorem prefixMass_toReal_approx :
    IsLSCApproxIn (∅ : Set ℕ)
      (fun w : List (Fin k) => (kAryOraclePrefixMass k ∅ w).toReal) := by
  have h := kAryOracleComplexityCapital_lowerSemicomputable k ∅ 0 le_rfl
  have heq : (fun w : List (Fin k) => (kAryOracleComplexityCapital k ∅ 0 w).toReal) =
      fun w => (kAryOraclePrefixMass k ∅ w).toReal := by
    funext w
    simp [kAryOracleComplexityCapital, kAryGaleFactor]
  rw [heq] at h
  exact (IsLowerSemicomputableIn.weak (fun _ => ENNReal.toReal_nonneg) h).approx

theorem pmGale_isConstructive (hc : IsComputableMeasure μ.ν) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) : IsConstructive (pmGale μ ((a : ℝ) / b)) := by
  have hQ : IsLSCApproxIn (∅ : Set ℕ) (fun w => (μ.ν w)⁻¹ ^ ((a : ℝ) / b)) :=
    (hc.compReal.inv_weak μ.pos).rpow (fun w => inv_nonneg.mpr (μ.nonneg w)) ha hb
  exact isConstructive_of_approx ((prefixMass_toReal_approx.mul hQ
    (fun _ => ENNReal.toReal_nonneg)
    (fun w => Real.rpow_nonneg (inv_nonneg.mpr (μ.nonneg w)) _)).approx)

/-- `d(w) ≥ 2^{s I_ν(w) - K(w)}`. -/
theorem pmGale_lower (s : ℝ) (w : List (Fin k)) :
    (2 : ℝ) ^ (s * nuInfo μ.ν w - kAryWordComplexity k ∅ w) ≤ pmGale μ s w := by
  have hm : ((2 : ℝ≥0∞)⁻¹ ^ kAryWordComplexity k ∅ w).toReal ≤
      (kAryOraclePrefixMass k ∅ w).toReal :=
    ENNReal.toReal_mono (prefixMass_ne_top w) (kAryOraclePrefixMass_complexity_lower k ∅ w)
  simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hm
  have hQ : (μ.ν w)⁻¹ ^ s = (2 : ℝ) ^ (s * nuInfo μ.ν w) := by
    rw [← μ.two_rpow_nuInfo, ← Real.rpow_mul (by norm_num), mul_comm]
  have hK : (2 : ℝ) ^ (-(kAryWordComplexity k ∅ w : ℝ)) =
      (2⁻¹ : ℝ) ^ kAryWordComplexity k ∅ w := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  rw [pmGale, hQ, sub_eq_add_neg, Real.rpow_add (by norm_num), hK, mul_comm]
  exact mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg (by norm_num) _)

omit μ in
theorem eventually_two_rpow_ge {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∀ᶠ m : ℕ in atTop, B ≤ (2 : ℝ) ^ (c * m) := by
  have h1 : 1 < (2 : ℝ) ^ c := Real.one_lt_rpow (by norm_num) hc
  have ht := tendsto_pow_atTop_atTop_of_one_lt h1
  refine (ht.eventually_ge_atTop B).mono fun m hm => ?_
  rwa [Real.rpow_mul (by norm_num), Real.rpow_natCast]

/-- A strict complexity saving below `s'' I_ν` forces the `s'`-gale up
exponentially in the length. -/
theorem pmGale_ge_of_saving {s'' s' κ : ℝ} (hss : s'' < s')
    (hlin : ∀ w, κ * w.length ≤ nuInfo μ.ν w) (w : List (Fin k))
    (hw : (kAryWordComplexity k ∅ w : ℝ) < s'' * nuInfo μ.ν w) :
    (2 : ℝ) ^ ((s' - s'') * κ * w.length) ≤ pmGale μ s' w := by
  refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (pmGale_lower μ s' w)
  have h1 := hlin w
  have h2 : (s' - s'') * (κ * w.length) ≤ (s' - s'') * nuInfo μ.ν w :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  nlinarith

theorem pmGale_succeeds [Nontrivial (Fin k)] {s'' s' : ℝ} (hss : s'' < s') (S : ℕ → Fin k)
    (hfreq : ∃ᶠ m in atTop,
      (kAryWordComplexity k ∅ (seqPrefix S m) : ℝ) < s'' * nuInfo μ.ν (seqPrefix S m)) :
    NuSucceeds (pmGale μ s') S := by
  obtain ⟨κ, hκ, hlin⟩ := μ.exists_nuInfo_linear
  intro B N
  obtain ⟨t, ⟨ht, hB⟩, htN⟩ := ((hfreq.and_eventually
    (eventually_two_rpow_ge (mul_pos (sub_pos.mpr hss) hκ) B)).and_eventually
      (eventually_ge_atTop N)).exists
  refine ⟨t, htN, hB.trans ?_⟩
  simpa using pmGale_ge_of_saving μ hss hlin (seqPrefix S t) ht

theorem pmGale_stronglySucceeds [Nontrivial (Fin k)] {s'' s' : ℝ} (hss : s'' < s')
    (S : ℕ → Fin k)
    (hev : ∀ᶠ m in atTop,
      (kAryWordComplexity k ∅ (seqPrefix S m) : ℝ) < s'' * nuInfo μ.ν (seqPrefix S m)) :
    NuStronglySucceeds (pmGale μ s') S := by
  obtain ⟨κ, hκ, hlin⟩ := μ.exists_nuInfo_linear
  intro B
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and
    (eventually_two_rpow_ge (mul_pos (sub_pos.mpr hss) hκ) B))
  refine ⟨N, fun t ht => (hN t ht).2.trans ?_⟩
  simpa using pmGale_ge_of_saving μ hss hlin (seqPrefix S t) (hN t ht).1

end Gale

/-! ### The complexity rate -/

section Rate

variable {k : ℕ} (μ : StronglyPositiveMeasure (Fin k)) [Nontrivial (Fin k)]

theorem nuInfo_prefix_pos (S : ℕ → Fin k) {m : ℕ} (hm : 0 < m) :
    0 < nuInfo μ.ν (seqPrefix S m) := by
  obtain ⟨κ, hκ, hlin⟩ := μ.exists_nuInfo_linear
  have h := hlin (seqPrefix S m)
  rw [seqPrefix_length] at h
  exact lt_of_lt_of_le (mul_pos hκ (by exact_mod_cast hm)) h

theorem nuComplexityRate_eq (S : ℕ → Fin k) {m : ℕ} (hm : 0 < m) :
    nuComplexityRate μ.ν S m = ENNReal.ofReal
      ((kAryWordComplexity k ∅ (seqPrefix S m) : ℝ) / nuInfo μ.ν (seqPrefix S m)) := by
  have hI := nuInfo_prefix_pos μ S hm
  simp only [nuComplexityRate, ite_eq_right_of_eq_false _ _ (eq_false (Nat.pos_iff_ne_zero.mp hm)),
    ENNReal.ofReal_div_of_pos hI, ENNReal.ofReal_natCast]

theorem nuComplexityRate_lt_iff (S : ℕ → Fin k) {m : ℕ} (hm : 0 < m) (u : ℝ) :
    nuComplexityRate μ.ν S m < ENNReal.ofReal u ↔
      (kAryWordComplexity k ∅ (seqPrefix S m) : ℝ) < u * nuInfo μ.ν (seqPrefix S m) := by
  have hI := nuInfo_prefix_pos μ S hm
  rw [nuComplexityRate_eq μ S hm,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (div_nonneg (by positivity) hI.le)]
  exact div_lt_iff₀ hI

theorem nuComplexityRate_le_of (S : ℕ → Fin k) {m : ℕ} (hm : 0 < m) {u : ℝ}
    (h : (kAryWordComplexity k ∅ (seqPrefix S m) : ℝ) ≤ u * nuInfo μ.ν (seqPrefix S m)) :
    nuComplexityRate μ.ν S m ≤ ENNReal.ofReal u := by
  have hI := nuInfo_prefix_pos μ S hm
  rw [nuComplexityRate_eq μ S hm]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hI).mpr h)

/-- At late prefixes of capital above one, a constructive `ν`-`s`-supergale
bounds the rate by `s + ε`. -/
theorem rate_le_of_active (hc : IsComputableMeasure μ.ν) (S : ℕ → Fin k) {s : ℝ}
    (hs0 : 0 ≤ s) {d : List (Fin k) → ℝ} (hd : IsMeasureSupergale μ.ν s d)
    (hdc : IsConstructive d) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m, N ≤ m → 1 < d (seqPrefix S m) →
      nuComplexityRate μ.ν S m ≤ ENNReal.ofReal (s + ε) := by
  obtain ⟨r, hsr, hrs⟩ := exists_rat_btwn (show s < s + ε / 2 by linarith)
  have hr0 : 0 < r := by exact_mod_cast hs0.trans_lt hsr
  obtain ⟨C, hC⟩ := nu_coding_bound μ hc r hr0 hd.1 hdc (μ.summable_weight hs0 hsr hd)
  obtain ⟨κ, hκ, hlin⟩ := μ.exists_nuInfo_linear
  obtain ⟨N, hN⟩ := exists_nat_gt ((C : ℝ) / (κ * (ε / 2)))
  refine ⟨N + 1, fun m hm hact => ?_⟩
  have hm0 : 0 < m := by omega
  have hK := hC _ hact
  have hI := hlin (seqPrefix S m)
  rw [seqPrefix_length] at hI
  have hκε : 0 < κ * (ε / 2) := mul_pos hκ (by linarith)
  have hNm : (N : ℝ) ≤ m := by exact_mod_cast (show N ≤ m by omega)
  have hCI : (C : ℝ) ≤ ε / 2 * nuInfo μ.ν (seqPrefix S m) := by
    have h1 : (C : ℝ) ≤ κ * (ε / 2) * m := by
      rw [div_lt_iff₀ hκε] at hN
      nlinarith
    nlinarith
  refine nuComplexityRate_le_of μ S hm0 ?_
  have hIpos := nuInfo_prefix_pos μ S hm0
  nlinarith

end Rate

/-! ### Theorem 4.1 -/

section Main

variable {k : ℕ}

theorem cdimNu_le_liminf [Nontrivial (Fin k)] (μ : StronglyPositiveMeasure (Fin k))
    (hc : IsComputableMeasure μ.ν) (S : ℕ → Fin k) :
    cdimNu μ.ν {S} ≤ liminf (nuComplexityRate μ.ν S) atTop := by
  set L := liminf (nuComplexityRate μ.ν S) atTop with hL
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hLt => ?_
  set x := L.toReal with hx
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
  have hLx : L = ENNReal.ofReal x := (ENNReal.ofReal_toReal hLt.ne).symm
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨a, b, ha, hb, hlow, hhigh⟩ :=
    exists_ratio_btwn (show 0 ≤ x + ε / 3 by positivity) (show x + ε / 3 < x + ε by linarith)
  have hlt : L < ENNReal.ofReal (x + ε / 3) := by
    rw [hLx]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have hfreq : ∃ᶠ m in atTop, nuComplexityRate μ.ν S m < ENNReal.ofReal (x + ε / 3) :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
  have hfreq' : ∃ᶠ m in atTop, (kAryWordComplexity k ∅ (seqPrefix S m) : ℝ) <
      (x + ε / 3) * nuInfo μ.ν (seqPrefix S m) :=
    (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun m hm =>
      (nuComplexityRate_lt_iff μ S hm.2 _).mp hm.1
  have hmem : (a : ℝ) / b ∈ nuConstrSupergaleSet μ.ν {S} := by
    refine ⟨by positivity, pmGale μ ((a : ℝ) / b), pmGale_isSupergale μ _,
      pmGale_isConstructive μ hc ha hb, ?_⟩
    rintro T rfl
    exact pmGale_succeeds μ hlow T hfreq'
  calc cdimNu μ.ν {S} ≤ ENNReal.ofReal ((a : ℝ) / b) := iInf₂_le _ hmem
    _ ≤ ENNReal.ofReal (x + ε) := ENNReal.ofReal_le_ofReal hhigh.le
    _ = L + ε := by rw [ENNReal.ofReal_add hx0 hε'.le, ← hLx, ENNReal.ofReal_coe_nnreal]

theorem cDimNu_le_limsup [Nontrivial (Fin k)] (μ : StronglyPositiveMeasure (Fin k))
    (hc : IsComputableMeasure μ.ν) (S : ℕ → Fin k) :
    cDimNu μ.ν {S} ≤ limsup (nuComplexityRate μ.ν S) atTop := by
  set L := limsup (nuComplexityRate μ.ν S) atTop with hL
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hLt => ?_
  set x := L.toReal with hx
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
  have hLx : L = ENNReal.ofReal x := (ENNReal.ofReal_toReal hLt.ne).symm
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨a, b, ha, hb, hlow, hhigh⟩ :=
    exists_ratio_btwn (show 0 ≤ x + ε / 3 by positivity) (show x + ε / 3 < x + ε by linarith)
  have hlt : L < ENNReal.ofReal (x + ε / 3) := by
    rw [hLx]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have hev : ∀ᶠ m in atTop, nuComplexityRate μ.ν S m < ENNReal.ofReal (x + ε / 3) :=
    eventually_lt_of_limsup_lt hlt
  have hev' : ∀ᶠ m in atTop, (kAryWordComplexity k ∅ (seqPrefix S m) : ℝ) <
      (x + ε / 3) * nuInfo μ.ν (seqPrefix S m) :=
    (hev.and (eventually_ge_atTop 1)).mono fun m hm =>
      (nuComplexityRate_lt_iff μ S hm.2 _).mp hm.1
  have hmem : (a : ℝ) / b ∈ nuConstrStrongSupergaleSet μ.ν {S} := by
    refine ⟨by positivity, pmGale μ ((a : ℝ) / b), pmGale_isSupergale μ _,
      pmGale_isConstructive μ hc ha hb, ?_⟩
    rintro T rfl
    exact pmGale_stronglySucceeds μ hlow T hev'
  calc cDimNu μ.ν {S} ≤ ENNReal.ofReal ((a : ℝ) / b) := iInf₂_le _ hmem
    _ ≤ ENNReal.ofReal (x + ε) := ENNReal.ofReal_le_ofReal hhigh.le
    _ = L + ε := by rw [ENNReal.ofReal_add hx0 hε'.le, ← hLx, ENNReal.ofReal_coe_nnreal]

theorem liminf_le_cdimNu [Nontrivial (Fin k)] (μ : StronglyPositiveMeasure (Fin k))
    (hc : IsComputableMeasure μ.ν) (S : ℕ → Fin k) :
    liminf (nuComplexityRate μ.ν S) atTop ≤ cdimNu μ.ν {S} := by
  refine le_iInf₂ fun s hs => ?_
  obtain ⟨hs0, d, hd, hdc, hsucc⟩ := hs
  have hS := hsucc S rfl
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨N, hN⟩ := rate_le_of_active μ hc S hs0 hd hdc hε'
  have hact : ∃ᶠ m in atTop, 1 < d (seqPrefix S m) :=
    frequently_atTop.mpr fun M => by
      obtain ⟨t, ht, hB⟩ := hS 2 M
      exact ⟨t, ht, by linarith⟩
  have hsmall : ∃ᶠ m in atTop, nuComplexityRate μ.ν S m ≤ ENNReal.ofReal (s + ε) :=
    (hact.and_eventually (eventually_ge_atTop N)).mono fun m hm => hN m hm.2 hm.1
  calc liminf (nuComplexityRate μ.ν S) atTop ≤ ENNReal.ofReal (s + ε) :=
        liminf_le_of_frequently_le hsmall (by isBoundedDefault)
    _ = ENNReal.ofReal s + ε := by rw [ENNReal.ofReal_add hs0 hε'.le, ENNReal.ofReal_coe_nnreal]

theorem limsup_le_cDimNu [Nontrivial (Fin k)] (μ : StronglyPositiveMeasure (Fin k))
    (hc : IsComputableMeasure μ.ν) (S : ℕ → Fin k) :
    limsup (nuComplexityRate μ.ν S) atTop ≤ cDimNu μ.ν {S} := by
  refine le_iInf₂ fun s hs => ?_
  obtain ⟨hs0, d, hd, hdc, hsucc⟩ := hs
  have hS := hsucc S rfl
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨N, hN⟩ := rate_le_of_active μ hc S hs0 hd hdc hε'
  obtain ⟨M, hM⟩ := hS 2
  have hsmall : ∀ᶠ m in atTop, nuComplexityRate μ.ν S m ≤ ENNReal.ofReal (s + ε) :=
    eventually_atTop.mpr ⟨max M N, fun m hm =>
      hN m (le_of_max_le_right hm) (by linarith [hM m (le_of_max_le_left hm)])⟩
  calc limsup (nuComplexityRate μ.ν S) atTop ≤ ENNReal.ofReal (s + ε) :=
        limsup_le_of_le (by isBoundedDefault) hsmall
    _ = ENNReal.ofReal s + ε := by rw [ENNReal.ofReal_add hs0 hε'.le, ENNReal.ofReal_coe_nnreal]

/-- **Lutz–Mayordomo, Theorem 4.1.**  For a strongly positive computable
probability measure `ν` on `Σ^∞` (`Σ = {0,…,k-1}`, `k ≥ 2`) and every
`S ∈ Σ^∞`, `dim^ν(S) = liminf_m K(S[0..m-1]) / I_ν(S[0..m-1])` and
`Dim^ν(S) = limsup_m K(S[0..m-1]) / I_ν(S[0..m-1])`. -/
theorem lutzMayordomo_theorem4_1 (hk : 2 ≤ k) (μ : StronglyPositiveMeasure (Fin k))
    (hc : IsComputableMeasure μ.ν) (S : ℕ → Fin k) :
    cdimNu μ.ν {S} = liminf (nuComplexityRate μ.ν S) atTop ∧
      cDimNu μ.ν {S} = limsup (nuComplexityRate μ.ν S) atTop := by
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  exact ⟨le_antisymm (cdimNu_le_liminf μ hc S) (liminf_le_cdimNu μ hc S),
    le_antisymm (cDimNu_le_limsup μ hc S) (limsup_le_cDimNu μ hc S)⟩

end Main

end

end LutzMayordomo
end Kolmogorov

