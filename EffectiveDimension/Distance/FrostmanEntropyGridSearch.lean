/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanEntropy
import EffectiveDimension.Distance.CholakProjectionDecoder

/-!
# Finite rational search for Frostman entropy

For Fiedler–Stull, arXiv:2309.11701, Lemma 39, cumulative masses are encoded
as base-`Q+1` digits. Bounded search tests all rational cylinder caps and
maximizes a rational approximation to the weighted entropy of the marginals.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Kolmogorov.ComputableReals
open scoped BigOperators Computability

/-- The `i`th cumulative numerator in a finite grid code. -/
def frostmanGridDigit (Q code i : ℕ) : ℕ := code / (Q + 1)^i % (Q + 1)

/-- The rational mass of depth-`k` cell `i`, formed by subtracting endpoints. -/
def frostmanGridMass (N Q code k i : ℕ) : ℚ :=
  ((frostmanGridDigit Q code ((i + 1) * 4^(N - k)) : ℚ) -
    (frostmanGridDigit Q code (i * 4^(N - k)) : ℚ)) / Q

/-- The exclusive bound for the codes of `4^N+1` cumulative numerators. -/
def frostmanGridCodeBound (N Q : ℕ) : ℕ := (Q + 1)^(4^N + 1)

/-- Every cumulative numerator lies in the prescribed integer range. -/
theorem frostmanGridDigit_le (Q code i : ℕ) : frostmanGridDigit Q code i ≤ Q := by
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos Q))

private def gridAllBelow (f : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec true (fun i b => b && f i) n

private theorem gridAllBelow_true (f : ℕ → Bool) (n : ℕ) :
    gridAllBelow f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [gridAllBelow]
  | succ n ih =>
    change (gridAllBelow f n && f n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    refine ⟨?_, fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩⟩
    rintro ⟨h, hn⟩ i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact h i hlt
    · exact hn

private theorem gridAllBelow_computableIn {X : Type*} [Primcodable X]
    {O : Set (ℕ →. ℕ)} {f : X → ℕ → Bool} (hf : ComputableIn₂ O f)
    {n : X → ℕ} (hn : ComputableIn O n) :
    ComputableIn O (fun x => gridAllBelow (f x) (n x)) := by
  have hstep : ComputableIn₂ O (fun (x : X) (q : ℕ × Bool) => q.2 && f x q.1) := by
    have hx : ComputableIn O (Prod.fst : X × (ℕ × Bool) → X) := ComputableIn.fst
    have hi : ComputableIn O (fun p : X × (ℕ × Bool) => p.2.1) :=
      ComputableIn.fst.comp ComputableIn.snd
    have hb : ComputableIn O (fun p : X × (ℕ × Bool) => p.2.2) :=
      ComputableIn.snd.comp ComputableIn.snd
    exact ((Primrec.and.to_comp.computableIn₂).comp hb (hf.comp hx hi)).to₂
  exact ComputableIn.nat_rec hn (ComputableIn.const true) hstep

private def gridSumBelow (f : ℕ → ℚ) (n : ℕ) : ℚ :=
  Nat.rec 0 (fun i s => s + f i) n

private theorem gridSumBelow_eq_sum (f : ℕ → ℚ) (n : ℕ) :
    gridSumBelow f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [gridSumBelow]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    change gridSumBelow f n + f n = _
    rw [ih]

private theorem gridSumBelow_computableIn {X : Type*} [Primcodable X]
    {O : Set (ℕ →. ℕ)} {f : X → ℕ → ℚ} (hf : ComputableIn₂ O f)
    {n : X → ℕ} (hn : ComputableIn O n) :
    ComputableIn O (fun x => gridSumBelow (f x) (n x)) := by
  have hstep : ComputableIn₂ O (fun (x : X) (q : ℕ × ℚ) => q.2 + f x q.1) := by
    have hx : ComputableIn O (Prod.fst : X × (ℕ × ℚ) → X) := ComputableIn.fst
    have hi : ComputableIn O (fun p : X × (ℕ × ℚ) => p.2.1) :=
      ComputableIn.fst.comp ComputableIn.snd
    have hb : ComputableIn O (fun p : X × (ℕ × ℚ) => p.2.2) :=
      ComputableIn.snd.comp ComputableIn.snd
    exact (computable₂_ratAdd.computableIn₂.comp hb (hf.comp hx hi)).to₂
  exact ComputableIn.nat_rec hn (ComputableIn.const 0) hstep

private theorem computable_gridPowFour {X : Type*} [Primcodable X]
    {f : X → ℕ} (h : Computable f) : Computable (fun x => (4 ^ f x : ℕ)) :=
  nat_pow_primrec₂.to_comp.comp (Computable.const 4) h

private theorem computable_frostmanGridDigit {X : Type*} [Primcodable X] {Q code i : X → ℕ}
    (hQ : Computable Q) (hc : Computable code) (hi : Computable i) :
    Computable (fun x => frostmanGridDigit (Q x) (code x) (i x)) := by
  have hb : Computable (fun x => Q x + 1) := Computable.succ.comp hQ
  exact Primrec.nat_mod.to_comp.comp
    (Primrec.nat_div.to_comp.comp hc (nat_pow_primrec₂.to_comp.comp hb hi)) hb

/-- The rational cylinder masses are computable uniformly in their integer parameters. -/
theorem computable_frostmanGridMass {X : Type*} [Primcodable X] {N Q code k i : X → ℕ}
    (hN : Computable N) (hQ : Computable Q) (hc : Computable code)
    (hk : Computable k) (hi : Computable i) :
    Computable (fun x => frostmanGridMass (N x) (Q x) (code x) (k x) (i x)) := by
  have hw := computable_gridPowFour (Primrec.nat_sub.to_comp.comp hN hk)
  have hleft := Primrec.nat_mul.to_comp.comp hi hw
  have hright := Primrec.nat_mul.to_comp.comp (Computable.succ.comp hi) hw
  have hdiff := computable₂_ratSub.comp
    (computable_nat_to_rat.comp (computable_frostmanGridDigit hQ hc hright))
    (computable_nat_to_rat.comp (computable_frostmanGridDigit hQ hc hleft))
  have hinv := Cholak.computable_ratInv.comp (computable_nat_to_rat.comp hQ)
  exact (computable₂_ratMul.comp hdiff hinv).of_eq (fun _ => (div_eq_mul_inv _ _).symm)

private theorem computable_frostmanGridCodeBound {X : Type*} [Primcodable X]
    {N Q : X → ℕ} (hN : Computable N) (hQ : Computable Q) :
    Computable (fun x => frostmanGridCodeBound (N x) (Q x)) :=
  nat_pow_primrec₂.to_comp.comp (Computable.succ.comp hQ)
    (Computable.succ.comp (computable_gridPowFour hN))

/-- Admissible CDF endpoints give a unit total mass, and all cylinder
masses are tested against their rational cap. -/
def frostmanGridAccept (cap : ℕ × ℕ → ℚ) (N Q code : ℕ) : Bool :=
  decide (0 < Q) && decide (frostmanGridDigit Q code 0 = 0) &&
    decide (frostmanGridDigit Q code (4^N) = Q) &&
    gridAllBelow (fun k =>
      gridAllBelow (fun i => decide (0 ≤ frostmanGridMass N Q code k i) &&
        decide (frostmanGridMass N Q code k i ≤ cap (k, i))) (4^k)) (N + 1)

/-- The acceptance test checks endpoint normalization and every ancestral mass bound. -/
theorem frostmanGridAccept_spec (cap : ℕ × ℕ → ℚ) (N Q code : ℕ) :
    frostmanGridAccept cap N Q code = true ↔
      0 < Q ∧ frostmanGridDigit Q code 0 = 0 ∧ frostmanGridDigit Q code (4^N) = Q ∧
      ∀ k ≤ N, ∀ i < 4^k, 0 ≤ frostmanGridMass N Q code k i ∧
        frostmanGridMass N Q code k i ≤ cap (k, i) := by
  simp only [frostmanGridAccept, Bool.and_eq_true, decide_eq_true_eq, gridAllBelow_true,
    Nat.lt_succ_iff, and_assoc]

/-- The CDF numerators of an accepted code are monotone at adjacent leaves. -/
theorem frostmanGridAccept_mono (cap : ℕ × ℕ → ℚ) {N Q code i : ℕ}
    (h : frostmanGridAccept cap N Q code = true) (hi : i < 4^N) :
    frostmanGridDigit Q code i ≤ frostmanGridDigit Q code (i+1) := by
  have hspec := (frostmanGridAccept_spec cap N Q code).mp h
  have hm := (hspec.2.2.2 N le_rfl i hi).1
  have hQ : (0 : ℚ) < Q := by exact_mod_cast hspec.1
  simp only [frostmanGridMass, Nat.sub_self, pow_zero, mul_one] at hm
  have hnum := sub_nonneg.mp (by
    simpa only [zero_mul] using (le_div_iff₀ hQ).mp hm :
      (0 : ℚ) ≤ (frostmanGridDigit Q code (i+1) : ℚ) - frostmanGridDigit Q code i)
  exact_mod_cast hnum

/-- The cylinder masses of an accepted code sum to one at every covered depth. -/
theorem frostmanGridAccept_sum (cap : ℕ × ℕ → ℚ) {N Q code k : ℕ}
    (h : frostmanGridAccept cap N Q code = true) (hk : k ≤ N) :
    (∑ i ∈ Finset.range (4^k), frostmanGridMass N Q code k i) = 1 := by
  have hspec := (frostmanGridAccept_spec cap N Q code).mp h
  have hQ : (Q : ℚ) ≠ 0 := by exact_mod_cast hspec.1.ne'
  let F (i : ℕ) : ℚ := frostmanGridDigit Q code (i * 4^(N-k))
  simp only [frostmanGridMass, ← Finset.sum_div]
  change (∑ i ∈ Finset.range (4^k), (F (i+1) - F i)) / (Q : ℚ) = 1
  have hmul : 4^k * 4^(N-k) = (4 : ℕ)^N := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [Finset.sum_range_sub]
  simp only [F, hmul, zero_mul, hspec.2.1, hspec.2.2.1, Nat.cast_zero, sub_zero]
  exact div_self hQ

/-- All tests are bounded and all comparisons involve rationals in the same oracle. -/
theorem computableIn_frostmanGridAccept (A : Set ℕ) (cap : ℕ × ℕ → ℚ)
    (hcap : ComputableIn {charOracle A} cap) :
    ComputableIn {charOracle A} (fun p : (ℕ × ℕ) × ℕ =>
      frostmanGridAccept cap p.1.1 p.1.2 p.2) := by
  let X := (ℕ × ℕ) × ℕ
  let Z := (X × ℕ) × ℕ
  have hN : Computable (fun x : X => x.1.1) := Computable.fst.comp Computable.fst
  have hQ : Computable (fun x : X => x.1.2) := Computable.snd.comp Computable.fst
  have hc : Computable (Prod.snd : X → ℕ) := Computable.snd
  have hx : Computable (fun x : Z => x.1.1) := Computable.fst.comp Computable.fst
  have hk : Computable (fun x : Z => x.1.2) := Computable.snd.comp Computable.fst
  have hi : Computable (Prod.snd : Z → ℕ) := Computable.snd
  have hm := computable_frostmanGridMass (hN.comp hx) (hQ.comp hx) (hc.comp hx) hk hi
  have hle : Computable₂ (fun q p : ℚ => decide (q ≤ p)) := primrec_ratLe.decide.to_comp
  have hpos := hle.comp (Computable.const 0) hm
  have hupper := hle.computableIn₂.comp hm.computableIn (hcap.comp (hk.pair hi).computableIn)
  have hand : Computable₂ (fun a b : Bool => a && b) := Primrec.and.to_comp
  have htest := hand.computableIn₂.comp hpos.computableIn hupper
  have hindex : Computable (fun x : X × ℕ => 4 ^ x.2) := computable_gridPowFour Computable.snd
  have hrow := gridAllBelow_computableIn htest.to₂ hindex.computableIn
  have hrows := gridAllBelow_computableIn hrow.to₂ (Computable.succ.comp hN).computableIn
  have heq : Computable₂ (fun a b : ℕ => decide (a = b)) := Primrec.eq.decide.to_comp
  have hlt : Computable₂ (fun a b : ℕ => decide (a < b)) := Primrec.nat_lt.decide.to_comp
  have hQpos := hlt.comp (Computable.const 0) hQ
  have hz := heq.comp (computable_frostmanGridDigit hQ hc (Computable.const 0)) (Computable.const 0)
  have hlast := heq.comp (computable_frostmanGridDigit hQ hc (computable_gridPowFour hN)) hQ
  exact hand.computableIn₂.comp
    (hand.comp (hand.comp hQpos hz) hlast).computableIn hrows

private def frostmanGridRationalScore (approx : ℚ × ℕ → ℚ) (N Q p code : ℕ) : ℚ :=
  gridSumBelow (fun k =>
    gridSumBelow (fun i => approx (frostmanGridMass N Q code (k + 1) i, p)) (4^(k + 1)) *
      (((k + 1 : ℕ) : ℚ)^4)⁻¹) N

/-- The weighted entropy of all positive-depth marginals of a grid code. -/
noncomputable def frostmanGridRealScore (N Q code : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N,
    (∑ i ∈ Finset.range (4^(k + 1)), negMulLog2 (frostmanGridMass N Q code (k + 1) i : ℝ)) *
      (((k + 1 : ℕ) : ℝ)^4)⁻¹

private theorem computableIn_frostmanGridRationalScore (A : Set ℕ) (approx : ℚ × ℕ → ℚ)
    (ha : ComputableIn {charOracle A} approx) :
    ComputableIn {charOracle A} (fun a : ((ℕ × ℕ) × ℕ) × ℕ =>
      frostmanGridRationalScore approx a.1.1.1 a.1.1.2 a.1.2 a.2) := by
  let X := ((ℕ × ℕ) × ℕ) × ℕ
  let Z := (X × ℕ) × ℕ
  have hd : Computable (fun x : X => x.1.1) := Computable.fst.comp Computable.fst
  have hN : Computable (fun x : X => x.1.1.1) := Computable.fst.comp hd
  have hQ : Computable (fun x : X => x.1.1.2) := Computable.snd.comp hd
  have hp : Computable (fun x : X => x.1.2) := Computable.snd.comp Computable.fst
  have hc : Computable (Prod.snd : X → ℕ) := Computable.snd
  have hx : Computable (fun x : Z => x.1.1) := Computable.fst.comp Computable.fst
  have hk : Computable (fun x : Z => x.1.2 + 1) :=
    Computable.succ.comp (Computable.snd.comp Computable.fst)
  have hi : Computable (Prod.snd : Z → ℕ) := Computable.snd
  have hm := computable_frostmanGridMass (hN.comp hx) (hQ.comp hx) (hc.comp hx) hk hi
  have hterm := ha.comp (hm.pair (hp.comp hx)).computableIn
  have hk' : Computable (fun x : X × ℕ => x.2 + 1) := Computable.succ.comp Computable.snd
  have hrow := gridSumBelow_computableIn hterm.to₂ (computable_gridPowFour hk').computableIn
  have hpow : Computable (fun x : X × ℕ => (((x.2 + 1 : ℕ) : ℚ)^4)) :=
    (computable_nat_to_rat.comp (nat_pow_primrec₂.to_comp.comp hk' (Computable.const 4))).of_eq
      fun _ => Nat.cast_pow _ _
  have hweight := Cholak.computable_ratInv.comp hpow
  have hstep := computable₂_ratMul.computableIn₂.comp hrow hweight.computableIn
  exact gridSumBelow_computableIn hstep.to₂ hN.computableIn

private theorem frostmanGridRationalScore_error (approx : ℚ × ℕ → ℚ)
    (happrox : ∀ q p, |(approx (q, p) : ℝ) - negMulLog2 (q : ℝ)| < (2 : ℝ)⁻¹^p)
    (N Q p code : ℕ) :
    |(frostmanGridRationalScore approx N Q p code : ℝ) - frostmanGridRealScore N Q code| ≤
      (N : ℝ) * (4 : ℝ)^N * (2 : ℝ)⁻¹^p := by
  let e : ℝ := (2 : ℝ)⁻¹^p
  let a (k i : ℕ) : ℝ := (approx (frostmanGridMass N Q code (k + 1) i, p) : ℝ)
  let b (k i : ℕ) : ℝ := negMulLog2 (frostmanGridMass N Q code (k + 1) i : ℝ)
  let w (k : ℕ) : ℝ := (((k + 1 : ℕ) : ℝ)^4)⁻¹
  have hrow (k : ℕ) (hk : k ∈ Finset.range N) :
      |((∑ i ∈ Finset.range (4^(k+1)), a k i) -
        (∑ i ∈ Finset.range (4^(k+1)), b k i)) * w k| ≤ (4 : ℝ)^N * e := by
    have hweight : w k ≤ 1 := by
      refine inv_le_one_of_one_le₀ ?_
      exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ k + 1 by omega))
    have hcount : (4 : ℝ)^(k+1) ≤ (4 : ℝ)^N :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
    rw [abs_mul, abs_of_nonneg (show 0 ≤ w k by unfold w; positivity), ← Finset.sum_sub_distrib]
    calc
      _ ≤ (∑ i ∈ Finset.range (4^(k+1)), |a k i - b k i|) * w k :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by unfold w; positivity)
      _ ≤ ((4 : ℝ)^(k+1) * e) * w k := by
        apply mul_le_mul_of_nonneg_right _ (by unfold w; positivity)
        calc
          _ ≤ ∑ _i ∈ Finset.range (4^(k+1)), e :=
            Finset.sum_le_sum (fun i _ => (happrox (frostmanGridMass N Q code (k+1) i) p).le)
          _ = _ := by simp [Nat.cast_pow]
      _ ≤ ((4 : ℝ)^N * e) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcount (by unfold e; positivity))
          hweight (by unfold w; positivity) (by unfold e; positivity)
      _ = _ := mul_one _
  unfold frostmanGridRationalScore frostmanGridRealScore
  simp only [gridSumBelow_eq_sum, Rat.cast_sum, Rat.cast_mul, Rat.cast_inv, Rat.cast_pow,
    Rat.cast_natCast]
  change |(∑ k ∈ Finset.range N, (∑ i ∈ Finset.range (4^(k+1)), a k i) * w k) -
    (∑ k ∈ Finset.range N, (∑ i ∈ Finset.range (4^(k+1)), b k i) * w k)| ≤ _
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  calc
    _ ≤ ∑ k ∈ Finset.range N, |((∑ i ∈ Finset.range (4^(k+1)), a k i) -
        (∑ i ∈ Finset.range (4^(k+1)), b k i)) * w k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range N, (4 : ℝ)^N * e := Finset.sum_le_sum hrow
    _ = _ := by simp [e, mul_assoc]

/-- A bounded search computes a rational score and a maximizing admissible
code. The same uniform score approximation controls the error in the true
weighted entropy, even for grid parameters supplied at run time. -/
theorem exists_computableIn_frostmanGridOptimizer (A : Set ℕ) (cap : ℕ × ℕ → ℚ)
    (hcap : ComputableIn {charOracle A} cap) :
    ∃ (score : ((ℕ × ℕ) × ℕ) → ℕ → ℚ) (best : ((ℕ × ℕ) × ℕ) → ℕ),
      ComputableIn₂ {charOracle A} score ∧ ComputableIn {charOracle A} best ∧
      (∀ N Q p code, |(score ((N, Q), p) code : ℝ) - frostmanGridRealScore N Q code| ≤
        (N : ℝ) * (4 : ℝ)^N * (2 : ℝ)⁻¹^p) ∧
      ∀ N Q p, (∃ code < frostmanGridCodeBound N Q, frostmanGridAccept cap N Q code = true) →
        best ((N, Q), p) < frostmanGridCodeBound N Q ∧
        frostmanGridAccept cap N Q (best ((N, Q), p)) = true ∧
        ∀ code < frostmanGridCodeBound N Q, frostmanGridAccept cap N Q code = true →
          score ((N, Q), p) code ≤ score ((N, Q), p) (best ((N, Q), p)) ∧
          frostmanGridRealScore N Q code ≤ frostmanGridRealScore N Q (best ((N, Q), p)) +
            2 * ((N : ℝ) * (4 : ℝ)^N * (2 : ℝ)⁻¹^p) := by
  obtain ⟨approx, hcomp, herror⟩ := computableRealFamilyIn_rationalEntropySummand A
  let X := (ℕ × ℕ) × ℕ
  let bound (x : X) := frostmanGridCodeBound x.1.1 x.1.2
  let accept (x : X) (c : ℕ) := frostmanGridAccept cap x.1.1 x.1.2 c
  let score (x : X) (c : ℕ) := frostmanGridRationalScore approx x.1.1 x.1.2 x.2 c
  have hb : Computable bound := computable_frostmanGridCodeBound
    (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst)
  have hp : Computable (fun z : X × ℕ => (z.1.1, z.2)) :=
    (Computable.fst.comp Computable.fst).pair Computable.snd
  have ha : ComputableIn₂ {charOracle A} accept :=
    ((computableIn_frostmanGridAccept A cap hcap).comp hp.computableIn).to₂
  have hs : ComputableIn₂ {charOracle A} score :=
    (computableIn_frostmanGridRationalScore A approx hcomp).to₂
  obtain ⟨best, hbest, hspec⟩ := exists_computableIn_entropyGridMaximizer A bound accept score hb ha hs
  refine ⟨score, best, hs, hbest, frostmanGridRationalScore_error approx herror, ?_⟩
  intro N Q p h
  rcases hspec ((N,Q),p) with ⟨_, hnone⟩ | ⟨hbound, hacc, hmax⟩
  · obtain ⟨c, hc, ht⟩ := h
    exact (Bool.false_ne_true ((hnone c hc).symm.trans ht)).elim
  · refine ⟨hbound, hacc, fun c hc ht => ⟨hmax c hc ht, ?_⟩⟩
    have hh : (score ((N, Q), p) c : ℝ) ≤ (score ((N, Q), p) (best ((N, Q), p)) : ℝ) := by
      exact_mod_cast hmax c hc ht
    have h₁ := (abs_le.mp (frostmanGridRationalScore_error approx herror N Q p c)).1
    have h₂ := (abs_le.mp (frostmanGridRationalScore_error approx herror N Q p (best ((N,Q),p)))).2
    change (frostmanGridRationalScore approx N Q p c : ℝ) ≤
      (frostmanGridRationalScore approx N Q p (best ((N,Q),p)) : ℝ) at hh
    linarith only [hh, h₁, h₂]

end Kolmogorov.PointToSet
