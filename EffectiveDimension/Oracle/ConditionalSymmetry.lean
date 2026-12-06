/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Oracle.ConditionalKraftChaitin
import KolmogorovMathlib.AlgorithmicProbability.ConditionalCoding
import KolmogorovMathlib.Prefix.ConditionalSymmetry
import KolmogorovMathlib.AlgorithmicRandomness.OracleComputability
import KolmogorovMathlib.Oracle.PrefixComplexity.Basic

/-!
# Section coding and the lower chain rule relative to an oracle

Stagewise truncation of oracle-lower-semicomputable families, their scaling by dyadic
powers, and the resulting coding bound for the sections of the pair a priori measure.

Main results:

* `oracle_section_coding_bound`: one constant bounds the scaled pair a priori mass by the
  weight of the relative conditional prefix complexity of the second component, whenever
  the first-component complexity value is correct.
* `oracle_chain_lower`: the lower direction of the relative chain rule for conditional prefix
  complexity, `k + K^A(u | z, v, k) ≤ K^A(⟨v, u⟩ | z) + b` for the correct value `k` of
  `K^A(v | z)`.

Reference: J. H. Lutz and N. Lutz (2018), arXiv:1511.00442, conditional string chain rule.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal Computability

/-- A total Boolean decision between two oracle-computable functions remains
oracle-computable. This is the effective case distinction used in conditional
prefix coding (Lutz–Lutz, 2018). -/
private lemma computableIn_cond
    {α β : Type*} [Primcodable α] [Primcodable β]
    (A : Set ℕ) {p : α → Bool} {f g : α → β}
    (hp : ComputableIn {charOracle A} p)
    (hf : ComputableIn {charOracle A} f)
    (hg : ComputableIn {charOracle A} g) :
    ComputableIn {charOracle A}
      (fun x => cond (p x) (f x) (g x)) := by
  have hpart : PartrecIn {charOracle A}
      (fun x => cond (p x) (Part.some (f x)) (Part.some (g x))) :=
    PartrecIn.cond hp hf.partrecIn hg.partrecIn
  apply PartrecIn.of_eq_tot hpart
  intro x
  cases p x <;> simp

/-- A finite initial-segment sum of an oracle-computable natural-valued
family is oracle-computable, uniformly in the parameters and bound.
This is the effective finite summation used by the truncated a-priori measure. -/
private lemma computableIn_range_sum
    {α : Type*} [Primcodable α]
    (A : Set ℕ) {g : α → ℕ → ℕ} {b : α → ℕ}
    (hg : ComputableIn₂ {charOracle A} g)
    (hb : Computable b) :
    ComputableIn {charOracle A}
      (fun a => ∑ t ∈ Finset.range (b a), g a t) := by
  have hterm : ComputableIn {charOracle A}
      (fun q : α × (ℕ × ℕ) => g q.1 q.2.1) :=
    hg.comp ComputableIn.fst
      (ComputableIn.fst.comp ComputableIn.snd)
  have hacc : ComputableIn {charOracle A}
      (fun q : α × (ℕ × ℕ) => q.2.2) :=
    ComputableIn.snd.comp ComputableIn.snd
  have hadd : Computable (fun q : ℕ × ℕ => q.1 + q.2) :=
    (Primrec.nat_add.comp Primrec.fst Primrec.snd).to_comp
  have hstep : ComputableIn₂ {charOracle A}
      (fun (a : α) (q : ℕ × ℕ) => q.2 + g a q.1) :=
    (hadd.computableIn.comp (hacc.pair hterm)).to₂
  have hrec : ComputableIn {charOracle A}
      (fun a : α => Nat.rec (motive := fun _ => ℕ) 0
        (fun t acc => acc + g a t) (b a)) :=
    ComputableIn.nat_rec hb.computableIn (ComputableIn.const 0) hstep
  apply hrec.of_eq
  intro a
  have hsum : ∀ n : ℕ,
      Nat.rec (motive := fun _ => ℕ) 0
        (fun t acc => acc + g a t) n =
        ∑ t ∈ Finset.range n, g a t := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        simpa [Finset.sum_range_succ] using
          congrArg (fun v : ℕ => v + g a n) ih
  exact hsum (b a)

/-- Dyadic increment numerators are oracle-computable when their monotone
approximating numerators are, as in conditional prefix coding. -/
private lemma incNum_computableIn
    (A : Set ℕ) (approx : ℕ → BitString → BitString → ℕ)
    (hcomp : ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        approx q.1 q.2.1 q.2.2)) :
    ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        incNum approx q.1 q.2.1 q.2.2) := by
  have hprevArg : Computable
      (fun q : ℕ × BitString × BitString =>
        (q.1 - 1, q.2.1, q.2.2)) :=
    ((Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)).to_comp).pair
      Computable.snd
  have hprev : ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        approx (q.1 - 1) q.2.1 q.2.2) :=
    hcomp.comp hprevArg.computableIn
  have hmul : Computable (fun q : ℕ × ℕ => q.1 * q.2) :=
    (Primrec.nat_mul.comp Primrec.fst Primrec.snd).to_comp
  have htwice : ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        2 * approx (q.1 - 1) q.2.1 q.2.2) :=
    hmul.computableIn.comp ((ComputableIn.const 2).pair hprev)
  have hsub : Computable (fun q : ℕ × ℕ => q.1 - q.2) :=
    (Primrec.nat_sub.comp Primrec.fst Primrec.snd).to_comp
  have hdiff : ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        approx q.1 q.2.1 q.2.2 -
          2 * approx (q.1 - 1) q.2.1 q.2.2) :=
    hsub.computableIn.comp (hcomp.pair htwice)
  have hzeroArg : Computable
      (fun q : ℕ × BitString × BitString => (0, q.2.1, q.2.2)) :=
    (Computable.const 0).pair Computable.snd
  have hzero : ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        approx 0 q.2.1 q.2.2) :=
    hcomp.comp hzeroArg.computableIn
  have htest : Computable
      (fun q : ℕ × BitString × BitString => decide (q.1 = 0)) :=
    (Primrec.eq.decide.comp Primrec.fst (Primrec.const 0)).to_comp
  have hif := computableIn_cond A htest.computableIn hzero hdiff
  apply hif.of_eq
  intro q
  cases q.1 with
  | zero => rfl
  | succ k => simp [incNum]

/-- Decoding the output of a dyadic event and computing its increment
preserves oracle computability (Lutz–Lutz, 2018). -/
private lemma evNum_value_computableIn
    (A : Set ℕ) (approx : ℕ → BitString → BitString → ℕ)
    (hcomp : ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        approx q.1 q.2.1 q.2.2)) :
    ComputableIn {charOracle A}
      (fun q : ℕ × BitString =>
        incNum approx (evK q.1) ((evOut q.1).getD []) q.2) := by
  have hout : Computable
      (fun q : ℕ × BitString => (evOut q.1).getD ([] : BitString)) :=
    Computable.option_getD
      (evOut_computable.comp Computable.fst) (Computable.const [])
  have harg : Computable
      (fun q : ℕ × BitString =>
        (evK q.1, (evOut q.1).getD ([] : BitString), q.2)) :=
    (evK_computable.comp Computable.fst).pair
      (hout.pair Computable.snd)
  have hval : ComputableIn {charOracle A}
      (fun q : ℕ × BitString =>
        incNum approx (evK q.1) ((evOut q.1).getD []) q.2) :=
    (incNum_computableIn A approx hcomp).comp harg.computableIn
  exact hval

/-- Each event's dyadic increment is computable relative to the oracle,
including the option-valued event decoder. -/
private lemma evNum_computableIn
    (A : Set ℕ) (approx : ℕ → BitString → BitString → ℕ)
    (hcomp : ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        approx q.1 q.2.1 q.2.2)) :
    ComputableIn {charOracle A}
      (fun q : ℕ × BitString => evNum approx q.1 q.2) := by
  have hval : ComputableIn {charOracle A}
      (fun q : ℕ × BitString =>
        incNum approx (evK q.1) ((evOut q.1).getD []) q.2) :=
    evNum_value_computableIn A approx hcomp
  have htest : Computable
      (fun q : ℕ × BitString => (evOut q.1).isSome) :=
    Primrec.option_isSome.to_comp.comp
      (evOut_computable.comp Computable.fst)
  have hif := computableIn_cond A htest.computableIn hval
    (ComputableIn.const 0)
  apply hif.of_eq
  intro q
  cases h : evOut q.1 with
  | none => simp [evNum, h]
  | some out => simp [evNum, h]

/-- The rescaled dyadic event increments form a uniformly
oracle-computable summand (Lutz–Lutz, 2018). -/
private lemma cumNum_term_computableIn
    (A : Set ℕ) (approx : ℕ → BitString → BitString → ℕ)
    (hcomp : ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        approx q.1 q.2.1 q.2.2)) :
    ComputableIn₂ {charOracle A}
      (fun (q : ℕ × ℕ × BitString) (t : ℕ) =>
        evNum approx t q.2.2 * 2 ^ (q.1 - evK t)) := by
  have harg : Computable
      (fun q : (ℕ × ℕ × BitString) × ℕ =>
        (q.2, q.1.2.2)) :=
    Computable.snd.pair
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hev : ComputableIn {charOracle A}
      (fun q : (ℕ × ℕ × BitString) × ℕ =>
        evNum approx q.2 q.1.2.2) := by
    have hStep :=
      (evNum_computableIn A approx hcomp).comp harg.computableIn
    exact hStep
  have hscale : Computable
      (fun q : (ℕ × ℕ × BitString) × ℕ =>
        2 ^ (q.1.1 - evK q.2)) :=
    primrec_two_pow_aux.to_comp.comp
      (Primrec.nat_sub.to_comp.comp
        (Computable.fst.comp Computable.fst)
        (evK_computable.comp Computable.snd))
  have hmul : Computable (fun q : ℕ × ℕ => q.1 * q.2) :=
    (Primrec.nat_mul.comp Primrec.fst Primrec.snd).to_comp
  have hterm : ComputableIn₂ {charOracle A}
      (fun (q : ℕ × ℕ × BitString) (t : ℕ) =>
        evNum approx t q.2.2 * 2 ^ (q.1 - evK t)) :=
    (hmul.computableIn.comp (hev.pair hscale.computableIn)).to₂
  exact hterm

/-- The finite cumulative mass numerator of dyadic events is uniformly
computable in the oracle. -/
private lemma cumNum_computableIn
    (A : Set ℕ) (approx : ℕ → BitString → BitString → ℕ)
    (hcomp : ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        approx q.1 q.2.1 q.2.2)) :
    ComputableIn {charOracle A}
      (fun q : ℕ × ℕ × BitString =>
        cumNum approx q.1 q.2.1 q.2.2) := by
  have hterm : ComputableIn₂ {charOracle A}
      (fun (q : ℕ × ℕ × BitString) (t : ℕ) =>
        evNum approx t q.2.2 * 2 ^ (q.1 - evK t)) :=
    cumNum_term_computableIn A approx hcomp
  exact computableIn_range_sum A hterm
    (Computable.fst.comp Computable.snd)

/-- The cumulative dyadic mass acceptance test is decidable relative
to the oracle (Lutz–Lutz, 2018). -/
private lemma truncGMassLe_computableIn
    (A : Set ℕ) (approx : ℕ → BitString → BitString → ℕ)
    (hcomp : ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        approx q.1 q.2.1 q.2.2)) (d : ℕ) :
    ComputableIn {charOracle A}
      (fun q : (ℕ × BitString × BitString) × ℕ =>
        decide (cumNum approx q.1.1 (q.2 + 1) q.1.2.2 ≤
          2 ^ (d + q.1.1))) := by
  have harg : Computable
      (fun q : (ℕ × BitString × BitString) × ℕ =>
        (q.1.1, q.2 + 1, q.1.2.2)) :=
    (Computable.fst.comp Computable.fst).pair
      ((Computable.succ.comp Computable.snd).pair
        (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  have hcum : ComputableIn {charOracle A}
      (fun q : (ℕ × BitString × BitString) × ℕ =>
        cumNum approx q.1.1 (q.2 + 1) q.1.2.2) := by
    have hStep :=
      (cumNum_computableIn A approx hcomp).comp harg.computableIn
    exact hStep
  have hbound : Computable
      (fun q : (ℕ × BitString × BitString) × ℕ =>
        2 ^ (d + q.1.1)) :=
    primrec_two_pow_aux.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Computable.const d) (Computable.fst.comp Computable.fst))
  have hleNat : Computable
      (fun q : ℕ × ℕ => decide (q.1 ≤ q.2)) :=
    (PrimrecRel.decide Primrec.nat_le).to_comp
  have hmass : ComputableIn {charOracle A}
      (fun q : (ℕ × BitString × BitString) × ℕ =>
        decide (cumNum approx q.1.1 (q.2 + 1) q.1.2.2 ≤
          2 ^ (d + q.1.1))) := by
    have hStep :=
      hleNat.computableIn.comp (hcum.pair hbound.computableIn)
    exact hStep
  exact hmass

/-- The dyadic event and mass tests jointly determine whether an event
is retained by truncation (Lutz–Lutz, 2018). -/
private lemma truncGCondition_computableIn
    (A : Set ℕ) (approx : ℕ → BitString → BitString → ℕ)
    (hcomp : ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        approx q.1 q.2.1 q.2.2)) (d : ℕ) :
    ComputableIn {charOracle A}
      (fun q : (ℕ × BitString × BitString) × ℕ =>
        decide (cumNum approx q.1.1 (q.2 + 1) q.1.2.2 ≤
          2 ^ (d + q.1.1) ∧ evOut q.2 = some q.1.2.1)) := by
  have hmass : ComputableIn {charOracle A}
      (fun q : (ℕ × BitString × BitString) × ℕ =>
        decide (cumNum approx q.1.1 (q.2 + 1) q.1.2.2 ≤
          2 ^ (d + q.1.1))) :=
    truncGMassLe_computableIn A approx hcomp d
  have houtarg : Computable
      (fun q : (ℕ × BitString × BitString) × ℕ =>
        (q.2, q.1.2.1)) :=
    Computable.snd.pair
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
  have hout : ComputableIn {charOracle A}
      (fun q : (ℕ × BitString × BitString) × ℕ =>
        decide (evOut q.2 = some q.1.2.1)) :=
    (evOutEq_decide_computable.comp houtarg).computableIn
  have hand : Computable (fun q : Bool × Bool => q.1 && q.2) :=
    (Primrec.and.comp Primrec.fst Primrec.snd).to_comp
  have htest : ComputableIn {charOracle A}
      (fun q : (ℕ × BitString × BitString) × ℕ =>
        decide (cumNum approx q.1.1 (q.2 + 1) q.1.2.2 ≤
            2 ^ (d + q.1.1) ∧ evOut q.2 = some q.1.2.1)) := by
    simpa only [Bool.decide_and] using
      hand.computableIn.comp (hmass.pair hout)
  exact htest

/-- The rescaled dyadic increment selected for truncation is uniformly
oracle-computable (Lutz–Lutz, 2018). -/
private lemma truncGValue_computableIn
    (A : Set ℕ) (approx : ℕ → BitString → BitString → ℕ)
    (hcomp : ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        approx q.1 q.2.1 q.2.2)) :
    ComputableIn {charOracle A}
      (fun q : (ℕ × BitString × BitString) × ℕ =>
        evNum approx q.2 q.1.2.2 * 2 ^ (q.1.1 - evK q.2)) := by
  have hevArg : Computable
      (fun q : (ℕ × BitString × BitString) × ℕ =>
        (q.2, q.1.2.2)) :=
    Computable.snd.pair
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hev : ComputableIn {charOracle A}
      (fun q : (ℕ × BitString × BitString) × ℕ =>
        evNum approx q.2 q.1.2.2) := by
    have hStep :=
      (evNum_computableIn A approx hcomp).comp hevArg.computableIn
    exact hStep
  have hscale : Computable
      (fun q : (ℕ × BitString × BitString) × ℕ =>
        2 ^ (q.1.1 - evK q.2)) :=
    primrec_two_pow_aux.to_comp.comp
      (Primrec.nat_sub.to_comp.comp
        (Computable.fst.comp Computable.fst)
        (evK_computable.comp Computable.snd))
  have hmul : Computable (fun q : ℕ × ℕ => q.1 * q.2) :=
    (Primrec.nat_mul.comp Primrec.fst Primrec.snd).to_comp
  have hvalue : ComputableIn {charOracle A}
      (fun q : (ℕ × BitString × BitString) × ℕ =>
        evNum approx q.2 q.1.2.2 * 2 ^ (q.1.1 - evK q.2)) := by
    have hStep :=
      hmul.computableIn.comp (hev.pair hscale.computableIn)
    exact hStep
  exact hvalue

/-- The retained contribution from each enumerated dyadic event is
computable relative to the oracle (Lutz–Lutz, 2018). -/
private lemma truncGTerm_computableIn
    (A : Set ℕ) (approx : ℕ → BitString → BitString → ℕ)
    (hcomp : ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        approx q.1 q.2.1 q.2.2)) (d : ℕ) :
    ComputableIn₂ {charOracle A}
      (fun (p : ℕ × BitString × BitString) t =>
        if cumNum approx p.1 (t + 1) p.2.2 ≤ 2 ^ (d + p.1) ∧
            evOut t = some p.2.1 then
          evNum approx t p.2.2 * 2 ^ (p.1 - evK t)
        else 0) := by
  have htest : ComputableIn {charOracle A}
      (fun q : (ℕ × BitString × BitString) × ℕ =>
        decide (cumNum approx q.1.1 (q.2 + 1) q.1.2.2 ≤
          2 ^ (d + q.1.1) ∧ evOut q.2 = some q.1.2.1)) :=
    truncGCondition_computableIn A approx hcomp d
  have hvalue : ComputableIn {charOracle A}
      (fun q : (ℕ × BitString × BitString) × ℕ =>
        evNum approx q.2 q.1.2.2 * 2 ^ (q.1.1 - evK q.2)) :=
    truncGValue_computableIn A approx hcomp
  have hterm : ComputableIn₂ {charOracle A}
      (fun (p : ℕ × BitString × BitString) t =>
        if cumNum approx p.1 (t + 1) p.2.2 ≤ 2 ^ (d + p.1) ∧
            evOut t = some p.2.1 then
          evNum approx t p.2.2 * 2 ^ (p.1 - evK t)
        else 0) := by
    have hif := computableIn_cond A htest hvalue (ComputableIn.const 0)
    have hjoint : ComputableIn {charOracle A}
        (fun q : (ℕ × BitString × BitString) × ℕ =>
          if cumNum approx q.1.1 (q.2 + 1) q.1.2.2 ≤ 2 ^ (d + q.1.1) ∧
              evOut q.2 = some q.1.2.1 then
            evNum approx q.2 q.1.2.2 * 2 ^ (q.1.1 - evK q.2)
          else 0) :=
      hif.of_eq (fun q => by simp only [Bool.cond_decide])
    exact hjoint.to₂
  exact hterm

/-- The stagewise online truncation of a relatively computable monotone
dyadic approximation has relatively computable numerators. -/
private lemma truncGapprox_computableIn
    (A : Set ℕ) (approx : ℕ → BitString → BitString → ℕ)
    (hcomp : ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        approx q.1 q.2.1 q.2.2)) (d : ℕ) :
    ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        truncGapprox approx d q.1 q.2.1 q.2.2) := by
  have hterm : ComputableIn₂ {charOracle A}
      (fun (p : ℕ × BitString × BitString) t =>
        if cumNum approx p.1 (t + 1) p.2.2 ≤ 2 ^ (d + p.1) ∧
            evOut t = some p.2.1 then
          evNum approx t p.2.2 * 2 ^ (p.1 - evK t)
        else 0) :=
    truncGTerm_computableIn A approx hcomp d
  exact computableIn_range_sum A hterm Computable.fst


/-- Oracle-relative lower semicomputability survives online truncation to a
conditional mass bound, with equality on every already bounded section.
This is the truncation in conditional prefix coding (Lutz–Lutz, 2018). -/
theorem IsLSCIn.truncate {A : Set ℕ}
    {f : BitString → BitString → ℝ≥0∞}
    (hf : IsLSCIn A f) (d : ℕ) :
    ∃ g : BitString → BitString → ℝ≥0∞,
      IsLSCIn A g ∧
      (∀ ctx, (∑' out : BitString, g out ctx) ≤ (2 : ℝ≥0∞) ^ d) ∧
      (∀ ctx, (∑' out : BitString, f out ctx) ≤ (2 : ℝ≥0∞) ^ d →
        ∀ out, g out ctx = f out ctx) := by
  obtain ⟨approx, hmono, hsup, hcomp⟩ := hf
  refine ⟨truncG approx d,
    ⟨truncGapprox approx d, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro s out ctx
    exact truncGapprox_mono (approx := approx) d s out ctx
  · intro out ctx
    rfl
  · exact truncGapprox_computableIn A approx hcomp d
  · intro ctx
    exact tsum_truncG_le (approx := approx) d ctx
  · intro ctx hle out
    exact truncG_eq_f_of_le hmono hsup d ctx hle out

/-- Shifting a relative dyadic approximation by a fixed number of binary
places remains oracle-computable. -/
private lemma computableIn_dyadicValue_shift
    (A : Set ℕ) (approx : ℕ → BitString → BitString → ℕ) (d : ℕ)
    (hcomp : ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        approx q.1 q.2.1 q.2.2)) :
    ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        if q.1 < d then 0 else approx (q.1 - d) q.2.1 q.2.2) := by
  have hsub : Computable
      (fun q : ℕ × BitString × BitString => q.1 - d) :=
    (Primrec.nat_sub.comp Primrec.fst (Primrec.const d)).to_comp
  have hargs : Computable
      (fun q : ℕ × BitString × BitString =>
        (q.1 - d, q.2.1, q.2.2)) :=
    hsub.pair Computable.snd
  have hbranch : ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        approx (q.1 - d) q.2.1 q.2.2) :=
    hcomp.comp hargs.computableIn
  obtain ⟨_, hp⟩ :=
    (Primrec.nat_lt.comp Primrec.fst (Primrec.const d) :
      PrimrecPred (fun q : ℕ × BitString × BitString => q.1 < d))
  have htest : Computable
      (fun q : ℕ × BitString × BitString => decide (q.1 < d)) :=
    hp.to_comp
  have hif := computableIn_cond A htest.computableIn
    (ComputableIn.const 0) hbranch
  exact hif.of_eq fun q => by
    by_cases h : q.1 < d <;> simp [h]

/-- Division by a fixed binary power preserves lower semicomputability
relative to the same oracle (conditional Kraft–Chaitin coding,
Lutz–Lutz, 2018). -/
theorem IsLSCIn.div_two_pow {A : Set ℕ}
    {f : BitString → BitString → ℝ≥0∞}
    (hf : IsLSCIn A f) (d : ℕ) :
    IsLSCIn A (fun out ctx => f out ctx / (2 : ℝ≥0∞) ^ d) := by
  obtain ⟨approx, hmono, hsup, hcomp⟩ := hf
  refine ⟨fun s out ctx =>
    if s < d then 0 else approx (s - d) out ctx, ?_, ?_, ?_⟩
  · intro s out ctx
    have dv0 : ∀ n : ℕ, dyadicValue 0 n = 0 := by
      intro n
      simp [dyadicValue]
    change dyadicValue
      (if s < d then 0 else approx (s - d) out ctx) s ≤
      dyadicValue
        (if s + 1 < d then 0 else approx (s + 1 - d) out ctx) (s + 1)
    split_ifs with h1 h2
    · rw [dv0 s, dv0 (s + 1)]
    · rw [dv0 s]
      exact zero_le
    · exact False.elim (by omega)
    · convert mul_le_mul_right (hmono (s - d) out ctx)
        ((2 : ℝ≥0∞)⁻¹ ^ d) using 1
      · have h_eq : (2 : ℝ≥0∞) ^ s =
            (2 : ℝ≥0∞) ^ (s - d + d) :=
          congrArg (fun n => (2 : ℝ≥0∞) ^ n) (by omega)
        have h_inv : ((2 : ℝ≥0∞) ^ d)⁻¹ =
            (2 : ℝ≥0∞)⁻¹ ^ d := by rw [← ENNReal.inv_pow]
        unfold dyadicValue
        rw [h_eq, pow_add, div_eq_mul_inv, ENNReal.mul_inv]
        · rw [← mul_assoc, mul_comm _ ((2 : ℝ≥0∞) ^ d)⁻¹,
            h_inv, ← div_eq_mul_inv]
        · exact Or.inl (by norm_num)
        · exact Or.inl (ENNReal.pow_ne_top (by norm_num))
      · have hs1 : s + 1 - d = s - d + 1 := by omega
        have h_eq : (2 : ℝ≥0∞) ^ (s + 1) =
            (2 : ℝ≥0∞) ^ (s + 1 - d + d) :=
          congrArg (fun n => (2 : ℝ≥0∞) ^ n) (by omega)
        have h_inv : ((2 : ℝ≥0∞) ^ d)⁻¹ =
            (2 : ℝ≥0∞)⁻¹ ^ d := by rw [← ENNReal.inv_pow]
        unfold dyadicValue
        rw [h_eq, pow_add, div_eq_mul_inv, ENNReal.mul_inv]
        · rw [hs1, ← mul_assoc,
            mul_comm _ ((2 : ℝ≥0∞) ^ d)⁻¹,
            h_inv, ← div_eq_mul_inv]
        · exact Or.inl (by norm_num)
        · exact Or.inl (ENNReal.pow_ne_top (by norm_num))
  · intro out ctx
    rw [iSup_dyadicValue_shift approx d out ctx, hsup out ctx]
  · exact computableIn_dyadicValue_shift A approx d hcomp

/-- Conditional coding of an oracle-lower-semicomputable family whose total
mass is at most a fixed binary power (Lutz–Lutz, 2018). -/
private theorem oracle_conditional_coding_bounded
    (A : Set ℕ) {f : BitString → BitString → ℝ≥0∞}
    (hf : IsLSCIn A f) (d : ℕ)
    (hmass : ∀ ctx,
      (∑' out : BitString, f out ctx) ≤ (2 : ℝ≥0∞) ^ d) :
    ∃ c : ℕ, ∀ out ctx : BitString,
      (2 : ℝ≥0∞)⁻¹ ^ c * f out ctx ≤
        complexityWeight (oraclePrefixComplexity A out ctx) := by
  have hdiv : IsLSCIn A
      (fun out ctx => f out ctx / (2 : ℝ≥0∞) ^ d) :=
    hf.div_two_pow d
  have hsum : ∀ ctx : BitString,
      (∑' out : BitString, f out ctx / (2 : ℝ≥0∞) ^ d) ≤ 1 := by
    intro ctx
    simp_rw [ENNReal.div_eq_inv_mul]
    rw [ENNReal.tsum_mul_left]
    rw [ENNReal.inv_mul_le_iff (by positivity) (by simp), mul_one]
    exact hmass ctx
  obtain ⟨c, hc⟩ := oracle_conditional_coding A hdiv hsum
  refine ⟨c + d, ?_⟩
  intro out ctx
  have hkey := hc out ctx
  have hrw : (2 : ℝ≥0∞)⁻¹ ^ (c + d) * f out ctx =
      (2 : ℝ≥0∞)⁻¹ ^ c *
        (f out ctx / (2 : ℝ≥0∞) ^ d) := by
    rw [pow_add, div_eq_mul_inv]
    simp only [← ENNReal.inv_pow]
    ring
  rw [hrw]
  exact hkey

/-- The dyadic approximations of the scaled a-priori pair section, decoded
from a condition containing the original condition, first string, and
complexity value (Lutz–Lutz, 2018). -/
private def oracleScaledApprox
    (approx : ℕ → BitString → BitString → ℕ)
    (s : ℕ) (out ctx : BitString) : ℕ :=
  if pairCode (decodeFirst ctx)
      (pairCode (decodeFirst (decodeSecond ctx))
        (natCode (decodeNat (decodeSecond ctx)))) = ctx then
    approx s (pairCode (decodeFirst (decodeSecond ctx)) out)
      (decodeFirst ctx) * 2 ^ (decodeNat (decodeSecond ctx))
  else 0

/-- The scaled dyadic approximations are monotone whenever their underlying
a-priori approximations are monotone. -/
private lemma oracleScaledApprox_mono
    (approx : ℕ → BitString → BitString → ℕ)
    (hmono : ∀ s out ctx,
      dyadicValue (approx s out ctx) s ≤
        dyadicValue (approx (s + 1) out ctx) (s + 1))
    (s : ℕ) (out ctx : BitString) :
    dyadicValue (oracleScaledApprox approx s out ctx) s ≤
      dyadicValue (oracleScaledApprox approx (s + 1) out ctx) (s + 1) := by
  unfold oracleScaledApprox
  split_ifs with h
  · rw [dyadicValue_mul_pow, dyadicValue_mul_pow]
    exact mul_le_mul_left (hmono s _ _) _
  · simp [dyadicValue]

/-- The supremum of the decoded scaled approximations is the scaled
a-priori section, uniformly in every condition. -/
private lemma oracleScaledApprox_iSup
    (U : Map) (approx : ℕ → BitString → BitString → ℕ)
    (hsup : ∀ out ctx,
      (⨆ s, dyadicValue (approx s out ctx) s) =
        aprioriMeasure U out ctx)
    (out ctx : BitString) :
    (⨆ s, dyadicValue (oracleScaledApprox approx s out ctx) s) =
      scaledSection U out ctx := by
  unfold oracleScaledApprox
  split_ifs with h
  · simp_rw [dyadicValue_mul_pow]
    rw [← ENNReal.iSup_mul]
    rw [hsup]
    convert (scaledSection_eq U (decodeFirst ctx)
      (decodeFirst (decodeSecond ctx)) out
      (decodeNat (decodeSecond ctx))).symm using 1
    congr 1
    exact h.symm
  · have hnot : ∀ z x k,
        ctx ≠ pairCode z (pairCode x (natCode k)) := by
      intro z x k contra
      apply h
      rw [contra]
      simp [decodeFirst_pairCode, decodeSecond_pairCode,
        decodeNat_pairCode]
    rw [scaledSection_eq_zero_of_not_pairCode U out ctx hnot]
    simp [dyadicValue]

/-- The canonical pair-context decoder has a computable
round-trip validity test (Lutz–Lutz, 2018). -/
private lemma oracleScaledContext_computable :
    Computable
      (fun q : ℕ × BitString × BitString =>
        decide (pairCode (decodeFirst q.2.2)
          (pairCode (decodeFirst (decodeSecond q.2.2))
            (natCode (decodeNat (decodeSecond q.2.2)))) = q.2.2)) := by
  have hfirst : Computable
      (fun ctx : BitString => decodeFirst (decodeSecond ctx)) :=
    decodeFirst_computable.comp decodeSecond_computable
  have hnumeral : Computable
      (fun ctx : BitString => decodeNat (decodeSecond ctx)) :=
    decodeNat_computable.comp decodeSecond_computable
  have hcode : Computable
      (fun ctx : BitString => natCode (decodeNat (decodeSecond ctx))) :=
    natCode_computable.comp hnumeral
  have hinnerArguments : Computable
      (fun ctx : BitString =>
        (decodeFirst (decodeSecond ctx),
          natCode (decodeNat (decodeSecond ctx)))) :=
    hfirst.pair hcode
  have hinner : Computable (fun ctx : BitString =>
      pairCode (decodeFirst (decodeSecond ctx))
        (natCode (decodeNat (decodeSecond ctx)))) := by
    have hStep := pairCode_computable.comp hinnerArguments
    exact hStep
  have hrebuiltArguments : Computable
      (fun ctx : BitString =>
        (decodeFirst ctx,
          pairCode (decodeFirst (decodeSecond ctx))
            (natCode (decodeNat (decodeSecond ctx))))) :=
    decodeFirst_computable.pair hinner
  have hrebuilt : Computable (fun ctx : BitString =>
      pairCode (decodeFirst ctx)
        (pairCode (decodeFirst (decodeSecond ctx))
          (natCode (decodeNat (decodeSecond ctx))))) := by
    have hStep := pairCode_computable.comp hrebuiltArguments
    exact hStep
  have hctx : Computable
      (fun q : ℕ × BitString × BitString => q.2.2) :=
    Computable.snd.comp Computable.snd
  have heq : Computable
      (fun q : BitString × BitString => decide (q.1 = q.2)) :=
    Primrec.eq.decide.to_comp
  have htest : Computable
      (fun q : ℕ × BitString × BitString =>
        decide (pairCode (decodeFirst q.2.2)
          (pairCode (decodeFirst (decodeSecond q.2.2))
            (natCode (decodeNat (decodeSecond q.2.2)))) = q.2.2)) := by
    have hStep := heq.comp ((hrebuilt.comp hctx).pair hctx)
    exact hStep
  exact htest

/-- The scaled a-priori dyadic numerator on a decoded pair context
is computable relative to the oracle (Lutz–Lutz, 2018). -/
private lemma oracleScaledValue_computableIn
    (A : Set ℕ) (approx : ℕ → BitString → BitString → ℕ)
    (hcomp : ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        approx q.1 q.2.1 q.2.2)) :
    ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        approx q.1 (pairCode (decodeFirst (decodeSecond q.2.2)) q.2.1)
          (decodeFirst q.2.2) * 2 ^ (decodeNat (decodeSecond q.2.2))) := by
  have hctx : Computable
      (fun q : ℕ × BitString × BitString => q.2.2) :=
    Computable.snd.comp Computable.snd
  have hfirst : Computable
      (fun q : ℕ × BitString × BitString =>
        decodeFirst (decodeSecond q.2.2)) :=
    decodeFirst_computable.comp
      (decodeSecond_computable.comp hctx)
  have hout : Computable
      (fun q : ℕ × BitString × BitString =>
        pairCode (decodeFirst (decodeSecond q.2.2)) q.2.1) := by
    have hStep := pairCode_computable.comp
      (hfirst.pair (Computable.fst.comp
        (Computable.snd : Computable
          (fun q : ℕ × BitString × BitString => q.2))))
    exact hStep
  have harg : Computable
      (fun q : ℕ × BitString × BitString =>
        (q.1, pairCode (decodeFirst (decodeSecond q.2.2)) q.2.1,
          decodeFirst q.2.2)) :=
    Computable.fst.pair
      (hout.pair (decodeFirst_computable.comp hctx))
  have hval : ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        approx q.1 (pairCode (decodeFirst (decodeSecond q.2.2)) q.2.1)
          (decodeFirst q.2.2)) := by
    have hStep :=
      hcomp.comp harg.computableIn
    exact hStep
  have hsecond : Computable
      (fun q : ℕ × BitString × BitString => decodeSecond q.2.2) :=
    decodeSecond_computable.comp hctx
  have hindex : Computable
      (fun q : ℕ × BitString × BitString =>
        decodeNat (decodeSecond q.2.2)) :=
    decodeNat_computable.comp hsecond
  have hfactor : Computable
      (fun q : ℕ × BitString × BitString =>
        2 ^ (decodeNat (decodeSecond q.2.2))) :=
    primrec_two_pow_aux.to_comp.comp hindex
  have hmul : Computable
      (fun q : ℕ × ℕ => q.1 * q.2) :=
    (Primrec.nat_mul.comp Primrec.fst Primrec.snd).to_comp
  have hscaled : ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        approx q.1 (pairCode (decodeFirst (decodeSecond q.2.2)) q.2.1)
          (decodeFirst q.2.2) * 2 ^ (decodeNat (decodeSecond q.2.2))) := by
    have hStep :=
      hmul.computableIn.comp (hval.pair hfactor.computableIn)
    exact hStep
  exact hscaled

/-- The scaled-section dyadic numerator is uniformly computable relative to
the oracle if the underlying a-priori numerator is. -/
private lemma oracleScaledApprox_computableIn
    (A : Set ℕ) (approx : ℕ → BitString → BitString → ℕ)
    (hcomp : ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        approx q.1 q.2.1 q.2.2)) :
    ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        oracleScaledApprox approx q.1 q.2.1 q.2.2) := by
  have htest : Computable
      (fun q : ℕ × BitString × BitString =>
        decide (pairCode (decodeFirst q.2.2)
          (pairCode (decodeFirst (decodeSecond q.2.2))
            (natCode (decodeNat (decodeSecond q.2.2)))) = q.2.2)) :=
    oracleScaledContext_computable
  have hscaled : ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        approx q.1 (pairCode (decodeFirst (decodeSecond q.2.2)) q.2.1)
          (decodeFirst q.2.2) * 2 ^ (decodeNat (decodeSecond q.2.2))) :=
    oracleScaledValue_computableIn A approx hcomp
  have hif := computableIn_cond A htest.computableIn
    hscaled (ComputableIn.const 0)
  exact hif.of_eq (fun q => by simp only [oracleScaledApprox, Bool.cond_decide])

/-- The scaled conditional a-priori pair section is lower semicomputable
relative to the same oracle, uniformly in every encoded condition.
This is the effective section step of the Lutz–Lutz (2018) chain rule. -/
theorem oracle_scaledSection_isLSCIn (A : Set ℕ) :
    IsLSCIn A (scaledSection (optimalOraclePrefix A)) := by
  have hU := exists_optimalOraclePrefix_spec A
  obtain ⟨approx, hmono, hsup, hcomp⟩ :=
    aprioriMeasure_isLSCIn A (optimalOraclePrefix A) hU.1 hU.2.1
  refine ⟨oracleScaledApprox approx, ?_, ?_, ?_⟩
  · intro s out ctx
    exact oracleScaledApprox_mono approx hmono s out ctx
  · intro out ctx
    exact oracleScaledApprox_iSup (optimalOraclePrefix A) approx hsup out ctx
  · exact oracleScaledApprox_computableIn A approx hcomp


/-- For every oracle, one coding constant bounds the scaled pair a-priori
mass by the relative conditional prefix-complexity weight whenever the
first-component complexity value is correct. This is the section estimate
of the Lutz–Lutz (2018) staged chain rule. -/
theorem oracle_section_coding_bound (A : Set ℕ) :
    ∃ c : ℕ, ∀ (z v u : BitString) (k : ℕ),
      (k : ENat) = oraclePrefixComplexity A v z →
        (2 : ℝ≥0∞)⁻¹ ^ c *
            (aprioriMeasure (optimalOraclePrefix A) (pairCode v u) z *
              (2 : ℝ≥0∞) ^ k) ≤
          complexityWeight
            (oraclePrefixComplexity A u
              (prefixCondComplexityContext z v k)) := by
  let U := optimalOraclePrefix A
  obtain ⟨d, hmarg⟩ := oracle_apriori_pair_marginal_bound A
  obtain ⟨g, hg_lsc, hg_sum, hg_agree⟩ :=
    (oracle_scaledSection_isLSCIn A).truncate d
  obtain ⟨c, hc⟩ :=
    oracle_conditional_coding_bounded A hg_lsc d hg_sum
  refine ⟨c, ?_⟩
  intro z v u k hk
  have hk_nat : k = oraclePrefixComplexityNat A v z := by
    have h : (k : ENat) =
        (oraclePrefixComplexityNat A v z : ENat) :=
      hk.trans (oraclePrefixComplexity_coe A v z).symm
    exact_mod_cast h
  have hcancel :
      (2 : ℝ≥0∞)⁻¹ ^ k * (2 : ℝ≥0∞) ^ k = 1 := by
    rw [← mul_pow,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
      one_pow]
  have hscaled :
      pairMarginal U v z * (2 : ℝ≥0∞) ^ k ≤ (2 : ℝ≥0∞) ^ d := by
    calc
      pairMarginal U v z * (2 : ℝ≥0∞) ^ k ≤
          ((2 : ℝ≥0∞) ^ d *
            (2 : ℝ≥0∞)⁻¹ ^ oraclePrefixComplexityNat A v z) *
              (2 : ℝ≥0∞) ^ k :=
        mul_le_mul' (hmarg v z) le_rfl
      _ = (2 : ℝ≥0∞) ^ d := by
        rw [← hk_nat, mul_assoc, hcancel, mul_one]
  have hsemi :
      (∑' y : BitString,
        aprioriMeasure U (pairCode v y) z * (2 : ℝ≥0∞) ^ k) ≤
        (2 : ℝ≥0∞) ^ d := by
    rw [pairSection_tsum]
    exact hscaled
  have hctx :
      (∑' out : BitString,
        scaledSection U out (prefixCondComplexityContext z v k)) ≤
          (2 : ℝ≥0∞) ^ d := by
    change (∑' out : BitString,
      scaledSection U out (pairCode z (pairCode v (natCode k)))) ≤ _
    rw [tsum_congr (fun out => scaledSection_eq U z v out k)]
    exact hsemi
  have hagree := hg_agree (prefixCondComplexityContext z v k) hctx u
  have hcode := hc u (prefixCondComplexityContext z v k)
  rw [hagree, prefixCondComplexityContext, scaledSection_eq] at hcode
  exact hcode

/-- The lower direction of relativized staged symmetry of information:
the first-component complexity and the complexity of the second component
given the first and its complexity value sum to at most the pair complexity
plus a constant chosen independently of all strings.
This is the conditional string chain rule used by Lutz–Lutz (2018). -/
theorem oracle_chain_lower (A : Set ℕ) :
    ∃ b : ℕ, ∀ (z v u : BitString) (k : ℕ),
      (k : ENat) = oraclePrefixComplexity A v z →
        (k : ENat) +
            oraclePrefixComplexity A u
              (prefixCondComplexityContext z v k) ≤
          oraclePrefixComplexity A (pairCode v u) z + (b : ENat) := by
  obtain ⟨c, hc⟩ := oracle_section_coding_bound A
  have hcode :
      ∃ c₁ : ℕ, ∀ (v u z : BitString) (k : ℕ),
        HasCondPrefixComplexityValue (optimalOraclePrefix A) v z k →
          (2 : ℝ≥0∞)⁻¹ ^ c₁ *
            (aprioriMeasure (optimalOraclePrefix A) (pairCode v u) z *
              (2 : ℝ≥0∞) ^ k) ≤
            complexityWeight
              (KP (optimalOraclePrefix A) u
                (prefixCondComplexityContext z v k)) := by
    refine ⟨c, ?_⟩
    intro v u z k hk
    exact hc z v u k hk
  obtain ⟨b, hb⟩ :=
    KPCondPair_chain_lower_of_conditional_coding
      (optimalOraclePrefix A) hcode
  refine ⟨b, ?_⟩
  intro z v u k hk
  have hpair := hb v u z k hk
  change oraclePrefixComplexity A v z +
      oraclePrefixComplexity A u (prefixCondComplexityContext z v k) ≤
        oraclePrefixComplexity A (pairCode v u) z + (b : ENat) at hpair
  rw [← hk] at hpair
  exact hpair

end Kolmogorov.PointToSet
