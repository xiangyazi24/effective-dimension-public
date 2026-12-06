/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.Oracle.Basic
import KolmogorovMathlib.AlgorithmicProbability.KraftChaitinCore.GeometricBound
import KolmogorovMathlib.Oracle.Universal.Enumeration
import KolmogorovMathlib.Oracle.PrefixComplexity.Basic
import KolmogorovMathlib.AlgorithmicProbability.KraftChaitin
import KolmogorovMathlib.AlgorithmicProbability.PairProjection
import KolmogorovMathlib.AlgorithmicRandomness.StageComputable

/-!
# Conditional Kraft–Chaitin coding relative to an oracle

Lower semicomputability of conditional families relative to an oracle (`IsLSCIn`) with its
closure properties, and the effective Kraft–Chaitin request stream for a family of
dyadic approximations: the geometric requests are computable relative to the oracle, the
allocator that serves them is computable uniformly in the condition, and the machine built
from the allocation is a relative prefix machine.

Main results:

* `conditionalKraftChaitin_realization`: an oracle-lower-semicomputable conditional
  subprobability is dominated, up to a multiplicative constant, by the weight of a single
  relative prefix machine.
* `oracle_conditional_coding`: hence by the weight of the optimal relative conditional
  prefix complexity.
* `oracle_apriori_pair_marginal_bound`: the pair marginal of the a priori measure of the
  optimal relative prefix machine is bounded by the weight of the first component.

Reference: J. H. Lutz and N. Lutz (2018), arXiv:1511.00442, conditional prefix coding.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal Computability

/-- A conditional family is lower semicomputable relative to an oracle
when increasing dyadic numerators are computable from that oracle,
uniformly in the approximation stage, output, and condition.
This is the effective semimeasure interface for the point chain rule
of Lutz–Lutz. -/
def IsLSCIn (A : Set ℕ)
    (m : BitString → BitString → ℝ≥0∞) : Prop :=
  ∃ approx : ℕ → BitString → BitString → ℕ,
    (∀ s out ctx,
      dyadicValue (approx s out ctx) s ≤
        dyadicValue (approx (s + 1) out ctx) (s + 1)) ∧
    (∀ out ctx,
      ⨆ s, dyadicValue (approx s out ctx) s = m out ctx) ∧
    ComputableIn {charOracle A}
      (fun p : ℕ × BitString × BitString =>
        approx p.1 p.2.1 p.2.2)

/-- An ordinarily lower-semicomputable conditional family is
lower semicomputable relative to every oracle. This is the
dyadic-approximation inclusion used in conditional prefix coding
for the Lutz–Lutz point chain rule. -/
theorem IsLSCIn.of_isLSC
    (A : Set ℕ) {m : BitString → BitString → ℝ≥0∞}
    (hm : IsLSC m) : IsLSCIn A m := by
  obtain ⟨approx, hmono, hsup, hcomp⟩ := hm
  exact ⟨approx, hmono, hsup,
    hcomp.computableIn (O := {charOracle A})⟩

/-- The zero conditional family has an increasing dyadic
approximation relative to every oracle. This is a basic
conditional semimeasure for Kraft–Chaitin coding. -/
theorem IsLSCIn.zero (A : Set ℕ) :
    IsLSCIn A (fun _ _ => (0 : ℝ≥0∞)) := by
  refine ⟨fun _ _ _ => 0, ?_, ?_, ?_⟩
  · intro s out ctx
    simp [dyadicValue]
  · intro out ctx
    simp [dyadicValue]
  · have hzero :
        Computable
          (fun _ : ℕ × BitString × BitString => (0 : ℕ)) :=
      Computable.const 0
    exact hzero.computableIn (O := {charOracle A})

/-- Equality of conditional families preserves lower
semicomputability relative to an oracle, as used in the
conditional coding theorem underlying the point chain rule. -/
theorem IsLSCIn.congr
    {A : Set ℕ} {m n : BitString → BitString → ℝ≥0∞}
    (hm : IsLSCIn A m)
    (heq : ∀ out ctx, m out ctx = n out ctx) :
    IsLSCIn A n := by
  obtain ⟨approx, hmono, hsup, hcomp⟩ := hm
  exact ⟨approx, hmono,
    (fun out ctx => (hsup out ctx).trans (heq out ctx)),
    hcomp⟩

/-- The pointwise product of two oracle-lower-semicomputable
nonnegative conditional functions is oracle-lower-semicomputable.
See the constructive gambling strategies of Lutz (2003), Section 3,
and the relative point chain rule of Lutz–Lutz (2018). -/
theorem IsLSCIn.mul {A : Set ℕ}
    {f g : BitString → BitString → ℝ≥0∞}
    (hf : IsLSCIn A f) (hg : IsLSCIn A g) :
    IsLSCIn A (fun out ctx => f out ctx * g out ctx) := by
  obtain ⟨qf, hqf_mono, hqf_sup, hqf_comp⟩ := hf
  obtain ⟨qg, hqg_mono, hqg_sup, hqg_comp⟩ := hg
  have dmul : ∀ (m n s p : ℕ),
      dyadicValue m s * dyadicValue n p =
        dyadicValue (m * n) (s + p) := by
    intro m n s p
    rw [dyadicValue_eq_mul_inv_pow, dyadicValue_eq_mul_inv_pow,
      dyadicValue_eq_mul_inv_pow, pow_add]
    push_cast
    ring
  have hF : ∀ out ctx,
      Monotone (fun m => dyadicValue (qf m out ctx) m) :=
    fun out ctx =>
      monotone_nat_of_le_succ (fun m => hqf_mono m out ctx)
  have hG : ∀ out ctx,
      Monotone (fun m => dyadicValue (qg m out ctx) m) :=
    fun out ctx =>
      monotone_nat_of_le_succ (fun m => hqg_mono m out ctx)
  have hval : ∀ out ctx T,
      dyadicValue
          (qf (T / 2) out ctx * qg (T / 2) out ctx *
            2 ^ (T - 2 * (T / 2))) T =
        dyadicValue (qf (T / 2) out ctx) (T / 2) *
          dyadicValue (qg (T / 2) out ctx) (T / 2) := by
    intro out ctx T
    set m := T / 2 with hm
    set δ := T - 2 * m with hδ
    have hTmδ : 2 * m + δ = T := by omega
    rw [mul_comm (qf m out ctx * qg m out ctx) (2 ^ δ),
      ← hTmδ, dyadicValue_two_pow_mul_add, two_mul m, dmul]
  refine ⟨fun S out ctx =>
    qf (S / 2) out ctx * qg (S / 2) out ctx *
      2 ^ (S - 2 * (S / 2)), ?_, ?_, ?_⟩
  · intro S out ctx
    rw [hval out ctx S, hval out ctx (S + 1)]
    exact mul_le_mul'
      (hF out ctx (Nat.div_le_div_right (Nat.le_succ S)))
      (hG out ctx (Nat.div_le_div_right (Nat.le_succ S)))
  · intro out ctx
    change
      (⨆ S, dyadicValue
        (qf (S / 2) out ctx * qg (S / 2) out ctx *
          2 ^ (S - 2 * (S / 2))) S) = f out ctx * g out ctx
    simp only [hval out ctx]
    rw [← hqf_sup out ctx, ← hqg_sup out ctx]
    apply le_antisymm
    · exact iSup_le fun S => mul_le_mul'
        (le_iSup (fun m => dyadicValue (qf m out ctx) m) (S / 2))
        (le_iSup (fun m => dyadicValue (qg m out ctx) m) (S / 2))
    · rw [ENNReal.iSup_mul]
      refine iSup_le fun m => ?_
      rw [ENNReal.mul_iSup]
      refine iSup_le fun n => ?_
      refine le_trans ?_ (le_iSup
        (fun S =>
          dyadicValue (qf (S / 2) out ctx) (S / 2) *
            dyadicValue (qg (S / 2) out ctx) (S / 2))
        (2 * max m n))
      have hhalf : (2 * max m n) / 2 = max m n := by omega
      rw [hhalf]
      exact mul_le_mul'
        (hF out ctx (le_max_left m n))
        (hG out ctx (le_max_right m n))
  · have cmul : Computable (fun q : ℕ × ℕ => q.1 * q.2) :=
      (Primrec.nat_mul.comp Primrec.fst Primrec.snd).to_comp
    have csub : Computable (fun q : ℕ × ℕ => q.1 - q.2) :=
      (Primrec.nat_sub.comp Primrec.fst Primrec.snd).to_comp
    have cdiv : Computable (fun n : ℕ => n / 2) :=
      (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp
    have cpow : Computable (fun n : ℕ => 2 ^ n) :=
      primrec_two_pow_aux.to_comp
    have hdiv : Computable
        (fun p : ℕ × BitString × BitString => p.1 / 2) :=
      cdiv.comp Computable.fst
    have hhalf : Computable
        (fun p : ℕ × BitString × BitString =>
          (p.1 / 2, p.2.1, p.2.2)) :=
      hdiv.pair Computable.snd
    have hqf' : ComputableIn {charOracle A}
        (fun p : ℕ × BitString × BitString =>
          qf (p.1 / 2) p.2.1 p.2.2) :=
      (hqf_comp.comp
        (hhalf.computableIn (O := {charOracle A}))).of_eq (fun _ => rfl)
    have hqg' : ComputableIn {charOracle A}
        (fun p : ℕ × BitString × BitString =>
          qg (p.1 / 2) p.2.1 p.2.2) :=
      (hqg_comp.comp
        (hhalf.computableIn (O := {charOracle A}))).of_eq (fun _ => rfl)
    have hsub : Computable
        (fun p : ℕ × BitString × BitString =>
          p.1 - 2 * (p.1 / 2)) :=
      csub.comp (Computable.fst.pair
        (cmul.comp ((Computable.const 2).pair hdiv)))
    have hδpow : ComputableIn {charOracle A}
        (fun p : ℕ × BitString × BitString =>
          2 ^ (p.1 - 2 * (p.1 / 2))) :=
      (cpow.comp hsub).computableIn (O := {charOracle A})
    have cmulIn : ComputableIn {charOracle A}
        (fun q : ℕ × ℕ => q.1 * q.2) :=
      cmul.computableIn (O := {charOracle A})
    exact cmulIn.comp
      ((cmulIn.comp (hqf'.pair hqg')).pair hδpow)

/-- The geometric threshold requests extracted from a relatively
lower-semicomputable conditional subprobability have Kraft mass
at most one in each condition, and their largest requested weight
dominates each output mass within a factor four.
This is the analytic part of conditional Kraft–Chaitin coding
for the Lutz–Lutz point chain rule. -/
theorem IsLSCIn.geometric_request_bounds
    (A : Set ℕ) {m : BitString → BitString → ℝ≥0∞}
    (hm : IsLSCIn A m)
    (hmass : ∀ ctx : BitString,
      (∑' out : BitString, m out ctx) ≤ 1) :
    ∃ approx : ℕ → BitString → BitString → ℕ,
      (∀ s out ctx,
        dyadicValue (approx s out ctx) s ≤
          dyadicValue (approx (s + 1) out ctx) (s + 1)) ∧
      (∀ out ctx,
        ⨆ s, dyadicValue (approx s out ctx) s = m out ctx) ∧
      ComputableIn {charOracle A}
        (fun p : ℕ × BitString × BitString =>
          approx p.1 p.2.1 p.2.2) ∧
      (∀ ctx : BitString,
        (∑' t : ℕ,
          match geomReq approx ctx t with
          | some (_, l) => (2 : ℝ≥0∞)⁻¹ ^ l
          | none => 0) ≤ 1) ∧
      (∀ ctx out : BitString,
        m out ctx ≤ (2 : ℝ≥0∞) ^ 2 *
          (⨆ t : ℕ,
            match geomReq approx ctx t with
            | some (o, l) =>
                if o = out then (2 : ℝ≥0∞)⁻¹ ^ l else 0
            | none => 0)) := by
  obtain ⟨approx, hmono, hsup, hcomp⟩ := hm
  refine ⟨approx, hmono, hsup, hcomp, ?_, ?_⟩
  · intro ctx
    exact geomReq_kraft_le_one hmono hsup hmass ctx
  · intro ctx out
    exact geomReq_geometric_bound hmono hsup hmass ctx out

/-- Every request in a conditional Kraft stream of mass at most one
receives a codeword of its requested length. The allocator acts
separately for each condition, as in conditional prefix coding
for the Lutz–Lutz point chain rule. -/
theorem conditionalKraft_allocation_length
    (req : BitString → ℕ → Option (BitString × ℕ))
    (hmass : ∀ ctx : BitString,
      (∑' t : ℕ,
        match req ctx t with
        | some (_, l) => (2 : ℝ≥0∞)⁻¹ ^ l
        | none => 0) ≤ 1)
    (ctx : BitString) (t : ℕ) (out : BitString) (l : ℕ)
    (hreq : req ctx t = some (out, l)) :
    ∃ p : BitString,
      KraftChaitin.allocFun (req ctx) t = some p ∧
      p.length = l := by
  exact KraftChaitin.allocFun_success
    (req ctx) t out l hreq (hmass ctx)

/-- Distinct allocated indices have prefix-incomparable
codewords in the same condition. This is the prefix-freeness
property used by conditional Kraft–Chaitin coding for the
Lutz–Lutz point chain rule. -/
theorem conditionalKraft_allocation_prefixFree
    (req : BitString → ℕ → Option (BitString × ℕ))
    (ctx : BitString) (s t : ℕ) (p q : BitString)
    (hp : KraftChaitin.allocFun (req ctx) s = some p)
    (hq : KraftChaitin.allocFun (req ctx) t = some q)
    (hst : s ≠ t) :
    ¬ List.IsPrefix p q := by
  exact KraftChaitin.allocFun_prefixFree
    (req ctx) s t p q hp hq hst

/-- The oracle-computable dyadic numerator decides whether a geometric
threshold has been reached at the selected stage (Lutz–Lutz, 2018). -/
private lemma geomCross_threshold_computableIn
    (A : Set ℕ) (approx : ℕ → BitString → BitString → ℕ)
    (hcomp : ComputableIn {charOracle A}
      (fun p : ℕ × BitString × BitString =>
        approx p.1 p.2.1 p.2.2)) :
    ComputableIn {charOracle A}
      (fun q : ℕ × ℕ × BitString × BitString =>
        decide (2 ^ q.2.1 ≤
          approx q.2.1 q.2.2.1 q.2.2.2 * 2 ^ (q.1 - 1))) := by
  have hSub : Computable
      (fun q : ℕ × ℕ × BitString × BitString => q.1 - 1) :=
    (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)).to_comp
  have hPowLevel : Computable
      (fun q : ℕ × ℕ × BitString × BitString => 2 ^ (q.1 - 1)) :=
    primrec_two_pow_aux.to_comp.comp hSub
  have hPowStage : Computable
      (fun q : ℕ × ℕ × BitString × BitString => 2 ^ q.2.1) :=
    primrec_two_pow_aux.to_comp.comp
      (Computable.fst.comp Computable.snd)
  have hMulNat : Computable (fun r : ℕ × ℕ => r.1 * r.2) :=
    Primrec.nat_mul.to_comp
  have hLeNat : Computable (fun r : ℕ × ℕ => decide (r.1 ≤ r.2)) :=
    (PrimrecRel.decide Primrec.nat_le).to_comp
  have hApproxArg : ComputableIn {charOracle A}
      (fun q : ℕ × ℕ × BitString × BitString => q.2) :=
    ComputableIn.snd
  have hApprox : ComputableIn {charOracle A}
      (fun q : ℕ × ℕ × BitString × BitString =>
        approx q.2.1 q.2.2.1 q.2.2.2) := by
    have hStep :=
      hcomp.comp hApproxArg
    exact hStep
  have hProductArg : ComputableIn {charOracle A}
      (fun q : ℕ × ℕ × BitString × BitString =>
        (approx q.2.1 q.2.2.1 q.2.2.2, 2 ^ (q.1 - 1))) := by
    have hStep :=
      hApprox.pair (hPowLevel.computableIn (O := {charOracle A}))
    exact hStep
  have hProduct : ComputableIn {charOracle A}
      (fun q : ℕ × ℕ × BitString × BitString =>
        approx q.2.1 q.2.2.1 q.2.2.2 * 2 ^ (q.1 - 1)) := by
    have hStep :=
      (hMulNat.computableIn (O := {charOracle A})).comp hProductArg
    exact hStep
  have hComparisonArg : ComputableIn {charOracle A}
      (fun q : ℕ × ℕ × BitString × BitString =>
        (2 ^ q.2.1,
          approx q.2.1 q.2.2.1 q.2.2.2 * 2 ^ (q.1 - 1))) := by
    have hStep :=
      hPowStage.computableIn.pair hProduct
    exact hStep
  have hresult :=
    (hLeNat.computableIn (O := {charOracle A})).comp hComparisonArg
  exact hresult

/-- A relatively computable dyadic numerator makes the entire geometric
crossing test uniformly decidable (Lutz–Lutz, 2018). -/
private lemma geomCross_boolean_computableIn
    (A : Set ℕ) (approx : ℕ → BitString → BitString → ℕ)
    (hcomp : ComputableIn {charOracle A}
      (fun p : ℕ × BitString × BitString =>
        approx p.1 p.2.1 p.2.2)) :
    ComputableIn {charOracle A}
      (fun q : ℕ × ℕ × BitString × BitString =>
        decide (1 ≤ q.1) &&
          decide (2 ^ q.2.1 ≤
            approx q.2.1 q.2.2.1 q.2.2.2 * 2 ^ (q.1 - 1))) := by
  have hLeNat : Computable (fun r : ℕ × ℕ => decide (r.1 ≤ r.2)) :=
    (PrimrecRel.decide Primrec.nat_le).to_comp
  have hPositive : Computable
      (fun q : ℕ × ℕ × BitString × BitString => decide (1 ≤ q.1)) :=
    by
      have hStep := hLeNat.comp ((Computable.const (1 : ℕ)).pair
        (Computable.fst : Computable
          (fun q : ℕ × ℕ × BitString × BitString => q.1)))
      exact hStep
  have hAnd : Computable (fun r : Bool × Bool => r.1 && r.2) :=
    (Primrec.and.comp Primrec.fst Primrec.snd).to_comp
  have hThreshold : ComputableIn {charOracle A}
      (fun q : ℕ × ℕ × BitString × BitString =>
        decide (2 ^ q.2.1 ≤
          approx q.2.1 q.2.2.1 q.2.2.2 * 2 ^ (q.1 - 1))) :=
    geomCross_threshold_computableIn A approx hcomp
  have hBooleanArguments : ComputableIn {charOracle A}
      (fun q : ℕ × ℕ × BitString × BitString =>
        (decide (1 ≤ q.1),
          decide (2 ^ q.2.1 ≤
            approx q.2.1 q.2.2.1 q.2.2.2 * 2 ^ (q.1 - 1)))) := by
    have hStep :=
      (hPositive.computableIn (O := {charOracle A})).pair hThreshold
    exact hStep
  have hresult :=
    (hAnd.computableIn (O := {charOracle A})).comp hBooleanArguments
  exact hresult

/-- The geometric dyadic threshold predicate is decidable relative to the oracle,
uniformly in the level, stage, output, and condition. This is the effective
threshold test in the conditional prefix coding argument for the point chain
rule of Lutz–Lutz (2018). -/
theorem geomCross_decide_computableIn
    (A : Set ℕ) (approx : ℕ → BitString → BitString → ℕ)
    (hcomp : ComputableIn {charOracle A}
      (fun p : ℕ × BitString × BitString =>
        approx p.1 p.2.1 p.2.2)) :
    ComputableIn {charOracle A}
      (fun q : ℕ × ℕ × BitString × BitString =>
        decide (geomCross approx q.2.2.1 q.2.2.2 q.1 q.2.1)) := by
  have hBoolean := geomCross_boolean_computableIn A approx hcomp
  apply hBoolean.of_eq
  intro q
  simp only [geomCross, Bool.decide_and]

/-- A computable choice of stage, together with an oracle-computable
dyadic approximation, gives a computable geometric crossing test
(Lutz–Lutz, 2018). -/
private lemma geomReq_stageCross_computableIn
    (A : Set ℕ) (approx : ℕ → BitString → BitString → ℕ)
    (hcomp : ComputableIn {charOracle A}
      (fun p : ℕ × BitString × BitString =>
        approx p.1 p.2.1 p.2.2))
    (stage : BitString × ℕ → ℕ) (hstage : Computable stage) :
    ComputableIn {charOracle A}
      (fun p : BitString × ℕ =>
        decide (geomCross approx
          ((evOut (Nat.unpair p.2).1).getD ([] : BitString))
          p.1 (Nat.unpair p.2).2 (stage p))) := by
  have hFirst : Computable
      (fun p : BitString × ℕ => (Nat.unpair p.2).1) :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hLength : Computable
      (fun p : BitString × ℕ => (Nat.unpair p.2).2) :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  have hOutOption : Computable
      (fun p : BitString × ℕ => evOut (Nat.unpair p.2).1) :=
    evOut_computable.comp hFirst
  have hOutValue : Computable
      (fun p : BitString × ℕ =>
        (evOut (Nat.unpair p.2).1).getD ([] : BitString)) :=
    Computable.option_getD hOutOption (Computable.const ([] : BitString))
  have hArguments : Computable
      (fun p : BitString × ℕ =>
        ((Nat.unpair p.2).2, stage p,
          (evOut (Nat.unpair p.2).1).getD ([] : BitString), p.1)) :=
    hLength.pair (hstage.pair (hOutValue.pair Computable.fst))
  have hArgumentsIn : ComputableIn {charOracle A}
      (fun p : BitString × ℕ =>
        ((Nat.unpair p.2).2, stage p,
          (evOut (Nat.unpair p.2).1).getD ([] : BitString), p.1)) :=
    hArguments.computableIn
  have hresult :=
    (geomCross_decide_computableIn A approx hcomp).comp hArgumentsIn
  exact hresult

/-- The current and preceding geometric crossing tests jointly decide
whether a request first appears at a stage (Lutz–Lutz, 2018). -/
private lemma geomReq_guard_computableIn
    (A : Set ℕ) (approx : ℕ → BitString → BitString → ℕ)
    (hcomp : ComputableIn {charOracle A}
      (fun p : ℕ × BitString × BitString =>
        approx p.1 p.2.1 p.2.2)) :
    ComputableIn {charOracle A}
      (fun p : BitString × ℕ => decide (geomCross approx
          ((evOut (Nat.unpair p.2).1).getD ([] : BitString))
          p.1 (Nat.unpair p.2).2 (evK (Nat.unpair p.2).1)) &&
        (decide (evK (Nat.unpair p.2).1 = 0) ||
          !decide (geomCross approx
            ((evOut (Nat.unpair p.2).1).getD ([] : BitString))
            p.1 (Nat.unpair p.2).2 (evK (Nat.unpair p.2).1 - 1)))) := by
  have hFirst : Computable
      (fun p : BitString × ℕ => (Nat.unpair p.2).1) :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hStage : Computable
      (fun p : BitString × ℕ => evK (Nat.unpair p.2).1) :=
    evK_computable.comp hFirst
  have hPrevious : Computable
      (fun p : BitString × ℕ => evK (Nat.unpair p.2).1 - 1) :=
    Primrec.nat_sub.to_comp.comp hStage (Computable.const (1 : ℕ))
  have hNow : ComputableIn {charOracle A}
      (fun p : BitString × ℕ =>
        decide (geomCross approx
          ((evOut (Nat.unpair p.2).1).getD ([] : BitString))
          p.1 (Nat.unpair p.2).2 (evK (Nat.unpair p.2).1))) :=
    geomReq_stageCross_computableIn A approx hcomp
      (fun p => evK (Nat.unpair p.2).1) hStage
  have hPrev : ComputableIn {charOracle A}
      (fun p : BitString × ℕ =>
        decide (geomCross approx
          ((evOut (Nat.unpair p.2).1).getD ([] : BitString))
          p.1 (Nat.unpair p.2).2 (evK (Nat.unpair p.2).1 - 1))) :=
    geomReq_stageCross_computableIn A approx hcomp
      (fun p => evK (Nat.unpair p.2).1 - 1) hPrevious
  have hEqNat : Computable
      (fun q : ℕ × ℕ => decide (q.1 = q.2)) :=
    (PrimrecRel.decide (Primrec.eq (α := ℕ))).to_comp
  have hZero : Computable
      (fun p : BitString × ℕ =>
        decide (evK (Nat.unpair p.2).1 = 0)) := by
    have hStep := hEqNat.comp (hStage.pair (Computable.const (0 : ℕ)))
    exact hStep
  have hBoolean : Computable
      (fun q : Bool × Bool × Bool => q.1 && (q.2.1 || !q.2.2)) :=
    (Primrec.and.comp Primrec.fst
      (Primrec.or.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.not.comp (Primrec.snd.comp Primrec.snd)))).to_comp
  have hEarlier : ComputableIn {charOracle A}
      (fun p : BitString × ℕ =>
        (decide (evK (Nat.unpair p.2).1 = 0),
          decide (geomCross approx
            ((evOut (Nat.unpair p.2).1).getD ([] : BitString))
            p.1 (Nat.unpair p.2).2 (evK (Nat.unpair p.2).1 - 1)))) := by
    have hStep :=
      (hZero.computableIn (O := {charOracle A})).pair hPrev
    exact hStep
  have hBooleanArguments : ComputableIn {charOracle A}
      (fun p : BitString × ℕ =>
        (decide (geomCross approx
          ((evOut (Nat.unpair p.2).1).getD ([] : BitString))
          p.1 (Nat.unpair p.2).2 (evK (Nat.unpair p.2).1)),
        (decide (evK (Nat.unpair p.2).1 = 0),
          decide (geomCross approx
            ((evOut (Nat.unpair p.2).1).getD ([] : BitString))
            p.1 (Nat.unpair p.2).2 (evK (Nat.unpair p.2).1 - 1))))) := by
    have hStep :=
      hNow.pair hEarlier
    exact hStep
  have hGuard : ComputableIn {charOracle A}
      (fun p : BitString × ℕ =>
        decide (geomCross approx
          ((evOut (Nat.unpair p.2).1).getD ([] : BitString))
          p.1 (Nat.unpair p.2).2 (evK (Nat.unpair p.2).1)) &&
        (decide (evK (Nat.unpair p.2).1 = 0) ||
          !decide (geomCross approx
            ((evOut (Nat.unpair p.2).1).getD ([] : BitString))
            p.1 (Nat.unpair p.2).2 (evK (Nat.unpair p.2).1 - 1)))) := by
    have hStep :=
      (hBoolean.computableIn (O := {charOracle A})).comp hBooleanArguments
    exact hStep
  exact hGuard

/-- Selection of a geometric request by a Boolean guard is computable
without an oracle (Lutz–Lutz, 2018). -/
private lemma geomReq_selection_computable :
    Computable (fun q : (BitString × ℕ) × Bool =>
      cond q.2
        ((evOut (Nat.unpair q.1.2).1).map
          (fun o => (o, (Nat.unpair q.1.2).2)))
        (none : Option (BitString × ℕ))) := by
  have hFirst : Computable
      (fun p : BitString × ℕ => (Nat.unpair p.2).1) :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hLength : Computable
      (fun p : BitString × ℕ => (Nat.unpair p.2).2) :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  have hOutOption : Computable
      (fun p : BitString × ℕ => evOut (Nat.unpair p.2).1) :=
    evOut_computable.comp hFirst
  have hPair : Computable₂
      (fun (p : BitString × ℕ) (o : BitString) =>
        (o, (Nat.unpair p.2).2)) :=
    (Computable.snd.pair (hLength.comp Computable.fst)).to₂
  have hPacked : Computable
      (fun p : BitString × ℕ =>
        (evOut (Nat.unpair p.2).1).map
          (fun o => (o, (Nat.unpair p.2).2))) :=
    Computable.option_map hOutOption hPair
  have hSelect : Computable
      (fun q : (BitString × ℕ) × Bool =>
        cond q.2
          ((evOut (Nat.unpair q.1.2).1).map
            (fun o => (o, (Nat.unpair q.1.2).2)))
          (none : Option (BitString × ℕ))) :=
    Computable.cond Computable.snd
      (hPacked.comp Computable.fst) (Computable.const none)
  exact hSelect

/-- The geometric request decoder agrees with the guarded threshold
and output tests (Lutz–Lutz, 2018). -/
private lemma geomReq_boolean_selection_eq
    (approx : ℕ → BitString → BitString → ℕ)
    (p : BitString × ℕ) :
    cond (decide (geomCross approx
          ((evOut (Nat.unpair p.2).1).getD ([] : BitString))
          p.1 (Nat.unpair p.2).2 (evK (Nat.unpair p.2).1)) &&
        (decide (evK (Nat.unpair p.2).1 = 0) ||
          !decide (geomCross approx
            ((evOut (Nat.unpair p.2).1).getD ([] : BitString))
            p.1 (Nat.unpair p.2).2 (evK (Nat.unpair p.2).1 - 1)))) ((evOut (Nat.unpair p.2).1).map
          (fun o => (o, (Nat.unpair p.2).2)))
          (none : Option (BitString × ℕ)) = geomReq approx p.1 p.2 := by
  change
    cond
      (decide (geomCross approx
        ((evOut (Nat.unpair p.2).1).getD ([] : BitString))
        p.1 (Nat.unpair p.2).2 (evK (Nat.unpair p.2).1)) &&
      (decide (evK (Nat.unpair p.2).1 = 0) ||
        !decide (geomCross approx
          ((evOut (Nat.unpair p.2).1).getD ([] : BitString))
          p.1 (Nat.unpair p.2).2 (evK (Nat.unpair p.2).1 - 1))))
      ((evOut (Nat.unpair p.2).1).map
        (fun o => (o, (Nat.unpair p.2).2)))
      (none : Option (BitString × ℕ)) =
    (evOut (Nat.unpair p.2).1).bind (fun o =>
      if geomCross approx o p.1 (Nat.unpair p.2).2
          (evK (Nat.unpair p.2).1) ∧
        (evK (Nat.unpair p.2).1 = 0 ∨
          ¬ geomCross approx o p.1 (Nat.unpair p.2).2
            (evK (Nat.unpair p.2).1 - 1)) then
        some (o, (Nat.unpair p.2).2)
      else none)
  cases he : evOut (Nat.unpair p.2).1 with
  | none =>
      simp
  | some o =>
      simp only [Option.getD_some, Option.map_some, Option.bind_some]
      by_cases hc : geomCross approx o p.1 (Nat.unpair p.2).2
          (evK (Nat.unpair p.2).1) <;>
      by_cases hz : evK (Nat.unpair p.2).1 = 0 <;>
      by_cases hp : geomCross approx o p.1 (Nat.unpair p.2).2
          (evK (Nat.unpair p.2).1 - 1) <;>
      simp [hc, hz, hp]


/-- The geometric Kraft request stream is computable relative to the oracle,
jointly in the condition and request index, whenever its dyadic numerator
approximation is uniformly oracle-computable. This is the effective
request-extraction step for conditional prefix coding in the Lutz–Lutz
(2018) point chain rule. -/
theorem geomReq_computableIn
    (A : Set ℕ) (approx : ℕ → BitString → BitString → ℕ)
    (hcomp : ComputableIn {charOracle A}
      (fun p : ℕ × BitString × BitString =>
        approx p.1 p.2.1 p.2.2)) :
    ComputableIn {charOracle A}
      (fun p : BitString × ℕ => geomReq approx p.1 p.2) := by
  have hGuard : ComputableIn {charOracle A}
      (fun p : BitString × ℕ => decide (geomCross approx
          ((evOut (Nat.unpair p.2).1).getD ([] : BitString))
          p.1 (Nat.unpair p.2).2 (evK (Nat.unpair p.2).1)) &&
        (decide (evK (Nat.unpair p.2).1 = 0) ||
          !decide (geomCross approx
            ((evOut (Nat.unpair p.2).1).getD ([] : BitString))
            p.1 (Nat.unpair p.2).2 (evK (Nat.unpair p.2).1 - 1)))) :=
    geomReq_guard_computableIn A approx hcomp
  have hArguments : ComputableIn {charOracle A}
      (fun p : BitString × ℕ => (p, decide (geomCross approx
          ((evOut (Nat.unpair p.2).1).getD ([] : BitString))
          p.1 (Nat.unpair p.2).2 (evK (Nat.unpair p.2).1)) &&
        (decide (evK (Nat.unpair p.2).1 = 0) ||
          !decide (geomCross approx
            ((evOut (Nat.unpair p.2).1).getD ([] : BitString))
            p.1 (Nat.unpair p.2).2 (evK (Nat.unpair p.2).1 - 1))))) :=
    ComputableIn.id.pair hGuard
  have hSelection : ComputableIn {charOracle A}
      (fun p : BitString × ℕ => cond (decide (geomCross approx
          ((evOut (Nat.unpair p.2).1).getD ([] : BitString))
          p.1 (Nat.unpair p.2).2 (evK (Nat.unpair p.2).1)) &&
        (decide (evK (Nat.unpair p.2).1 = 0) ||
          !decide (geomCross approx
            ((evOut (Nat.unpair p.2).1).getD ([] : BitString))
            p.1 (Nat.unpair p.2).2 (evK (Nat.unpair p.2).1 - 1)))) ((evOut (Nat.unpair p.2).1).map
          (fun o => (o, (Nat.unpair p.2).2)))
          (none : Option (BitString × ℕ))) :=
    geomReq_selection_computable.computableIn.comp hArguments
  exact hSelection.of_eq (geomReq_boolean_selection_eq approx)

/-- Updating a finite free list from a conditional Kraft request is computable.
This is the finite allocation operation for the conditional point chain rule
of Lutz–Lutz (2018). -/
private lemma conditionalFreeListStep_computable :
    Computable (fun p : Option (BitString × ℕ) × Option (List BitString) =>
      p.2.bind fun free =>
        (p.1.map (fun pr =>
          (KraftChaitin.allocateOne free pr.2).map Prod.snd)).getD (some free)) := by
  have halloc : Computable (fun p : (BitString × ℕ) × List BitString =>
      KraftChaitin.allocateOne p.2 p.1.2) :=
    @Computable.comp ((BitString × ℕ) × List BitString) (List BitString × ℕ)
      (Option (BitString × List BitString)) inferInstance inferInstance inferInstance
      (fun p => KraftChaitin.allocateOne p.1 p.2) (fun p => (p.2, p.1.2))
      KraftChaitin.allocateOne_computable
      (Computable.pair Computable.snd (Computable.snd.comp Computable.fst))
  have hfree : Computable (fun p : (BitString × ℕ) × List BitString =>
      (KraftChaitin.allocateOne p.2 p.1.2).map Prod.snd) :=
    Computable.option_map halloc (Computable.snd.comp Computable.snd).to₂
  have hrequest : Computable₂
      (fun p : Option (BitString × ℕ) × List BitString =>
        fun pr : BitString × ℕ =>
          (KraftChaitin.allocateOne p.2 pr.2).map Prod.snd) :=
    @Computable.comp
      ((Option (BitString × ℕ) × List BitString) × (BitString × ℕ))
      ((BitString × ℕ) × List BitString) (Option (List BitString))
      inferInstance inferInstance inferInstance
      (fun p => (KraftChaitin.allocateOne p.2 p.1.2).map Prod.snd)
      (fun p => (p.2, p.1.2)) hfree
      (Computable.pair Computable.snd (Computable.snd.comp Computable.fst))
  have hmap : Computable₂ (fun request : Option (BitString × ℕ) =>
      fun free : List BitString =>
        request.map (fun pr =>
          (KraftChaitin.allocateOne free pr.2).map Prod.snd)) :=
    Computable.option_map Computable.fst hrequest
  have hidle : Computable₂ (fun _ : Option (BitString × ℕ) =>
      fun free : List BitString => some free) :=
    (Computable.option_some.comp Computable.snd).to₂
  have hupdate : Computable₂ (fun request : Option (BitString × ℕ) =>
      fun free : List BitString =>
        (request.map (fun pr =>
          (KraftChaitin.allocateOne free pr.2).map Prod.snd)).getD (some free)) :=
    Computable.option_getD hmap hidle
  exact Computable.option_bind Computable.snd
    (hupdate.comp (Computable.fst.comp Computable.fst) Computable.snd)

/-- A conditional Kraft–Chaitin free-list state is computable relative to an
oracle, jointly in the condition and the number of processed requests.
The condition remains an argument throughout finite recursion, as required
for conditional prefix coding in the point chain rule of Lutz–Lutz (2018). -/
theorem allocatorState_computableIn_uniform (A : Set ℕ)
    (req : BitString → ℕ → Option (BitString × ℕ))
    (hreq : ComputableIn {charOracle A}
      (fun p : BitString × ℕ => req p.1 p.2)) :
    ComputableIn {charOracle A}
      (fun p : BitString × ℕ =>
        KraftChaitin.allocatorState (req p.1) p.2) := by
  have hquery : ComputableIn {charOracle A}
      (fun p : (BitString × ℕ) × (ℕ × Option (List BitString)) =>
        req p.1.1 p.2.1) :=
    hreq.comp
      ((ComputableIn.fst.comp ComputableIn.fst).pair
        (ComputableIn.fst.comp ComputableIn.snd))
  have hinput : ComputableIn {charOracle A}
      (fun p : (BitString × ℕ) × (ℕ × Option (List BitString)) =>
        (req p.1.1 p.2.1, p.2.2)) :=
    hquery.pair (ComputableIn.snd.comp ComputableIn.snd)
  have hstep : ComputableIn₂ {charOracle A}
      (fun (p : BitString × ℕ) (q : ℕ × Option (List BitString)) =>
        q.2.bind fun free =>
          ((req p.1 q.1).map (fun pr =>
            (KraftChaitin.allocateOne free pr.2).map Prod.snd)).getD
              (some free)) :=
    (conditionalFreeListStep_computable.computableIn.comp hinput).to₂
  refine (ComputableIn.nat_rec ComputableIn.snd
    (ComputableIn.const (some ([[]] : List BitString))) hstep).of_eq ?_
  intro p
  exact (KraftChaitin.allocatorState_eq_rec (req p.1) p.2).symm

/-- Extracting the allocated code from a finite free list and an optional
conditional request is computable. This is the code-extraction operation
for conditional prefix coding in Lutz–Lutz (2018). -/
private lemma conditionalAllocatedCode_computable :
    Computable (fun p : Option (List BitString) × Option (BitString × ℕ) =>
      p.1.bind fun free => p.2.bind fun pr =>
        (KraftChaitin.allocateOne free pr.2).map Prod.fst) := by
  have halloc : Computable
      (fun p : (List BitString × Option (BitString × ℕ)) × (BitString × ℕ) =>
        KraftChaitin.allocateOne p.1.1 p.2.2) :=
    @Computable.comp
      ((List BitString × Option (BitString × ℕ)) × (BitString × ℕ))
      (List BitString × ℕ) (Option (BitString × List BitString))
      inferInstance inferInstance inferInstance
      (fun p => KraftChaitin.allocateOne p.1 p.2)
      (fun p => (p.1.1, p.2.2))
      KraftChaitin.allocateOne_computable
      ((Computable.fst.comp Computable.fst).pair
        (Computable.snd.comp Computable.snd))
  have hcode : Computable
      (fun p : (List BitString × Option (BitString × ℕ)) × (BitString × ℕ) =>
        (KraftChaitin.allocateOne p.1.1 p.2.2).map Prod.fst) :=
    halloc.option_map (Computable.fst.comp Computable.snd)
  have hrequest : Computable
      (fun p : List BitString × Option (BitString × ℕ) =>
        p.2.bind fun pr =>
          (KraftChaitin.allocateOne p.1 pr.2).map Prod.fst) :=
    Computable.option_bind Computable.snd hcode
  have hinput : Computable
      (fun p : (Option (List BitString) × Option (BitString × ℕ)) ×
          List BitString => (p.2, p.1.2)) :=
    Computable.pair Computable.snd
      (Computable.snd.comp Computable.fst)
  exact Computable.option_bind Computable.fst (hrequest.comp hinput)

/-- Allocated conditional Kraft–Chaitin codewords are computable relative to
an oracle, jointly in the condition and request index. This is the
effective allocation operation used in conditional prefix coding for
the Lutz–Lutz (2018) point chain rule. -/
theorem allocFun_computableIn_uniform (A : Set ℕ)
    (req : BitString → ℕ → Option (BitString × ℕ))
    (hreq : ComputableIn {charOracle A}
      (fun p : BitString × ℕ => req p.1 p.2)) :
    ComputableIn {charOracle A}
      (fun p : BitString × ℕ =>
        KraftChaitin.allocFun (req p.1) p.2) := by
  have hstate := allocatorState_computableIn_uniform A req hreq
  have hinput : ComputableIn {charOracle A}
      (fun p : BitString × ℕ =>
        (KraftChaitin.allocatorState (req p.1) p.2, req p.1 p.2)) :=
    hstate.pair hreq
  refine (conditionalAllocatedCode_computable.computableIn.comp hinput).of_eq ?_
  intro p
  rw [KraftChaitin.allocFun_eq_bind]
  cases KraftChaitin.allocatorState (req p.1) p.2 with
  | none => rfl
  | some free => cases req p.1 p.2 <;> rfl

example (A : Set ℕ)
    (approx : ℕ → BitString → BitString → ℕ)
    (hcomp : ComputableIn {charOracle A}
      (fun p : ℕ × BitString × BitString =>
        approx p.1 p.2.1 p.2.2)) :
    ComputableIn {charOracle A}
      (fun p : BitString × ℕ => geomReq approx p.1 p.2) :=
  geomReq_computableIn A approx hcomp

/-- Recognition of a requested code in the appropriate condition is
computable relative to the oracle. This is the inversion predicate
for conditional prefix coding in Lutz–Lutz (2018). -/
private theorem conditionalCodeTest_computableIn
    (A : Set ℕ)
    (req : BitString → ℕ → Option (BitString × ℕ))
    (alloc : BitString → ℕ → Option BitString)
    (hreq : ComputableIn {charOracle A}
      (fun p : BitString × ℕ => req p.1 p.2))
    (halloc : ComputableIn {charOracle A}
      (fun p : BitString × ℕ => alloc p.1 p.2)) :
    ComputableIn {charOracle A}
      (fun p : (BitString × BitString) × ℕ =>
        decide (alloc p.1.2 p.2 = some p.1.1 ∧
          (req p.1.2 p.2).isSome = true)) := by
  have hargs : ComputableIn {charOracle A}
      (fun p : (BitString × BitString) × ℕ =>
        (p.1.2, p.2)) :=
    ((Computable.snd.comp Computable.fst).pair
      Computable.snd).computableIn
  have heq : Computable
      (fun p : Option BitString × Option BitString =>
        decide (p.1 = p.2)) :=
    (PrimrecPred.decide
      (PrimrecRel.comp Primrec.eq Primrec.fst Primrec.snd)).to_comp
  have hcode : ComputableIn {charOracle A}
      (fun p : (BitString × BitString) × ℕ =>
        some p.1.1) :=
    (Primrec.option_some.comp
      (Primrec.fst.comp Primrec.fst)).computableIn
  have hmatch : ComputableIn {charOracle A}
      (fun p : (BitString × BitString) × ℕ =>
        decide (alloc p.1.2 p.2 = some p.1.1)) :=
    heq.computableIn.comp
      ((halloc.comp hargs).pair hcode)
  have hpresent : ComputableIn {charOracle A}
      (fun p : (BitString × BitString) × ℕ =>
        (req p.1.2 p.2).isSome) :=
    Primrec.option_isSome.computableIn.comp
      (hreq.comp hargs)
  have hand : Computable
      (fun p : Bool × Bool => p.1 && p.2) :=
    (Computable.cond Computable.fst Computable.snd
      (Computable.const false)).of_eq
      (fun p => by cases p.1 <;> rfl)
  exact (hand.computableIn.comp
    (hmatch.pair hpresent)).of_eq fun p => by
      simp only [Bool.decide_and, Bool.decide_eq_true]

/-- Reading a requested output at a supplied search index is
partial recursive relative to the oracle. This is the output
operation for conditional prefix coding in Lutz–Lutz (2018). -/
private theorem conditionalCodeOutput_partrecIn
    (A : Set ℕ)
    (req : BitString → ℕ → Option (BitString × ℕ))
    (hreq : ComputableIn {charOracle A}
      (fun p : BitString × ℕ => req p.1 p.2)) :
    PartrecIn₂ {charOracle A}
      (fun (p : BitString × BitString) (n : ℕ) =>
        Part.ofOption ((req p.2 n).map Prod.fst)) := by
  have hargs : ComputableIn {charOracle A}
      (fun p : (BitString × BitString) × ℕ =>
        (p.1.2, p.2)) :=
    ((Computable.snd.comp Computable.fst).pair
      Computable.snd).computableIn
  have hmap : Computable
      (fun o : Option (BitString × ℕ) =>
        o.map Prod.fst) :=
    Computable.option_map Computable.id
      (Computable.fst.comp Computable.snd).to₂
  have houtput : ComputableIn {charOracle A}
      (fun p : (BitString × BitString) × ℕ =>
        (req p.1.2 p.2).map Prod.fst) :=
    hmap.computableIn.comp (hreq.comp hargs)
  have hdecode : PartrecIn {charOracle A}
      (fun o : Option BitString => Part.ofOption o) :=
    (Computable.ofOption Computable.id).partrecIn
  exact (hdecode.comp houtput).to₂

/-- The conditional Kraft decoder searches the actual input context
for the first code allocation matching its program, and returns the
corresponding requested output. See Lutz–Lutz (2018),
conditional prefix coding. -/
private def conditionalCodeMachine
    (req : BitString → ℕ → Option (BitString × ℕ))
    (alloc : BitString → ℕ → Option BitString) : Map :=
  fun p =>
    (Nat.rfind fun n => Part.some
      (decide (alloc p.2 n = some p.1 ∧
        (req p.2 n).isSome = true))).bind
    fun n => Part.ofOption ((req p.2 n).map Prod.fst)

/-- A uniformly oracle-computable request stream and its allocation
induce one relative conditional prefix machine, with all conditions
handled by the same partial map. See Lutz–Lutz (2018),
conditional Kraft–Chaitin coding. -/
theorem conditionalCodeMachine_spec
    (A : Set ℕ)
    (req : BitString → ℕ → Option (BitString × ℕ))
    (alloc : BitString → ℕ → Option BitString)
    (hreq : ComputableIn {charOracle A}
      (fun p : BitString × ℕ => req p.1 p.2))
    (halloc : ComputableIn {charOracle A}
      (fun p : BitString × ℕ => alloc p.1 p.2))
    (hprefix : ∀ ctx n m cn cm,
      alloc ctx n = some cn →
      alloc ctx m = some cm →
      n ≠ m → ¬ List.IsPrefix cn cm) :
    IsDecompressorIn (charOracle A)
      (conditionalCodeMachine req alloc) ∧
    IsPrefixMachine (conditionalCodeMachine req alloc) ∧
    ∀ ctx n out l c,
      req ctx n = some (out, l) →
      alloc ctx n = some c →
      conditionalCodeMachine req alloc (c, ctx) =
        Part.some out := by
  have hpred : PartrecIn₂ {charOracle A}
      (fun (p : BitString × BitString) (n : ℕ) =>
        Part.some (decide (alloc p.2 n = some p.1 ∧
          (req p.2 n).isSome = true))) :=
    (conditionalCodeTest_computableIn
      A req alloc hreq halloc).partrecIn.to₂
  have hsearch : PartrecIn {charOracle A}
      (fun p : BitString × BitString =>
        Nat.rfind fun n => Part.some
          (decide (alloc p.2 n = some p.1 ∧
            (req p.2 n).isSome = true))) :=
    PartrecIn.rfind hpred
  have hout := conditionalCodeOutput_partrecIn A req hreq
  have hpart : PartrecIn {charOracle A}
      (conditionalCodeMachine req alloc) := by
    change PartrecIn {charOracle A}
      (fun p : BitString × BitString =>
        (Nat.rfind fun n => Part.some
          (decide (alloc p.2 n = some p.1 ∧
            (req p.2 n).isSome = true))).bind
        fun n => Part.ofOption
          ((req p.2 n).map Prod.fst))
    exact PartrecIn.bind hsearch hout
  refine ⟨(isDecompressorIn_iff_partrecIn
    (charOracle A) _).mpr hpart, ?_, ?_⟩
  · intro ctx p hp q hq hpq
    change (conditionalCodeMachine req alloc (p, ctx)).Dom at hp
    change (conditionalCodeMachine req alloc (q, ctx)).Dom at hq
    obtain ⟨xp, hxp⟩ := Part.dom_iff_mem.mp hp
    obtain ⟨np, hnp, _⟩ := Part.mem_bind_iff.mp hxp
    obtain ⟨xq, hxq⟩ := Part.dom_iff_mem.mp hq
    obtain ⟨nq, hnq, _⟩ := Part.mem_bind_iff.mp hxq
    have hpalloc :
        alloc ctx np = some p :=
      (of_decide_eq_true
        (Part.mem_some_iff.mp (Nat.rfind_spec hnp)).symm).1
    have hqalloc :
        alloc ctx nq = some q :=
      (of_decide_eq_true
        (Part.mem_some_iff.mp (Nat.rfind_spec hnq)).symm).1
    by_contra hneq
    have hstages : np ≠ nq := by
      intro heq
      subst nq
      exact hneq (Option.some.inj
        (hpalloc.symm.trans hqalloc))
    exact hprefix ctx np nq p q
      hpalloc hqalloc hstages hpq
  · intro ctx n out l c hreqn hallocn
    have hn : n ∈ Nat.rfind
        (show ℕ →. Bool from fun j => Part.some
          (decide (alloc ctx j = some c ∧
            (req ctx j).isSome = true))) := by
      rw [Nat.mem_rfind]
      refine ⟨?_, fun {j} hj => ?_⟩
      · simp only [Part.mem_some_iff,
          eq_comm (a := true), decide_eq_true_eq]
        exact ⟨hallocn, by rw [hreqn]; rfl⟩
      · simp only [Part.mem_some_iff,
          eq_comm (a := false),
          decide_eq_false_iff_not, not_and]
        intro hjalloc
        exact absurd (List.prefix_refl c)
          (hprefix ctx n j c c
            hallocn hjalloc (Nat.ne_of_lt hj).symm)
    have hfind : Nat.rfind
        (show ℕ →. Bool from fun j => Part.some
          (decide (alloc ctx j = some c ∧
            (req ctx j).isSome = true))) =
        Part.some n := by
      exact Part.eq_some_iff.mpr hn
    change
      (Nat.rfind (fun j => Part.some
        (decide (alloc ctx j = some c ∧
          (req ctx j).isSome = true)))).bind
        (fun j => Part.ofOption ((req ctx j).map Prod.fst)) =
        Part.some out
    rw [hfind]
    simp [hreqn]

/-- A lower semicomputable conditional subprobability relative to an
oracle admits a single relative prefix machine satisfying the
Kraft–Chaitin coding inequality in every condition.
See the conditional coding argument in Lutz–Lutz (2018). -/
theorem conditionalKraftChaitin_realization
    (A : Set ℕ)
    {m : BitString → BitString → ℝ≥0∞}
    (hm : IsLSCIn A m)
    (hmass : ∀ ctx : BitString,
      (∑' out : BitString, m out ctx) ≤ 1) :
    ∃ M : Map,
      IsDecompressorIn (charOracle A) M ∧
      IsPrefixMachine M ∧
      ∃ c : ℕ, ∀ out ctx : BitString,
        (2 : ℝ≥0∞)⁻¹ ^ c * m out ctx ≤
        complexityWeight (KP M out ctx) := by
  obtain ⟨approx, hmono, hsup, hcomp, hkraft, hgeo⟩ :=
    IsLSCIn.geometric_request_bounds A hm hmass
  let req : BitString → ℕ → Option (BitString × ℕ) :=
    geomReq approx
  have hreq : ComputableIn {charOracle A}
      (fun p : BitString × ℕ => req p.1 p.2) :=
    geomReq_computableIn A approx hcomp
  let alloc : BitString → ℕ → Option BitString :=
    fun ctx => KraftChaitin.allocFun (req ctx)
  have halloc : ComputableIn {charOracle A}
      (fun p : BitString × ℕ => alloc p.1 p.2) :=
    allocFun_computableIn_uniform A req hreq
  have hmatch : ∀ ctx n out l,
      req ctx n = some (out, l) →
      ∃ c : BitString,
        alloc ctx n = some c ∧ c.length = l := by
    intro ctx n out l h
    exact conditionalKraft_allocation_length
      req hkraft ctx n out l h
  have hprefix : ∀ ctx n j cn cj,
      alloc ctx n = some cn →
      alloc ctx j = some cj →
      n ≠ j → ¬ List.IsPrefix cn cj := by
    intro ctx n j cn cj hn hj hnj
    exact conditionalKraft_allocation_prefixFree
      req ctx n j cn cj hn hj hnj
  obtain ⟨hMrec, hMprefix, hMmatch⟩ :=
    conditionalCodeMachine_spec A req alloc
      hreq halloc hprefix
  obtain ⟨c, hc⟩ :=
    realization_bound_of_machine
      m req alloc (conditionalCodeMachine req alloc)
      2 hmatch hMmatch hgeo
  exact ⟨conditionalCodeMachine req alloc,
    hMrec, hMprefix, c, hc⟩

/-- The optimal relative conditional prefix machine dominates every
oracle-lower-semicomputable conditional subprobability by a
uniform multiplicative constant.
See Lutz–Lutz (2018), conditional prefix coding. -/
theorem oracle_conditional_coding
    (A : Set ℕ)
    {m : BitString → BitString → ℝ≥0∞}
    (hm : IsLSCIn A m)
    (hmass : ∀ ctx : BitString,
      (∑' out : BitString, m out ctx) ≤ 1) :
    ∃ c : ℕ, ∀ out ctx : BitString,
      (2 : ℝ≥0∞)⁻¹ ^ c * m out ctx ≤
      complexityWeight (oraclePrefixComplexity A out ctx) := by
  obtain ⟨M, hM, hprefix, c, hc⟩ :=
    conditionalKraftChaitin_realization A hm hmass
  obtain ⟨k, hk⟩ :=
    (exists_optimalOraclePrefix_spec A).2.2
      M hM hprefix
  refine ⟨c + k, ?_⟩
  intro out ctx
  change (2 : ℝ≥0∞)⁻¹ ^ (c + k) * m out ctx ≤
    complexityWeight (KP (optimalOraclePrefix A) out ctx)
  calc
    (2 : ℝ≥0∞)⁻¹ ^ (c + k) * m out ctx =
        (2 : ℝ≥0∞)⁻¹ ^ k *
          ((2 : ℝ≥0∞)⁻¹ ^ c * m out ctx) := by
      rw [pow_add]
      ac_rfl
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ k *
          complexityWeight (KP M out ctx) :=
      mul_le_mul' le_rfl (hc out ctx)
    _ = complexityWeight (KP M out ctx + (k : ENat)) := by
      rw [complexityWeight_add_nat]
      ac_rfl
    _ ≤ complexityWeight
          (KP (optimalOraclePrefix A) out ctx) :=
      complexityWeight_le_of_le (hk out ctx)

/-- The programs accepted at an oracle stage, for a specified output and condition. -/
private noncomputable def oracleAprioriAcceptedList
    (A : Set ℕ) (e s : ℕ) (out ctx : BitString) : List BitString :=
  (boundedPrograms s).filter (fun p =>
    decide (oracleStage A s e (Encodable.encode (p, ctx)) =
      some (Encodable.encode out)))

/-- The dyadic numerator of the accepted-program mass at one oracle stage. -/
private noncomputable def oracleAprioriApprox
    (A : Set ℕ) (e s : ℕ) (out ctx : BitString) : ℕ :=
  ((oracleAprioriAcceptedList A e s out ctx).map
    (fun p => 2 ^ (s - p.length))).sum

/-- The finite set of programs accepted at one oracle stage. -/
private noncomputable def oracleAprioriAcc
    (A : Set ℕ) (e s : ℕ) (out ctx : BitString) : Finset BitString :=
  (oracleAprioriAcceptedList A e s out ctx).toFinset

/-- No program occurs twice in one accepted-program list. -/
private lemma oracleAprioriAcceptedList_nodup
    (A : Set ℕ) (e s : ℕ) (out ctx : BitString) :
    (oracleAprioriAcceptedList A e s out ctx).Nodup :=
  (boundedPrograms_nodup s).filter _

/-- A program is accepted precisely when it has bounded length and its oracle
stage computes the required output. -/
private lemma mem_oracleAprioriAcc
    {A : Set ℕ} {e s : ℕ} {out ctx p : BitString} :
    p ∈ oracleAprioriAcc A e s out ctx ↔
      p.length ≤ s ∧
        oracleStage A s e (Encodable.encode (p, ctx)) =
          some (Encodable.encode out) := by
  unfold oracleAprioriAcc oracleAprioriAcceptedList
  simp only [List.mem_toFinset, List.mem_filter, mem_boundedPrograms_iff]
  apply and_congr_right
  intro _
  constructor
  · exact of_decide_eq_true
  · exact decide_eq_true

/-- Persistence of an oracle stage makes the accepted-program sets increasing. -/
private lemma oracleAprioriAcc_mono
    (A : Set ℕ) (e s : ℕ) (out ctx : BitString) :
    oracleAprioriAcc A e s out ctx ⊆
      oracleAprioriAcc A e (s + 1) out ctx := by
  intro p hp
  obtain ⟨hlen, hstage⟩ := (mem_oracleAprioriAcc).mp hp
  exact (mem_oracleAprioriAcc).mpr
    ⟨hlen.trans (Nat.le_succ s),
      oracleStage_persistent A e (Encodable.encode (p, ctx))
        (Encodable.encode out) s (s + 1) (Nat.le_succ s) hstage⟩

/-- The dyadic numerator represents the finite sum of the accepted program
weights. -/
private lemma dyadicValue_oracleAprioriApprox
    (A : Set ℕ) (e s : ℕ) (out ctx : BitString) :
    dyadicValue (oracleAprioriApprox A e s out ctx) s =
      ∑ p ∈ oracleAprioriAcc A e s out ctx, progWeight p := by
  convert Finset.sum_congr rfl (fun p hp => ?_) using 1
  any_goals exact fun p =>
    (2 ^ (s - p.length) : ℝ≥0∞) / (2 ^ s : ℝ≥0∞)
  · unfold dyadicValue oracleAprioriApprox oracleAprioriAcc
    rw [List.sum_toFinset]
    · induction (oracleAprioriAcceptedList A e s out ctx) with
      | nil => simp
      | cons _ _ ih =>
          simp_all +decide only [List.map_cons, List.sum_cons, Nat.cast_add,
            Nat.cast_pow, Nat.cast_ofNat, Nat.cast_list_sum, List.map_map,
            div_eq_mul_inv, mul_comm]
          rw [mul_add, mul_comm]
          aesop
    · exact oracleAprioriAcceptedList_nodup A e s out ctx
  · rw [ENNReal.div_eq_inv_mul]
    rw [show (2 ^ s : ℝ≥0∞) =
        2 ^ (s - p.length) * 2 ^ p.length by
      rw [← pow_add, Nat.sub_add_cancel
        (show p.length ≤ s from
          (mem_oracleAprioriAcc.mp hp).1)]]
    norm_num [progWeight]
    rw [ENNReal.mul_inv, mul_comm]
    · rw [← mul_assoc, ENNReal.mul_inv_cancel] <;> norm_num
      exact ENNReal.inv_pow
    · exact Or.inl (by positivity)
    · exact Or.inl (ENNReal.pow_ne_top (by norm_num))

/-- Accepted-program dyadic masses are nondecreasing with the oracle stage. -/
private lemma oracleAprioriApprox_mono
    (A : Set ℕ) (e s : ℕ) (out ctx : BitString) :
    dyadicValue (oracleAprioriApprox A e s out ctx) s ≤
      dyadicValue (oracleAprioriApprox A e (s + 1) out ctx) (s + 1) := by
  rw [dyadicValue_oracleAprioriApprox, dyadicValue_oracleAprioriApprox]
  exact Finset.sum_le_sum_of_subset (oracleAprioriAcc_mono A e s out ctx)

/-- A numerical oracle-stage index represents production by the original
conditional decompressor, uniformly in programs and conditions. -/
private lemma produces_iff_oracleStage
    {A : Set ℕ} {M : Map} (e : ℕ)
    (he : ∀ n v, v ∈ mapToNatFun M n ↔
      ∃ t, oracleStage A t e n = some v)
    (p out ctx : BitString) :
    produces M p ctx out ↔
      ∃ t, oracleStage A t e (Encodable.encode (p, ctx)) =
        some (Encodable.encode out) := by
  rw [← he (Encodable.encode (p, ctx)) (Encodable.encode out)]
  change out ∈ M (p, ctx) ↔
    Encodable.encode out ∈ mapToNatFun M (Encodable.encode (p, ctx))
  have hencoded : mapToNatFun M (Encodable.encode (p, ctx)) =
      (M (p, ctx)).map Encodable.encode := by
    simp only [mapToNatFun, Encodable.encodek, Part.ofOption, Part.bind_some]
  rw [hencoded]
  constructor
  · exact Part.mem_map Encodable.encode
  · intro h
    obtain ⟨w, hw, heq⟩ := (Part.mem_map_iff Encodable.encode).mp h
    have hwout : w = out := Encodable.encode_injective heq
    exact hwout ▸ hw

/-- The supremum of the accepted oracle-stage masses equals the a-priori
measure of the decompressor. -/
private lemma oracleAprioriApprox_iSup
    {A : Set ℕ} {M : Map} (e : ℕ)
    (he : ∀ n v, v ∈ mapToNatFun M n ↔
      ∃ t, oracleStage A t e n = some v)
    (out ctx : BitString) :
    (⨆ s, dyadicValue (oracleAprioriApprox A e s out ctx) s) =
      aprioriMeasure M out ctx := by
  have h_lhs :
      (⨆ s, dyadicValue (oracleAprioriApprox A e s out ctx) s) =
        ⨆ s, ∑ p ∈ oracleAprioriAcc A e s out ctx, progWeight p :=
    iSup_congr fun s => dyadicValue_oracleAprioriApprox A e s out ctx
  refine le_antisymm (h_lhs ▸ ?_) (h_lhs ▸ ?_)
  · refine iSup_le fun s => ?_
    classical
    refine le_trans ?_ (ENNReal.sum_le_tsum
      (f := fun p => if produces M p ctx out then progWeight p else 0)
      (oracleAprioriAcc A e s out ctx))
    refine Finset.sum_le_sum fun p hp => ?_
    rw [ite_eq_left]
    exact (produces_iff_oracleStage e he p out ctx).2
      ⟨s, (mem_oracleAprioriAcc.mp hp).2⟩
  · classical
    refine ENNReal.tsum_eq_iSup_sum.trans_le ?_
    refine iSup_le fun S => ?_
    obtain ⟨k, hk⟩ : ∃ k : ℕ,
        ∀ p ∈ S, produces M p ctx out →
          oracleStage A k e (Encodable.encode (p, ctx)) =
            some (Encodable.encode out) ∧ p.length ≤ k := by
      have h_finite :
          ∀ p ∈ S, produces M p ctx out →
            ∃ k : ℕ,
              oracleStage A k e (Encodable.encode (p, ctx)) =
                some (Encodable.encode out) ∧ p.length ≤ k := by
        intro p hp hproduces
        obtain ⟨k, hk⟩ :=
          (produces_iff_oracleStage e he p out ctx).mp hproduces
        exact ⟨k + p.length,
          oracleStage_persistent A e (Encodable.encode (p, ctx))
            (Encodable.encode out) k (k + p.length) (by omega) hk,
          by omega⟩
      choose! k hk₁ hk₂ using h_finite
      use Finset.sup S k
      exact fun p hp hp' =>
        ⟨oracleStage_persistent A e (Encodable.encode (p, ctx))
          (Encodable.encode out) (k p) (Finset.sup S k)
          (Finset.le_sup (f := k) hp) (hk₁ p hp hp'),
          (hk₂ p hp hp').trans (Finset.le_sup (f := k) hp)⟩
    refine le_trans ?_ (le_iSup _ k)
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset ?_
    intro p hp
    obtain ⟨hpS, hproduces⟩ := Finset.mem_filter.mp hp
    exact (mem_oracleAprioriAcc).mpr
      ⟨(hk p hpS hproduces).2, (hk p hpS hproduces).1⟩

/-- Finite sums of a uniformly oracle-computable natural-valued function over
computably given finite lists are uniformly oracle-computable. -/
private lemma computableIn_list_sum_map
    {α β : Type} [Primcodable α] [Primcodable β] [Inhabited β]
    (A : Set ℕ) {L : α → List β} {f : α → β → ℕ}
    (hL : Computable L)
    (hf : ComputableIn₂ {charOracle A} f) :
    ComputableIn {charOracle A} (fun z => ((L z).map (f z)).sum) := by
  have hidx : Computable (fun q : α × ℕ × ℕ =>
      ((L q.1)[q.2.1]?).getD default) :=
    Computable.option_getD
      (Computable.list_getElem?.comp (hL.comp Computable.fst)
        (Computable.fst.comp Computable.snd))
      (Computable.const default)
  have hterm : ComputableIn {charOracle A}
      (fun q : α × (ℕ × ℕ) =>
        f q.1 (((L q.1)[q.2.1]?).getD default)) :=
    hf.comp ComputableIn.fst hidx.computableIn
  have hadd : Computable (fun q : ℕ × ℕ => q.1 + q.2) :=
    Primrec.nat_add.to_comp
  have hstep : ComputableIn₂ {charOracle A}
      (fun (z : α) (q : ℕ × ℕ) =>
        q.2 + f z (((L z)[q.1]?).getD default)) :=
    (hadd.computableIn.comp
      ((ComputableIn.snd.comp ComputableIn.snd).pair hterm)).to₂
  have hrec : ComputableIn {charOracle A}
      (fun z : α =>
        Nat.rec (motive := fun _ => ℕ) 0
          (fun k ih => ih + f z (((L z)[k]?).getD default))
          (L z).length) :=
    ComputableIn.nat_rec
      (Computable.list_length.comp hL).computableIn
      (ComputableIn.const 0) hstep
  exact hrec.of_eq fun z => natRec_map_sum (L z) (f z)

/-- Oracle-stage acceptance is uniformly decidable from the oracle
and a finite program evaluation (Lutz–Lutz, 2018). -/
private lemma oracleAprioriStageTest_computableIn
    (A : Set ℕ) (e : ℕ) :
    ComputableIn {charOracle A}
      (fun q : (ℕ × BitString × BitString) × BitString =>
        decide (oracleStage A q.1.1 e (Encodable.encode (q.2, q.1.2.2)) =
          some (Encodable.encode q.1.2.1))) := by
  have hprogramContext : Computable
      (fun q : (ℕ × BitString × BitString) × BitString =>
        (q.2, q.1.2.2)) :=
    Computable.snd.pair
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hencodedProgram : Computable
      (fun q : (ℕ × BitString × BitString) × BitString =>
        Encodable.encode (q.2, q.1.2.2)) :=
    Computable.encode.comp hprogramContext
  have hstageArguments : Computable
      (fun q : (ℕ × BitString × BitString) × BitString =>
        (q.1.1, e, Encodable.encode (q.2, q.1.2.2))) :=
    (Computable.fst.comp Computable.fst).pair
      ((Computable.const e).pair hencodedProgram)
  have hstage : ComputableIn {charOracle A}
      (fun q : (ℕ × BitString × BitString) × BitString =>
        oracleStage A q.1.1 e (Encodable.encode (q.2, q.1.2.2))) := by
    have hStep :=
      (oracleStage_computable A).comp hstageArguments.computableIn
    exact hStep
  have houtput : Computable
      (fun q : (ℕ × BitString × BitString) × BitString =>
        (some (Encodable.encode q.1.2.1) : Option ℕ)) :=
    Computable.option_some.comp
      (Computable.encode.comp
        (Computable.fst.comp (Computable.snd.comp Computable.fst)))
  have heq : Computable
      (fun q : Option ℕ × Option ℕ => decide (q.1 = q.2)) :=
    (Primrec.eq.decide.to_comp :
      Computable₂ (fun a b : Option ℕ => decide (a = b)))
  have htest : ComputableIn {charOracle A}
      (fun q : (ℕ × BitString × BitString) × BitString =>
        decide (oracleStage A q.1.1 e (Encodable.encode (q.2, q.1.2.2)) =
          some (Encodable.encode q.1.2.1))) := by
    have hStep :=
      heq.computableIn.comp (hstage.pair houtput.computableIn)
    exact hStep
  exact htest

/-- A stagewise accepted program contributes a computable dyadic
numerator relative to the oracle (Lutz–Lutz, 2018). -/
private lemma oracleAprioriTerm_computableIn
    (A : Set ℕ) (e : ℕ) :
    ComputableIn {charOracle A}
      (fun q : (ℕ × BitString × BitString) × BitString =>
        if oracleStage A q.1.1 e (Encodable.encode (q.2, q.1.2.2)) =
            some (Encodable.encode q.1.2.1)
        then 2 ^ (q.1.1 - q.2.length) else 0) := by
  have htest : ComputableIn {charOracle A}
      (fun q : (ℕ × BitString × BitString) × BitString =>
        decide (oracleStage A q.1.1 e (Encodable.encode (q.2, q.1.2.2)) =
          some (Encodable.encode q.1.2.1))) :=
    oracleAprioriStageTest_computableIn A e
  have hpower : Computable
      (fun q : (ℕ × BitString × BitString) × BitString =>
        2 ^ (q.1.1 - q.2.length)) :=
    primrec_two_pow_aux.to_comp.comp
      ((Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.list_length.comp Primrec.snd)).to_comp)
  have hchoice : Computable
      (fun q : ((ℕ × BitString × BitString) × BitString) × Bool =>
        cond q.2 (2 ^ (q.1.1.1 - q.1.2.length)) (0 : ℕ)) :=
    Computable.cond Computable.snd
      (hpower.comp Computable.fst) (Computable.const 0)
  have hf : ComputableIn {charOracle A}
      (fun q : (ℕ × BitString × BitString) × BitString =>
        if oracleStage A q.1.1 e (Encodable.encode (q.2, q.1.2.2)) =
            some (Encodable.encode q.1.2.1)
        then 2 ^ (q.1.1 - q.2.length) else 0) :=
    (hchoice.computableIn.comp (ComputableIn.id.pair htest)).of_eq
      (fun q => by simp only [Bool.cond_decide, id_eq])
  exact hf

/-- The accepted-program dyadic numerator is computable relative to the
oracle, uniformly in the stage, output, and condition. -/
private lemma oracleAprioriApprox_computableIn
    (A : Set ℕ) (e : ℕ) :
    ComputableIn {charOracle A}
      (fun q : ℕ × BitString × BitString =>
        oracleAprioriApprox A e q.1 q.2.1 q.2.2) := by
  have hL : Computable (fun q : ℕ × BitString × BitString =>
      boundedPrograms q.1) :=
    primrec_boundedPrograms.to_comp.comp Computable.fst
  have hf : ComputableIn {charOracle A}
      (fun q : (ℕ × BitString × BitString) × BitString =>
        if oracleStage A q.1.1 e (Encodable.encode (q.2, q.1.2.2)) =
            some (Encodable.encode q.1.2.1)
        then 2 ^ (q.1.1 - q.2.length) else 0) :=
    oracleAprioriTerm_computableIn A e
  refine (computableIn_list_sum_map A hL hf.to₂).of_eq ?_
  rintro ⟨s, ⟨out, ctx⟩⟩
  unfold oracleAprioriApprox oracleAprioriAcceptedList
  let P : BitString → Prop := fun p =>
    oracleStage A s e (Encodable.encode (p, ctx)) =
      some (Encodable.encode out)
  let f : BitString → ℕ := fun p => 2 ^ (s - p.length)
  change (((boundedPrograms s).map (fun p => if P p then f p else 0)).sum) =
    (((boundedPrograms s).filter (fun p => decide (P p))).map f).sum
  induction boundedPrograms s with
  | nil => rfl
  | cons head tail ih =>
      by_cases h : P head
      · simp [h, ih]
      · simp [h, ih]

/-- A relative conditional prefix decompressor has an oracle-lower-
semicomputable a-priori semimeasure. This is the effective mass step in
conditional coding for the point chain rule of Lutz–Lutz (2018). -/
theorem aprioriMeasure_isLSCIn
    (A : Set ℕ) (M : Map)
    (hrec : IsDecompressorIn (charOracle A) M)
    (_hprefix : IsPrefixMachine M) :
    IsLSCIn A (fun out ctx => aprioriMeasure M out ctx) := by
  have hf : PartrecIn {charOracle A} (mapToNatFun M) := hrec
  obtain ⟨e, he⟩ := oracleStage_universal A (mapToNatFun M) hf
  refine ⟨oracleAprioriApprox A e, ?_, ?_, ?_⟩
  · intro s out ctx
    exact oracleAprioriApprox_mono A e s out ctx
  · intro out ctx
    exact oracleAprioriApprox_iSup e he out ctx
  · exact oracleAprioriApprox_computableIn A e

/-- For every oracle, the pair-output marginal of the optimal oracle prefix
machine is bounded by a constant multiple of the complexity weight of
the first component, in every condition. This is the relative
pair-marginal coding estimate used in the Lutz–Lutz (2018) point
chain rule. -/
theorem oracle_apriori_pair_marginal_bound (A : Set ℕ) :
    ∃ d : ℕ, ∀ v z : BitString,
      (∑' u : BitString,
        aprioriMeasure (optimalOraclePrefix A) (pairCode v u) z) ≤
      (2 : ℝ≥0∞) ^ d *
        (2 : ℝ≥0∞)⁻¹ ^ oraclePrefixComplexityNat A v z := by
  let U := optimalOraclePrefix A
  have hU := exists_optimalOraclePrefix_spec A
  have hUrec : PartrecIn {charOracle A} U :=
    (isDecompressorIn_iff_partrecIn (charOracle A) U).mp hU.1
  have hprojrec : IsDecompressorIn (charOracle A) (projMap U) := by
    apply (isDecompressorIn_iff_partrecIn (charOracle A) (projMap U)).mpr
    have hdecode : Computable₂
        (fun (_ : BitString × BitString) (w : BitString) => decodeFirst w) :=
      (decodeFirst_computable.comp Computable.snd).to₂
    exact hUrec.map hdecode.computableIn₂
  have hprojprefix : IsPrefixMachine (projMap U) := by
    intro ctx
    rw [domainAt_projMap]
    exact hU.2.1 ctx
  have hlsc : IsLSCIn A (fun v z => aprioriMeasure (projMap U) v z) :=
    aprioriMeasure_isLSCIn A (projMap U) hprojrec hprojprefix
  have hmass : ∀ z : BitString,
      (∑' v : BitString, aprioriMeasure (projMap U) v z) ≤ 1 :=
    fun z => tsum_aprioriMeasure_le_one (projMap U) z hprojprefix
  obtain ⟨d, hd⟩ := oracle_conditional_coding A hlsc hmass
  refine ⟨d, ?_⟩
  intro v z
  have hscaled :
      (2 : ℝ≥0∞)⁻¹ ^ d * pairMarginal U v z ≤
        (2 : ℝ≥0∞)⁻¹ ^ oraclePrefixComplexityNat A v z := by
    calc
      (2 : ℝ≥0∞)⁻¹ ^ d * pairMarginal U v z ≤
          (2 : ℝ≥0∞)⁻¹ ^ d * aprioriMeasure (projMap U) v z :=
        mul_le_mul' le_rfl (pairMarginal_le_aprioriMeasure_projMap U v z)
      _ ≤ complexityWeight (oraclePrefixComplexity A v z) := hd v z
      _ = (2 : ℝ≥0∞)⁻¹ ^ oraclePrefixComplexityNat A v z := by
        rw [← oraclePrefixComplexity_coe A v z, complexityWeight_coe]
  have hcancel :
      (2 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞)⁻¹ ^ d = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
      one_pow]
  change pairMarginal U v z ≤
    (2 : ℝ≥0∞) ^ d *
      (2 : ℝ≥0∞)⁻¹ ^ oraclePrefixComplexityNat A v z
  calc
    pairMarginal U v z =
        (2 : ℝ≥0∞) ^ d *
          ((2 : ℝ≥0∞)⁻¹ ^ d * pairMarginal U v z) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ (2 : ℝ≥0∞) ^ d *
        (2 : ℝ≥0∞)⁻¹ ^ oraclePrefixComplexityNat A v z :=
      mul_le_mul' le_rfl hscaled

end Kolmogorov.PointToSet
