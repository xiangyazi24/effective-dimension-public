/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.Oracle.Universal.Enumeration
import KolmogorovMathlib.Oracle.KraftChaitin
import KolmogorovMathlib.Prefix.TwoStage
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniform relative selection and finite Kraft request streams

A total uniformly relatively enumerable relation admits a
relative-computable choice function by first-hit enumeration.
A family of finite lists gives a countable optional request stream,
with multiplicities and Kraft mass preserved under pairing.

Stull (2019), Theorem 5; Lutz, Lutz and Mayordomo (2023),
Theorem 4.1; Lutz and Mayordomo (2008), Theorem 4.6.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal BigOperators

noncomputable section

/-- A uniformly A-enumerable relation with nonempty fibers has
an A-computable choice function.
Stull (2019), Theorem 5; Lutz–Lutz–Mayordomo (2023), Theorem 4.1. -/
theorem relative_uniform_selection
    {α : Type*} [Primcodable α] (A : Set ℕ)
    (P : ℕ → α → Prop)
    (hP : IsREIn A (fun u : ℕ × α => P u.1 u.2))
    (hex : ∀ M : ℕ, ∃ a : α, P M a) :
    ∃ f : ℕ → α,
      ComputableIn {charOracle A} f ∧ ∀ M, P M (f M) := by
  classical
  obtain ⟨e, he, henum⟩ :=
    (relative_enumeration A
      (fun u : ℕ × α => P u.1 u.2)).mp hP
  let select : ℕ × (ℕ × α) → Option α :=
    fun u => if u.2.1 = u.1 then some u.2.2 else none
  have hselect : Computable select := by
    have htest : Computable
        (fun u : ℕ × (ℕ × α) => decide (u.2.1 = u.1)) := by
      have hleft : Computable
          (fun u : ℕ × (ℕ × α) => u.2.1) :=
        Computable.fst.comp Computable.snd
      have hright : Computable
          (fun u : ℕ × (ℕ × α) => u.1) :=
        Computable.fst
      have h := (PrimrecRel.decide Primrec.eq).to_comp.comp hleft hright
      exact h
    have hyes : Computable
        (fun u : ℕ × (ℕ × α) => some u.2.2) :=
      Computable.option_some.comp (Computable.snd.comp Computable.snd)
    have hno : Computable
        (fun _ : ℕ × (ℕ × α) => (none : Option α)) :=
      Computable.const none
    refine (Computable.cond htest hyes hno).of_eq ?_
    intro u
    by_cases hu : u.2.1 = u.1 <;> simp [select, hu]
  let hit : ℕ → ℕ → Option α :=
    fun M t => (e t).bind fun p => select (M, p)
  have hhit : ComputableIn₂ {charOracle A} hit := by
    have hbind : Computable
        (fun u : ℕ × Option (ℕ × α) =>
          u.2.bind fun p => select (u.1, p)) :=
      Computable.option_bind Computable.snd
        (hselect.comp
          ((Computable.fst.comp Computable.fst).pair Computable.snd))
    have harg : ComputableIn {charOracle A}
        (fun u : ℕ × ℕ => (u.1, e u.2)) :=
      ComputableIn.pair ComputableIn.fst (he.comp ComputableIn.snd)
    exact ComputableIn₂.mk (hbind.computableIn.comp harg)
  have htotal (M : ℕ) :
      (Nat.rfindOpt (hit M)).Dom := by
    rw [Nat.rfindOpt_dom]
    obtain ⟨a, ha⟩ := hex M
    obtain ⟨t, ht⟩ := (henum (M, a)).mp ha
    exact ⟨t, a, by simp [hit, select, ht]⟩
  let f : ℕ → α :=
    fun M => (Nat.rfindOpt (hit M)).get (htotal M)
  have hf : ComputableIn {charOracle A} f :=
    PartrecIn.of_eq_tot (relative_closure_rfindOpt A hit hhit)
      (fun M => Part.get_mem (htotal M))
  refine ⟨f, hf, ?_⟩
  intro M
  obtain ⟨t, ht⟩ :=
    Nat.rfindOpt_spec (Part.get_mem (htotal M))
  have hvalue : hit M t = some (f M) := ht
  have heq : ∃ a : α, e t = some (M, a) ∧ a = f M := by
    cases he' : e t with
    | none =>
        simp [hit, he'] at hvalue
    | some p =>
        rcases p with ⟨m, a⟩
        by_cases hmeq : m = M
        · subst m
          simp [hit, select, he'] at hvalue
          exact ⟨a, rfl, hvalue⟩
        · simp [hit, select, he', hmeq] at hvalue
  obtain ⟨a, ha, hfa⟩ := heq
  rw [← hfa]
  exact (henum (M, a)).mpr ⟨t, ha⟩

/-- Boolean tests decidable in the oracle give a uniform
oracle-computable selection when every fiber is inhabited.
Stull (2019), Theorem 5, finite search. -/
theorem relative_uniform_selection_decidable
    {α : Type*} [Primcodable α]
    (A : Set ℕ) (P : ℕ → α → Prop)
    (Q : ℕ → α → Bool)
    (hQ : ComputableIn {charOracle A}
      (fun u : ℕ × α => Q u.1 u.2))
    (hPQ : ∀ M a, P M a ↔ Q M a = true)
    (hex : ∀ M, ∃ a, P M a) :
    ∃ f : ℕ → α,
      ComputableIn {charOracle A} f ∧ ∀ M, P M (f M) := by
  have hQRE : IsREIn A
      (fun u : ℕ × α => Q u.1 u.2 = true) := by
    apply isREIn_of_computableIn_decide
    exact hQ.of_eq (fun u => by
      cases h : Q u.1 u.2 <;> simp)
  have hPRE : IsREIn A
      (fun u : ℕ × α => P u.1 u.2) := by
    obtain ⟨g, hg, hdom⟩ := hQRE
    exact ⟨g, hg, fun u => (hPQ u.1 u.2).trans (hdom u)⟩
  exact relative_uniform_selection A P hPRE hex

/-- An unambiguous self-delimiting payload for one request's
level and finite object.
Lutz–Lutz–Mayordomo (2023), Theorem 4.1, Kraft coding. -/
def relativeRequestPayload
    {β : Type*} [Primcodable β] (M : ℕ) (b : β) : BitString :=
  natCode (Nat.pair M (Encodable.encode b))

/-- Optional Kraft requests indexed by paired natural numbers;
list positions beyond the list's length produce no request.
Lutz–Lutz–Mayordomo (2023), Theorem 4.1, request enumeration. -/
def relativeFlattenedRequests
    {β : Type*} [Primcodable β]
    (g : ℕ → List β) (len : ℕ → β → ℕ)
    (t : ℕ) : Option (BitString × ℕ) :=
  let p := Nat.unpair t
  ((g p.1)[p.2]?).map fun b =>
    (relativeRequestPayload p.1 b, len p.1 b)

/-- Every occurrence in every finite list is represented in
the paired request stream at its specified length.
Lutz–Lutz–Mayordomo (2023), Theorem 4.1. -/
theorem relativeFlattenedRequests_attains
    {β : Type*} [Primcodable β]
    (g : ℕ → List β) (len : ℕ → β → ℕ)
    (M : ℕ) (b : β) (hb : b ∈ g M) :
    ∃ t : ℕ, relativeFlattenedRequests g len t =
      some (relativeRequestPayload M b, len M b) := by
  obtain ⟨j, hj⟩ := (List.mem_iff_getElem?).mp hb
  refine ⟨Nat.pair M j, ?_⟩
  simp [relativeFlattenedRequests, Nat.unpair_pair, hj]

/-- Flattening a uniformly A-computable finite-list family
preserves computation relative to the same oracle.
Lutz–Lutz–Mayordomo (2023), Theorem 4.1. -/
theorem relativeFlattenedRequests_computableIn
    {β : Type*} [Primcodable β]
    (A : Set ℕ) (g : ℕ → List β) (len : ℕ → β → ℕ)
    (hg : ComputableIn {charOracle A} g)
    (hlen : Computable (fun p : ℕ × β => len p.1 p.2)) :
    ComputableIn {charOracle A}
      (relativeFlattenedRequests g len) := by
  have hget : Computable (fun p : List β × ℕ => p.1[p.2]?) :=
    Primrec.list_getElem?.to_comp
  have hlevel : Computable (fun p : ℕ × β => p.1) :=
    Computable.fst
  have hencoded : Computable
      (fun p : ℕ × β => Encodable.encode p.2) :=
    Computable.encode.comp Computable.snd
  have hp := hlevel.pair hencoded
  have hpair : Computable
      (fun p : ℕ × ℕ => Nat.pair p.1 p.2) :=
    (Primrec₂.natPair.to_comp : Computable₂ Nat.pair)
  have hcode := natCode_computable.comp (hpair.comp hp)
  have hrecord := hcode.pair hlen
  have hrecord₂ : Computable₂
      (fun (p : (ℕ × ℕ) × Option β) (b : β) =>
        (relativeRequestPayload p.1.1 b, len p.1.1 b)) := by
    have hfirst : Computable
        (fun u : ((ℕ × ℕ) × Option β) × β => u.1.1.1) :=
      Computable.fst.comp (Computable.fst.comp Computable.fst)
    have hsecond : Computable
        (fun u : ((ℕ × ℕ) × Option β) × β => u.2) :=
      Computable.snd
    have hargs := hfirst.pair hsecond
    have h := (hrecord.comp hargs).to₂
    exact h
  have hsome : Computable
      (fun p : (ℕ × ℕ) × Option β => p.2) :=
    Computable.snd
  have hmap := Computable.option_map hsome hrecord₂
  have hlevelIndex : ComputableIn {charOracle A}
      (fun p : ℕ × ℕ => p.1) :=
    ComputableIn.fst
  have hlistIndex : ComputableIn {charOracle A}
      (fun p : ℕ × ℕ => p.2) :=
    ComputableIn.snd
  have harg := (hg.comp hlevelIndex).pair hlistIndex
  have hgetIn := hget.computableIn.comp harg
  have hidentity : ComputableIn {charOracle A}
      (fun p : ℕ × ℕ => p) :=
    ComputableIn.id
  have hrequest := hmap.computableIn.comp (hidentity.pair hgetIn)
  have hunpair : Computable (fun t : ℕ => Nat.unpair t) :=
    Computable.unpair
  have h := hrequest.comp hunpair.computableIn
  exact h.of_eq (fun _ => rfl)

private theorem relativeListWeight_tsum
    {β : Type*} (xs : List β) (w : β → ℝ≥0∞) :
    (∑' j : ℕ, (xs[j]?).elim 0 w) = (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
      have hsplit :
          (∑' j : ℕ, ((b :: xs)[j]?).elim 0 w) =
          (∑ j ∈ Finset.range 1, ((b :: xs)[j]?).elim 0 w) +
            ∑' k : ℕ, ((b :: xs)[k + 1]?).elim 0 w :=
        (Summable.sum_add_tsum_nat_add'
          (k := 1) ENNReal.summable).symm
      calc
        (∑' j : ℕ, ((b :: xs)[j]?).elim 0 w) =
            (∑ j ∈ Finset.range 1, ((b :: xs)[j]?).elim 0 w) +
              ∑' k : ℕ, ((b :: xs)[k + 1]?).elim 0 w := hsplit
        _ = w b + ∑' k : ℕ, (xs[k]?).elim 0 w := by simp
        _ = ((b :: xs).map w).sum := by simp [ih]

/-- Flattened Kraft mass equals the double sum over list
occurrences, even when a list repeats an object.
Lutz–Lutz–Mayordomo (2023), Theorem 4.1, mass estimate. -/
theorem relativeFlattenedRequests_mass
    {β : Type*} [Primcodable β]
    (g : ℕ → List β) (len : ℕ → β → ℕ) :
    oracleRequestMass (relativeFlattenedRequests g len) =
      ∑' M : ℕ,
        ((g M).map fun b => (2 : ℝ≥0∞)⁻¹ ^ len M b).sum := by
  let weight : ℕ × ℕ → ℝ≥0∞ := fun p =>
    ((g p.1)[p.2]?).elim 0
      (fun b => (2 : ℝ≥0∞)⁻¹ ^ len p.1 b)
  have hstage (t : ℕ) :
      ((relativeFlattenedRequests g len t).elim 0
        (fun pr => (2 : ℝ≥0∞)⁻¹ ^ pr.2)) =
        weight (Nat.unpair t) := by
    simp only [relativeFlattenedRequests, weight]
    cases h : (g (Nat.unpair t).1)[(Nat.unpair t).2]? <;> simp
  calc
    oracleRequestMass (relativeFlattenedRequests g len) =
        ∑' t : ℕ, weight (Nat.unpair t) := by
      unfold oracleRequestMass
      exact tsum_congr hstage
    _ = ∑' p : ℕ × ℕ, weight p :=
      Nat.pairEquiv.symm.tsum_eq weight
    _ = ∑' M : ℕ, ∑' j : ℕ, weight (M, j) :=
      ENNReal.tsum_prod'
    _ = ∑' M : ℕ,
        ((g M).map fun b => (2 : ℝ≥0∞)⁻¹ ^ len M b).sum := by
      apply tsum_congr
      intro M
      exact relativeListWeight_tsum (g M)
        (fun b => (2 : ℝ≥0∞)⁻¹ ^ len M b)

/-- A double Kraft budget over finite lists bounds the Kraft
mass of the corresponding optional request stream.
Lutz–Lutz–Mayordomo (2023), Theorem 4.1. -/
theorem relativeFlattenedRequests_mass_le_one
    {β : Type*} [Primcodable β]
    (g : ℕ → List β) (len : ℕ → β → ℕ)
    (hbudget : (∑' M : ℕ,
      ((g M).map fun b => (2 : ℝ≥0∞)⁻¹ ^ len M b).sum) ≤ 1) :
    oracleRequestMass (relativeFlattenedRequests g len) ≤ 1 := by
  rw [relativeFlattenedRequests_mass g len]
  exact hbudget

/-- Relative Kraft–Chaitin coding supplies a single additive
complexity constant for all levels and finite-list entries.
Lutz–Lutz–Mayordomo (2023), Theorem 4.1, coding argument. -/
theorem relativeFlattenedRequests_coding
    {β : Type*} [Primcodable β]
    (A : Set ℕ) (g : ℕ → List β) (len : ℕ → β → ℕ)
    (hg : ComputableIn {charOracle A} g)
    (hlen : Computable (fun p : ℕ × β => len p.1 p.2))
    (hbudget : (∑' M : ℕ,
      ((g M).map fun b => (2 : ℝ≥0∞)⁻¹ ^ len M b).sum) ≤ 1) :
    ∃ c : ℕ, ∀ M : ℕ, ∀ b ∈ g M,
      oracleComplexity A (relativeRequestPayload M b) ≤ len M b + c := by
  have hr : ComputableIn {charOracle A}
      (relativeFlattenedRequests g len) :=
    relativeFlattenedRequests_computableIn A g len hg hlen
  have hm :
      oracleRequestMass (relativeFlattenedRequests g len) ≤ 1 :=
    relativeFlattenedRequests_mass_le_one g len hbudget
  obtain ⟨c, hc⟩ :=
    oracle_kraftChaitin_bound A (relativeFlattenedRequests g len) hr hm
  refine ⟨c, ?_⟩
  intro M b hb
  obtain ⟨t, ht⟩ :=
    relativeFlattenedRequests_attains g len M b hb
  exact hc t (relativeRequestPayload M b) (len M b) ht

/-- Rounding the nonnegative rational exponent p·r/q down
produces a dyadic upper bound for its real exponential cost.
Lutz–Lutz–Mayordomo (2023), Theorem 4.1, rational weights. -/
theorem rationalExponent_dyadic_upper
    (p q r : ℕ) (hq : 0 < q) :
    (2 : ℝ) ^ (-((p * r / q : ℕ) : ℝ)) ≥
      (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ) * (r : ℝ))) := by
  have hqreal : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast hq
  have hnat : (p * r / q) * q ≤ p * r :=
    Nat.div_mul_le_self (p * r) q
  have hmul : ((p * r / q : ℕ) : ℝ) * (q : ℝ) ≤
      (p : ℝ) * (r : ℝ) := by
    exact_mod_cast hnat
  have hdiv : ((p * r / q : ℕ) : ℝ) ≤
      (p : ℝ) / (q : ℝ) * (r : ℝ) := by
    have h := (le_div_iff₀ hqreal).mpr hmul
    calc
      ((p * r / q : ℕ) : ℝ) ≤
          (p : ℝ) * (r : ℝ) / (q : ℝ) := h
      _ = (p : ℝ) / (q : ℝ) * (r : ℝ) := by ring
  exact Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1 : ℝ) ≤ 2) (neg_le_neg hdiv)

/-- A finite dyadic Kraft-budget test is decidable by rational
arithmetic, hence by integer numerator and denominator operations.
Lutz–Lutz–Mayordomo (2023), Theorem 4.1. -/
def RationalDyadicBudget (lengths : List ℕ) (budget : ℕ) : Prop :=
  (lengths.map fun l => ((2 : ℚ)⁻¹) ^ l).sum ≤
    ((2 : ℚ)⁻¹) ^ budget

/-- Finite dyadic weights admit an exact computable rational
comparison with a dyadic Kraft budget.
Lutz–Lutz–Mayordomo (2023), Theorem 4.1. -/
instance rationalDyadicBudget_decidable
    (lengths : List ℕ) (budget : ℕ) :
    Decidable (RationalDyadicBudget lengths budget) := by
  unfold RationalDyadicBudget
  infer_instance

end

end Kolmogorov.PointToSet
