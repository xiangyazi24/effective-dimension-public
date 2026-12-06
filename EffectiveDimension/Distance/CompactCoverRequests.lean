/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CompactPointToSet
import EffectiveDimension.Distance.CompactPointToSetTheorem
import EffectiveDimension.Oracle.UniformSelection
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Rat.Cast.Lemmas

/-!
# Oracle requests for effectively compact sets

Finite rational ideal covers are selected using the positive
cover enumeration and exact rational budget tests. At level M,
the actual request lengths have total weight at most 2^(-(M+1)).
Their union has Kraft mass at most one. Rounding a rational
exponent upward gives additive overhead one and preserves the
exponent itself.

Reference: D. M. Stull, "Pinned distance sets using effective
dimension", Theorem 5.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped ENNReal BigOperators Computability

noncomputable section

private theorem compactList_encode_eq_encode_map
    {α : Type*} [Encodable α] (L : List α) :
    Encodable.encode L =
      Encodable.encode (L.map Encodable.encode) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      change _ =
        Nat.succ
          (Nat.pair (Encodable.encode a)
            (Encodable.encode (L.map Encodable.encode)))
      rw [← ih]
      rfl

private theorem compactFinArrow_encode
    {β : Type*} [Encodable β] (n : ℕ) (f : Fin n → β) :
    @Encodable.encode (Fin n → β) Encodable.finArrow f =
      Encodable.encode (List.ofFn f) := by
  have h :=
    @Encodable.encode_ofEquiv _ _ _
      (Equiv.vectorEquivFin β n).symm f
  refine h.trans ?_
  change
    Encodable.encode
        ((Equiv.vectorEquivFin β n).symm f).val =
      _
  exact congrArg _ (List.Vector.toList_ofFn f)

private theorem compactFinPi_encode
    {β : Type*} [Encodable β] (n : ℕ) (f : Fin n → β) :
    @Encodable.encode (Fin n → β)
        (Encodable.finPi n (fun _ => β)) f =
      Encodable.encode
        (List.ofFn fun i => (⟨i, f i⟩ : Σ _ : Fin n, β)) := by
  have h :=
    @Encodable.encode_ofEquiv _ _
      (@Subtype.encodable _ _ Encodable.finArrow _)
      (Equiv.piEquivSubtypeSigma (Fin n) (fun _ => β)) f
  refine h.trans ?_
  refine
    (@Encodable.Subtype.encode_eq _ _
      Encodable.finArrow _ _).trans ?_
  exact compactFinArrow_encode _ _

private theorem compactRationalVector_encode
    (n : ℕ) (v : Fin n → ℚ) :
    Encodable.encode v =
      Encodable.encode
        (List.ofFn fun i : Fin n =>
          Nat.pair (i : ℕ) (Encodable.encode (v i))) := by
  rw [compactFinPi_encode n v,
    compactList_encode_eq_encode_map, List.map_ofFn]
  rfl

private theorem compactRationalVectorEncode_computable
    (n : ℕ) :
    Computable
      (fun v : Fin n → ℚ => Encodable.encode v) := by
  have hrat :
      Computable (fun q : ℚ => Encodable.encode q) :=
    ComputableReals.primrec_ratCode.to_comp
  have hentries :
      Computable
        (fun v : Fin n → ℚ =>
          List.ofFn fun i : Fin n =>
            Nat.pair (i : ℕ) (Encodable.encode (v i))) := by
    apply Computable.list_ofFn
    intro i
    have h := Primrec₂.natPair.to_comp.comp
      (Computable.const (i : ℕ))
      (hrat.comp
        (Computable.fin_app.comp Computable.id
          (Computable.const i)))
    exact h
  have h := Computable.encode.comp hentries
  exact h.of_eq (fun v => (compactRationalVector_encode n v).symm)

private theorem compactRationalBallEncode_computable
    (n : ℕ) :
    Computable
      (fun b : CompactRationalBall n => Encodable.encode b) := by
  have hrat :
      Computable (fun q : ℚ => Encodable.encode q) :=
    ComputableReals.primrec_ratCode.to_comp
  change
    Computable
      (fun b : CompactRationalBall n =>
        Nat.pair (Encodable.encode b.1)
          (Encodable.encode b.2))
  exact
    Primrec₂.natPair.to_comp.comp
      ((compactRationalVectorEncode_computable n).comp
        Computable.fst)
      (hrat.comp Computable.snd)

private def compactRationalDyadicPowerRec : ℕ → ℚ
  | 0 => 1
  | r + 1 => compactRationalDyadicPowerRec r * (2 : ℚ)⁻¹

private theorem compactRationalDyadicPowerRec_eq_pow (r : ℕ) :
    compactRationalDyadicPowerRec r = ((2 : ℚ)⁻¹) ^ r := by
  induction r with
  | zero => simp [compactRationalDyadicPowerRec]
  | succ r ih =>
      simp [compactRationalDyadicPowerRec, ih, pow_succ]

private theorem compactRationalDyadicPowerRec_eq_natRec (r : ℕ) :
    compactRationalDyadicPowerRec r =
      Nat.rec (motive := fun _ => ℚ) 1
        (fun _ s => s * (2 : ℚ)⁻¹) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp [compactRationalDyadicPowerRec, ih]

private theorem compactRationalDyadicPower_computable :
    Computable
      (fun r : ℕ => ((2 : ℚ)⁻¹) ^ r) := by
  have htail :
      Computable (fun u : ℕ × (ℕ × ℚ) => u.2.2) := by
    have h :=
      (Computable.snd :
        Computable (fun v : ℕ × ℚ => v.2)).comp
      (Computable.snd :
        Computable (fun u : ℕ × (ℕ × ℚ) => u.2))
    exact h
  have hmul := Kolmogorov.computable₂_ratMul.comp
    htail (Computable.const ((2 : ℚ)⁻¹))
  have hstep := hmul.to₂
  have hrec := Computable.nat_rec Computable.id
    (Computable.const (1 : ℚ)) hstep
  refine hrec.of_eq ?_
  intro r
  simpa only [id_eq] using
    (compactRationalDyadicPowerRec_eq_natRec r).symm.trans
      (compactRationalDyadicPowerRec_eq_pow r)

private theorem compactRationalBallOfIdeal_computable
    (n : ℕ) :
    Computable (compactRationalBallOfIdeal n) := by
  have hcenter :
      Computable
        (fun a : ℕ × ℕ =>
          ((@Encodable.decode (Fin n → ℚ)
            (@Primcodable.toEncodable _ _) a.1).getD 0)) :=
    (Computable.option_getD Computable.decode
      (Computable.const (0 : Fin n → ℚ))).comp
        Computable.fst
  have hradius :
      Computable
        (fun a : ℕ × ℕ => ((2 : ℚ)⁻¹) ^ a.2) :=
    compactRationalDyadicPower_computable.comp
      Computable.snd
  exact hcenter.pair hradius

private theorem compactIdealListCode_computable
    (n : ℕ) :
    Computable
      (fun L : List (ℕ × ℕ) =>
        Encodable.encode
          (L.map (compactRationalBallOfIdeal n))) := by
  have hentry :
      Computable
        (fun a : ℕ × ℕ =>
          Encodable.encode (compactRationalBallOfIdeal n a)) :=
    (compactRationalBallEncode_computable n).comp
      (compactRationalBallOfIdeal_computable n)
  have hentries :
      Computable
        (fun L : List (ℕ × ℕ) =>
          L.map fun a =>
            Encodable.encode
              (compactRationalBallOfIdeal n a)) :=
    Computable.list_map Computable.id
      (hentry.comp Computable.snd).to₂
  refine (Computable.encode.comp hentries).of_eq ?_
  intro L
  simpa only [List.map_map, Function.comp_def] using
    (compactList_encode_eq_encode_map
      (L.map (compactRationalBallOfIdeal n))).symm

private theorem compactRationalDyadicSum_computable :
    Computable
      (fun L : List ℕ =>
        (L.map fun l => ((2 : ℚ)⁻¹) ^ l).sum) := by
  have hindex :
      Computable (fun u : List ℕ × (ℕ × ℚ) => u.2.1) := by
    have h :=
      (Computable.fst :
        Computable (fun v : ℕ × ℚ => v.1)).comp
      (Computable.snd :
        Computable (fun u : List ℕ × (ℕ × ℚ) => u.2))
    exact h
  have hacc :
      Computable (fun u : List ℕ × (ℕ × ℚ) => u.2.2) := by
    have h :=
      (Computable.snd :
        Computable (fun v : ℕ × ℚ => v.2)).comp
      (Computable.snd :
        Computable (fun u : List ℕ × (ℕ × ℚ) => u.2))
    exact h
  have hpow := compactRationalDyadicPower_computable.comp hindex
  have hadd := ComputableReals.computable_ratAdd.comp hpow hacc
  have hstep := hadd.to₂
  have hfold := Computable.list_foldr Computable.id
    (Computable.const (0 : ℚ)) hstep
  refine hfold.of_eq ?_
  intro L
  induction L with
  | nil => simp
  | cons l L ih =>
      change
        List.foldr (fun b s => ((2 : ℚ)⁻¹) ^ b + s) 0 L =
          (List.map (fun l => ((2 : ℚ)⁻¹) ^ l) L).sum at ih
      change
        ((2 : ℚ)⁻¹) ^ l +
          List.foldr (fun b s => ((2 : ℚ)⁻¹) ^ b + s) 0 L =
        ((2 : ℚ)⁻¹) ^ l +
          (List.map (fun l => ((2 : ℚ)⁻¹) ^ l) L).sum
      exact congrArg (fun z : ℚ => ((2 : ℚ)⁻¹) ^ l + z) ih

private theorem compactRationalDyadicBudget_computable :
    Computable
      (fun u : List ℕ × ℕ =>
        decide (RationalDyadicBudget u.1 u.2)) := by
  have hsum := compactRationalDyadicSum_computable.comp
    (Computable.fst :
      Computable (fun u : List ℕ × ℕ => u.1))
  have hpower := compactRationalDyadicPower_computable.comp
    (Computable.snd :
      Computable (fun u : List ℕ × ℕ => u.2))
  have htest := (PrimrecRel.decide
    ComputableReals.primrec_ratLe).to_comp.comp hsum hpower
  refine htest.of_eq ?_
  intro u
  simp only [RationalDyadicBudget]

private theorem compactCoverLength_computable
    (p q : ℕ) :
    Computable
      (fun a : ℕ × ℕ => p * a.2 / q + 1) :=
  (Primrec.succ.comp
    (Primrec.nat_div.comp
      (Primrec.nat_mul.comp (Primrec.const p) Primrec.snd)
      (Primrec.const q))).to_comp

private theorem compactIdealLists_selection
    (n : ℕ) (A : Set ℕ)
    (F : Set (EuclideanSpace ℝ (Fin n)))
    (hF : EffectivelyCompactIn n A F)
    (p q : ℕ)
    (hex : ∀ M : ℕ,
      ∃ L : List (ℕ × ℕ),
        (∀ a ∈ L, M ≤ a.2) ∧
        RationalDyadicBudget
          (L.map fun a => p * a.2 / q + 1) (M + 1) ∧
        Encodable.encode
            (L.map (compactRationalBallOfIdeal n)) ∈
          compactRationalCoverCodes n F) :
    ∃ g : ℕ → List (ℕ × ℕ),
      ComputableIn {charOracle A} g ∧
      ∀ M : ℕ,
        (∀ a ∈ g M, M ≤ a.2) ∧
        RationalDyadicBudget
          ((g M).map fun a => p * a.2 / q + 1) (M + 1) ∧
        Encodable.encode
            ((g M).map (compactRationalBallOfIdeal n)) ∈
          compactRationalCoverCodes n F := by
  classical
  obtain ⟨e, he, henum⟩ :=
    hF.coverCodesAndTestEnumeration
      (fun _ : ℕ × ℕ => true) (Computable.const true)
  let P : ℕ → (List (ℕ × ℕ) × ℕ) → Prop :=
    fun M u =>
      e u.2 =
          some
            (M, Encodable.encode
              (u.1.map (compactRationalBallOfIdeal n))) ∧
        (∀ a ∈ u.1, M ≤ a.2) ∧
        RationalDyadicBudget
          (u.1.map fun a => p * a.2 / q + 1) (M + 1)
  let Q : ℕ → (List (ℕ × ℕ) × ℕ) → Bool :=
    fun M u =>
      decide
          (e u.2 =
            some
              (M, Encodable.encode
                (u.1.map (compactRationalBallOfIdeal n)))) &&
        (decide (∀ a ∈ u.1, M ≤ a.2) &&
          decide
            (RationalDyadicBudget
              (u.1.map fun a => p * a.2 / q + 1) (M + 1)))
  have hM :
      Computable
        (fun z : ℕ × (List (ℕ × ℕ) × ℕ) => z.1) :=
    Computable.fst
  have hL :
      Computable
        (fun z : ℕ × (List (ℕ × ℕ) × ℕ) => z.2.1) :=
    Computable.fst.comp Computable.snd
  have hj :
      Computable
        (fun z : ℕ × (List (ℕ × ℕ) × ℕ) => z.2.2) :=
    Computable.snd.comp Computable.snd

  have hcodeRaw := Computable.option_some.comp
    (hM.pair ((compactIdealListCode_computable n).comp hL))
  have hcode :
      Computable
        (fun z : ℕ × (List (ℕ × ℕ) × ℕ) =>
          some
            (z.1, Encodable.encode
              (z.2.1.map (compactRationalBallOfIdeal n)))) := by
    exact hcodeRaw.of_eq (fun _ => rfl)

  have heqRaw := Kolmogorov.primrec_decideEq.computableIn.comp
    ((he.comp hj.computableIn).pair hcode.computableIn)
  have heq :
      ComputableIn {charOracle A}
        (fun z : ℕ × (List (ℕ × ℕ) × ℕ) =>
          decide
            (e z.2.2 =
              some
                (z.1, Encodable.encode
                  (z.2.1.map (compactRationalBallOfIdeal n))))) := by
    exact heqRaw.of_eq (fun _ => rfl)
  have hprecRel :
      PrimrecRel
        (fun (a : ℕ × ℕ) (M : ℕ) => M ≤ a.2) :=
    Primrec.nat_le.comp Primrec.snd
      (Primrec.snd.comp Primrec.fst)

  have hprecRaw := hprecRel.forall_mem_list.decide.to_comp.comp hL hM
  have hprec :
      Computable
        (fun z : ℕ × (List (ℕ × ℕ) × ℕ) =>
          decide (∀ a ∈ z.2.1, z.1 ≤ a.2)) := by
    exact hprecRaw.of_eq (fun _ => rfl)

  have hlengths :
      Computable
        (fun L : List (ℕ × ℕ) =>
          L.map fun a => p * a.2 / q + 1) :=
    Computable.list_map Computable.id
      ((compactCoverLength_computable p q).comp
        Computable.snd).to₂

  have hbudgetRaw := compactRationalDyadicBudget_computable.comp
    ((hlengths.comp hL).pair
      (Primrec.succ.to_comp.comp hM))
  have hbudget :
      Computable
        (fun z : ℕ × (List (ℕ × ℕ) × ℕ) =>
          decide
            (RationalDyadicBudget
              (z.2.1.map fun a => p * a.2 / q + 1)
              (z.1 + 1))) := by
    exact hbudgetRaw.of_eq (fun _ => rfl)
  have hand :
      Computable
        (fun b : Bool × Bool => b.1 && b.2) :=
    Primrec.and.to_comp

  have htestsRaw := hand.comp (hprec.pair hbudget)
  have htests :
      Computable
        (fun z : ℕ × (List (ℕ × ℕ) × ℕ) =>
          decide (∀ a ∈ z.2.1, z.1 ≤ a.2) &&
            decide
              (RationalDyadicBudget
                (z.2.1.map fun a => p * a.2 / q + 1)
                (z.1 + 1))) := by
    exact htestsRaw.of_eq (fun _ => rfl)

  have hQRaw := hand.computableIn.comp
    (heq.pair htests.computableIn)
  have hQ :
      ComputableIn {charOracle A}
        (fun z : ℕ × (List (ℕ × ℕ) × ℕ) =>
          Q z.1 z.2) := by
    exact hQRaw.of_eq (fun _ => rfl)
  have hPQ : ∀ M u, P M u ↔ Q M u = true := by
    intro M u
    simp only [P, Q, Bool.and_eq_true, decide_eq_true_eq]
  have hnonempty : ∀ M, ∃ u, P M u := by
    intro M
    obtain ⟨L, hprec, hbudget, hcover⟩ := hex M
    obtain ⟨j, hj⟩ :=
      (henum
        (M, Encodable.encode
          (L.map (compactRationalBallOfIdeal n)))).mp
            ⟨hcover, rfl⟩
    exact ⟨(L, j), hj, hprec, hbudget⟩
  obtain ⟨f, hf, hchosen⟩ :=
    relative_uniform_selection_decidable
      A P Q hQ hPQ hnonempty
  refine
    ⟨fun M => (f M).1,
      ComputableIn.fst.comp hf, ?_⟩
  intro M
  have h := hchosen M
  refine ⟨h.2.1, h.2.2, ?_⟩
  exact
    ((henum
      (M, Encodable.encode
        ((f M).1.map (compactRationalBallOfIdeal n)))).mpr
          ⟨(f M).2, h.1⟩).1

private theorem compactDyadicWeight_ofReal (k : ℕ) :
    ENNReal.ofReal ((((2 : ℚ)⁻¹) ^ k : ℚ) : ℝ) =
      (2 : ℝ≥0∞)⁻¹ ^ k := by
  simp only [Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]
  rw [ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_ofNat]

private theorem compactDyadicSum_ofReal (ks : List ℕ) :
    ENNReal.ofReal
        (((ks.map fun k => ((2 : ℚ)⁻¹) ^ k).sum : ℚ) : ℝ) =
      (ks.map fun k => (2 : ℝ≥0∞)⁻¹ ^ k).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
      have hnonneg :
          (0 : ℚ) ≤ (ks.map fun j => ((2 : ℚ)⁻¹) ^ j).sum := by
        apply List.sum_nonneg
        intro v hv
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
        positivity
      have hcast :
          (0 : ℝ) ≤
            (((ks.map fun j => ((2 : ℚ)⁻¹) ^ j).sum : ℚ) : ℝ) := by
        exact_mod_cast hnonneg
      simp only [List.map_cons, List.sum_cons, Rat.cast_add]
      rw [ENNReal.ofReal_add (by positivity) hcast,
        compactDyadicWeight_ofReal, ih]

private theorem compactRationalDyadicBudget_iff (ks : List ℕ) (M : ℕ) :
    RationalDyadicBudget ks M ↔
      (ks.map fun k => (2 : ℝ≥0∞)⁻¹ ^ k).sum ≤
        (2 : ℝ≥0∞)⁻¹ ^ M := by
  have hnonneg :
      (0 : ℝ) ≤ ((((2 : ℚ)⁻¹) ^ M : ℚ) : ℝ) := by
    exact_mod_cast (show (0 : ℚ) ≤ ((2 : ℚ)⁻¹) ^ M by positivity)
  unfold RationalDyadicBudget
  rw [← compactDyadicSum_ofReal, ← compactDyadicWeight_ofReal,
    ENNReal.ofReal_le_ofReal_iff hnonneg, Rat.cast_le]

private theorem compactRequestLength_gt (p q r : ℕ) (hq : 0 < q) :
    (p : ℝ) / (q : ℝ) * (r : ℝ) <
      ((p * r / q + 1 : ℕ) : ℝ) := by
  have hqreal : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hnat : p * r < (p * r / q + 1) * q :=
    (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (p * r / q))
  have hmul :
      (p : ℝ) * (r : ℝ) <
        ((p * r / q + 1 : ℕ) : ℝ) * (q : ℝ) := by
    exact_mod_cast hnat
  calc
    (p : ℝ) / (q : ℝ) * (r : ℝ) =
        (p : ℝ) * (r : ℝ) / (q : ℝ) := by ring
    _ < ((p * r / q + 1 : ℕ) : ℝ) :=
      (div_lt_iff₀ hqreal).mpr hmul

private theorem compactRequestLength_le (p q r : ℕ) (hq : 0 < q) :
    ((p * r / q + 1 : ℕ) : ℝ) ≤
      (p : ℝ) / (q : ℝ) * (r : ℝ) + 1 := by
  have hqreal : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hmul :
      ((p * r / q : ℕ) : ℝ) * (q : ℝ) ≤
        (p : ℝ) * (r : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (p * r) q
  have hfloor :
      ((p * r / q : ℕ) : ℝ) ≤
        (p : ℝ) / (q : ℝ) * (r : ℝ) := by
    calc
      ((p * r / q : ℕ) : ℝ) ≤
          (p : ℝ) * (r : ℝ) / (q : ℝ) :=
        (le_div_iff₀ hqreal).mpr hmul
      _ = (p : ℝ) / (q : ℝ) * (r : ℝ) := by ring
  simpa only [Nat.cast_add, Nat.cast_one] using
    add_le_add hfloor (le_refl (1 : ℝ))

private theorem compactRequestWeight_le (p q r : ℕ) (hq : 0 < q) :
    (2 : ℝ≥0∞)⁻¹ ^ (p * r / q + 1) ≤
      (2 : ℝ≥0∞) ^ (-((p : ℝ) / (q : ℝ)) * (r : ℝ)) := by
  have hexp :
      -(((p * r / q + 1 : ℕ) : ℝ)) ≤
        -((p : ℝ) / (q : ℝ)) * (r : ℝ) := by
    simpa only [neg_mul] using
      neg_le_neg (compactRequestLength_gt p q r hq).le
  calc
    (2 : ℝ≥0∞)⁻¹ ^ (p * r / q + 1) =
        (2 : ℝ≥0∞) ^ (-(((p * r / q + 1 : ℕ) : ℝ))) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_natCast, ENNReal.inv_pow]
    _ ≤ (2 : ℝ≥0∞) ^ (-((p : ℝ) / (q : ℝ)) * (r : ℝ)) :=
      ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hexp

private theorem compactFiniteRequestWeight_le
    (p q : ℕ) (hq : 0 < q) (C : Finset (ℕ × ℕ)) :
    (C.toList.map fun a =>
      (2 : ℝ≥0∞)⁻¹ ^ (p * a.2 / q + 1)).sum ≤
        idealDyadicCoverCost ((p : ℝ) / (q : ℝ))
          (↑C : Set (ℕ × ℕ)) := by
  classical
  calc
    (C.toList.map fun a =>
      (2 : ℝ≥0∞)⁻¹ ^ (p * a.2 / q + 1)).sum ≤
        (C.toList.map fun a =>
          (2 : ℝ≥0∞) ^ (-((p : ℝ) / (q : ℝ)) * (a.2 : ℝ))).sum :=
      List.sum_le_sum (fun a _ => compactRequestWeight_le p q a.2 hq)
    _ = idealDyadicCoverCost ((p : ℝ) / (q : ℝ))
          (↑C : Set (ℕ × ℕ)) := by
      simpa only [idealDyadicCoverCost, Finset.sum_map_toList] using
        (Finset.tsum_subtype' C
          (fun a : ℕ × ℕ =>
            (2 : ℝ≥0∞) ^
              (-((p : ℝ) / (q : ℝ)) * (a.2 : ℝ)))).symm

private theorem exists_compactRationalDyadicBudget
    (n : ℕ) (F : Set (EuclideanSpace ℝ (Fin n)))
    (hcompact : IsCompact F) (p q : ℕ) (hq : 0 < q)
    (hlt : _root_.dimH F <
      ENNReal.ofReal ((p : ℝ) / (q : ℝ))) (M : ℕ) :
    ∃ L : List (ℕ × ℕ),
      (∀ a ∈ L, M ≤ a.2) ∧
      RationalDyadicBudget (L.map fun a => p * a.2 / q + 1) (M + 1) ∧
      Encodable.encode (L.map (compactRationalBallOfIdeal n)) ∈
        compactRationalCoverCodes n F := by
  classical
  obtain ⟨C, hcover, hcost, hcode⟩ :=
    exists_rationalCode_of_dimH_lt n F hcompact
      ((p : ℝ) / (q : ℝ)) hlt M
      ((2 : ℝ)⁻¹ ^ (M + 1)) (by positivity)
  refine ⟨C.toList, ?_, ?_, hcode⟩
  · intro a ha
    exact hcover.1 a (Finset.mem_toList.mp ha)
  · apply (compactRationalDyadicBudget_iff _ _).mpr
    simp only [List.map_map, Function.comp_def]
    calc
      (C.toList.map fun a =>
        (2 : ℝ≥0∞)⁻¹ ^ (p * a.2 / q + 1)).sum ≤
          idealDyadicCoverCost ((p : ℝ) / (q : ℝ))
            (↑C : Set (ℕ × ℕ)) :=
        compactFiniteRequestWeight_le p q hq C
      _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (M + 1)) := hcost.le
      _ = (2 : ℝ≥0∞)⁻¹ ^ (M + 1) := by
        rw [ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
          ENNReal.ofReal_ofNat]

private theorem compactRationalDyadicBudgets_mass
    {β : Type*} (g : ℕ → List β) (len : β → ℕ)
    (hbudget : ∀ M : ℕ,
      RationalDyadicBudget ((g M).map len) (M + 1)) :
    (∑' M : ℕ,
      ((g M).map fun b => (2 : ℝ≥0∞)⁻¹ ^ len b).sum) ≤ 1 := by
  calc
    (∑' M : ℕ,
      ((g M).map fun b => (2 : ℝ≥0∞)⁻¹ ^ len b).sum) ≤
        ∑' M : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (M + 1) := by
      apply ENNReal.tsum_le_tsum
      intro M
      simpa only [List.map_map, Function.comp_def] using
        (compactRationalDyadicBudget_iff _ _).mp (hbudget M)
    _ = 1 := by
      rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private theorem compactIdealList_cover
    (n : ℕ) (F : Set (EuclideanSpace ℝ (Fin n)))
    (M : ℕ) (L : List (ℕ × ℕ))
    (hscale : ∀ a ∈ L, M ≤ a.2)
    (hcode : Encodable.encode (L.map (compactRationalBallOfIdeal n)) ∈
      compactRationalCoverCodes n F) :
    IsIdealDyadicCover (euclideanPresentation n) F M {a | a ∈ L} := by
  obtain ⟨balls, hencode, _, hcover⟩ := hcode
  have hballs : balls = L.map (compactRationalBallOfIdeal n) :=
    Encodable.encode_injective hencode
  subst balls
  refine ⟨hscale, ?_⟩
  intro x hx
  obtain ⟨b, hb, hball⟩ := Set.mem_iUnion₂.mp (hcover hx)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact Set.mem_iUnion₂.mpr ⟨a, ha, by
    simpa only [compactRationalBallOfIdeal_ball] using hball⟩

private theorem compactRationalExponent_eq (t : ℚ) (ht : 0 ≤ t) :
    (t.num.toNat : ℝ) / (t.den : ℝ) = (t : ℝ) := by
  have hn : (t.num.toNat : ℤ) = t.num :=
    Int.toNat_of_nonneg (Rat.num_nonneg.mpr ht)
  have hnr : (t.num.toNat : ℝ) = (t.num : ℝ) := by
    exact_mod_cast hn
  rw [hnr, Rat.cast_def]

/-- Paired enumeration of requests for ideal-center indices.
Stull, Theorem 5, descriptions of covering balls. -/
def compactCenterRequests
    (g : ℕ → List (ℕ × ℕ)) (len : ℕ → (ℕ × ℕ) → ℕ)
    (j : ℕ) : Option (BitString × ℕ) :=
  let p := Nat.unpair j
  ((g p.1)[p.2]?).map fun a => (natBits a.1, len p.1 a)

/-- Every listed ball contributes a request naming its center.
Stull, Theorem 5, descriptions of covering balls. -/
theorem compactCenterRequests_attains
    (g : ℕ → List (ℕ × ℕ)) (len : ℕ → (ℕ × ℕ) → ℕ)
    (M : ℕ) (a : ℕ × ℕ) (ha : a ∈ g M) :
    ∃ j : ℕ, compactCenterRequests g len j =
      some (natBits a.1, len M a) := by
  obtain ⟨k, hk⟩ := (List.mem_iff_getElem?).mp ha
  exact ⟨Nat.pair M k, by
    simp [compactCenterRequests, Nat.unpair_pair, hk]⟩

/-- A computable finite-cover family gives a relatively computable
stream naming its centers. Stull, Theorem 5. -/
theorem compactCenterRequests_computableIn
    (A : Set ℕ) (g : ℕ → List (ℕ × ℕ))
    (len : ℕ → (ℕ × ℕ) → ℕ)
    (hg : ComputableIn {charOracle A} g)
    (hlen : Computable (fun p : ℕ × (ℕ × ℕ) => len p.1 p.2)) :
    ComputableIn {charOracle A} (compactCenterRequests g len) := by
  have hget : Computable
      (fun p : List (ℕ × ℕ) × ℕ => p.1[p.2]?) :=
    Primrec.list_getElem?.to_comp
  have hcenter : Computable
      (fun p : ℕ × (ℕ × ℕ) => natBits p.2.1) :=
    natBits_computable.comp (Computable.fst.comp Computable.snd)
  have hrecord := hcenter.pair hlen
  have hrecord₂ : Computable₂
      (fun (p : (ℕ × ℕ) × Option (ℕ × ℕ)) (a : ℕ × ℕ) =>
        (natBits a.1, len p.1.1 a)) := by
    have hfirst : Computable
        (fun u : ((ℕ × ℕ) × Option (ℕ × ℕ)) × (ℕ × ℕ) =>
          u.1.1.1) :=
      Computable.fst.comp (Computable.fst.comp Computable.fst)
    have hsecond : Computable
        (fun u : ((ℕ × ℕ) × Option (ℕ × ℕ)) × (ℕ × ℕ) => u.2) :=
      Computable.snd
    exact (hrecord.comp (hfirst.pair hsecond)).to₂
  have hsome : Computable
      (fun p : (ℕ × ℕ) × Option (ℕ × ℕ) => p.2) :=
    Computable.snd
  have hmap := Computable.option_map hsome hrecord₂
  have hlevel : ComputableIn {charOracle A}
      (fun p : ℕ × ℕ => p.1) := ComputableIn.fst
  have hindex : ComputableIn {charOracle A}
      (fun p : ℕ × ℕ => p.2) := ComputableIn.snd
  have hgetIn := hget.computableIn.comp ((hg.comp hlevel).pair hindex)
  have hid : ComputableIn {charOracle A}
      (fun p : ℕ × ℕ => p) := ComputableIn.id
  have hrequest := hmap.computableIn.comp (hid.pair hgetIn)
  have hunpair : Computable (fun j : ℕ => Nat.unpair j) :=
    Computable.unpair
  exact (hrequest.comp hunpair.computableIn).of_eq (fun _ => rfl)

/-- Changing the output to the center preserves every requested
length and hence the Kraft mass. Stull, Theorem 5. -/
theorem compactCenterRequests_mass
    (g : ℕ → List (ℕ × ℕ)) (len : ℕ → (ℕ × ℕ) → ℕ) :
    oracleRequestMass (compactCenterRequests g len) =
      oracleRequestMass (relativeFlattenedRequests g len) := by
  unfold oracleRequestMass
  apply tsum_congr
  intro j
  simp only [compactCenterRequests, relativeFlattenedRequests]
  cases h : (g (Nat.unpair j).1)[(Nat.unpair j).2]? <;> simp

/-- Above every rational exponent strictly exceeding Hausdorff
dimension, effective compactness supplies one relative request stream
with that exponent and additive overhead one. Stull, Theorem 5. -/
noncomputable def EffectivelyCompactIn.coverRequests
    {n : ℕ} {A : Set ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : EffectivelyCompactIn n A F)
    (t : ℚ) (ht : 0 ≤ t)
    (hlt : _root_.dimH F < ENNReal.ofReal (t : ℝ)) :
    CompactOracleCoverRequests n A F (t : ℝ) := by
  classical
  let p : ℕ := t.num.toNat
  let q : ℕ := t.den
  have hq : 0 < q := t.pos
  have hratio : (p : ℝ) / (q : ℝ) = (t : ℝ) :=
    compactRationalExponent_eq t ht
  have hgap :
      _root_.dimH F < ENNReal.ofReal ((p : ℝ) / (q : ℝ)) := by
    rw [hratio]
    exact hlt
  have hex : ∀ M : ℕ,
      ∃ L : List (ℕ × ℕ),
        (∀ a ∈ L, M ≤ a.2) ∧
        RationalDyadicBudget
          (L.map fun a => p * a.2 / q + 1) (M + 1) ∧
        Encodable.encode
            (L.map (compactRationalBallOfIdeal n)) ∈
          compactRationalCoverCodes n F :=
    exists_compactRationalDyadicBudget n F hF.isCompact p q hq hgap
  have hselection := compactIdealLists_selection n A F hF p q hex
  let g : ℕ → List (ℕ × ℕ) := Classical.choose hselection
  have hg : ComputableIn {charOracle A} g :=
    (Classical.choose_spec hselection).1
  have hvalid : ∀ M : ℕ,
      (∀ a ∈ g M, M ≤ a.2) ∧
      RationalDyadicBudget
        ((g M).map fun a => p * a.2 / q + 1) (M + 1) ∧
      Encodable.encode
          ((g M).map (compactRationalBallOfIdeal n)) ∈
        compactRationalCoverCodes n F :=
    (Classical.choose_spec hselection).2
  let len : ℕ → (ℕ × ℕ) → ℕ :=
    fun _ a => p * a.2 / q + 1
  have hlen :
      Computable (fun u : ℕ × (ℕ × ℕ) => len u.1 u.2) :=
    (compactCoverLength_computable p q).comp Computable.snd
  refine
    { covers := fun M => {a | a ∈ g M}
      covers_cover := fun M =>
        compactIdealList_cover n F M (g M)
          (hvalid M).1 (hvalid M).2.2
      requests := compactCenterRequests g len
      requests_computable :=
        compactCenterRequests_computableIn A g len hg hlen
      requests_mass := ?_
      overhead := 1
      requests_cover := ?_ }
  · rw [compactCenterRequests_mass]
    apply relativeFlattenedRequests_mass_le_one
    exact compactRationalDyadicBudgets_mass g
      (fun a => p * a.2 / q + 1) (fun M => (hvalid M).2.1)
  · intro M a ha
    obtain ⟨j, hj⟩ := compactCenterRequests_attains g len M a ha
    refine ⟨j, len M a, hj, ?_⟩
    simpa only [len, hratio] using
      compactRequestLength_le p q a.2 hq

/-- For a compact Euclidean set whose rational covers are enumerable
in a prescribed oracle, Hausdorff dimension equals the supremum of
lower point dimensions for that oracle. Stull, Theorem 5. -/
theorem EffectivelyCompactIn.pointToSet
    {n : ℕ} {A : Set ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : EffectivelyCompactIn n A F) :
    _root_.dimH F =
      ⨆ x ∈ F,
        (staticPointDimensions (euclideanPresentation n) A x).1 := by
  by_cases hEmpty : F = ∅
  · subst F
    exact hF.pointToSet_empty
  · exact hF.pointToSet_of_rationalCoverRequests
      (fun t ht hlt => hF.coverRequests t ht hlt)

end

end Kolmogorov.PointToSet
