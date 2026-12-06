/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.ClosedDomainIFS
import EffectiveDimension.SelfSimilar.ClosedDomainCylinders
import EffectiveDimension.SelfSimilar.EuclideanComputableDomain
import EffectiveDimension.SelfSimilar.VariableRatioComputable
import EffectiveDimension.SelfSimilar.VariableRatioApproximationRelative
import EffectiveDimension.Oracle.ComputableRationalPower
import KolmogorovMathlib.PointToSet.ComputableMetric.Presentation
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.GetD
import Mathlib.Data.List.TakeDrop

/-!
# Relative computation on closed-domain similarity systems

Ideal points of a domain presentation provide valid arguments for every
generator. Approximate finite compositions round inside the domain
presentation, then the represented inclusion supplies ambient rational
approximations. Separated ideal points determine the contraction ratios.

J. H. Lutz and E. Mayordomo, Dimensions of Points in Self-Similar
Fractals, Sections 5 and 6, Lemmas 6.4 and 6.5, and Theorem 6.6.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Metric
open scoped Computability Topology

noncomputable section

/-- A relative domain presentation with represented generators and an
effective ambient inclusion. Lutz--Mayordomo, Section 6. -/
structure ClosedDomainRepresentedIFSIn {n k : ℕ}
    (O : Set ℕ) (S : ClosedDomainIFS n k) where
  /-- The domain presentation. Lutz--Mayordomo, Section 2. -/
  presentation : Presentation S.domain
  /-- Its metric table is relative computable. Lutz--Mayordomo, Section 2. -/
  presentation_computable : ComputablePresentationIn presentation O
  /-- Domain names determine ambient names. Lutz--Mayordomo, Section 2. -/
  inclusion_represented : IsRepresentedMapIn presentation
    (euclideanPresentation n) O
    (fun x : S.domain => (x : VariableRatioSpace n))
  /-- Every generator transforms domain names. Lutz--Mayordomo, Section 6. -/
  generator_represented : ∀ i : Fin k,
    IsRepresentedMapIn presentation presentation O (S.step i)

/-- The Euclidean computable-domain presentation supplies the relative
representation at the empty oracle.
Lutz--Mayordomo, Theorems 6.1 and 6.6. -/
def EuclideanComputableClosedDomainIFS.closedDomainRepresentation
    {n k : ℕ} {S : ClosedDomainIFS n k}
    (hS : EuclideanComputableClosedDomainIFS S) :
    ClosedDomainRepresentedIFSIn (∅ : Set ℕ) S where
  presentation := hS.domainPresentation.presentation
  presentation_computable := hS.domainPresentation.presentation_computable
  inclusion_represented := hS.domainPresentation.inclusion_represented
  generator_represented := hS.generators_represented

private def closedDomainConstantIndex (j : ℕ) : ℕ :=
  Encodable.encode (Nat.Partrec.Code.const j)

private theorem closedDomainConstantIndex_computable :
    Computable closedDomainConstantIndex := by
  have h := (Primrec.encode.comp Nat.Partrec.Code.primrec_const).to_comp
  exact h.of_eq fun _ => rfl

private theorem closedDomainConstantIndex_eval (O : Set ℕ) (j p : ℕ) :
    oracleEval O (closedDomainConstantIndex j) p = Part.some j := by
  classical
  have hs : ∀ t w, oracleStage O t (closedDomainConstantIndex j) p =
      some w → w = j := by
    intro t w hw
    unfold oracleStage at hw
    obtain ⟨a, _, ha⟩ := List.exists_of_findSome?_eq_some hw
    have hm := Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr ha)
    simpa only [closedDomainConstantIndex, Denumerable.ofNat_encode,
      Nat.Partrec.Code.eval_const, Part.mem_some_iff] using hm
  obtain ⟨a, ha⟩ := Nat.Partrec.Code.evaln_complete.mp
    (show j ∈ Nat.Partrec.Code.eval (Nat.Partrec.Code.const j)
      (Encodable.encode (([] : List ℕ), p)) by simp)
  have hex : ∃ t, oracleStage O t (closedDomainConstantIndex j) p =
      some j := by
    cases ht : oracleStage O (Nat.pair 0 a + 1)
        (closedDomainConstantIndex j) p with
    | none =>
        unfold oracleStage at ht
        have hn := List.findSome?_eq_none_iff.mp ht
          (Nat.pair 0 a) (List.mem_range.mpr (Nat.lt_succ_self _))
        simp only [closedDomainConstantIndex, Denumerable.ofNat_encode,
          Nat.unpair_pair, List.range_zero, List.map_nil] at hn
        rw [Option.mem_def.mp ha] at hn
        contradiction
    | some w =>
        have hw := hs _ w ht
        subst w
        exact ⟨_, ht⟩
  apply Part.eq_some_iff.mpr
  change j ∈ Nat.rfindOpt
    (fun t => oracleStage O t (closedDomainConstantIndex j) p)
  apply (Nat.rfindOpt_mono (fun {a m n} hmn ha =>
    Option.mem_def.mpr (oracleStage_persistent O
      (closedDomainConstantIndex j) p a m n hmn
      (Option.mem_def.mp ha)))).mpr
  obtain ⟨t, ht⟩ := hex
  exact ⟨t, Option.mem_def.mpr ht⟩

private def closedDomainEvaluationArguments (z : ℕ × ℕ) : ℕ × ℕ :=
  (closedDomainConstantIndex z.1, z.2)

private def closedDomainEvaluationValue (E : ℕ × ℕ →. ℕ)
    (hE : ∀ z, (E (closedDomainEvaluationArguments z)).Dom)
    (z : ℕ × ℕ) : ℕ :=
  (E (closedDomainEvaluationArguments z)).get (hE z)

/-- A represented map has a total relative evaluator on the ideal
points of its source presentation. Lutz--Mayordomo, Section 6. -/
theorem representedMap_idealPoint_evaluator
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (P : Presentation X) (Q : Presentation Y) (O : Set ℕ)
    (hP : ComputablePresentationIn P O)
    (f : X → Y) (hf : IsRepresentedMapIn P Q O f) :
    ∃ F : ℕ × ℕ → ℕ,
      ComputableIn {charOracle O} F ∧ ∀ j p,
        dist (Q.ι (F (j, p))) (f (P.ι j)) < dyadicRadius p := by
  obtain ⟨E, hE, hEval⟩ := eval_computable_names_uniform P Q O hP f hf
  have hargs := (closedDomainConstantIndex_computable.comp
    (Computable.fst (α := ℕ) (β := ℕ))).pair
      (Computable.snd (α := ℕ) (β := ℕ))
  have hpartial := hE.comp hargs.computableIn
  have hdom : ∀ z, (E (closedDomainEvaluationArguments z)).Dom := by
    intro z
    have hname : IsCauchyName P (P.ι z.1) (fun _ => z.1) := by
      intro t
      simpa only [dist_self] using dyadicRadius_pos t
    have hindex : ∀ t, z.1 ∈
        oracleEval O (closedDomainConstantIndex z.1) t := by
      intro t
      rw [closedDomainConstantIndex_eval]
      exact Part.mem_some _
    obtain ⟨j, hj, _⟩ := hEval (P.ι z.1) (fun _ => z.1)
      (closedDomainConstantIndex z.1) hname hindex z.2
    exact Part.dom_iff_mem.mpr ⟨j, hj⟩
  refine ⟨closedDomainEvaluationValue E hdom, ?_, ?_⟩
  · have h := PartrecIn.of_eq_tot hpartial
      (fun z => Part.get_mem (hdom z))
    exact h.of_eq fun _ => rfl
  · intro j p
    have hname : IsCauchyName P (P.ι j) (fun _ => j) := by
      intro t
      simpa only [dist_self] using dyadicRadius_pos t
    have hindex : ∀ t, j ∈
        oracleEval O (closedDomainConstantIndex j) t := by
      intro t
      rw [closedDomainConstantIndex_eval]
      exact Part.mem_some _
    obtain ⟨a, ha, herr⟩ := hEval (P.ι j) (fun _ => j)
      (closedDomainConstantIndex j) hname hindex p
    have heq := Part.mem_unique (Part.get_mem (hdom (j, p))) ha
    change dist (Q.ι ((E (closedDomainEvaluationArguments (j, p))).get
      (hdom (j, p)))) (f (P.ι j)) < dyadicRadius p
    rw [heq]
    exact herr

private theorem closedDomainFiniteList_computable
    {O : Set (ℕ →. ℕ)} {α β : Type*}
    [Primcodable α] [Primcodable β] :
    ∀ (k : ℕ) (f : Fin k → α → β),
      (∀ i, ComputableIn O (f i)) →
      ComputableIn O (fun a => List.ofFn (fun i => f i a)) := by
  intro k
  induction k with
  | zero =>
      intro f hf
      have h : Computable (fun _ : α => ([] : List β)) :=
        Computable.const ([] : List β)
      exact (h.computableIn (O := O)).of_eq fun a => by
        simp only [List.ofFn_zero]
  | succ k ih =>
      intro f hf
      have htail := ih (fun i : Fin k => f i.succ) (fun i => hf i.succ)
      have hcons : ComputableIn₂ O
          (fun (x : β) (xs : List β) => x :: xs) := by
        exact Computable.list_cons.computableIn₂
      have h := hcons.comp (hf 0) htail
      exact h.of_eq fun a => by simp only [List.ofFn_succ]

private theorem closedDomainFiniteFamily_computable
    {O : Set (ℕ →. ℕ)} {α β : Type*}
    [Primcodable α] [Primcodable β] [Inhabited β]
    (k : ℕ) (f : Fin k → α → β)
    (hf : ∀ i, ComputableIn O (f i)) :
    ComputableIn O (fun z : Fin k × α => f z.1 z.2) := by
  have hsnd := (Computable.snd (α := Fin k) (β := α)).computableIn (O := O)
  have hlist := (closedDomainFiniteList_computable k f hf).comp hsnd
  have hfin : Computable (fun i : Fin k => (i : ℕ)) :=
    Primrec.fin_val.to_comp
  have hfst := (Computable.fst (α := Fin k) (β := α)).computableIn (O := O)
  have hidx := (hfin.computableIn (O := O)).comp hfst
  have hget : Computable₂ (fun (xs : List β) (j : ℕ) =>
      xs.getD j default) := (Primrec.list_getD (default : β)).to_comp
  have h := (hget.computableIn₂ (O := O)).comp hlist hidx
  refine h.of_eq ?_
  intro ⟨i, a⟩
  have hi : i.val < (List.ofFn (fun j : Fin k => f j a)).length := by
    simpa only [List.length_ofFn] using i.isLt
  rw [List.getD_eq_getElem _ (default : β) hi]
  simp only [List.getElem_ofFn]

/-- The generator family has one relative evaluator whose outputs are
indices of actual domain points. Lutz--Mayordomo, Lemma 6.4. -/
theorem ClosedDomainRepresentedIFSIn.generator_evaluator
    {n k : ℕ} {O : Set ℕ} {S : ClosedDomainIFS n k}
    (hS : ClosedDomainRepresentedIFSIn O S) :
    ∃ F : Fin k × (ℕ × ℕ) → ℕ,
      ComputableIn {charOracle O} F ∧ ∀ i j p,
        dist (hS.presentation.ι (F (i, (j, p))))
          (S.step i (hS.presentation.ι j)) < dyadicRadius p := by
  classical
  have hAll := fun i : Fin k =>
    representedMap_idealPoint_evaluator hS.presentation hS.presentation O
      hS.presentation_computable (S.step i) (hS.generator_represented i)
  choose F hF hAcc using hAll
  refine ⟨fun z => F z.1 z.2,
    closedDomainFiniteFamily_computable k F hF, ?_⟩
  exact hAcc

/-- Approximate word evaluation uses only ideal points of the domain.
Lutz--Mayordomo, Section 6, finite compositions. -/
def closedDomainApproximateWord {k : ℕ}
    (F : Fin k × (ℕ × ℕ) → ℕ) (j : ℕ)
    (w : List (Fin k)) (p : ℕ) : ℕ :=
  w.foldr (fun i a => F (i, (a, p))) j

private abbrev closedDomainWordArguments (k : ℕ) := List (Fin k) × ℕ
private abbrev closedDomainWordStepArguments (k : ℕ) :=
  closedDomainWordArguments k × (ℕ × ℕ)

/-- Word evaluation is one relative computation in the word and
precision. Lutz--Mayordomo, Lemma 6.4. -/
theorem closedDomainApproximateWord_computableIn {k : ℕ}
    (O : Set ℕ) (F : Fin k × (ℕ × ℕ) → ℕ)
    (hF : ComputableIn {charOracle O} F) (j : ℕ) (i₀ : Fin k) :
    ComputableIn {charOracle O}
      (fun z : List (Fin k) × ℕ =>
        closedDomainApproximateWord F j z.1 z.2) := by
  have hreverse : Primrec
      (fun z : closedDomainWordStepArguments k => z.1.1.reverse) :=
    Primrec.list_reverse.comp (Primrec.fst.comp Primrec.fst)
  have hindex : Primrec
      (fun z : closedDomainWordStepArguments k => z.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hvalue : Primrec
      (fun z : closedDomainWordStepArguments k => z.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hprec : Primrec
      (fun z : closedDomainWordStepArguments k => z.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hget : Computable₂
      (fun (xs : List (Fin k)) (t : ℕ) => xs.getD t i₀) :=
    (Primrec.list_getD i₀).to_comp
  have hreverseIn := hreverse.computableIn (O := {charOracle O})
  have hindexIn := hindex.computableIn (O := {charOracle O})
  have hletter := (hget.computableIn₂ (O := {charOracle O})).comp
    hreverseIn hindexIn
  have hvalueIn := hvalue.computableIn (O := {charOracle O})
  have hprecIn := hprec.computableIn (O := {charOracle O})
  have hargs := hletter.pair (hvalueIn.pair hprecIn)
  have hstep := (hF.comp hargs).to₂
  have hcount : Primrec
      (fun z : closedDomainWordArguments k => z.1.length) :=
    Primrec.list_length.comp Primrec.fst
  have hEval := ComputableIn.nat_rec
    (hcount.computableIn (O := {charOracle O}))
    (ComputableIn.const (O := {charOracle O}) j) hstep
  have hiterate (v : List (Fin k)) (p t : ℕ) (ht : t ≤ v.length) :
      Nat.rec j (fun a b => F (v.getD a i₀, (b, p))) t =
        (v.take t).foldl (fun b i => F (i, (b, p))) j := by
    induction t with
    | zero => simp
    | succ t ih =>
        have hlt : t < v.length := by omega
        have hh := ih hlt.le
        have hcat := List.take_concat_get' v t hlt
        change F (v.getD t i₀,
          (Nat.rec j (fun a b => F (v.getD a i₀, (b, p))) t, p)) = _
        rw [← hcat, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [← hh, List.getD_eq_getElem v i₀ hlt]
  refine hEval.of_eq ?_
  intro z
  have hh := hiterate z.1.reverse z.2 z.1.length (by simp)
  have htake : z.1.reverse.take z.1.length = z.1.reverse := by
    simpa only [List.length_reverse] using
      (show z.1.reverse.take z.1.reverse.length = z.1.reverse from
        List.take_length)
  rw [htake, List.foldl_reverse] at hh
  simpa only [closedDomainApproximateWord] using hh

/-- The contraction error barrier for domain-ideal word evaluation.
Lutz--Mayordomo, Lemma 6.4. -/
theorem closedDomainApproximateWord_error_barrier
    {n k : ℕ} (S : ClosedDomainIFS n k) (P : Presentation S.domain)
    (F : Fin k × (ℕ × ℕ) → ℕ)
    (hF : ∀ i j p, dist (P.ι (F (i, (j, p))))
      (S.step i (P.ι j)) < dyadicRadius p)
    (j p : ℕ) (B : ℝ) (hB : 0 < B)
    (hbudget : dyadicRadius p + S.ratios.maxRatio * B < B)
    (w : List (Fin k)) :
    dist (P.ι (closedDomainApproximateWord F j w p))
      (S.wordMap w (P.ι j)) < B := by
  induction w with
  | nil =>
      simpa only [closedDomainApproximateWord, List.foldr_nil,
        ClosedDomainIFS.wordMap_nil, dist_self] using hB
  | cons i w ih =>
      have hstep := hF i (closedDomainApproximateWord F j w p) p
      have hcontract := S.step_dist i
        (P.ι (closedDomainApproximateWord F j w p))
        (S.wordMap w (P.ι j))
      have hmul := mul_lt_mul_of_pos_left ih (S.ratios.ratio_pos i)
      have hfactor := mul_le_mul_of_nonneg_right
        (S.ratios.ratio_le_maxRatio i) hB.le
      change dist (P.ι (F (i, (closedDomainApproximateWord F j w p, p))))
        (S.step i (S.wordMap w (P.ι j))) < B
      have htriangle := dist_triangle
        (P.ι (F (i, (closedDomainApproximateWord F j w p, p))))
        (S.step i (P.ι (closedDomainApproximateWord F j w p)))
        (S.step i (S.wordMap w (P.ι j)))
      rw [hcontract] at htriangle
      linarith only [hstep, hmul, hfactor, htriangle, hbudget]

private theorem closedDomain_precision_schedule
    {k : ℕ} (R : VariableRatioSystem k)
    (A : VariableRatioApproximation R) (a : ℝ) (ha : 0 < a) :
    ∃ b : ℕ, ∀ m : ℕ,
      dyadicRadius (b * (m + 1)) +
        R.maxRatio * (a * (A.δ : ℝ) ^ m) < a * (A.δ : ℝ) ^ m := by
  have hδ : (0 : ℝ) < (A.δ : ℝ) := by exact_mod_cast A.δ_pos
  obtain ⟨b, hb⟩ := exists_dyadicRadius_lt
    (lt_min (mul_pos ha (sub_pos.mpr R.maxRatio_lt_one)) hδ)
  refine ⟨b, ?_⟩
  intro m
  have hbδ : dyadicRadius b ≤ (A.δ : ℝ) :=
    (hb.trans_le (min_le_right _ _)).le
  have hsmall : dyadicRadius b < a * (1 - R.maxRatio) :=
    hb.trans_le (min_le_left _ _)
  have hpow := pow_le_pow_left₀ (dyadicRadius_pos b).le hbδ m
  have hmul := mul_lt_mul_of_pos_right hsmall (pow_pos hδ m)
  have hdyadic :
      dyadicRadius (b * (m + 1)) =
        dyadicRadius b * dyadicRadius b ^ m := by
    simp only [dyadicRadius, pow_mul, pow_succ]
    ring
  rw [hdyadic]
  have hle := mul_le_mul_of_nonneg_left hpow (dyadicRadius_pos b).le
  nlinarith only [hle, hmul]

private def closedDomainAmbientDecode (n : ℕ) (j : ℕ) : Fin n → ℚ :=
  (@Encodable.decode (Fin n → ℚ) (@Primcodable.toEncodable _ _) j).getD 0

private def closedDomainHubArguments {k : ℕ}
    (F : Fin k × (ℕ × ℕ) → ℕ) (j b : ℕ)
    (w : List (Fin k)) : ℕ × ℕ :=
  (closedDomainApproximateWord F j w (b * (w.length + 1)),
    b * (w.length + 1))

private def closedDomainRationalHub {n k : ℕ}
    (F : Fin k × (ℕ × ℕ) → ℕ) (I : ℕ × ℕ → ℕ)
    (j b : ℕ) (w : List (Fin k)) : Fin n → ℚ :=
  closedDomainAmbientDecode n (I (closedDomainHubArguments F j b w))

/-- A represented closed-domain system has a single relative rational
hub accurate at the exact word-ratio scale, from any domain ideal point.
Lutz--Mayordomo, Lemma 6.4. -/
theorem ClosedDomainRepresentedIFSIn.exists_computable_hub
    {n k : ℕ} {O : Set ℕ} {S : ClosedDomainIFS n k}
    (hS : ClosedDomainRepresentedIFSIn O S)
    (A : VariableRatioApproximation S.ratios) (j l : ℕ) :
    ∃ hub : List (Fin k) → Fin n → ℚ,
      ComputableIn {charOracle O} hub ∧ ∀ w,
        dist (rationalEuclideanPoint (hub w))
          (S.wordMap w (hS.presentation.ι j) : VariableRatioSpace n) <
            (dyadicRadius l / 2) * variableWordRatio S.ratios w := by
  obtain ⟨F, hF, hFAcc⟩ := hS.generator_evaluator
  obtain ⟨I, hI, hIAcc⟩ := representedMap_idealPoint_evaluator
    hS.presentation (euclideanPresentation n) O
    hS.presentation_computable
    (fun x : S.domain => (x : VariableRatioSpace n)) hS.inclusion_represented
  obtain ⟨b, hBudget⟩ := closedDomain_precision_schedule S.ratios A
    (dyadicRadius l / 4) (div_pos (dyadicRadius_pos l) (by norm_num))
  have hi : 0 < k := lt_of_lt_of_le (by decide) S.ratios.card_ge_two
  have hEval := closedDomainApproximateWord_computableIn O F hF j ⟨0, hi⟩
  have hPrec : Primrec (fun w : List (Fin k) => b * (w.length + 1)) :=
    Primrec.nat_mul.comp (Primrec.const b)
      (Primrec.succ.comp Primrec.list_length)
  have hPrecIn := hPrec.computableIn (O := {charOracle O})
  have hidIn := (Computable.id (α := List (Fin k))).computableIn
    (O := {charOracle O})
  have hinput := hidIn.pair hPrecIn
  have hargs := (hEval.comp hinput).pair hPrecIn
  have hdecode := Computable.option_getD
    (Computable.decode (α := Fin n → ℚ))
    (Computable.const (0 : Fin n → ℚ))
  have hhub := (hdecode.computableIn (O := {charOracle O})).comp
    (hI.comp hargs)
  refine ⟨closedDomainRationalHub F I j b,
    hhub.of_eq (fun _ => rfl), ?_⟩
  intro w
  have hδ : (0 : ℝ) < (A.δ : ℝ) := by exact_mod_cast A.δ_pos
  have hB : 0 < (dyadicRadius l / 4) * (A.δ : ℝ) ^ w.length :=
    mul_pos (div_pos (dyadicRadius_pos l) (by norm_num)) (pow_pos hδ _)
  have hword := closedDomainApproximateWord_error_barrier S hS.presentation
    F hFAcc j (b * (w.length + 1))
    ((dyadicRadius l / 4) * (A.δ : ℝ) ^ w.length)
    hB (hBudget w.length) w
  have hambient := hIAcc
    (closedDomainApproximateWord F j w (b * (w.length + 1)))
    (b * (w.length + 1))
  have hcenter :
      (euclideanPresentation n).ι
        (I (closedDomainHubArguments F j b w)) =
      rationalEuclideanPoint (closedDomainRationalHub F I j b w) :=
    euclideanPresentation_center_rationalVector n _
  change dist ((euclideanPresentation n).ι
      (I (closedDomainHubArguments F j b w)))
      (hS.presentation.ι
        (closedDomainApproximateWord F j w (b * (w.length + 1))) :
          VariableRatioSpace n) <
      dyadicRadius (b * (w.length + 1)) at hambient
  rw [hcenter] at hambient
  have hsmall :
      dyadicRadius (b * (w.length + 1)) <
        (dyadicRadius l / 4) * (A.δ : ℝ) ^ w.length := by
    have hnonneg := mul_nonneg S.ratios.maxRatio_pos.le hB.le
    linarith only [hBudget w.length, hnonneg]
  have hwordAmbient :
      dist (hS.presentation.ι
        (closedDomainApproximateWord F j w (b * (w.length + 1))) :
          VariableRatioSpace n)
        (S.wordMap w (hS.presentation.ι j) : VariableRatioSpace n) <
      (dyadicRadius l / 4) * (A.δ : ℝ) ^ w.length := by
    simpa only [Subtype.dist_eq] using hword
  have htriangle := dist_triangle
    (rationalEuclideanPoint (closedDomainRationalHub F I j b w))
    (hS.presentation.ι
      (closedDomainApproximateWord F j w (b * (w.length + 1))) :
        VariableRatioSpace n)
    (S.wordMap w (hS.presentation.ι j) : VariableRatioSpace n)
  have hnonneg : 0 ≤ dyadicRadius l / 2 :=
    div_nonneg (dyadicRadius_pos l).le (by norm_num)
  have hproduct := mul_le_mul_of_nonneg_left
    (variableRatio_rational_product_lower S.ratios A w) hnonneg
  linarith only [htriangle, hambient, hsmall, hwordAmbient, hproduct]

private theorem closedDomain_distance_error
    {X : Type*} [MetricSpace X] (a b x y : X) :
    |dist a b - dist x y| ≤ dist a x + dist b y := by
  have hleft := dist_triangle x a y
  have hleft' := dist_triangle a b y
  have hright := dist_triangle a x b
  have hright' := dist_triangle x y b
  rw [dist_comm x a] at hleft
  rw [dist_comm y b] at hright'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def closedDomainImageDistanceApprox {k : ℕ}
    (M : (ℕ × ℕ) × ℕ → ℚ) (F : Fin k × (ℕ × ℕ) → ℕ)
    (a b : ℕ) (z : Fin k × ℕ) : ℚ :=
  M ((F (z.1, (a, z.2 + 2)), F (z.1, (b, z.2 + 2))), z.2 + 2)

private theorem closedDomainImageDistanceApprox_computable {k : ℕ}
    (O : Set ℕ) (M : (ℕ × ℕ) × ℕ → ℚ)
    (F : Fin k × (ℕ × ℕ) → ℕ)
    (hM : ComputableIn {charOracle O} M)
    (hF : ComputableIn {charOracle O} F) (a b : ℕ) :
    ComputableIn {charOracle O} (closedDomainImageDistanceApprox M F a b) := by
  have hp : Primrec (fun z : Fin k × ℕ => z.2 + 2) :=
    Primrec.nat_add.comp Primrec.snd (Primrec.const 2)
  have hi : Primrec (fun z : Fin k × ℕ => z.1) := Primrec.fst
  have hfirst := hF.comp (hi.computableIn.pair
    ((Computable.const a).computableIn.pair hp.computableIn))
  have hsecond := hF.comp (hi.computableIn.pair
    ((Computable.const b).computableIn.pair hp.computableIn))
  have h := hM.comp ((hfirst.pair hsecond).pair hp.computableIn)
  exact h.of_eq fun _ => rfl

/-- Distances between images of two domain ideal points form a relative
computable real family. Lutz--Mayordomo, Lemma 6.5. -/
theorem ClosedDomainRepresentedIFSIn.image_distances_computableIn
    {n k : ℕ} {O : Set ℕ} {S : ClosedDomainIFS n k}
    (hS : ClosedDomainRepresentedIFSIn O S) (a b : ℕ) :
    IsComputableRealFamilyIn O (fun i : Fin k =>
      dist (S.step i (hS.presentation.ι a))
        (S.step i (hS.presentation.ι b))) := by
  obtain ⟨M, hM, hMErr⟩ := hS.presentation_computable
  obtain ⟨F, hF, hFErr⟩ := hS.generator_evaluator
  refine ⟨closedDomainImageDistanceApprox M F a b,
    closedDomainImageDistanceApprox_computable O M F hM hF a b, ?_⟩
  intro i p
  have hfirst := hFErr i a (p + 2)
  have hsecond := hFErr i b (p + 2)
  have hmetric := hMErr (F (i, (a, p + 2)), F (i, (b, p + 2))) (p + 2)
  have hdist := closedDomain_distance_error
    (hS.presentation.ι (F (i, (a, p + 2))))
    (hS.presentation.ι (F (i, (b, p + 2))))
    (S.step i (hS.presentation.ι a))
    (S.step i (hS.presentation.ι b))
  have hsum :
      |(closedDomainImageDistanceApprox M F a b (i, p) : ℝ) -
          dist (S.step i (hS.presentation.ι a))
            (S.step i (hS.presentation.ι b))| ≤
        |(closedDomainImageDistanceApprox M F a b (i, p) : ℝ) -
          dist (hS.presentation.ι (F (i, (a, p + 2))))
            (hS.presentation.ι (F (i, (b, p + 2))))| +
        |dist (hS.presentation.ι (F (i, (a, p + 2))))
            (hS.presentation.ι (F (i, (b, p + 2)))) -
          dist (S.step i (hS.presentation.ι a))
            (S.step i (hS.presentation.ι b))| := by
    exact abs_sub_le _ _ _
  have hscale : 3 * dyadicRadius (p + 2) < dyadicRadius p := by
    have hdyadic : dyadicRadius (p + 2) = dyadicRadius p / 4 := by
      calc
        dyadicRadius (p + 2) =
            dyadicRadius p * ((2 : ℝ)⁻¹) ^ 2 := by
          simp only [dyadicRadius, pow_add]
        _ = dyadicRadius p / 4 := by
          norm_num; ring
    rw [hdyadic]
    have hp : (0 : ℝ) < dyadicRadius p := dyadicRadius_pos p
    linarith only [hp]
  change |(closedDomainImageDistanceApprox M F a b (i, p) : ℝ) - _| <
    dyadicRadius p
  change |(closedDomainImageDistanceApprox M F a b (i, p) : ℝ) - _| <
    dyadicRadius (p + 2) at hmetric
  have hdistSmall :
      |dist (hS.presentation.ι (F (i, (a, p + 2))))
          (hS.presentation.ι (F (i, (b, p + 2)))) -
        dist (S.step i (hS.presentation.ι a))
          (S.step i (hS.presentation.ι b))| <
        2 * dyadicRadius (p + 2) := by
    linarith only [hdist, hfirst, hsecond]
  calc
    _ ≤ _ := hsum
    _ < dyadicRadius (p + 2) + 2 * dyadicRadius (p + 2) :=
      add_lt_add hmetric hdistSmall
    _ = 3 * dyadicRadius (p + 2) := by ring
    _ < dyadicRadius p := hscale

private def closedDomainProductApprox {α : Type*}
    (u : α × ℕ → ℚ) (v : Unit × ℕ → ℚ) (N : ℕ)
    (z : α × ℕ) : ℚ :=
  u (z.1, z.2 + N) * v ((), z.2 + N)

private theorem closedDomain_boundedFamily_mul_const
    {α : Type*} [Primcodable α] (O : Set ℕ)
    (f : α → ℝ) (y B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ i, |f i| ≤ B)
    (hf : IsComputableRealFamilyIn O f)
    (hy : IsComputableRealIn O y) :
    IsComputableRealFamilyIn O (fun i => f i * y) := by
  obtain ⟨u, hu, hU⟩ := hf
  obtain ⟨v, hv, hV⟩ := hy
  have hpos : 0 < B + |y| + 1 := by positivity
  obtain ⟨N, hN⟩ := exists_dyadicRadius_lt
    (show 0 < 1 / (B + |y| + 1) by positivity)
  have hsmall : (B + |y| + 1) * dyadicRadius N < 1 := by
    have h := (lt_div_iff₀ hpos).mp hN
    simpa only [mul_comm] using h
  have hp : Primrec (fun z : α × ℕ => z.2 + N) :=
    Primrec.nat_add.comp Primrec.snd (Primrec.const N)
  have hi : Primrec (fun z : α × ℕ => z.1) := Primrec.fst
  have hleft := hu.comp (hi.computableIn.pair hp.computableIn)
  have hright := hv.comp ((Computable.const ()).computableIn.pair hp.computableIn)
  have hcomp := computable₂_ratMul.computableIn₂.comp hleft hright
  refine ⟨closedDomainProductApprox u v N, hcomp.of_eq (fun _ => rfl), ?_⟩
  intro i p
  have hδ : dyadicRadius (p + N) ≤ 1 := by
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hUb : |(u (i, p + N) : ℝ)| ≤ B + 1 := by
    have h := abs_add_le ((u (i, p + N) : ℝ) - f i) (f i)
    rw [sub_add_cancel] at h
    have he : |(u (i, p + N) : ℝ) - f i| <
        dyadicRadius (p + N) := by
      simpa only [dyadicRadius] using hU i (p + N)
    linarith only [h, he, hδ, hbound i]
  have hfirst := mul_le_mul_of_nonneg_right hUb
    (abs_nonneg ((v ((), p + N) : ℝ) - y))
  have hfirst' :
      (B + 1) * |(v ((), p + N) : ℝ) - y| <
        (B + 1) * dyadicRadius (p + N) := by
    have h := mul_lt_mul_of_pos_left (hV () (p + N))
      (show 0 < B + 1 by linarith only [hB])
    simpa only [dyadicRadius] using h
  have hsecond :
      |(u (i, p + N) : ℝ) - f i| * |y| ≤
        dyadicRadius (p + N) * |y| := by
    have he : |(u (i, p + N) : ℝ) - f i| ≤
        dyadicRadius (p + N) := by
      simpa only [dyadicRadius] using (hU i (p + N)).le
    exact mul_le_mul_of_nonneg_right he (abs_nonneg y)
  have herror :
      |(closedDomainProductApprox u v N (i, p) : ℝ) - f i * y| <
        (B + |y| + 1) * dyadicRadius (p + N) := by
    have htriangle := abs_add_le
      ((u (i, p + N) : ℝ) * ((v ((), p + N) : ℝ) - y))
      (((u (i, p + N) : ℝ) - f i) * y)
    have heq :
        (u (i, p + N) : ℝ) * ((v ((), p + N) : ℝ) - y) +
          ((u (i, p + N) : ℝ) - f i) * y =
        (closedDomainProductApprox u v N (i, p) : ℝ) - f i * y := by
      simp only [closedDomainProductApprox, Rat.cast_mul]
      ring
    rw [heq, abs_mul, abs_mul] at htriangle
    calc
      _ ≤ (B + 1) * |(v ((), p + N) : ℝ) - y| +
            dyadicRadius (p + N) * |y| :=
        htriangle.trans (add_le_add hfirst hsecond)
      _ < (B + 1) * dyadicRadius (p + N) +
            dyadicRadius (p + N) * |y| :=
        add_lt_add_of_lt_of_le hfirst' le_rfl
      _ = (B + |y| + 1) * dyadicRadius (p + N) := by ring
  have hscale :
      (B + |y| + 1) * dyadicRadius (p + N) < dyadicRadius p := by
    calc
      (B + |y| + 1) * dyadicRadius (p + N) =
          ((B + |y| + 1) * dyadicRadius N) * dyadicRadius p := by
        simp only [dyadicRadius, pow_add]
        ring
      _ < 1 * dyadicRadius p :=
        mul_lt_mul_of_pos_right hsmall (dyadicRadius_pos p)
      _ = dyadicRadius p := one_mul _
  exact herror.trans hscale

/-- Two separated domain ideal points determine an oracle-computable
family of contraction ratios. Lutz--Mayordomo, Lemma 6.5. -/
theorem ClosedDomainRepresentedIFSIn.ratios_computableIn_of_separated
    {n k : ℕ} {O : Set ℕ} {S : ClosedDomainIFS n k}
    (hS : ClosedDomainRepresentedIFSIn O S) (a b : ℕ)
    (hsep : 0 < dist (hS.presentation.ι a) (hS.presentation.ι b)) :
    IsComputableRealFamilyIn O S.ratios.ratio := by
  have hd : IsComputableRealIn O
      (dist (hS.presentation.ι a) (hS.presentation.ι b)) := by
    obtain ⟨M, hM, hMErr⟩ := hS.presentation_computable
    refine ⟨fun z : Unit × ℕ => M ((a, b), z.2), ?_, ?_⟩
    · have hargs := (Computable.const (a, b)).pair
        (Computable.snd (α := Unit) (β := ℕ))
      have h := hM.comp hargs.computableIn
      exact h.of_eq fun _ => rfl
    · intro u p
      exact hMErr (a, b) p
  have hinv : IsComputableRealIn O
      (dist (hS.presentation.ι a) (hS.presentation.ι b))⁻¹ := by
    have h := computableRealIn_rpow_rat O hd hsep (-1 : ℚ)
    simpa only [Rat.cast_neg, Rat.cast_one, Real.rpow_neg_one] using h
  have hnum := hS.image_distances_computableIn a b
  have hbound : ∀ i : Fin k,
      |dist (S.step i (hS.presentation.ι a))
        (S.step i (hS.presentation.ι b))| ≤
        dist (hS.presentation.ι a) (hS.presentation.ι b) := by
    intro i
    rw [abs_of_nonneg dist_nonneg, S.step_dist]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (S.ratios.ratio_lt_one i).le hsep.le
  have hproduct := closedDomain_boundedFamily_mul_const O
    (fun i : Fin k => dist (S.step i (hS.presentation.ι a))
      (S.step i (hS.presentation.ι b)))
    (dist (hS.presentation.ι a) (hS.presentation.ι b))⁻¹
    (dist (hS.presentation.ι a) (hS.presentation.ι b))
    hsep.le hbound hnum hinv
  have heq : (fun i : Fin k =>
      dist (S.step i (hS.presentation.ι a))
        (S.step i (hS.presentation.ι b)) *
        (dist (hS.presentation.ι a) (hS.presentation.ι b))⁻¹) =
      S.ratios.ratio := by
    funext i
    rw [S.step_dist, mul_assoc, mul_inv_cancel₀ hsep.ne', mul_one]
  rw [heq] at hproduct
  exact hproduct

private def closedDomainClampedApprox {k : ℕ}
    (q : Fin k × ℕ → ℚ) (δ : ℚ) (i : Fin k) (t : ℕ) : ℚ :=
  max δ (min (1 - δ) (q (i, t)))

private theorem closedDomain_clamp_error
    (l u x y ε : ℝ) (hl : l ≤ x) (hu : x ≤ u)
    (hε : 0 ≤ ε) (hy : |y - x| ≤ ε) :
    |max l (min u y) - x| ≤ ε := by
  have hlo : x - ε ≤ y := by linarith only [(abs_le.mp hy).1]
  have hhi : y ≤ x + ε := by linarith only [(abs_le.mp hy).2]
  have hlow : x - ε ≤ max l (min u y) :=
    (le_min (by linarith only [hu, hε]) hlo).trans (le_max_right _ _)
  have hhigh : max l (min u y) ≤ x + ε :=
    max_le (by linarith only [hl, hε])
      ((min_le_right u y).trans hhi)
  exact abs_le.mpr ⟨by linarith only [hlow], by linarith only [hhigh]⟩

/-- Relative computability of the ratio family supplies a rational
stopping-approximation table in the same oracle.
Lutz--Mayordomo, Lemma 6.5 and Appendix C. -/
theorem exists_variableRatioApproximation_of_computable_ratios
    {k : ℕ} (O : Set ℕ) (R : VariableRatioSystem k)
    (hR : IsComputableRealFamilyIn O R.ratio) :
    ∃ A : VariableRatioApproximation R,
      VariableRatioApproximationComputableIn O R A := by
  obtain ⟨q, hq, hqErr⟩ := hR
  obtain ⟨δ, hδposReal, hδsmall⟩ := exists_rat_btwn
    (lt_min R.minRatio_pos (sub_pos.mpr R.maxRatio_lt_one))
  have hδpos : (0 : ℚ) < δ := by exact_mod_cast hδposReal
  have hδmin := hδsmall.trans_le (min_le_left _ _)
  have hδmax := hδsmall.trans_le (min_le_right _ _)
  have hlow (i : Fin k) : (δ : ℝ) < R.ratio i :=
    hδmin.trans_le (R.minRatio_le_ratio i)
  have hupp (i : Fin k) : R.ratio i < 1 - (δ : ℝ) := by
    linarith only [R.ratio_le_maxRatio i, hδmax]
  have hk : 0 < k := lt_of_lt_of_le (by decide) R.card_ge_two
  have hδorder : δ ≤ 1 - δ := by
    have h := ((hlow ⟨0, hk⟩).trans (hupp ⟨0, hk⟩)).le
    exact_mod_cast h
  have hmin := ComputableReals.primrec_ratMin.to_comp.computableIn₂.comp
    (Computable.const (1 - δ)).computableIn hq
  have hmax := ComputableReals.primrec_ratMax.to_comp.computableIn₂.comp
    (Computable.const δ).computableIn hmin
  refine ⟨⟨δ, hδpos, hlow, hupp, closedDomainClampedApprox q δ,
    ?_, ?_, ?_⟩, ?_⟩
  · intro i t
    exact le_max_left _ _
  · intro i t
    exact max_le hδorder (min_le_left _ _)
  · intro i t
    have h := closedDomain_clamp_error (δ : ℝ) (1 - (δ : ℝ))
      (R.ratio i) (q (i, t) : ℝ) ((2 : ℝ)⁻¹ ^ t)
      (hlow i).le (hupp i).le (by positivity) (hqErr i t).le
    simpa only [closedDomainClampedApprox, Rat.cast_max, Rat.cast_min,
      Rat.cast_sub, Rat.cast_one] using h
  · exact hmax.of_eq fun _ => rfl

/-- A dense domain presentation supplies an interior center and a dyadic
scale which also bounds the diameter of the OSC witness.
Lutz--Mayordomo, Section 2, Lemma 6.4 and Theorem 6.6. -/
theorem ClosedDomainOSC.exists_presentation_inner_scale
    {n k : ℕ} {S : ClosedDomainIFS n k}
    {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC S G) (P : Presentation S.domain) :
    ∃ (j l : ℕ),
      Metric.ball (P.ι j : VariableRatioSpace n) ((2 : ℝ)⁻¹ ^ l) ⊆ G ∧
      Metric.diam G ≤ (2 : ℝ) ^ l := by
  obtain ⟨x, hx⟩ := hOSC.nonemptyG
  obtain ⟨ε, hε, hεG⟩ := (Metric.isOpen_iff.mp hOSC.openG) x hx
  have hεhalf : 0 < ε / 2 := by positivity
  obtain ⟨j, hj⟩ :=
    (Metric.denseRange_iff.mp P.dense)
      ⟨x, hOSC.domainG hx⟩ (ε / 2) hεhalf
  have hq : dist (P.ι j : VariableRatioSpace n) x < ε / 2 := by
    simpa only [Subtype.dist_eq, dist_comm] using hj
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hεhalf
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hsmall : Metric.ball (P.ι j : VariableRatioSpace n)
      ((2 : ℝ)⁻¹ ^ m) ⊆ G := by
    intro y hy
    apply hεG
    have hdist := Metric.mem_ball.mp hy
    have htri := dist_triangle y (P.ι j : VariableRatioSpace n) x
    exact Metric.mem_ball.mpr (by linarith only [htri, hdist, hq, hm])
  have hDpos : 0 < max 1 (Metric.diam G) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.logb 2 (max 1 (Metric.diam G)))
  have hpowN : max 1 (Metric.diam G) < (2 : ℝ) ^ N := by
    have h := (Real.logb_lt_iff_lt_rpow
      (by norm_num : (1 : ℝ) < 2) hDpos).mp hN
    simpa only [Real.rpow_natCast] using h
  refine ⟨j, max N m, ?_, ?_⟩
  · intro y hy
    apply hsmall
    apply Metric.mem_ball.mpr
    have hmon : (2 : ℝ)⁻¹ ^ max N m ≤ (2 : ℝ)⁻¹ ^ m :=
      pow_le_pow_of_le_one
        (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ ≤ 1)
        (Nat.le_max_right N m)
    exact (Metric.mem_ball.mp hy).trans_le hmon
  · exact (le_max_right 1 (Metric.diam G)).trans
      (hpowN.le.trans (pow_le_pow_right₀
        (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_max_left N m)))

private def closedDomainCoordinateDirection {n k : ℕ}
    (S : ClosedDomainIFS n k) : VariableRatioSpace n :=
  EuclideanSpace.basisFun (Fin n) ℝ ⟨0, S.dimension_pos⟩

private theorem closedDomainCoordinateDirection_norm {n k : ℕ}
    (S : ClosedDomainIFS n k) :
    ‖closedDomainCoordinateDirection S‖ = 1 := by
  exact (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one ⟨0, S.dimension_pos⟩

/-- Ambient openness supplies two separated ideal points in any
dense presentation of the closed domain.
Lutz--Mayordomo, Section 2 and Lemma 6.5. -/
theorem ClosedDomainOSC.exists_separated_presentation_points
    {n k : ℕ} {S : ClosedDomainIFS n k}
    {G : Set (VariableRatioSpace n)}
    (hOSC : ClosedDomainOSC S G) (P : Presentation S.domain) :
    ∃ i j : ℕ, 0 < dist (P.ι i) (P.ι j) := by
  obtain ⟨i, l, hball, hdiam⟩ := hOSC.exists_presentation_inner_scale P
  have hrad : 0 < (2 : ℝ)⁻¹ ^ l := by positivity
  have hhalf : 0 < ((2 : ℝ)⁻¹ ^ l) / 2 := by positivity
  have hoffset :
      dist ((P.ι i : VariableRatioSpace n) +
        (((2 : ℝ)⁻¹ ^ l) / 2) • closedDomainCoordinateDirection S)
        (P.ι i : VariableRatioSpace n) = ((2 : ℝ)⁻¹ ^ l) / 2 := by
    rw [dist_eq_norm]
    have hsub :
        (P.ι i : VariableRatioSpace n) +
            (((2 : ℝ)⁻¹ ^ l) / 2) • closedDomainCoordinateDirection S -
            (P.ι i : VariableRatioSpace n) =
          (((2 : ℝ)⁻¹ ^ l) / 2) • closedDomainCoordinateDirection S := by abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hhalf,
      closedDomainCoordinateDirection_norm, mul_one]
  have hpointG :
      (P.ι i : VariableRatioSpace n) +
        (((2 : ℝ)⁻¹ ^ l) / 2) • closedDomainCoordinateDirection S ∈ G := by
    apply hball
    apply Metric.mem_ball.mpr
    rw [hoffset]
    linarith only [hrad]
  obtain ⟨j, hj⟩ :=
    (Metric.denseRange_iff.mp P.dense)
      ⟨(P.ι i : VariableRatioSpace n) +
          (((2 : ℝ)⁻¹ ^ l) / 2) • closedDomainCoordinateDirection S,
        hOSC.domainG hpointG⟩
      (((2 : ℝ)⁻¹ ^ l) / 4) (by positivity)
  refine ⟨i, j, dist_pos.mpr ?_⟩
  intro heq
  have hj' :
      dist (P.ι j : VariableRatioSpace n)
        ((P.ι i : VariableRatioSpace n) +
          (((2 : ℝ)⁻¹ ^ l) / 2) • closedDomainCoordinateDirection S) <
            ((2 : ℝ)⁻¹ ^ l) / 4 := by
    simpa only [Subtype.dist_eq, dist_comm] using hj
  rw [← heq, dist_comm, hoffset] at hj'
  linarith only [hrad, hj']

end

end Kolmogorov.PointToSet
