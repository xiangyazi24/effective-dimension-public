/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.VariableRatioCylinders
import EffectiveDimension.SelfSimilar.VariableRatioStoppingBounds
import EffectiveDimension.SelfSimilar.EqualRatioDecoder
import KolmogorovMathlib.PointToSet.ComputableMetric.Presentation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Represented similarities, rational hubs and stopping information

Computable Euclidean presentations give total rational approximations
to represented generator maps. The finite compositions of such
approximations converge at a precision selected from a positive
rational lower contraction margin. Enlarging the geometric OSC
scale accounts for the diameter of the open witness.

Lutz–Mayordomo (2008), Lemma 4.4 and Theorem 4.6.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter Metric Set
open scoped Topology Computability ENNReal BigOperators

noncomputable section

/-- A variable-ratio family is represented relative to the oracle:
the Euclidean presentation and every generator are computable in
the rational-name representation.
Lutz–Mayordomo (2008), Theorem 4.6. -/
def VariableRatioRepresentedIFSIn {n k : ℕ}
    (A : Set ℕ) (S : VariableRatioIFS n k) : Prop :=
  ComputablePresentationIn (euclideanPresentation n) A ∧
    ∀ i : Fin k,
      IsRepresentedMapIn (euclideanPresentation n)
        (euclideanPresentation n) A (S.step i)

/-- A single enlarged exponent simultaneously controls the inner
dyadic ball and the diameter of an OSC witness.
Lutz–Mayordomo (2008), Theorem 4.6. -/
structure VariableRatioOSCScaleGeometry {n k : ℕ}
    (S : VariableRatioIFS n k)
    (G : Set (VariableRatioSpace n))
    (g : VariableRatioOSCGeometry S G) where
  l : ℕ
  D : ℝ
  inner_ball :
    Metric.ball (rationalEuclideanPoint g.q₀)
      ((2 : ℝ)⁻¹ ^ l) ⊆ G
  diameter_bound : Metric.diam G ≤ D
  D_ge_one : 1 ≤ D
  D_le_two_pow : D ≤ (2 : ℝ) ^ l

/-- An enlarged dyadic OSC scale exists for every bounded open
OSC witness, with the exponent chosen before words and precision.
Lutz–Mayordomo (2008), Lemma 4.4. -/
theorem VariableRatioOSCScaleGeometry.exists {n k : ℕ}
    {S : VariableRatioIFS n k}
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (hOSC : VariableRatioOSC S G) :
    Nonempty (VariableRatioOSCScaleGeometry S G g) := by
  have hBounded : Metric.ediam G ≠ ⊤ :=
    Metric.isBounded_iff_ediam_ne_top.mp hOSC.boundedG
  let D : ℝ := max 1 (Metric.diam G)
  have hD : 1 ≤ D := le_max_left _ _
  have hdiam : Metric.diam G ≤ D := le_max_right _ _
  have hDpos : 0 < D :=
    (by norm_num : (0 : ℝ) < 1).trans_le hD
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.logb 2 D)
  have hpowN : D < (2 : ℝ) ^ N := by
    have h := (Real.logb_lt_iff_lt_rpow
      (by norm_num : (1 : ℝ) < 2) hDpos).mp hN
    simpa only [Real.rpow_natCast] using h
  let l : ℕ := max N g.l
  have hNle : N ≤ l := Nat.le_max_left _ _
  have hl0 : g.l ≤ l := Nat.le_max_right _ _
  have hpowL : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ l :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hNle
  have hHalf :
      (2 : ℝ)⁻¹ ^ l ≤ (2 : ℝ)⁻¹ ^ g.l :=
    pow_le_pow_of_le_one
      (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ ≤ 1) hl0
  refine ⟨⟨l, D, ?_, hdiam, hD, hpowN.le.trans hpowL⟩⟩
  intro z hz
  apply g.inner_ball
  exact Metric.mem_ball.mpr
    ((Metric.mem_ball.mp hz).trans_le hHalf)

/-- A rational hub is accurate inside the contracted dyadic
inner-ball scale of every word.
Lutz–Mayordomo (2008), Lemma 4.4. -/
def VariableRatioHubAccurate {n k : ℕ}
    {S : VariableRatioIFS n k}
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hub : List (Fin k) → Fin n → ℚ) : Prop :=
  ∀ w,
    dist (rationalEuclideanPoint (hub w))
      (variableRatioWordMap S w (rationalEuclideanPoint g.q₀)) <
        (((2 : ℝ)⁻¹ ^ scale.l) / 2) *
          variableWordRatio S.ratios w

/-- A represented generator can be evaluated with arbitrarily small
dyadic error on rational ideal points.
Lutz–Mayordomo (2008), Theorem 4.6, computable maps. -/
theorem variableRatio_generator_rational_evaluator
    {n k : ℕ} (A : Set ℕ) (S : VariableRatioIFS n k)
    (hS : VariableRatioRepresentedIFSIn A S)
    (i : Fin k) :
    ∃ F : (Fin n → ℚ) × ℕ → (Fin n → ℚ),
      ComputableIn {charOracle A} F ∧
      ∀ (q : Fin n → ℚ) (p : ℕ),
        dist (rationalEuclideanPoint (F (q, p)))
          (S.step i (rationalEuclideanPoint q)) <
            dyadicRadius p := by
  obtain ⟨E, hE, hEval⟩ :=
    eval_computable_names_uniform
      (euclideanPresentation n) (euclideanPresentation n)
      A hS.1 (S.step i) (hS.2 i)
  obtain ⟨idx, hidx, hidx_spec⟩ :=
    equalRatio_rational_name_index A n
  let args : (Fin n → ℚ) × ℕ → ℕ × ℕ :=
    fun z => (idx z.1, z.2)
  have hargs : ComputableIn {charOracle A} args := by
    have h := (hidx.computableIn.comp
      (ComputableIn.fst :
        ComputableIn {charOracle A}
          (fun z : (Fin n → ℚ) × ℕ => z.1))).pair
      (ComputableIn.snd :
        ComputableIn {charOracle A}
          (fun z : (Fin n → ℚ) × ℕ => z.2))
    exact h.of_eq (fun _ => rfl)
  let P : (Fin n → ℚ) × ℕ →. ℕ := fun z => E (args z)
  have hP : PartrecIn {charOracle A} P := hE.comp hargs
  have hdom (z : (Fin n → ℚ) × ℕ) : (P z).Dom := by
    let q := z.1
    let a : ℕ → ℕ := fun _ => equalRatioRationalIndex q
    have ha : IsCauchyName (euclideanPresentation n)
        (rationalEuclideanPoint q) a := by
      intro p
      rw [show (euclideanPresentation n).ι (a p) =
        rationalEuclideanPoint q from equalRatioRationalIndex_center q]
      rw [dist_self]
      exact dyadicRadius_pos p
    have he : ∀ p, a p ∈ oracleEval A (idx q) p :=
      fun p => hidx_spec q p
    obtain ⟨j, hj, _⟩ :=
      hEval (rationalEuclideanPoint q) a (idx q) ha he z.2
    exact Part.dom_iff_mem.mpr ⟨j, hj⟩
  let val : (Fin n → ℚ) × ℕ → ℕ :=
    fun z => (P z).get (hdom z)
  have hval : ComputableIn {charOracle A} val :=
    PartrecIn.of_eq_tot hP (fun z => Part.get_mem (hdom z))
  let decode : ℕ → (Fin n → ℚ) := fun j =>
    (@Encodable.decode (Fin n → ℚ)
      (@Primcodable.toEncodable _ _) j).getD 0
  have hdecode : Computable decode :=
    Computable.option_getD Computable.decode (Computable.const 0)
  let F : (Fin n → ℚ) × ℕ → (Fin n → ℚ) :=
    fun z => decode (val z)
  refine ⟨F, hdecode.computableIn.comp hval, ?_⟩
  intro q p
  let a : ℕ → ℕ := fun _ => equalRatioRationalIndex q
  have ha : IsCauchyName (euclideanPresentation n)
      (rationalEuclideanPoint q) a := by
    intro t
    rw [show (euclideanPresentation n).ι (a t) =
      rationalEuclideanPoint q from equalRatioRationalIndex_center q]
    simp only [dist_self]
    exact dyadicRadius_pos t
  have he : ∀ t, a t ∈ oracleEval A (idx q) t :=
    hidx_spec q
  obtain ⟨j, hj, hdist⟩ :=
    hEval (rationalEuclideanPoint q) a (idx q) ha he p
  have hjval : val (q, p) = j :=
    Part.mem_unique (Part.get_mem (hdom (q, p))) hj
  have hcenter :
      (euclideanPresentation n).ι j = rationalEuclideanPoint (decode j) :=
    euclideanPresentation_center_rationalVector n j
  change dist (rationalEuclideanPoint (decode (val (q, p))))
      (S.step i (rationalEuclideanPoint q)) < dyadicRadius p
  rw [hjval, ← hcenter]
  exact hdist

private theorem variableRatio_relative_list_ofFn
    {O : Set (ℕ →. ℕ)}
    {α β : Type*} [Primcodable α] [Primcodable β] :
    ∀ (k : ℕ) (f : Fin k → α → β),
      (∀ i, ComputableIn O (f i)) →
      ComputableIn O
        (fun a : α => List.ofFn (fun i : Fin k => f i a)) := by
  intro k
  induction k with
  | zero =>
      intro f hf
      simpa only [List.ofFn_zero] using
        ((Computable.const ([] : List β)).computableIn (O := O))
  | succ k ih =>
      intro f hf
      have hhead : ComputableIn O (f 0) := hf 0
      have htail :
          ComputableIn O
            (fun a : α => List.ofFn
              (fun i : Fin k => f i.succ a)) :=
        ih (fun i : Fin k => f i.succ) (fun i => hf i.succ)
      have hcons :=
        Computable.list_cons.computableIn₂.comp hhead htail
      exact hcons.of_eq (fun a => by
        simp only [List.ofFn_succ])

private theorem variableRatio_relative_finite_choice
    {O : Set (ℕ →. ℕ)}
    {α β : Type*} [Primcodable α] [Primcodable β]
    [Inhabited β]
    (k : ℕ) (f : Fin k → α → β)
    (hf : ∀ i, ComputableIn O (f i)) :
    ComputableIn O (fun z : Fin k × α => f z.1 z.2) := by
  have hlist :=
    (variableRatio_relative_list_ofFn k f hf).comp
      (ComputableIn.snd :
        ComputableIn O (fun z : Fin k × α => z.2))
  have hidx :=
    (Primrec.fin_val.to_comp.computableIn).comp
      (ComputableIn.fst :
        ComputableIn O (fun z : Fin k × α => z.1))
  have hget :=
    (Primrec.list_getD (default : β)).to_comp.computableIn₂.comp
      hlist hidx
  refine hget.of_eq ?_
  intro ⟨i, a⟩
  have hbound :
      i.val < (List.ofFn (fun j : Fin k => f j a)).length := by
    simp
  rw [List.getD_eq_getElem
    (List.ofFn (fun j : Fin k => f j a)) (default : β) hbound]
  simp only [List.getElem_ofFn]

/-- A finite family of represented variable-ratio generators has
one oracle-computable evaluator with the letter in the input.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatio_generator_family_evaluator
    {n k : ℕ} (A : Set ℕ) (S : VariableRatioIFS n k)
    (hS : VariableRatioRepresentedIFSIn A S) :
    ∃ F : Fin k × ((Fin n → ℚ) × ℕ) → (Fin n → ℚ),
      ComputableIn {charOracle A} F ∧
      ∀ (i : Fin k) (q : Fin n → ℚ) (p : ℕ),
        dist (rationalEuclideanPoint (F (i, (q, p))))
          (S.step i (rationalEuclideanPoint q)) <
            dyadicRadius p := by
  classical
  have hChoose (i : Fin k) :
      ∃ F : (Fin n → ℚ) × ℕ → (Fin n → ℚ),
        ComputableIn {charOracle A} F ∧
        ∀ (q : Fin n → ℚ) (p : ℕ),
          dist (rationalEuclideanPoint (F (q, p)))
            (S.step i (rationalEuclideanPoint q)) <
              dyadicRadius p :=
    variableRatio_generator_rational_evaluator A S hS i
  let f : Fin k → ((Fin n → ℚ) × ℕ) → (Fin n → ℚ) :=
    fun i => Classical.choose (hChoose i)
  have hf : ∀ i, ComputableIn {charOracle A} (f i) :=
    fun i => (Classical.choose_spec (hChoose i)).1
  have huniform :=
    variableRatio_relative_finite_choice k f hf
  refine ⟨fun z => f z.1 z.2, huniform, ?_⟩
  intro i q p
  exact (Classical.choose_spec (hChoose i)).2 q p

/-- The rational finite-word evaluator has error below any
contraction-invariant budget.
Lutz–Mayordomo (2008), Theorem 4.6, finite compositions. -/
theorem variableRatioApproximateWord_error_barrier
    {n k : ℕ} (S : VariableRatioIFS n k)
    (F : Fin k × ((Fin n → ℚ) × ℕ) → (Fin n → ℚ))
    (hF : ∀ (i : Fin k) (q : Fin n → ℚ) (p : ℕ),
      dist (rationalEuclideanPoint (F (i, (q, p))))
        (S.step i (rationalEuclideanPoint q)) < dyadicRadius p)
    (q₀ : Fin n → ℚ) (p : ℕ) (B : ℝ)
    (hB : 0 < B)
    (hbudget : dyadicRadius p +
      S.ratios.maxRatio * B < B)
    (w : List (Fin k)) :
    dist (rationalEuclideanPoint (equalRatioApproximateWord F q₀ w p))
      (variableRatioWordMap S w (rationalEuclideanPoint q₀)) < B := by
  induction w with
  | nil =>
      simpa only [equalRatioApproximateWord, List.foldr_nil,
        variableRatioWordMap_nil, dist_self] using hB
  | cons i w ih =>
      let q := equalRatioApproximateWord F q₀ w p
      have hstep := hF i q p
      have hcontract := S.step_dist i
        (rationalEuclideanPoint q)
        (variableRatioWordMap S w (rationalEuclideanPoint q₀))
      have hc : 0 < S.ratios.ratio i := S.ratios.ratio_pos i
      have hmul :
          S.ratios.ratio i *
            dist (rationalEuclideanPoint q)
              (variableRatioWordMap S w (rationalEuclideanPoint q₀)) <
          S.ratios.ratio i * B :=
        mul_lt_mul_of_pos_left (by simpa only [q] using ih) hc
      have hfactor :
          S.ratios.ratio i * B ≤ S.ratios.maxRatio * B :=
        mul_le_mul_of_nonneg_right
          (S.ratios.ratio_le_maxRatio i) hB.le
      change
        dist (rationalEuclideanPoint (F (i, (q, p))))
          (S.step i
            (variableRatioWordMap S w (rationalEuclideanPoint q₀))) < B
      calc
        dist (rationalEuclideanPoint (F (i, (q, p))))
            (S.step i (variableRatioWordMap S w
              (rationalEuclideanPoint q₀))) ≤
          dist (rationalEuclideanPoint (F (i, (q, p))))
            (S.step i (rationalEuclideanPoint q)) +
          dist (S.step i (rationalEuclideanPoint q))
            (S.step i (variableRatioWordMap S w
              (rationalEuclideanPoint q₀))) :=
          dist_triangle _ _ _
        _ < dyadicRadius p + S.ratios.maxRatio * B := by
          rw [hcontract]
          linarith only [hstep, hmul, hfactor]
        _ < B := hbudget

/-- The rational lower bound in the stopping approximation gives
a computable lower bound for every word contraction product.
Lutz–Mayordomo (2008), Appendix C. -/
theorem variableRatio_rational_product_lower
    {k : ℕ} (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (w : List (Fin k)) :
    (A.δ : ℝ) ^ w.length ≤ variableWordRatio S w := by
  have hδ : (0 : ℝ) ≤ (A.δ : ℝ) := by
    exact_mod_cast A.δ_pos.le
  induction w with
  | nil =>
      simp [variableWordRatio]
  | cons i w ih =>
      change (A.δ : ℝ) ^ (w.length + 1) ≤
        S.ratio i * variableWordRatio S w
      rw [pow_succ]
      calc
        (A.δ : ℝ) ^ w.length * (A.δ : ℝ) =
            (A.δ : ℝ) * (A.δ : ℝ) ^ w.length := by ring
        _ ≤ S.ratio i * variableWordRatio S w :=
          mul_le_mul (A.lower i).le ih
            (pow_nonneg hδ _) (S.ratio_pos i).le

/-- A fixed linear dyadic precision schedule gives per-word
errors smaller than the contracted inner-ball margin.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatio_uniform_hub_precision
    {n k : ℕ} (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g) :
    ∃ b : ℕ, ∀ m : ℕ,
      dyadicRadius (b * (m + 1)) +
        S.ratios.maxRatio *
          (((2 : ℝ)⁻¹ ^ scale.l / 2) * (A.δ : ℝ) ^ m) <
        ((2 : ℝ)⁻¹ ^ scale.l / 2) * (A.δ : ℝ) ^ m := by
  have hδ : (0 : ℝ) < (A.δ : ℝ) := by
    exact_mod_cast A.δ_pos
  have hmax : S.ratios.maxRatio < 1 :=
    S.ratios.maxRatio_lt_one
  let a : ℝ := ((2 : ℝ)⁻¹ ^ scale.l) / 2
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  have hsmallTarget : 0 < a * (1 - S.ratios.maxRatio) :=
    mul_pos ha (sub_pos.mpr hmax)
  obtain ⟨b, hb⟩ :=
    exists_dyadicRadius_lt (lt_min hsmallTarget hδ)
  refine ⟨b, ?_⟩
  intro m
  have hbpos : 0 < dyadicRadius b := dyadicRadius_pos b
  have hbδ : dyadicRadius b ≤ (A.δ : ℝ) :=
    (hb.trans_le (min_le_right _ _)).le
  have hbSmall : dyadicRadius b < a * (1 - S.ratios.maxRatio) :=
    hb.trans_le (min_le_left _ _)
  have hpowers :
      (dyadicRadius b) ^ m ≤ (A.δ : ℝ) ^ m :=
    pow_le_pow_left₀ hbpos.le hbδ m
  have hδpow : 0 < (A.δ : ℝ) ^ m := pow_pos hδ m
  have hbudget1 :
      dyadicRadius (b * (m + 1)) ≤
        dyadicRadius b * (A.δ : ℝ) ^ m := by
    have hpow :
        dyadicRadius (b * (m + 1)) =
          dyadicRadius b * (dyadicRadius b) ^ m := by
      simp only [dyadicRadius, pow_mul, pow_succ]
      ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_left hpowers hbpos.le
  have hbudget2 :
      dyadicRadius b * (A.δ : ℝ) ^ m <
        a * (1 - S.ratios.maxRatio) * (A.δ : ℝ) ^ m :=
    mul_lt_mul_of_pos_right hbSmall hδpow
  have hidentity :
      a * (1 - S.ratios.maxRatio) * (A.δ : ℝ) ^ m +
        S.ratios.maxRatio * (a * (A.δ : ℝ) ^ m) =
      a * (A.δ : ℝ) ^ m := by ring
  change dyadicRadius (b * (m + 1)) +
        S.ratios.maxRatio * (a * (A.δ : ℝ) ^ m) <
      a * (A.δ : ℝ) ^ m
  linarith only [hbudget1, hbudget2, hidentity]

/-- Represented generators have a single relative computable
rational hub lying in the interior of every word's OSC ball.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatio_exists_computable_hub
    {n k : ℕ} (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hS : VariableRatioRepresentedIFSIn O S) :
    ∃ hub : List (Fin k) → Fin n → ℚ,
      ComputableIn {charOracle O} hub ∧
      VariableRatioHubAccurate g scale hub := by
  obtain ⟨F, hF, hAcc⟩ :=
    variableRatio_generator_family_evaluator O S hS
  obtain ⟨b, hBudget⟩ :=
    variableRatio_uniform_hub_precision S A g scale
  let i₀ : Fin k :=
    ⟨0, by have h := S.ratios.card_ge_two; omega⟩
  have hEval :
      ComputableIn {charOracle O}
        (fun z : List (Fin k) × ℕ =>
          equalRatioApproximateWord F g.q₀ z.1 z.2) :=
    equalRatioApproximateWord_computable O F hF g.q₀ i₀
  have hPrec :
      Computable (fun w : List (Fin k) =>
        b * (w.length + 1)) := by
    have hl : Computable (@List.length (Fin k)) :=
      Computable.list_length
    have hs : Computable (fun w : List (Fin k) =>
        w.length + 1) :=
      Computable.succ.comp hl
    exact (Primrec.nat_mul.to_comp.comp
      (Computable.const b) hs)
  let hub : List (Fin k) → Fin n → ℚ :=
    fun w => equalRatioApproximateWord F g.q₀ w (b * (w.length + 1))
  have hComp : ComputableIn {charOracle O} hub := by
    have hinput : ComputableIn {charOracle O}
        (fun w : List (Fin k) => (w, b * (w.length + 1))) :=
      (Computable.id :
        Computable (fun w : List (Fin k) => w)).computableIn.pair
        hPrec.computableIn
    exact hEval.comp hinput
  refine ⟨hub, hComp, ?_⟩
  intro w
  let B : ℝ :=
    (((2 : ℝ)⁻¹ ^ scale.l) / 2) * (A.δ : ℝ) ^ w.length
  have hδ : (0 : ℝ) < (A.δ : ℝ) := by
    exact_mod_cast A.δ_pos
  have hB : 0 < B := by
    dsimp only [B]
    positivity
  have hbudget :
      dyadicRadius (b * (w.length + 1)) +
        S.ratios.maxRatio * B < B := by
    simpa only [B] using hBudget w.length
  have hWord :=
    variableRatioApproximateWord_error_barrier
      S F hAcc g.q₀ (b * (w.length + 1)) B
      hB hbudget w
  have hLower := variableRatio_rational_product_lower S.ratios A w
  have hTarget :
      B ≤ (((2 : ℝ)⁻¹ ^ scale.l) / 2) *
        variableWordRatio S.ratios w :=
    mul_le_mul_of_nonneg_left hLower (by positivity)
  exact hWord.trans_le hTarget

private theorem variableStoppingThreshold_cast (r m₀ : ℕ) :
    (variableStoppingThreshold r m₀ : ℝ) =
      (2 : ℝ)⁻¹ ^ r - (2 : ℝ)⁻¹ ^ (r + m₀) := by
  simp [variableStoppingThreshold]

private theorem two_mul_half_pow_succ (n : ℕ) :
    2 * (2 : ℝ)⁻¹ ^ (n + 1) = (2 : ℝ)⁻¹ ^ n := by
  rw [pow_succ]
  calc
    2 * ((2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹) =
        (2 * (2 : ℝ)⁻¹) * (2 : ℝ)⁻¹ ^ n := by ring
    _ = (2 : ℝ)⁻¹ ^ n := by norm_num


/-- Crossing words satisfy the uniform strict ratio band obtained
from the rational stopping threshold and a fixed safety margin.
Lutz–Mayordomo (2008), Lemma 4.5(iii). -/
theorem variableStoppingCrossing_ratio_band {k : ℕ}
    (S : VariableRatioSystem k)
    (A : VariableRatioApproximation S)
    (d α : ℝ) (m₀ : ℕ)
    (hm₀ : StoppingSafetyMargin S d α m₀)
    (r : ℕ) (w : List (Fin k))
    (hw : VariableStoppingCrossing S A m₀ r w) :
    (2 : ℝ)⁻¹ ^ r * (2 : ℝ) ^ (-(α / d)) <
        variableWordRatio S w ∧
      variableWordRatio S w < (2 : ℝ)⁻¹ ^ r := by
  have hlenpos : 0 < w.length := by
    cases w with
    | nil =>
        have hstopNil :
            (1 : ℚ) ≤ variableStoppingThreshold r m₀ := by
          simpa [variableWordProductApprox] using hw.1
        have hstopR :
            (1 : ℝ) ≤ (variableStoppingThreshold r m₀ : ℝ) := by
          exact_mod_cast hstopNil
        have htheta : (variableStoppingThreshold r m₀ : ℝ) < 1 := by
          rw [variableStoppingThreshold_cast]
          have hpowle : (2 : ℝ)⁻¹ ^ r ≤ 1 := by
            simpa only [pow_zero] using
              (pow_le_pow_of_le_one
                (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
                (by norm_num : (2 : ℝ)⁻¹ ≤ 1) (Nat.zero_le r))
          have hpos :
              0 < (2 : ℝ)⁻¹ ^ (r + m₀) :=
            pow_pos (by norm_num) _
          nlinarith
        linarith
    | cons i w =>
        simp
  have hE :
      2 * (2 : ℝ)⁻¹ ^ (r + m₀ + 1) =
        (2 : ℝ)⁻¹ ^ (r + m₀) := by
    simpa [Nat.add_assoc] using two_mul_half_pow_succ (r + m₀)
  have hprev : w.length - 1 < w.length := by omega
  have hprevApprox :=
    hw.2 (w.length - 1) hprev
  have hprevErr :=
    variableWordProductApprox_error_lt S A
      (w.take (w.length - 1)) (r + m₀ + 1)
  have hprevCast :
      (variableStoppingThreshold r m₀ : ℝ) <
        ((variableWordProductApprox S A
          (w.take (w.length - 1)) (r + m₀ + 1) : ℚ) : ℝ) := by
    exact_mod_cast hprevApprox
  have hprevLow := (abs_lt.mp hprevErr).2
  have hfactor :
      (variableStoppingThreshold r m₀ : ℝ) -
          (2 : ℝ)⁻¹ ^ (r + m₀) =
        (2 : ℝ)⁻¹ ^ r *
          (1 - 2 * (2 : ℝ)⁻¹ ^ m₀) := by
    rw [variableStoppingThreshold_cast, pow_add]
    ring
  have hprevRatio :
      (2 : ℝ)⁻¹ ^ r *
          (1 - 2 * (2 : ℝ)⁻¹ ^ m₀) <
        variableWordRatio S (w.take (w.length - 1)) := by
    have htmp :
        (variableStoppingThreshold r m₀ : ℝ) -
            (2 : ℝ)⁻¹ ^ (r + m₀) <
          variableWordRatio S (w.take (w.length - 1)) := by
      rw [hE] at hprevLow
      linarith
    rw [hfactor] at htmp
    exact htmp
  have htailLen :
      (w.drop (w.length - 1)).length = 1 := by
    simp [List.length_drop]
    omega
  have htail :
      S.minRatio ≤ variableWordRatio S (w.drop (w.length - 1)) := by
    have h := (variableWordRatio_bounds S
      (w.drop (w.length - 1))).1
    rw [htailLen] at h
    simpa using h
  have hprevPos :
      0 < variableWordRatio S (w.take (w.length - 1)) :=
    variableWordRatio_pos S _
  have hdecomp :
      variableWordRatio S w =
        variableWordRatio S (w.take (w.length - 1)) *
          variableWordRatio S (w.drop (w.length - 1)) := by
    calc
      variableWordRatio S w =
          variableWordRatio S
            (w.take (w.length - 1) ++ w.drop (w.length - 1)) := by
              rw [List.take_append_drop]
      _ = variableWordRatio S (w.take (w.length - 1)) *
            variableWordRatio S (w.drop (w.length - 1)) :=
        variableWordRatio_append S _ _
  have hprod :
      (2 : ℝ)⁻¹ ^ r *
          (1 - 2 * (2 : ℝ)⁻¹ ^ m₀) * S.minRatio <
        variableWordRatio S w := by
    calc
      _ < variableWordRatio S (w.take (w.length - 1)) *
          S.minRatio :=
        mul_lt_mul_of_pos_right hprevRatio S.minRatio_pos
      _ ≤ variableWordRatio S (w.take (w.length - 1)) *
          variableWordRatio S (w.drop (w.length - 1)) :=
        mul_le_mul_of_nonneg_left htail (le_of_lt hprevPos)
      _ = variableWordRatio S w := hdecomp.symm
  have hsafe := hm₀.2
  have hscaled :
      (2 : ℝ)⁻¹ ^ r * (2 : ℝ) ^ (-(α / d)) <
        (2 : ℝ)⁻¹ ^ r *
          (S.minRatio * (1 - 2 * (2 : ℝ)⁻¹ ^ m₀)) :=
    mul_lt_mul_of_pos_left hsafe
      (pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) r)
  have hupper := variableStoppingCrossing_ratio_lt S A m₀ r w hw
  constructor
  · calc
      (2 : ℝ)⁻¹ ^ r * (2 : ℝ) ^ (-(α / d)) <
          (2 : ℝ)⁻¹ ^ r *
            (S.minRatio * (1 - 2 * (2 : ℝ)⁻¹ ^ m₀)) := hscaled
      _ = (2 : ℝ)⁻¹ ^ r *
            (1 - 2 * (2 : ℝ)⁻¹ ^ m₀) * S.minRatio := by ring
      _ < variableWordRatio S w := hprod
  · exact hupper


end

end Kolmogorov.PointToSet
