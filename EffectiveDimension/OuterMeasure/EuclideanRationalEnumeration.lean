/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.RationalStageSemantics
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Enumeration on rational Euclidean points

Natural program indices and the diagonal window formula give the Euclidean
form of the checked enumeration. The ambient outer measure is defined on all
sets, without a measurability premise.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter
open scoped Topology
open scoped ENNReal

/-- Decode a natural program index, using the zero program at unused codes. -/
def rationalProgramAt (k : ℕ) : Nat.Partrec.Code :=
  (Encodable.decode k).getD Nat.Partrec.Code.zero

/-- Natural indices include every partial-recursive program. -/
theorem rationalProgramAt_surjective : Function.Surjective rationalProgramAt := by
  intro c
  refine ⟨Encodable.encode c, ?_⟩
  simp [rationalProgramAt]

section Diagonal

variable {Q X : Type*} [Primcodable Q] [DecidableEq Q]

/-- The finite names in a stage window whose presented points lie in an
ambient set. No effectiveness of membership in the ambient set is needed. -/
noncomputable def rationalReportWindowCut (point : Q → X) (E : Set X) (s : ℕ) : Finset Q := by
  classical
  exact (rationalReportWindow s : List Q).toFinset.filter (fun q => point q ∈ E)

private theorem mem_windowCut (point : Q → X) (E : Set X) (s : ℕ) (q : Q) :
    q ∈ rationalReportWindowCut point E s ↔
      q ∈ (rationalReportWindow s : List Q).toFinset ∧ point q ∈ E := by
  classical
  simp [rationalReportWindowCut]

/-- The supremal extension is the diagonal limit of cover costs on the
growing rational windows, including for a nonmeasurable ambient set. -/
theorem rationalIndexedOuterMeasure_apply (point : Q → X) (code : Nat.Partrec.Code)
    (b : ℕ) (E : Set X) :
    rationalIndexedOuterMeasure point code b E =
      ⨆ t, ENNReal.ofReal (boundedListReportStage code b rationalReportWindow
        t (rationalReportWindowCut point E t).toList : ℝ) := by
  let m := (boundedPrimRationalTableOfCode code canonicalReportInput).validated
    (fun s => (rationalReportWindow s : List Q).toFinset) rationalReportWindow_mono b
  rw [rationalIndexedOuterMeasure, boundedReportOuterMeasure, ValidatedReport.toOuterMeasure,
    FiniteStageContent.toOuterMeasure_apply]
  simp_rw [ofReal_boundedListReportStage code b rationalReportWindow rationalReportWindow_mono,
    Finset.toList_toFinset]
  change (⨆ s : ℕ, ⨆ A : {A : Finset Q // ∀ q ∈ A, point q ∈ E}, m.content.value s A.1) =
    ⨆ t : ℕ, m.content.value t (rationalReportWindowCut point E t)
  apply le_antisymm
  · refine iSup_le fun s => iSup_le fun A => ?_
    obtain ⟨k,hk⟩ := rationalReportWindow_exhausts A.1
    let t := max s k
    have hA : A.1 ⊆ rationalReportWindowCut point E t := fun q hq =>
      (mem_windowCut point E t q).2
        ⟨rationalReportWindow_mono (le_max_right s k) (hk hq), A.2 q hq⟩
    exact ((m.content.mono_stage A.1 (le_max_left s k)).trans
      (m.content.mono_set t hA)).trans (le_iSup
        (fun t => m.content.value t (rationalReportWindowCut point E t)) t)
  · refine iSup_le fun t => ?_
    let A : {A : Finset Q // ∀ q ∈ A, point q ∈ E} :=
      ⟨rationalReportWindowCut point E t, fun q hq => ((mem_windowCut point E t q).1 hq).2⟩
    exact (le_iSup (fun B : {A : Finset Q // ∀ q ∈ A, point q ∈ E} =>
      m.content.value t B.1) A).trans (le_iSup (fun s : ℕ =>
        ⨆ B : {A : Finset Q // ∀ q ∈ A, point q ∈ E}, m.content.value s B.1) t)

/-- The rational cover cost increases jointly with the waiting stage and the
represented finite input, not merely with its list presentation. -/
theorem boundedListReportStage_mono (code : Nat.Partrec.Code) (b : ℕ)
    (window : ℕ → List Q) (hw : Monotone (fun t => (window t).toFinset))
    {s t : ℕ} (hst : s ≤ t) {L K : List Q} (hLK : L.toFinset ⊆ K.toFinset) :
    boundedListReportStage code b window s L ≤ boundedListReportStage code b window t K := by
  let m := (boundedPrimRationalTableOfCode code canonicalReportInput).validated
    (fun s => (window s).toFinset) hw b
  have hr : ENNReal.ofReal (boundedListReportStage code b window s L : ℝ) ≤
      ENNReal.ofReal (boundedListReportStage code b window t K : ℝ) := by
    rw [ofReal_boundedListReportStage code b window hw,
      ofReal_boundedListReportStage code b window hw]
    exact (m.content.mono_stage L.toFinset hst).trans (m.content.mono_set t hLK)
  have hn : (0 : ℝ) ≤ (boundedListReportStage code b window t K : ℝ) := by
    exact_mod_cast boundedListReportStage_nonneg code b window t K
  exact_mod_cast (ENNReal.ofReal_le_ofReal_iff hn).1 hr

/-- The rational stage witness is independent of the order and repetitions
of the supplied point names. -/
theorem boundedListReportStage_congr (code : Nat.Partrec.Code) (b : ℕ)
    (window : ℕ → List Q) (hw : Monotone (fun t => (window t).toFinset))
    (s : ℕ) {L K : List Q} (h : L.toFinset = K.toFinset) :
    boundedListReportStage code b window s L = boundedListReportStage code b window s K :=
  le_antisymm (boundedListReportStage_mono _ _ _ hw le_rfl h.le)
    (boundedListReportStage_mono _ _ _ hw le_rfl h.ge)

/-- The increasing diagonal approximation converges to the ambient
outer measure, as in the diagonal formula of the construction. -/
theorem rationalIndexedOuterMeasure_tendsto (point : Q → X) (code : Nat.Partrec.Code)
    (b : ℕ) (E : Set X) :
    Tendsto (fun t => ENNReal.ofReal (boundedListReportStage code b rationalReportWindow
      t (rationalReportWindowCut point E t).toList : ℝ)) atTop
      (𝓝 (rationalIndexedOuterMeasure point code b E)) := by
  rw [rationalIndexedOuterMeasure_apply]
  apply tendsto_atTop_iSup
  intro s t hst
  apply ENNReal.ofReal_le_ofReal
  have hsub : rationalReportWindowCut point E s ⊆ rationalReportWindowCut point E t := by
    intro q hq
    obtain ⟨hW,hE⟩ := (mem_windowCut point E s q).1 hq
    exact (mem_windowCut point E t q).2 ⟨rationalReportWindow_mono hst hW,hE⟩
  exact_mod_cast boundedListReportStage_mono code b rationalReportWindow
    rationalReportWindow_mono hst (by simpa only [Finset.toList_toFinset] using hsub)

end Diagonal

/-- The usual coordinatewise rational embedding in Euclidean space. -/
noncomputable def rationalReportEuclideanPoint {n : ℕ} (q : Fin n → ℚ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (q i : ℝ))

/-- The rational Euclidean embedding preserves distinct coordinate tuples. -/
theorem rationalReportEuclideanPoint_injective {n : ℕ} :
    Function.Injective (rationalReportEuclideanPoint (n := n)) := by
  intro q r h
  funext i
  have hi : (q i : ℝ) = (r i : ℝ) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) h
  exact Rat.cast_injective hi

/-- The Euclidean outer measure with natural program index and common
singleton budget. -/
noncomputable def euclideanRationalReportOuterMeasure (n k b : ℕ) :
    OuterMeasure (EuclideanSpace ℝ (Fin n)) :=
  rationalIndexedOuterMeasure rationalReportEuclideanPoint (rationalProgramAt k) b

/-- Each naturally indexed Euclidean outer measure is normalized and strongly
finite and has a computable finite-rational-set witness. -/
theorem euclideanRationalReportOuterMeasure_mem (n k b : ℕ) :
    RationalReportOuterMeasureClass rationalReportEuclideanPoint
      (euclideanRationalReportOuterMeasure n k b) :=
  rationalIndexedOuterMeasure_mem _ rationalReportEuclideanPoint_injective _ _

/-- The range of the natural-index Euclidean construction equals the
normalized strongly finite rationally lower semicomputable class. -/
theorem range_euclideanRationalReportOuterMeasure (n : ℕ) :
    Set.range (fun kb : ℕ × ℕ => euclideanRationalReportOuterMeasure n kb.1 kb.2) =
      {μ | RationalReportOuterMeasureClass (rationalReportEuclideanPoint (n := n)) μ} := by
  ext μ
  constructor
  · rintro ⟨⟨k,b⟩,rfl⟩
    exact euclideanRationalReportOuterMeasure_mem n k b
  · intro h
    have hm : μ ∈ Set.range (fun kb : Nat.Partrec.Code × ℕ =>
        rationalIndexedOuterMeasure rationalReportEuclideanPoint kb.1 kb.2) := by
      rw [range_rationalIndexedOuterMeasure _ rationalReportEuclideanPoint_injective]
      exact h
    obtain ⟨⟨c,b⟩,he⟩ := hm
    obtain ⟨k,rfl⟩ := rationalProgramAt_surjective c
    exact ⟨⟨k,b⟩,he⟩

end Kolmogorov.PointToSet
