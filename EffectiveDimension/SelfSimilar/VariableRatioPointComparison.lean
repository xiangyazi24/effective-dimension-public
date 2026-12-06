/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.VariableRatioInformationComparison
import KolmogorovMathlib.InformationInequalities.Easy.Direction
import KolmogorovMathlib.Oracle.PrefixComplexity.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational word hubs and the forward information comparison

The finite-alphabet binary encoding has a computable inverse
on valid word codes. A computable rational hub therefore has
oracle complexity bounded by the oracle complexity of its word,
up to one constant. Strict containment at the target precision
turns this into a point-complexity upper bound.

Lutz–Mayordomo (2008), Theorem 4.6.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter Metric
open scoped Topology Computability ENNReal BigOperators

noncomputable section

/-- The fixed-width binary encoding of finite k-letter words
has a total computable inverse on its image.
Lutz–Mayordomo (2008), Section 3, effective symbolic coding. -/
theorem variableRatio_wordBits_computable_inverse
    (k : ℕ) (hk : 0 < k) :
    ∃ decodeWord : BitString → List (Fin k),
      Computable decodeWord ∧
      ∀ w : List (Fin k),
        decodeWord (wordBits (Fin k) w) = w := by
  classical
  obtain ⟨dec, hdec, hdecW⟩ :=
    exists_primrec_wordBits_decoder (Fin k)
  let idx : Fin k → Fin k :=
    fun a => ⟨alphabetIndex (Fin k) a, by
      simpa using (alphabetIndex_lt_card a)⟩
  have hidx : Function.Injective idx := by
    intro a b h
    exact alphabetIndex_injective (congrArg Fin.val h)
  have hbij : Function.Bijective idx :=
    (Fintype.bijective_iff_injective_and_card idx).2
      ⟨hidx, by simp⟩
  let e : Fin k ≃ Fin k := Equiv.ofBijective idx hbij
  let i₀ : Fin k := ⟨0, hk⟩
  let table : List (Fin k) := List.ofFn (fun j : Fin k => e.symm j)
  let lookup : ℕ → Fin k := fun j => table.getD j i₀
  have hLookup : Primrec lookup :=
    (Primrec.list_getD i₀).comp
      (Primrec.const table) Primrec.id
  have hLookupSpec (a : Fin k) :
      lookup (alphabetIndex (Fin k) a) = a := by
    have hbound :
        alphabetIndex (Fin k) a < table.length := by
      simpa only [table, List.length_ofFn, Fintype.card_fin]
        using (alphabetIndex_lt_card a)
    dsimp only [lookup]
    rw [List.getD_eq_getElem table i₀ hbound]
    simp only [table, List.getElem_ofFn]
    change e.symm (idx a) = a
    exact e.left_inv a
  let decodeWord : BitString → List (Fin k) :=
    fun bits => (dec bits).map lookup
  have hMap : Computable
      (fun xs : List ℕ => xs.map lookup) :=
    (Primrec.list_map Primrec.id
      (hLookup.comp Primrec.snd).to₂).to_comp
  have hDecode : Computable decodeWord := by
    exact (hMap.comp hdec.to_comp).of_eq (fun _ => rfl)
  refine ⟨decodeWord, hDecode, ?_⟩
  have hMapSpec (w : List (Fin k)) :
      (w.map (alphabetIndex (Fin k))).map lookup = w := by
    induction w with
    | nil => rfl
    | cons a w ih =>
        simp only [List.map_cons]
        rw [hLookupSpec a, ih]
  intro w
  dsimp only [decodeWord]
  rw [hdecW w]
  exact hMapSpec w

/-- A relatively computable rational word hub has an index whose
oracle complexity is bounded by that of the encoded word, with
one additive constant independent of the word.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioHub_index_complexity_le_word
    {n k : ℕ} (hk : 0 < k) (O : Set ℕ)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : ComputableIn {charOracle O} hub) :
    ∃ c : ℕ, ∀ w : List (Fin k),
      oracleNatComplexity O (equalRatioRationalIndex (hub w)) ≤
        oracleComplexity O (wordBits (Fin k) w) + c := by
  obtain ⟨decodeWord, hDecode, hDecodeSpec⟩ :=
    variableRatio_wordBits_computable_inverse k hk
  let encodeIndex : BitString → ℕ :=
    fun bits => equalRatioRationalIndex (hub (decodeWord bits))
  have hEncodeIndex : ComputableIn {charOracle O} encodeIndex := by
    exact ((equalRatioRationalIndex_computable n).computableIn.comp (hhub.comp hDecode.computableIn)).of_eq (fun _ => rfl)
  let F : List BitString →. BitString :=
    fun xs => Part.some (natBits (encodeIndex (xs.headD [])))
  have hF : PartrecIn {charOracle O} F := by
    have hHead : Computable
        (fun xs : List BitString => xs.headD []) :=
      (Computable.option_getD Primrec.list_head?.to_comp
        (Computable.const ([] : BitString))).of_eq
          (fun xs => by cases xs <;> rfl)
    have h := natBits_computable.computableIn.comp
      (hEncodeIndex.comp hHead.computableIn)
    exact h.partrecIn
  obtain ⟨c, hc⟩ := oracle_tuple_bounds_composition O 1 F hF
  refine ⟨c, ?_⟩
  intro w
  have hMem :
      natBits (equalRatioRationalIndex (hub w)) ∈
        F [wordBits (Fin k) w] := by
    change natBits (equalRatioRationalIndex (hub w)) ∈
      Part.some (natBits
        (equalRatioRationalIndex
          (hub (decodeWord (wordBits (Fin k) w)))))
    rw [hDecodeSpec w]
    exact Part.mem_some _
  have hCost :=
    hc [wordBits (Fin k) w]
      (natBits (equalRatioRationalIndex (hub w))) (by simp) hMem
  simpa only [List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, oracleNatComplexity] using hCost

/-- The canonical stopping-word hub lies strictly within the
precision-r ball about its coded point when the enlarged OSC
scale bounds the witness diameter.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioCanonicalHub_strict_near_codingMap
    {n k : ℕ}
    (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀)
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hOSC : VariableRatioOSC S G)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : VariableRatioHubAccurate g scale hub)
    (r : ℕ) (T : KarySequence k) :
    dist (rationalEuclideanPoint
      (hub (canonicalApproxPrefix S.ratios A
        m₀ hm₀ (r + scale.l) T)))
      (variableCodingMap S T) < dyadicRadius r := by
  let w : List (Fin k) :=
    canonicalApproxPrefix S.ratios A m₀ hm₀ (r + scale.l) T
  have hcanon :=
    canonicalApproxPrefix_isCanonical
      S.ratios A m₀ hm₀ (r + scale.l) T
  have hwpre : w = kAryPrefix T w.length := hcanon.2
  have hclose :
      variableCodingMap S T ∈
        closure (variableCylinder S G w) := by
    simpa only [← hwpre] using
      (g.codingMap_mem_closure_cylinder hOSC T w.length)
  have hHub :
      rationalEuclideanPoint (hub w) ∈
        variableCylinder S G w :=
    variableRatioHub_mem_cylinder g scale hub hhub w
  have hBall :
      closure (variableCylinder S G w) ⊆
        Metric.closedBall (rationalEuclideanPoint (hub w))
          (variableWordRatio S.ratios w * Metric.diam G) := by
    apply closure_minimal
    · intro z hz
      exact Metric.mem_closedBall.mpr
        (hOSC.cylinder_distance w z
          (rationalEuclideanPoint (hub w)) hz hHub)
    · exact Metric.isClosed_closedBall
  have hDist :
      dist (rationalEuclideanPoint (hub w))
        (variableCodingMap S T) ≤
        variableWordRatio S.ratios w * Metric.diam G := by
    simpa only [dist_comm] using
      (Metric.mem_closedBall.mp (hBall hclose))
  have hRatio :
      variableWordRatio S.ratios w <
        (2 : ℝ)⁻¹ ^ (r + scale.l) :=
    variableStoppingCrossing_ratio_lt S.ratios A
      m₀ (r + scale.l) w hcanon.1
  have hHalf :
      0 ≤ (2 : ℝ)⁻¹ ^ (r + scale.l) :=
    pow_nonneg (by norm_num) _
  have hDpos : 0 < scale.D :=
    (by norm_num : (0 : ℝ) < 1).trans_le scale.D_ge_one
  have hCancel :
      ((2 : ℝ)⁻¹ ^ scale.l) * (2 : ℝ) ^ scale.l = 1 := by
    rw [← mul_pow]
    norm_num
  change
    dist (rationalEuclideanPoint (hub w))
      (variableCodingMap S T) < dyadicRadius r
  calc
    dist (rationalEuclideanPoint (hub w))
        (variableCodingMap S T) ≤
      variableWordRatio S.ratios w * Metric.diam G := hDist
    _ ≤ variableWordRatio S.ratios w * scale.D :=
      mul_le_mul_of_nonneg_left scale.diameter_bound
        (variableWordRatio_pos S.ratios w).le
    _ < (2 : ℝ)⁻¹ ^ (r + scale.l) * scale.D :=
      mul_lt_mul_of_pos_right hRatio hDpos
    _ ≤ (2 : ℝ)⁻¹ ^ (r + scale.l) *
        (2 : ℝ) ^ scale.l :=
      mul_le_mul_of_nonneg_left scale.D_le_two_pow hHalf
    _ = dyadicRadius r := by
      rw [pow_add]
      simp only [dyadicRadius]
      calc
        (2 : ℝ)⁻¹ ^ r * (2 : ℝ)⁻¹ ^ scale.l *
            (2 : ℝ) ^ scale.l =
          (2 : ℝ)⁻¹ ^ r *
            ((2 : ℝ)⁻¹ ^ scale.l * (2 : ℝ) ^ scale.l) := by ring
        _ = (2 : ℝ)⁻¹ ^ r := by rw [hCancel]; ring

/-- A relatively computable rational hub and the strict cylinder
bound yield one constant for the comparison of point complexity
with its canonical stopping-prefix complexity.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioCodingPoint_complexity_le_word
    {n k : ℕ}
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (m₀ : ℕ) (hm₀ : 2 ≤ m₀)
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hOSC : VariableRatioOSC S G)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : VariableRatioHubAccurate g scale hub)
    (hcomp : ComputableIn {charOracle O} hub) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : KarySequence k) (r : ℕ),
        (precisionComplexityNat (euclideanPresentation n)
          O (variableCodingMap S T) (dyadicRadius r) : ℝ) ≤
        (oracleComplexity O (wordBits (Fin k)
          (canonicalApproxPrefix S.ratios A
            m₀ hm₀ (r + scale.l) T)) : ℝ) + C := by
  obtain ⟨c, hc⟩ :=
    variableRatioHub_index_complexity_le_word
      (lt_of_lt_of_le (by decide : 0 < 2)
        S.ratios.card_ge_two) O hub hcomp
  refine ⟨(c : ℝ), (Nat.cast_nonneg c : (0 : ℝ) ≤ (c : ℝ)), ?_⟩
  intro T r
  let w : List (Fin k) :=
    canonicalApproxPrefix S.ratios A m₀ hm₀ (r + scale.l) T
  let j : ℕ := equalRatioRationalIndex (hub w)
  have hNear :
      dist (rationalEuclideanPoint (hub w))
        (variableCodingMap S T) < dyadicRadius r := by
    simpa only [w] using
      variableRatioCanonicalHub_strict_near_codingMap
        S A m₀ hm₀ g scale hOSC hub hhub r T
  have hCenter :
      (euclideanPresentation n).ι j =
        rationalEuclideanPoint (hub w) :=
    equalRatioRationalIndex_center (hub w)
  have hCandidate :
      dist ((euclideanPresentation n).ι j)
        (variableCodingMap S T) < dyadicRadius r := by
    rw [hCenter]
    exact hNear
  have hK :
      precisionComplexityNat (euclideanPresentation n) O
        (variableCodingMap S T) (dyadicRadius r) ≤
      oracleNatComplexity O j := by
    unfold precisionComplexityNat
    have hh :
        precisionComplexity (euclideanPresentation n) O
          (variableCodingMap S T) (dyadicRadius r) ≤
          (oracleNatComplexity O j : ENat) :=
      iInf₂_le j hCandidate
    have ht := ENat.toNat_le_toNat hh (ENat.natCast_ne_top _)
    simpa only [ENat.toNat_natCast] using ht
  have hKreal :
      (precisionComplexityNat (euclideanPresentation n) O
        (variableCodingMap S T) (dyadicRadius r) : ℝ) ≤
          (oracleNatComplexity O j : ℝ) := by
    exact_mod_cast hK
  have hWord :
      (oracleNatComplexity O j : ℝ) ≤
        (oracleComplexity O (wordBits (Fin k) w) : ℝ) + (c : ℝ) := by
    exact_mod_cast (hc w)
  exact hKreal.trans hWord

/-- A represented variable-ratio IFS satisfying the OSC gives
two source/point complexity comparisons with both constants
fixed before the address and precision.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem variableRatioCoding_information_comparisons
    {n k : ℕ} (hn : 0 < n)
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (hA : VariableRatioApproximationComputable S.ratios A)
    (hS : VariableRatioRepresentedIFSIn O S)
    (d α : ℝ) (m₀ : ℕ)
    (hm₀ : StoppingSafetyMargin S.ratios d α m₀)
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hOSC : VariableRatioOSC S G) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ (T : KarySequence k) (r : ℕ),
        (precisionComplexityNat (euclideanPresentation n)
          O (variableCodingMap S T) (dyadicRadius r) : ℝ) ≤
        (oracleComplexity O (wordBits (Fin k)
          (canonicalApproxPrefix S.ratios A
            m₀ hm₀.1 (r + scale.l) T)) : ℝ) + C₁ ∧
        (oracleComplexity O (wordBits (Fin k)
          (canonicalApproxPrefix S.ratios A
            m₀ hm₀.1 (r + scale.l) T)) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n)
          O (variableCodingMap S T) (dyadicRadius r) : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 1) + C₂ := by
  obtain ⟨hub, hHubComp, hHubAcc⟩ :=
    variableRatio_exists_computable_hub O S A g scale hS
  obtain ⟨C₁, hC₁, hFirst⟩ :=
    variableRatioCodingPoint_complexity_le_word
      O S A m₀ hm₀.1 g scale hOSC hub hHubAcc hHubComp
  obtain ⟨C₂, hC₂, hSecond⟩ :=
    variableRatioStoppingWord_complexity_le
      hn O S A hA d α m₀ hm₀ g scale hOSC hub
      hHubAcc hHubComp
  exact ⟨C₁, hC₁, C₂, hC₂, fun T r => ⟨hFirst T r, hSecond T r⟩⟩

end

end Kolmogorov.PointToSet
