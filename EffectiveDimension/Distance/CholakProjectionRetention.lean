/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakDefinitions
import EffectiveDimension.Projections.ProjectionIncidenceSearch
import EffectiveDimension.Projections.FiniteRetainedInformation
import EffectiveDimension.Euclidean.MutualDataProcessing
import EffectiveDimension.Line.AdvisedPointChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Transfer of projection information between oracles

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 13.
If the weaker oracle already knows the direction, the additional
saving in a projection is bounded by the additional saving in
the source point, up to logarithmic precision information.
The proof uses finite rational grid words, with an explicit
computable projection and bounded grid correction.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped ENNReal Computability RealInnerProductSpace

noncomputable section

/-- For a finite output word, oracle saving is bounded by the
source-word saving and its original conditional description cost.
The first logarithm is the asymmetry cost of the prefix chain rule. -/
theorem oracle_output_saving_le_source_saving
    (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O) :
    ∃ c : ℝ, ∀ P X : BitString,
      (oracleComplexity B P : ℝ) - (oracleComplexity O P : ℝ) ≤
        (oracleComplexity B X : ℝ) - (oracleComplexity O X : ℝ) +
        (oraclePrefixComplexityNat B P X : ℝ) +
        2 * Real.logb 2 ((oracleComplexity B P : ℝ) + 1) + c := by
  obtain ⟨a,ha⟩ := oracle_finite_word_information_le_oracle_saving B O hBO
  obtain ⟨b,hb⟩ := oracle_string_chain_quantitative B
  let swap : BitString → BitString := fun w =>
    pairCode (decodeSecond w) (decodeFirst w)
  have hswap : Computable swap := by
    have h := pairCode_computable.comp
      (decodeSecond_computable.pair decodeFirst_computable)
    exact h.of_eq (fun _ => rfl)
  obtain ⟨d,hd⟩ := oracle_output_map_le B swap hswap
  refine ⟨a+b+(d:ℝ),?_⟩
  intro P X
  have hpair : (oracleComplexity B (pairCode P X) : ℝ) ≤
      (oracleComplexity B (pairCode X P) : ℝ) + (d:ℝ) := by
    have h := hd (pairCode X P) []
    simp only [swap,decodeSecond_pairCode,decodeFirst_pairCode] at h
    exact_mod_cast h
  linarith only [ha P X,(hb X P).1,hpair]

private def projectionRational (a q : Fin 2 → ℚ) : Fin 1 → ℚ :=
  fun _ => a 0*q 0+a 1*q 1

private def projectionRationalCode (w : BitString × BitString) : BitString :=
  rationalEuclideanVectorCode 1
    (projectionRational (rationalEuclideanVectorDecode 2 w.1)
      (rationalEuclideanVectorDecode 2 w.2))

private theorem projectionRationalCode_computable :
    Computable projectionRationalCode := by
  have ha := (rationalEuclideanVectorDecode_computable 2).comp
    (Computable.fst : Computable (@Prod.fst BitString BitString))
  have hq := (rationalEuclideanVectorDecode_computable 2).comp
    (Computable.snd : Computable (@Prod.snd BitString BitString))
  have ha₀ := Computable.fin_app.comp ha (Computable.const (0:Fin 2))
  have ha₁ := Computable.fin_app.comp ha (Computable.const (1:Fin 2))
  have hq₀ := Computable.fin_app.comp hq (Computable.const (0:Fin 2))
  have hq₁ := Computable.fin_app.comp hq (Computable.const (1:Fin 2))
  have hdot := computable₂_ratAdd.comp
    (computable₂_ratMul.comp ha₀ hq₀)
    (computable₂_ratMul.comp ha₁ hq₁)
  have hvec : Computable (fun w : BitString × BitString =>
      projectionRational (rationalEuclideanVectorDecode 2 w.1)
        (rationalEuclideanVectorDecode 2 w.2)) := by
    apply computable_rational_coordinates
    intro _
    exact hdot.of_eq (fun _ => rfl)
  exact (rationalEuclideanVectorCode_computable 1).comp hvec

private theorem projectionRational_cast (a q : Fin 2 → ℚ) :
    (projectionRational a q 0 : ℝ) =
      inner ℝ (rationalEuclideanPoint a) (rationalEuclideanPoint q) := by
  simp [projectionRational,PiLp.inner_apply,Fin.sum_univ_two,
    rationalEuclideanPoint_apply]
  ring

private def projectionMetadata (a : ℕ) (w : BitString × ℕ) : BitString :=
  pairCode (natBits w.2) (pairCode (natBits a) w.1)

private theorem projectionMetadata_computable (a : ℕ) :
    Computable (projectionMetadata a) := by
  have h₁ := natBits_computable.comp
    (Computable.snd : Computable (@Prod.snd BitString ℕ))
  have h₂ := pairCode_computable.comp
    ((Computable.const (natBits a)).pair
      (Computable.fst : Computable (@Prod.fst BitString ℕ)))
  have h := pairCode_computable.comp (h₁.pair h₂)
  exact h.of_eq (fun _ => rfl)

private noncomputable def projectionGridDecode (w : BitString) : BitString :=
  rationalConditionalNearbyCode 1
    (projectionRationalCode
      (decodeSecond (decodeSecond (decodeSecond w)),decodeFirst w))
    (decodeBits (decodeFirst (decodeSecond w)))
    (decodeBits (decodeFirst (decodeSecond (decodeSecond w))))

private theorem projectionGridDecode_computable :
    Computable projectionGridDecode := by
  have hK := decodeSecond_computable
  have htail := decodeSecond_computable.comp hK
  have hdir := decodeSecond_computable.comp htail
  have hdot := projectionRationalCode_computable.comp
    (hdir.pair decodeFirst_computable)
  have hr := decodeBits_computable.comp (decodeFirst_computable.comp hK)
  have ha := decodeBits_computable.comp (decodeFirst_computable.comp htail)
  have h := (rationalConditionalNearbyCode_computable 1).comp
    ((hdot.pair hr).pair ha)
  exact h.of_eq (fun _ => rfl)

private theorem projectionGridDecode_metadata (X w : BitString) (r a : ℕ) :
    projectionGridDecode (pairCode X (projectionMetadata a (w,r))) =
      rationalConditionalNearbyCode 1 (projectionRationalCode (w,X)) r a := by
  have hr : decodeBits (natBits r) = r := decodeBits_natBits r
  have ha : decodeBits (natBits a) = a := decodeBits_natBits a
  simp [projectionGridDecode,projectionMetadata,decodeFirst_pairCode,
    decodeSecond_pairCode,hr,ha]

private theorem projectionGridShift_two : dyadicGridShift 2 = 3 := by decide

private theorem projectionRadius_add (r h : ℕ) :
    dyadicRadius (r+h) = dyadicRadius r * dyadicRadius h := by
  unfold dyadicRadius
  rw [pow_add]

private theorem projectionRadius_le_one (r : ℕ) : dyadicRadius r ≤ 1 := by
  have h := dyadicRadius_antitone (Nat.zero_le r)
  simpa [dyadicRadius] using h

private theorem fineGrid_dist_le_quarter (x : PlanePoint) (r : ℕ) :
    dist (rationalEuclideanPoint (realDyadicGrid x (r+dyadicGridShift 2))) x ≤
      dyadicRadius r / 4 := by
  have hh := realDyadicGrid_dist_le x (r+dyadicGridShift 2)
  have hs : Real.sqrt (2:ℝ) ≤ 2 := by
    apply (Real.sqrt_le_iff).mpr
    norm_num
  rw [projectionGridShift_two,projectionRadius_add] at hh
  have hthree : dyadicRadius 3 = (1:ℝ)/8 := by norm_num [dyadicRadius]
  rw [hthree] at hh
  calc
    _ ≤ Real.sqrt 2 * (dyadicRadius r * (1/8)) := hh
    _ ≤ 2*(dyadicRadius r*(1/8)) :=
      mul_le_mul_of_nonneg_right hs
        (mul_nonneg (dyadicRadius_pos r).le (by norm_num))
    _ = _ := by ring

private theorem rational_projection_grid_approx (e x : PlanePoint)
    (he : ‖e‖ = 1) :
    ∃ h : ℕ, ∀ r : ℕ,
      rationalEuclideanPoint
          (projectionRational (projectionDirectionApprox e (r+h))
            (realDyadicGrid x (r+dyadicGridShift 2))) ∈
        Metric.ball (euclideanOne (inner ℝ e x)) (dyadicRadius r) := by
  obtain ⟨h,hh⟩ := exists_dyadicRadius_lt
    (show 0 < 1/(4*(‖x‖+1)) by positivity)
  have hm : dyadicRadius h * (‖x‖+1) ≤ 1/4 := by
    have h' := (lt_div_iff₀ (show 0 < 4*(‖x‖+1) by positivity)).mp hh
    nlinarith only [h']
  refine ⟨h,?_⟩
  intro r
  let q := rationalEuclideanPoint (realDyadicGrid x (r+dyadicGridShift 2))
  let a := rationalEuclideanPoint (projectionDirectionApprox e (r+h))
  have hq : dist q x ≤ dyadicRadius r/4 := fineGrid_dist_le_quarter x r
  have haq : dist a e < dyadicRadius (r+h) :=
    projectionDirectionApprox_dist e (r+h)
  have hqnorm : ‖q‖ ≤ ‖x‖+1 := by
    have h := dist_triangle q x (0:PlanePoint)
    simp only [dist_zero_right] at h
    linarith only [h,hq,projectionRadius_le_one r]
  have h₁ : |inner ℝ a q-inner ℝ e q| ≤ dyadicRadius r/4 := by
    rw [← inner_sub_left]
    have hab := abs_real_inner_le_norm (a-e) q
    rw [← dist_eq_norm] at hab
    calc
      _ ≤ dist a e * ‖q‖ := hab
      _ ≤ dyadicRadius (r+h)*(‖x‖+1) :=
        mul_le_mul haq.le hqnorm (norm_nonneg _) (dyadicRadius_pos _).le
      _ = dyadicRadius r * (dyadicRadius h * (‖x‖+1)) := by
        rw [projectionRadius_add,mul_assoc]
      _ ≤ dyadicRadius r/4 := by
        simpa only [div_eq_mul_inv,one_mul] using
          mul_le_mul_of_nonneg_left hm (dyadicRadius_pos r).le
  have h₂ : |inner ℝ e q-inner ℝ e x| ≤ dyadicRadius r/4 := by
    rw [← inner_sub_right]
    have h := abs_real_inner_le_norm e (q-x)
    rw [he,one_mul,← dist_eq_norm] at h
    exact h.trans hq
  have hdot : |inner ℝ a q-inner ℝ e x| < dyadicRadius r := by
    have h := (abs_sub_le (inner ℝ a q) (inner ℝ e q) (inner ℝ e x)).trans
      (add_le_add h₁ h₂)
    linarith only [h,dyadicRadius_pos r]
  rw [Metric.mem_ball,EuclideanSpace.dist_eq,Fin.sum_univ_one]
  have heq : (rationalEuclideanPoint
      (projectionRational (projectionDirectionApprox e (r+h))
        (realDyadicGrid x (r+dyadicGridShift 2)))) 0 = inner ℝ a q := by
    rw [rationalEuclideanPoint_apply,projectionRational_cast]
  rw [heq]
  change Real.sqrt ((dist (inner ℝ a q) (inner ℝ e x))^2) < dyadicRadius r
  rw [Real.sqrt_sq dist_nonneg,Real.dist_eq]
  exact hdot

private theorem projection_log_shift (r h : ℕ) :
    Real.logb 2 (((r+h:ℕ):ℝ)+1) ≤
      Real.logb 2 ((r:ℝ)+2)+Real.logb 2 ((h:ℝ)+1) := by
  have hp : 0 < (((r+h:ℕ):ℝ)+1) := by positivity
  have hle : (((r+h:ℕ):ℝ)+1) ≤ ((r:ℝ)+2)*((h:ℝ)+1) := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg r : (0:ℝ)≤r)
      (Nat.cast_nonneg h : (0:ℝ)≤h),(Nat.cast_nonneg h : (0:ℝ)≤h)]
  calc
    _ ≤ Real.logb 2 (((r:ℝ)+2)*((h:ℝ)+1)) :=
      Real.logb_le_logb_of_le (by norm_num) hp hle
    _ = _ := by rw [Real.logb_mul (by positivity) (by positivity)]

private theorem projection_log_le (r : ℕ) :
    Real.logb 2 ((r:ℝ)+1) ≤ Real.logb 2 ((r:ℝ)+2) :=
  Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)

private theorem direction_code_log (B : Set ℕ) (e : PlanePoint)
    (heB : charOracle (pointOracle e) ≤ᵀ charOracle B) (h : ℕ) :
    ∃ c : ℝ, ∀ r : ℕ,
      (oracleComplexity B
        (natBits (euclideanCanonicalIndex 2 (euclideanPointIndex e (r+h)))) : ℝ) ≤
        2*Real.logb 2 ((r:ℝ)+2)+c := by
  obtain ⟨c,hc⟩ := euclideanPointIndex_complexity_log e
  obtain ⟨d,hd⟩ := oracle_monotonicity (pointOracle e) B heB
  let f : BitString → BitString := fun w =>
    natBits (euclideanCanonicalIndex 2 (decodeBits w))
  have hf : Computable f := by
    have h := natBits_computable.comp
      ((euclideanCanonicalIndex_computable 2).comp decodeBits_computable)
    exact h
  obtain ⟨k,hk⟩ := oracle_output_map_le B f hf
  refine ⟨2*Real.logb 2 ((h:ℝ)+1)+c+(d:ℝ)+(k:ℝ),?_⟩
  intro r
  let i := euclideanPointIndex e (r+h)
  have h₁ : (oracleComplexity B (natBits i) : ℝ) ≤
      (oracleNatComplexity (pointOracle e) i : ℝ)+(d:ℝ) := by
    exact_mod_cast hd (natBits i)
  have h₂ : (oracleComplexity B (natBits (euclideanCanonicalIndex 2 i)) : ℝ) ≤
      (oracleComplexity B (natBits i) : ℝ)+(k:ℝ) := by
    have h' := hk (natBits i) []
    have hi : decodeBits (natBits i) = i := decodeBits_natBits i
    simp only [f,hi] at h'
    exact_mod_cast h'
  have h₃ := hc (r+h)
  change (oracleNatComplexity (pointOracle e) i : ℝ) ≤ _ at h₃
  linarith only [h₁,h₂,h₃,projection_log_shift r h]

/-- The projection's exact coarse-grid word has logarithmic
conditional complexity given the padded source grid, relative
to any oracle computing the direction. The padding is a
dimension-only constant in the precision. -/
theorem projection_grid_conditional_log
    (B : Set ℕ) (e x : PlanePoint) (he : ‖e‖=1)
    (heB : charOracle (pointOracle e) ≤ᵀ charOracle B) :
    ∃ C : ℝ, ∀ r : ℕ,
      (oraclePrefixComplexityNat B
        (rationalEuclideanVectorCode 1 (realDyadicGrid (euclideanOne (inner ℝ e x)) r))
        (rationalEuclideanVectorCode 2 (realDyadicGrid x (r+dyadicGridShift 2))) : ℝ) ≤
        4*Real.logb 2 ((r:ℝ)+2)+C := by
  obtain ⟨h,hh⟩ := rational_projection_grid_approx e x he
  obtain ⟨c,hc⟩ := direction_code_log B e heB h
  have : Nonempty (Fin (nearbyAdviceBound 1)) :=
    ⟨⟨0,by unfold nearbyAdviceBound; omega⟩⟩
  obtain ⟨d,hd⟩ := oracle_precision_parameter_finite_cost B
    (fun a : Fin (nearbyAdviceBound 1) => projectionMetadata a.val)
    (fun a => projectionMetadata_computable a.val)
  obtain ⟨k,hk⟩ := oracle_copyCondition_le B
  have hf : Computable₂ (fun (_ : BitString) (w : BitString) =>
      projectionGridDecode w) := by
    exact (projectionGridDecode_computable.comp Computable.snd).to₂
  obtain ⟨j,hj⟩ := oracle_output_condition_map_le B
    (fun (_ : BitString) (w : BitString) => projectionGridDecode w) hf
  obtain ⟨l,hl⟩ := oracle_conditional_remove_short_info B
  refine ⟨c+d+(k:ℝ)+(j:ℝ)+(l:ℝ),?_⟩
  intro r
  let X := rationalEuclideanVectorCode 2 (realDyadicGrid x (r+dyadicGridShift 2))
  let P := rationalEuclideanVectorCode 1
    (realDyadicGrid (euclideanOne (inner ℝ e x)) r)
  let w := natBits (euclideanCanonicalIndex 2 (euclideanPointIndex e (r+h)))
  let q := projectionRational (projectionDirectionApprox e (r+h))
    (realDyadicGrid x (r+dyadicGridShift 2))
  obtain ⟨a,ha,heq⟩ := rationalConditionalNearbyCode_exists
    (euclideanOne (inner ℝ e x)) q r (hh r)
  have hcode : projectionRationalCode (w,X) = rationalEuclideanVectorCode 1 q := by
    simp only [projectionRationalCode,X,rationalEuclideanVectorDecode_code,
      w,projectionDirectionApprox,q]
  let K := projectionMetadata a (w,r)
  let Y := pairCode X K
  have hdecode : projectionGridDecode Y = P := by
    rw [show Y = pairCode X (projectionMetadata a (w,r)) from rfl,
      projectionGridDecode_metadata,hcode,heq]
  have h₁ := hd (⟨a,ha⟩ : Fin (nearbyAdviceBound 1)) w r
  change (oracleComplexity B K : ℝ) ≤
    (oracleComplexity B w : ℝ)+2*Real.logb 2 ((r:ℝ)+1)+d at h₁
  have h₂ := hc r
  change (oracleComplexity B w : ℝ) ≤ _ at h₂
  have h₃ : (oraclePrefixComplexityNat B P Y : ℝ) ≤ (k:ℝ)+(j:ℝ) := by
    have hmap := hj Y Y
    rw [hdecode] at hmap
    exact_mod_cast hmap.trans (Nat.add_le_add_right (hk Y) j)
  have h₄ : (oraclePrefixComplexityNat B P X : ℝ) ≤
      (oraclePrefixComplexityNat B P Y : ℝ)+(oracleComplexity B K : ℝ)+(l:ℝ) := by
    exact_mod_cast hl P X K
  change (oraclePrefixComplexityNat B P X : ℝ) ≤ _
  linarith only [h₁,h₂,h₃,h₄,projection_log_le r]

private theorem padded_source_grid_cost (B : Set ℕ) :
    ∃ c : ℝ, ∀ (x : PlanePoint) (r : ℕ),
      (oracleComplexity B
        (rationalEuclideanVectorCode 2 (realDyadicGrid x (r+dyadicGridShift 2))) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) B x (dyadicRadius r) : ℝ)+
        6*Real.logb 2 ((r:ℝ)+2)+c := by
  have : Nonempty (Fin (refinementAdviceBound 2)) :=
    ⟨⟨0,by unfold refinementAdviceBound; omega⟩⟩
  obtain ⟨c,hc⟩ := oracle_precision_parameter_finite_cost B
    (fun a : Fin (refinementAdviceBound 2) => fun z : BitString × ℕ =>
      rationalConditionalRefinementCode 2 z.1 z.2 a.val)
    (fun a => by
      have h := (rationalConditionalRefinementCode_computable 2).comp
        ((Computable.id : Computable (fun z : BitString × ℕ => z)).pair
          (Computable.const a.val))
      exact h)
  obtain ⟨d,hd⟩ := oracle_coarseGridCode_le_euclideanPrecisionComplexity B 2
  refine ⟨c+d,?_⟩
  intro x r
  obtain ⟨a,ha,he⟩ := rationalConditionalRefinementCode_exists x r
  have h := hc (⟨a,ha⟩ : Fin (refinementAdviceBound 2))
    (rationalEuclideanVectorCode 2 (realDyadicGrid x r)) r
  change (oracleComplexity B
    (rationalConditionalRefinementCode 2
      (rationalEuclideanVectorCode 2 (realDyadicGrid x r)) r a) : ℝ) ≤ _ at h
  rw [he] at h
  linarith only [h,hd x r,projection_log_le r]

/-- Additional projection saving cannot exceed additional source
saving by more than a logarithmic precision allowance.
This estimate does not require either oracle to preserve the
direction's own information, only access to its name in B. -/
theorem projection_precision_saving_le_source_saving
    (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O)
    (e x : PlanePoint) (he : ‖e‖=1)
    (heB : charOracle (pointOracle e) ≤ᵀ charOracle B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation 1) B
        (euclideanOne (inner ℝ e x)) (dyadicRadius r) : ℝ) -
      (precisionComplexityNat (euclideanPresentation 1) O
        (euclideanOne (inner ℝ e x)) (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) B x (dyadicRadius r) : ℝ) -
      (precisionComplexityNat (euclideanPresentation 2) O x (dyadicRadius r) : ℝ) +
        C*Real.logb 2 ((r:ℝ)+2)+C := by
  let p := euclideanOne (inner ℝ e x)
  obtain ⟨a,ha⟩ := oracle_output_saving_le_source_saving B O hBO
  obtain ⟨b,hb⟩ := projection_grid_conditional_log B e x he heB
  obtain ⟨c,hc⟩ := padded_source_grid_cost B
  obtain ⟨d,hd⟩ := euclideanPrecisionComplexity_le_coarseGridCode B 1
  obtain ⟨f,hf⟩ := oracle_coarseGridCode_le_euclideanPrecisionComplexity O 1
  obtain ⟨M,hM,hlinear⟩ := advisedGridCode_complexity_linear_at_point
    1 (by decide) B p
  let D := a+b+c+d+f+2*Real.logb 2 M
  let C := 20+|D|
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro r
  let P := rationalEuclideanVectorCode 1 (realDyadicGrid p r)
  let X := rationalEuclideanVectorCode 2 (realDyadicGrid x (r+dyadicGridShift 2))
  have h₁ := ha P X
  have h₂ := hb r
  change (oraclePrefixComplexityNat B P X : ℝ) ≤ _ at h₂
  have h₃ := hc x r
  change (oracleComplexity B X : ℝ) ≤ _ at h₃
  have h₄ : (precisionComplexityNat (euclideanPresentation 2) O x
      (dyadicRadius r) : ℝ) ≤ (oracleComplexity O X : ℝ) := by
    exact_mod_cast euclideanPrecisionComplexity_le_fineGridCode O x r
  have h₅ := hd p r
  change (precisionComplexityNat (euclideanPresentation 1) B p (dyadicRadius r) : ℝ) ≤
    (oracleComplexity B P : ℝ)+4*Real.logb 2 ((r:ℝ)+2)+d at h₅
  have h₆ := hf p r
  change (oracleComplexity O P : ℝ) ≤ _ at h₆
  have hlin := hlinear [] r
  change (oracleComplexity B P : ℝ)+1 ≤ M*((r:ℝ)+2) at hlin
  have hlog : Real.logb 2 ((oracleComplexity B P : ℝ)+1) ≤
      Real.logb 2 M+Real.logb 2 ((r:ℝ)+2) := by
    calc
      _ ≤ Real.logb 2 (M*((r:ℝ)+2)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hlin
      _ = _ := by rw [Real.logb_mul hM.ne' (by positivity)]
  have hnonneg : 0 ≤ Real.logb 2 ((r:ℝ)+2) :=
    Real.logb_nonneg (by norm_num) (by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)])
  have hD : D ≤ C := by dsimp [C]; linarith [le_abs_self D]
  have hC : 20 ≤ C := by dsimp [C]; linarith [abs_nonneg D]
  have hmul := mul_le_mul_of_nonneg_right hC hnonneg
  change (precisionComplexityNat (euclideanPresentation 1) B p (dyadicRadius r) : ℝ) -
    (precisionComplexityNat (euclideanPresentation 1) O p (dyadicRadius r) : ℝ) ≤ _
  dsimp only [D] at hD
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hlog,hmul,hD]

end

end Kolmogorov.PointToSet.Cholak
