/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.LutzStullPointwise

/-! # Single-scale form of the Lutz–Stull projection chain

This file restates the chain behind `lutzStull_projection_precision_lower`
with two changes, keeping all other arguments verbatim.

* The direction-slope hypothesis is required only at scales `u ≤ r`, and
  only inside the quantifier over the scale `r`. Its additive slack may be
  logarithmic in `r` (`S * log₂ (r+2) + S`).
* The hypotheses that the oracle computes the canonical point names of the
  direction and its coordinate permutations are replaced by the weaker
  statement that the oracle describes each of them at precision `u` with
  `O(log u)` bits (`LogPrecisionKnown`). This is all the chain uses.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Computability ENNReal RealInnerProductSpace

/-- The oracle `O` describes `x` at every dyadic precision `r` with a
logarithmic number of bits. -/
def LogPrecisionKnown {d : ℕ} (O : Set ℕ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ c : ℝ, ∀ r : ℕ,
    (precisionComplexityNat (euclideanPresentation d) O x (dyadicRadius r) : ℝ) ≤
      c * Real.logb 2 ((r : ℝ) + 2) + c

/-- Precision complexity can only drop, up to a constant, under a stronger oracle. -/
theorem precisionComplexityNat_le_of_turing {d : ℕ} (A O : Set ℕ)
    (hAO : charOracle A ≤ᵀ charOracle O) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℕ),
      precisionComplexityNat (euclideanPresentation d) O x (dyadicRadius r) ≤
        precisionComplexityNat (euclideanPresentation d) A x (dyadicRadius r) + c := by
  obtain ⟨c, hc⟩ := oracle_monotonicity A O hAO
  refine ⟨c, fun x r => ?_⟩
  obtain ⟨i, hi, heq⟩ := staticPointDimensions_attained (euclideanPresentation d) A x
    (dyadicRadius r) (dyadicRadius_pos r)
  have hA : precisionComplexityNat (euclideanPresentation d) A x (dyadicRadius r) =
      oracleNatComplexity A i := by
    unfold precisionComplexityNat
    rw [heq, ENat.toNat_natCast]
  have hO : precisionComplexityNat (euclideanPresentation d) O x (dyadicRadius r) ≤
      oracleNatComplexity O i := by
    have h : precisionComplexity (euclideanPresentation d) O x (dyadicRadius r) ≤
        (oracleNatComplexity O i : ENat) :=
      iInf_le_of_le i (iInf_le_of_le hi le_rfl)
    unfold precisionComplexityNat
    exact (ENat.toNat_le_toNat h (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)
  rw [hA]
  exact hO.trans (hc (natBits i))

theorem LogPrecisionKnown.mono {d : ℕ} {A O : Set ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : LogPrecisionKnown A x) (hAO : charOracle A ≤ᵀ charOracle O) :
    LogPrecisionKnown O x := by
  obtain ⟨c, hc⟩ := hx
  obtain ⟨a, ha⟩ := precisionComplexityNat_le_of_turing (d := d) A O hAO
  refine ⟨|c| + a, fun r => ?_⟩
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have h1 : (precisionComplexityNat (euclideanPresentation d) O x (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation d) A x (dyadicRadius r) : ℝ) + a := by
    exact_mod_cast ha x r
  have h2 := hc r
  have h3 : c * Real.logb 2 ((r : ℝ) + 2) ≤ |c| * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) hL
  nlinarith [le_abs_self c, Nat.cast_nonneg (α := ℝ) a]

/-- A point computed by its own canonical point oracle is logarithmically known. -/
theorem logPrecisionKnown_pointOracle {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    LogPrecisionKnown (pointOracle x) x := by
  obtain ⟨c, hc⟩ := pointOracle_precision_log x
  refine ⟨|c| + 2, fun r => ?_⟩
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hlog : Real.logb 2 ((r : ℝ) + 1) ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have h := hc r
  nlinarith [le_abs_self c, abs_nonneg c]

/-! ### The fibre query with a logarithmically known direction -/

private def ssQuery_data (w : BitString) : BitString :=
  pairCode (decodeSecond (decodeFirst (decodeFirst w)))
    (pairCode (decodeSecond w) (decodeSecond (decodeFirst w)))

private theorem ssQuery_data_computable : Computable ssQuery_data := by
  have h₁ := decodeFirst_computable.comp decodeFirst_computable
  have hA := decodeSecond_computable.comp h₁
  have hB := decodeSecond_computable.comp decodeFirst_computable
  have hC := pairCode_computable.comp (decodeSecond_computable.pair hB)
  have h := pairCode_computable.comp (hA.pair hC)
  exact h

private theorem ssQuery_composition (O : Set ℕ) :
    ∃ c : ℝ, ∀ p σ V T Y : BitString,
      (oraclePrefixComplexityNat O Y (pairCode p σ) : ℝ) ≤
        (oraclePrefixComplexityNat O T (pairCode p σ) : ℝ) +
        (oraclePrefixComplexityNat O Y (pairCode σ (pairCode V T)) : ℝ) +
        (oracleComplexity O V : ℝ) + c := by
  obtain ⟨a, ha⟩ := oracle_string_chain_in_context O
  obtain ⟨b, hb⟩ := oracle_condition_map_le O ssQuery_data ssQuery_data_computable
  obtain ⟨c, hc⟩ := oracle_conditional_remove_short_info O
  obtain ⟨d, hd⟩ := oracle_output_map_le O decodeSecond decodeSecond_computable
  refine ⟨a + (b : ℝ) + (c : ℝ) + (d : ℝ), ?_⟩
  intro p σ V T Y
  let P := pairCode p σ
  let Q := pairCode P T
  have hmap : oraclePrefixComplexityNat O Y (pairCode Q V) ≤
      oraclePrefixComplexityNat O Y (pairCode σ (pairCode V T)) + b := by
    simpa only [Q, P, ssQuery_data, decodeFirst_pairCode, decodeSecond_pairCode] using
      hb Y (pairCode Q V)
  have hrem : (oraclePrefixComplexityNat O Y Q : ℝ) ≤
      (oraclePrefixComplexityNat O Y (pairCode σ (pairCode V T)) : ℝ) +
        (oracleComplexity O V : ℝ) + (b : ℝ) + (c : ℝ) := by
    have hh := hc Y Q V
    exact_mod_cast (show oraclePrefixComplexityNat O Y Q ≤
      oraclePrefixComplexityNat O Y (pairCode σ (pairCode V T)) +
        oracleComplexity O V + b + c by omega)
  have hproj : (oraclePrefixComplexityNat O Y P : ℝ) ≤
      (oraclePrefixComplexityNat O (pairCode T Y) P : ℝ) + (d : ℝ) := by
    have hh := hd (pairCode T Y) P
    rw [decodeSecond_pairCode] at hh
    exact_mod_cast hh
  linarith only [(ha P T Y).1, hrem, hproj]

private theorem ssCanonicalCentre {d : ℕ} (i : ℕ) :
    rationalEuclideanPoint (rationalEuclideanVectorDecode d
      (natBits (euclideanCanonicalIndex d i))) = (euclideanPresentation d).ι i := by
  simp only [rationalEuclideanVectorDecode, natBits, decodeBits_natBits,
    euclideanCanonicalIndex, Encodable.encodek, Option.getD_some,
    euclideanPresentation_center_rationalVector]

private theorem ssCanonicalCode {d : ℕ} (i : ℕ) :
    rationalEuclideanVectorCode d (rationalEuclideanVectorDecode d
      (natBits (euclideanCanonicalIndex d i))) = natBits (euclideanCanonicalIndex d i) := by
  simp only [rationalEuclideanVectorDecode, natBits, decodeBits_natBits,
    euclideanCanonicalIndex, Encodable.encodek, Option.getD_some,
    rationalEuclideanVectorCode]

/-- A logarithmically known direction has, at each precision, a rational
approximation of logarithmic oracle complexity. -/
theorem logPrecisionKnown_centre {d : ℕ} (O : Set ℕ)
    (e : EuclideanSpace ℝ (Fin d)) (he : LogPrecisionKnown O e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, ∃ v : Fin d → ℚ,
      dist (rationalEuclideanPoint v) e < dyadicRadius r ∧
      (oracleComplexity O (rationalEuclideanVectorCode d v) : ℝ) ≤
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨c, hc⟩ := he
  let f : BitString → BitString := fun s => natBits (euclideanCanonicalIndex d (decodeBits s))
  have hf : Computable f := natBits_computable.comp
    ((euclideanCanonicalIndex_computable d).comp decodeBits_computable)
  obtain ⟨b, hb⟩ := oracle_output_map_le O f hf
  refine ⟨|c| + b, by positivity, fun r => ?_⟩
  obtain ⟨i, hi, heq⟩ := staticPointDimensions_attained (euclideanPresentation d) O e
    (dyadicRadius r) (dyadicRadius_pos r)
  refine ⟨rationalEuclideanVectorDecode d (natBits (euclideanCanonicalIndex d i)), ?_, ?_⟩
  · rw [ssCanonicalCentre]
    exact hi
  · have hP : precisionComplexityNat (euclideanPresentation d) O e (dyadicRadius r) =
        oracleNatComplexity O i := by
      unfold precisionComplexityNat
      rw [heq, ENat.toNat_natCast]
    have hf' : f (natBits i) = natBits (euclideanCanonicalIndex d i) := by
      simp [f, natBits]
    have hp : (oracleComplexity O (f (natBits i)) : ℝ) ≤
        (oracleNatComplexity O i : ℝ) + (b : ℝ) := by
      exact_mod_cast hb (natBits i) []
    rw [ssCanonicalCode, ← hf']
    have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := Real.logb_nonneg (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) r])
    have h2 := hc r
    rw [hP] at h2
    have h3 : c * Real.logb 2 ((r : ℝ) + 2) ≤ |c| * Real.logb 2 ((r : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self c) hL
    nlinarith [le_abs_self c, Nat.cast_nonneg (α := ℝ) b]

/-- `fibreQuery_from_scalar_maxMin` with a logarithmically known direction. -/
theorem ssFibreQuery_from_scalar_maxMin {d : ℕ} (hd : 0 < d) (B O : Set ℕ)
    (hBO : charOracle B ≤ᵀ charOracle O)
    (e z : EuclideanSpace ℝ (Fin d))
    (he : ‖e‖ = 1) (heO : LogPrecisionKnown O e)
    (c : Fin d → ℚ) (M : ℚ)
    (hc : dist (rationalEuclideanPoint c) z < 1/8)
    (hM : ‖rationalEuclideanPoint c‖ + 3 ≤ (M : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : BitString) (r a j : ℕ),
      dyadicRadius r ≤ 1/8 →
      dist ((euclideanPresentation d).ι j) z < dyadicRadius a →
      ∃ (v : Fin d → ℚ) (t : ℚ) (word : BitString),
        dist (rationalEuclideanPoint v) e < dyadicRadius r ∧
        |inner ℝ e z - (t : ℝ)| < dyadicRadius r ∧
        word ∈ fibreSearchOutput d B c M σ (fibreSearchQuery v t r)
          (advisedPrecisionComplexityNat d B z r σ) ∧
        (oraclePrefixComplexityNat O word
          (pairCode (natBits (euclideanCanonicalIndex d j)) σ) : ℝ) ≤
          (advisedConditionalPrecisionComplexityNat 1 d (by decide) hd O
            (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) z r a σ : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C₁, h₁⟩ := fibreSearchOutput_log_description_of_codes B c M z
  obtain ⟨C₂, hC₂, h₂⟩ := logPrecisionKnown_centre O e heO
  obtain ⟨C₃, h₃⟩ := ssQuery_composition O
  obtain ⟨C₄, h₄⟩ := oraclePrefixComplexityNat_mono_oracle_conditional B O hBO
  let K := 4 + |C₁| + C₂ + |C₃| + (C₄ : ℝ)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro σ r a j hr hj
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)
  obtain ⟨i, hi, hcost⟩ := advisedConditionalPrecisionComplexityNat_output_at_condition
    1 d (by decide) hd O y z r a σ j hj
  let u := rationalEuclideanVectorDecode 1 (natBits (euclideanCanonicalIndex 1 i))
  let t := u 0
  obtain ⟨v, hvi, hvc⟩ := h₂ r
  have ht : |inner ℝ e z - (t : ℝ)| < dyadicRadius r := by
    have h' : dist (rationalEuclideanPoint u) y < dyadicRadius r := by
      rw [show rationalEuclideanPoint u = (euclideanPresentation 1).ι i from ssCanonicalCentre i]
      exact hi
    have hh : dist (rationalEuclideanPoint u 0) (y 0) ≤ dist (rationalEuclideanPoint u) y := by
      rw [dist_eq_norm, dist_eq_norm]
      simpa only [PiLp.sub_apply] using PiLp.norm_apply_le (rationalEuclideanPoint u - y) (0 : Fin 1)
    have h'' := hh.trans_lt h'
    simpa only [Real.dist_eq, rationalEuclideanPoint_apply, y, PiLp.toLp_apply, t, abs_sub_comm] using h''
  let query := fibreSearchQuery v t r
  let budget := advisedPrecisionComplexityNat d B z r σ
  have hdom : (fibreSearchOutput d B c M σ query budget).Dom :=
    fibreSearchOutput_source d B c v M t r σ e z he hc hvi.le ht hr hM
  obtain ⟨word, hw⟩ := Part.dom_iff_mem.mp hdom
  refine ⟨v,t,word,hvi,ht,hw,?_⟩
  let V := rationalEuclideanVectorCode d v
  let T := rationalEuclideanVectorCode 1 (fun _ => t)
  let p := natBits (euclideanCanonicalIndex d j)
  have hT : T = natBits (euclideanCanonicalIndex 1 i) := by
    have hu : (fun _ : Fin 1 => t) = u := by
      funext j
      rw [Subsingleton.elim j (0 : Fin 1)]
    change rationalEuclideanVectorCode 1 (fun _ => t) = _
    rw [hu]
    exact ssCanonicalCode i
  have hscalar : (oraclePrefixComplexityNat O T (pairCode p σ) : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat 1 d (by decide) hd O y z r a σ : ℝ) := by
    rw [hT]
    exact_mod_cast hcost
  have hsim : (oraclePrefixComplexityNat O word (pairCode σ (pairCode V T)) : ℝ) ≤
      (oraclePrefixComplexityNat B word (pairCode σ (pairCode V T)) : ℝ) + (C₄ : ℝ) := by
    exact_mod_cast h₄ word (pairCode σ (pairCode V T))
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hK1 : 4 + C₂ ≤ K := by
    dsimp [K]; linarith [abs_nonneg C₁, abs_nonneg C₃, Nat.cast_nonneg (α := ℝ) C₄]
  have hK2 : C₁ + C₂ + C₃ + (C₄ : ℝ) ≤ K := by
    dsimp [K]; linarith [le_abs_self C₁, le_abs_self C₃]
  change (oraclePrefixComplexityNat O word (pairCode p σ) : ℝ) ≤
    (advisedConditionalPrecisionComplexityNat 1 d (by decide) hd O y z r a σ : ℝ) +
      K * Real.logb 2 ((r : ℝ) + 2) + K
  linarith only [hscalar, hsim, h₁ σ word v t r hw, hvc, h₃ p σ V T word,
    mul_le_mul_of_nonneg_right hK1 hL, hK2]

/-- `fibreScalar_source_refinement` with a logarithmically known direction. -/
theorem ssFibreScalar_source_refinement {d : ℕ} (hd : 0 < d) (B O : Set ℕ)
    (hBO : charOracle B ≤ᵀ charOracle O)
    (e z : EuclideanSpace ℝ (Fin d))
    (he : ‖e‖ = 1) (heO : LogPrecisionKnown O e)
    (c : Fin d → ℚ) (M : ℚ)
    (hc : dist (rationalEuclideanPoint c) z < 1/8)
    (hM : ‖rationalEuclideanPoint c‖ + 3 ≤ (M : ℝ)) :
    ∃ C E : ℝ, 0 ≤ C ∧ 0 ≤ E ∧
      ∀ (σ : BitString) (r a j : ℕ) (η α β δ J D : ℝ),
        let L := Real.logb 2 ((r : ℝ) + 2)
        dyadicRadius r ≤ 1/8 →
        ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2) * dyadicRadius r ≤ 1/2 →
        dist ((euclideanPresentation d).ι j) z < dyadicRadius a →
        0 < δ → 0 ≤ α → 0 ≤ β → 0 ≤ J → 0 ≤ D →
        (advisedPrecisionComplexityNat d B z r σ : ℝ) ≤
          (η + α) * (r : ℝ) + J * L + J →
        (∀ (w : EuclideanSpace ℝ (Fin d)) (k : ℕ), 1 ≤ k → k ≤ r →
          inner ℝ e w = inner ℝ e z →
          dist w z < 1 → dyadicRadius k ≤ dist z w → dist z w < dyadicRadius (k - 1) →
          η * (r : ℝ) + δ * ((r - k : ℕ) : ℝ) - β * (r : ℝ) - (D * L + D) ≤
            (advisedPrecisionComplexityNat d B w r σ : ℝ)) →
        (advisedPrecisionComplexityNat d O z r
          (pairCode (natBits (euclideanCanonicalIndex d j)) σ) : ℝ) ≤
          (advisedConditionalPrecisionComplexityNat 1 d (by decide) hd O
            (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) z r a σ : ℝ) +
          (d : ℝ) * (((α + β) * (r : ℝ) + (J + C + D) * L + (J + C + D)) / δ) +
          E * L + E := by
  have hM0 : 0 ≤ (M : ℝ) := by
    linarith only [hM, norm_nonneg (rationalEuclideanPoint c)]
  obtain ⟨C, E, hC, hE, href⟩ :=
    fibreSearchOutput_source_refinement d hd B O c M hM0
  obtain ⟨Q, hQ, hquery⟩ := ssFibreQuery_from_scalar_maxMin hd B O hBO e z he heO c M hc hM
  refine ⟨C, E + Q, hC, by linarith only [hE, hQ], ?_⟩
  intro σ r a j η α β δ J D
  dsimp only
  intro hr hsmall hj hδ hα hβ hJ hD hup hlo
  obtain ⟨v, t, word, hv, ht, hw, hdesc⟩ := hquery σ r a j hr hj
  have h' :=
    href v t r σ (pairCode (natBits (euclideanCanonicalIndex d j)) σ)
      word _ e z η α β δ J D he hv.le ht hc hsmall hw hδ hα hβ hJ hD hup hlo
  linarith only [h', hdesc]

/-- `fibreScalar_source_refinement_centreFree` with a logarithmically known direction. -/
theorem ssFibreScalar_source_refinement_centreFree {d : ℕ}
    (hd : 0 < d) (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O)
    (e z : EuclideanSpace ℝ (Fin d))
    (he : ‖e‖ = 1) (heO : LogPrecisionKnown O e)
    (c : Fin d → ℚ) (M : ℚ)
    (hc : dist (rationalEuclideanPoint c) z < 1/8)
    (hM : ‖rationalEuclideanPoint c‖ + 3 ≤ (M : ℝ)) :
    ∃ C E : ℝ, 0 ≤ C ∧ 0 ≤ E ∧
      ∀ (σ : BitString) (r : ℕ) (η α β δ J D : ℝ),
        let L := Real.logb 2 ((r : ℝ) + 2)
        dyadicRadius r ≤ 1/8 →
        ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2) * dyadicRadius r ≤ 1/2 →
        0 < δ → 0 ≤ α → 0 ≤ β → 0 ≤ J → 0 ≤ D →
        (advisedPrecisionComplexityNat d B z r σ : ℝ) ≤
          (η + α) * (r : ℝ) + J * L + J →
        (∀ (w : EuclideanSpace ℝ (Fin d)) (k : ℕ), 1 ≤ k → k ≤ r →
          inner ℝ e w = inner ℝ e z →
          dist w z < 1 → dyadicRadius k ≤ dist z w → dist z w < dyadicRadius (k - 1) →
          η * (r : ℝ) + δ * ((r - k : ℕ) : ℝ) - β * (r : ℝ) - (D * L + D) ≤
            (advisedPrecisionComplexityNat d B w r σ : ℝ)) →
        (advisedPrecisionComplexityNat d O z r σ : ℝ) ≤
          (advisedPrecisionComplexityNat 1 O
            (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) r σ : ℝ) +
          (d : ℝ) * (((α + β) * (r : ℝ) + (J + C + D) * L + (J + C + D)) / δ) +
          E * L + E := by
  obtain ⟨C, E, hC, hE, href⟩ := ssFibreScalar_source_refinement hd B O hBO e z he heO c M hc hM
  let j := euclideanPointIndex z 0
  have hj : dist ((euclideanPresentation d).ι j) z < dyadicRadius 0 :=
    euclideanPointIndex_spec z 0
  obtain ⟨a, ha⟩ := advisedPrecisionComplexityNat_fix_condition O
    (natBits (euclideanCanonicalIndex d j))
  obtain ⟨b, hb⟩ := advisedConditionalPrecisionComplexityNat_le_advisedPrecisionComplexityNat_uniform O
  let F := E + (a : ℝ) + (b : ℝ)
  refine ⟨C, F, hC, by dsimp [F]; positivity, ?_⟩
  intro σ r η α β δ J D
  dsimp only
  intro hr hsmall hδ hα hβ hJ hD hup hlo
  have h := href σ r 0 j η α β δ J D hr hsmall hj hδ hα hβ hJ hD hup hlo
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)
  have ha' : (advisedPrecisionComplexityNat d O z r σ : ℝ) ≤
      (advisedPrecisionComplexityNat d O z r
        (pairCode (natBits (euclideanCanonicalIndex d j)) σ) : ℝ) + a := by
    exact_mod_cast ha d z r σ
  have hb' : (advisedConditionalPrecisionComplexityNat 1 d (by decide) hd O y z r 0 σ : ℝ) ≤
      (advisedPrecisionComplexityNat 1 O y r σ : ℝ) + b := by
    exact_mod_cast hb 1 d (by decide) hd y z r 0 σ
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  change _ ≤ (advisedPrecisionComplexityNat 1 O y r σ : ℝ) + _ + F * _ + F
  dsimp only [F]
  linarith only [h, ha', hb',
    mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hlog,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hlog]

/-! ### Annular and conditional packages -/

/-- `projection_precision_lower_of_annular` with a logarithmically known direction. -/
theorem ssProjection_precision_lower_of_annular
    {d : ℕ} (hd : 0 < d) (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O)
    (e z : EuclideanSpace ℝ (Fin d))
    (he : ‖e‖ = 1) (heO : LogPrecisionKnown O e)
    (η loss : ℝ) (hη : 0 ≤ η) (hδ : 0 < 1 - loss - η)
    (hηdim : ENNReal.ofReal η <
      (staticPointDimensions (euclideanPresentation d) B z).1)
    (c : Fin d → ℚ) (M : ℚ)
    (hc : dist (rationalEuclideanPoint c) z < 1/8)
    (hM : ‖rationalEuclideanPoint c‖ + 3 ≤ (M : ℝ)) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ (D ε : ℝ) (r : ℕ),
        let L := Real.logb 2 ((r : ℝ) + 2)
        let δ := 1 - loss - η
        let E := H + ((d : ℝ) / δ) * D
        0 ≤ D → 0 ≤ ε →
        dyadicRadius r ≤ 1/8 →
        ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2) * dyadicRadius r ≤ 1/2 →
        (precisionComplexityNat (euclideanPresentation d) B z (dyadicRadius r) : ℝ) -
          ε * (r : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation d) O z (dyadicRadius r) : ℝ) →
        (∀ (w : EuclideanSpace ℝ (Fin d)) (k : ℕ), 1 ≤ k → k ≤ r →
          inner ℝ e w = inner ℝ e z →
          dist w z < 1 → dyadicRadius k ≤ dist z w → dist z w < dyadicRadius (k - 1) →
          η * (k : ℝ) + (1 - loss) * ((r - k : ℕ) : ℝ) - ε * (r : ℝ) - (D * L + D) ≤
            (advisedPrecisionComplexityNat d B w r (advisedCapAdvice d hd B z η r) : ℝ)) →
        η * (r : ℝ) - (1 + (d : ℝ) / δ) * (ε * (r : ℝ)) - (E * L + E) ≤
          (precisionComplexityNat (euclideanPresentation 1) O
            (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) (dyadicRadius r) : ℝ) := by
  let δ : ℝ := 1 - loss - η
  have hΔ : 0 < δ := hδ
  let Q : ℝ := (d : ℝ) / δ
  have hQ : 0 ≤ Q := div_nonneg (Nat.cast_nonneg d) hΔ.le
  obtain ⟨J, hJ, hprof⟩ := projectionCapProfile_of_lowerDimension d hd B z η hη hηdim
  obtain ⟨T, hT, hretain⟩ := advisedCap_retention_at d hd B O hBO z
  obtain ⟨C, E, hC, hE, href⟩ :=
    ssFibreScalar_source_refinement_centreFree hd B O hBO e z he heO c M hc hM
  obtain ⟨a, ha⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat 1 O
  let H : ℝ := J + T + E + Q * (J + C) + (a : ℝ)
  refine ⟨H, ?_, ?_⟩
  · dsimp only [H]
    have h := mul_nonneg hQ (add_nonneg hJ hC)
    linarith only [hJ, hT, hE, h, Nat.cast_nonneg (α := ℝ) a]
  intro D ε r
  dsimp only
  intro hD hε hr hsmall hni hann
  let L := Real.logb 2 ((r : ℝ) + 2)
  let σ := advisedCapAdvice d hd B z η r
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hupper :
      (advisedPrecisionComplexityNat d B z r σ : ℝ) ≤
        (η + 0) * (r : ℝ) + J * L + J := by
    simpa only [add_zero, σ, L] using (hprof r).1
  have hlow := (hprof r).2 r le_rfl
  have hret := hretain η ε hη r hni
  have hann' (w : EuclideanSpace ℝ (Fin d)) (k : ℕ)
      (hk : 1 ≤ k) (hkr : k ≤ r) (heq : inner ℝ e w = inner ℝ e z)
      (hu : dist w z < 1) (hlo : dyadicRadius k ≤ dist z w)
      (hhi : dist z w < dyadicRadius (k - 1)) :
      η * (r : ℝ) + δ * ((r - k : ℕ) : ℝ) - ε * (r : ℝ) - (D * L + D) ≤
        (advisedPrecisionComplexityNat d B w r σ : ℝ) := by
    have h := hann w k hk hkr heq hu hlo hhi
    convert h using 1
    rw [Nat.cast_sub hkr]
    dsimp only [δ]
    ring
  have hh := href σ r η 0 ε δ J D hr hsmall hΔ le_rfl hε hJ hD hupper hann'
  have hh' :
      (advisedPrecisionComplexityNat d O z r σ : ℝ) ≤
        (advisedPrecisionComplexityNat 1 O y r σ : ℝ) +
          Q * ((ε * (r : ℝ)) + (J + C + D) * L + (J + C + D)) + E * L + E := by
    simpa only [y, L, zero_add, ← mul_div_assoc, Q, div_mul_eq_mul_div] using hh
  have hscalar : (advisedPrecisionComplexityNat 1 O y r σ : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) O y (dyadicRadius r) : ℝ) + a := by
    exact_mod_cast ha σ y r
  change η * (r : ℝ) - (1 + Q) * (ε * (r : ℝ)) - ((H + Q * D) * L + (H + Q * D)) ≤ _
  dsimp only [H]
  linarith only [hh', hret, hlow, hscalar, mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hL]

/-- `projection_precision_lower_of_conditional` with a logarithmically known direction. -/
theorem ssProjection_precision_lower_of_conditional
    {d : ℕ} (hd : 0 < d) (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O)
    (e z : EuclideanSpace ℝ (Fin d))
    (he : ‖e‖ = 1) (heO : LogPrecisionKnown O e)
    (η loss : ℝ) (hη : 0 ≤ η) (hδ : 0 < 1 - loss - η)
    (hηdim : ENNReal.ofReal η <
      (staticPointDimensions (euclideanPresentation d) B z).1)
    (c : Fin d → ℚ) (M : ℚ)
    (hc : dist (rationalEuclideanPoint c) z < 1/8)
    (hM : ‖rationalEuclideanPoint c‖ + 3 ≤ (M : ℝ)) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ (D ε : ℝ) (r : ℕ),
        let L := Real.logb 2 ((r : ℝ) + 2)
        let Q := (d : ℝ) / (1 - loss - η)
        let E := H + Q * D
        let σ := advisedCapAdvice d hd B z η r
        0 ≤ D → 0 ≤ ε →
        dyadicRadius r ≤ 1/8 →
        ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2) * dyadicRadius r ≤ 1/2 →
        (precisionComplexityNat (euclideanPresentation d) B z (dyadicRadius r) : ℝ) -
          ε * (r : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation d) O z (dyadicRadius r) : ℝ) →
        (∀ (w : EuclideanSpace ℝ (Fin d)) (k : ℕ), 1 ≤ k → k ≤ r →
          inner ℝ e w = inner ℝ e z →
          dist w z < 1 → dyadicRadius k ≤ dist z w → dist z w < dyadicRadius (k - 1) →
          (1 - loss) * ((r - k : ℕ) : ℝ) - ε * (r : ℝ) - (D * L + D) ≤
            (advisedConditionalPrecisionComplexityNat d d hd hd B w z r r σ : ℝ)) →
        η * (r : ℝ) - (1 + Q) * (ε * (r : ℝ)) - (E * L + E) ≤
          (precisionComplexityNat (euclideanPresentation 1) O
            (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) (dyadicRadius r) : ℝ) := by
  obtain ⟨C, hC, hproj⟩ :=
    ssProjection_precision_lower_of_annular hd B O hBO e z he heO η loss hη hδ hηdim c M hc hM
  obtain ⟨J, hJ, hprof⟩ := projectionCapProfile_of_lowerDimension d hd B z η hη hηdim
  obtain ⟨T, hT, hchain⟩ := advisedCoarse_add_conditional_le_nearby_precision hd B z
  let Q : ℝ := (d : ℝ) / (1 - loss - η)
  have hQ : 0 ≤ Q := div_nonneg (Nat.cast_nonneg d) hδ.le
  refine ⟨C + Q * (J + T), add_nonneg hC (mul_nonneg hQ (add_nonneg hJ hT)), ?_⟩
  intro D ε r
  dsimp only
  intro hD hε hr hsmall hni hcond
  have htot : 0 ≤ J + T + D := add_nonneg (add_nonneg hJ hT) hD
  let L := Real.logb 2 ((r : ℝ) + 2)
  let σ := advisedCapAdvice d hd B z η r
  have hAnn (w : EuclideanSpace ℝ (Fin d)) (k : ℕ)
      (hk : 1 ≤ k) (hkr : k ≤ r) (heq : inner ℝ e w = inner ℝ e z)
      (hunit : dist w z < 1) (hlo : dyadicRadius k ≤ dist z w)
      (hhi : dist z w < dyadicRadius (k - 1)) :
      η * (k : ℝ) + (1 - loss) * ((r - k : ℕ) : ℝ) - ε * (r : ℝ) -
        ((J + T + D) * L + (J + T + D)) ≤
          (advisedPrecisionComplexityNat d B w r σ : ℝ) := by
    have hh : dyadicRadius (k - 1) = 2 * dyadicRadius k := by
      cases k with
      | zero => omega
      | succ k =>
        simp only [Nat.add_one_sub_one, dyadicRadius, pow_succ]
        field_simp
    have hnear : dist w z < 2 * dyadicRadius k := by
      rw [dist_comm, ← hh]
      exact hhi
    linarith only [(hprof r).2 k hkr, hchain w σ k r hkr hnear,
      hcond w k hk hkr heq hunit hlo hhi]
  have hfinal := hproj (J + T + D) ε r htot hε hr hsmall hni hAnn
  have hcombine : C + Q * (J + T) + Q * D = C + Q * (J + T + D) := by ring
  change _ - ((C + Q * (J + T) + Q * D) * L + (C + Q * (J + T) + Q * D)) ≤ _
  rw [hcombine]
  exact hfinal

/-! ### Fibre information with logarithmically known direction blocks -/

private theorem ssDirectionWords_log {m n : ℕ} (hm : 0 < m) (B : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, ∀ u : ℕ,
      let G := rationalEuclideanVectorCode n (realDyadicGrid y u)
      let X := rationalEuclideanVectorCode m (realDyadicGrid x u)
      2 * Real.logb 2 ((oracleComplexity B G : ℝ) + 1) +
        2 * Real.logb 2 ((oracleComplexity B (pairCode G X) : ℝ) + 1) ≤
           4 * Real.logb 2 ((u : ℝ) + 2) + C := by
  have hmn : 0 < m+n := by omega
  obtain ⟨M, hM, hlin⟩ := advisedGridCode_complexity_linear_at_point
    (m+n) hmn B (euclideanAppend x y)
  obtain ⟨a, ha⟩ := oracle_realDyadicGrid_condition_first_equiv B m n
  obtain ⟨b, hb⟩ := oracle_output_map_le B decodeFirst decodeFirst_computable
  let N := M + (a : ℝ) + (b : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨4 * Real.logb 2 N, ?_⟩
  intro u
  let G := rationalEuclideanVectorCode n (realDyadicGrid y u)
  let X := rationalEuclideanVectorCode m (realDyadicGrid x u)
  let E := pairCode G X
  let P := rationalEuclideanVectorCode (m+n) (realDyadicGrid (euclideanAppend x y) u)
  have hE : (oracleComplexity B E : ℝ) ≤ (oracleComplexity B P : ℝ) + (a : ℝ) := by
    exact_mod_cast (ha x y u).2
  have hG : (oracleComplexity B G : ℝ) ≤ (oracleComplexity B E : ℝ) + (b : ℝ) := by
    have hh := hb E []
    simp only [E, decodeFirst_pairCode] at hh
    exact_mod_cast hh
  have hPos : (1 : ℝ) ≤ (u : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) u]
  have hScaled := mul_le_mul_of_nonneg_left hPos (show 0 ≤ (a : ℝ) + (b : ℝ) by positivity)
  have hPlin : (oracleComplexity B P : ℝ) + 1 ≤ M * ((u : ℝ) + 2) := hlin [] u
  have hGlin : (oracleComplexity B G : ℝ) + 1 ≤ N * ((u : ℝ) + 2) := by
    dsimp [N]
    linarith only [hE, hG, hPlin, hScaled]
  have hElin : (oracleComplexity B E : ℝ) + 1 ≤ N * ((u : ℝ) + 2) := by
    dsimp [N]
    linarith only [hE, hPlin, hScaled, Nat.cast_nonneg (α := ℝ) b]
  have hgl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hGlin
  have hel := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hElin
  rw [Real.logb_mul hN.ne' (by positivity)] at hgl hel
  change 2 * Real.logb 2 ((oracleComplexity B G : ℝ) + 1) +
    2 * Real.logb 2 ((oracleComplexity B E : ℝ) + 1) ≤
      4 * Real.logb 2 ((u : ℝ) + 2) + 4 * Real.logb 2 N
  linarith only [hgl,hel]

/-- Grid words of logarithmically known direction blocks have
logarithmic complexity relative to the oracle. -/
theorem ssPairedDirectionGrid_log {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (O : Set ℕ) (hO : LogPrecisionKnown O (euclideanAppend x y)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℕ,
      (oracleComplexity O (pairCode
        (rationalEuclideanVectorCode n (realDyadicGrid y u))
        (rationalEuclideanVectorCode m (realDyadicGrid x u))) : ℝ) ≤
        C * Real.logb 2 ((u : ℝ) + 2) + C := by
  obtain ⟨c, hc⟩ := hO
  obtain ⟨b, hb⟩ := euclideanAppend_coarseGridCode_equiv O m n
  refine ⟨|c| + 4 + |b|, by positivity, fun u => ?_⟩
  have hL : 0 ≤ Real.logb 2 ((u : ℝ) + 2) := Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) u])
  have h1 := (hb x y u).2
  have h2 := hc u
  have h3 : c * Real.logb 2 ((u : ℝ) + 2) ≤ |c| * Real.logb 2 ((u : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) hL
  nlinarith [le_abs_self c, le_abs_self b, abs_nonneg b]

/-- `fibreDirection_information` with logarithmically known direction blocks. -/
theorem ssFibreDirection_information {m n d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin d))
    (hO : LogPrecisionKnown O (euclideanAppend x y)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η loss D ε : ℝ) (u r : ℕ),
      0 ≤ η → ENNReal.ofReal η < (staticPointDimensions (euclideanPresentation d) B z).1 →
      u ≤ r →
      (precisionComplexityNat (euclideanPresentation d) B z (dyadicRadius r) : ℝ) -
          ε * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation d) O z (dyadicRadius r) : ℝ) →
      let G := rationalEuclideanVectorCode n (realDyadicGrid y u)
      let X := rationalEuclideanVectorCode m (realDyadicGrid x u)
      let Z := rationalEuclideanVectorCode d (realDyadicGrid z r)
      (1-loss) * (u : ℝ) - D ≤ (oraclePrefixComplexityNat B X G : ℝ) →
      (1-loss) * (u : ℝ) - D - ε * (r : ℝ) -
        (C * Real.logb 2 ((r : ℝ) + 2) + C) ≤
        (oraclePrefixComplexityNat B X
          (pairCode (pairCode G Z) (advisedCapAdvice d hd B z η r)) : ℝ) := by
  obtain ⟨a, ha⟩ := oracle_finite_paired_retained_transfer B O hBO
  obtain ⟨b, hb0, hb⟩ := ssPairedDirectionGrid_log x y O hO
  obtain ⟨c, hc⟩ := ssDirectionWords_log hm B x y
  obtain ⟨f, hf⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv B d
  obtain ⟨g, hg⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv O d
  obtain ⟨k, hk0, hk⟩ := advisedCapAdvice_coarseGrid_cost hd B z
  obtain ⟨p, hp⟩ := oracle_condition_map_le B decodeSecond decodeSecond_computable
  obtain ⟨q, hq⟩ := oracle_recover_advice B
  let C := 18 + |a| + b + |c| + |f| + |g| + k + (p : ℝ) + (q : ℝ)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro η loss D ε u r hη hdim hur hNI
  dsimp only
  intro hslope
  let G := rationalEuclideanVectorCode n (realDyadicGrid y u)
  let X := rationalEuclideanVectorCode m (realDyadicGrid x u)
  let Z := rationalEuclideanVectorCode d (realDyadicGrid z r)
  let σ := advisedCapAdvice d hd B z η r
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hT := ha G X Z u loss D hslope
  have hB := hb u
  have hLog := hc u
  change _ ≤ _ + _ + (oracleComplexity O (pairCode G X) : ℝ) +
    2 * Real.logb 2 ((oracleComplexity B G : ℝ) + 1) +
    2 * Real.logb 2 ((oracleComplexity B (pairCode G X) : ℝ) + 1) + a at hT
  have hBase := (hf z r).2
  have hAux := (hg z r).1
  have hCap := hk η hη hdim r
  have hMap : (oraclePrefixComplexityNat B σ (pairCode G Z) : ℝ) ≤
      (oraclePrefixComplexityNat B σ Z : ℝ) + (p : ℝ) := by
    have hh := hp σ (pairCode G Z)
    rw [decodeSecond_pairCode] at hh
    exact_mod_cast hh
  have hRec : (oraclePrefixComplexityNat B X (pairCode G Z) : ℝ) ≤
      (oraclePrefixComplexityNat B X (pairCode (pairCode G Z) σ) : ℝ) +
        (oraclePrefixComplexityNat B σ (pairCode G Z) : ℝ) + (q : ℝ) := by
    exact_mod_cast hq σ X (pairCode G Z)
  have hur' : (u : ℝ) ≤ (r : ℝ) := by exact_mod_cast hur
  have hLog₁ : Real.logb 2 ((u : ℝ) + 2) ≤ L :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num)
    (show 1 ≤ (r : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hCoeff : 12 + b + k ≤ C := by
    dsimp [C]
    linarith only [abs_nonneg a, abs_nonneg c, abs_nonneg f, abs_nonneg g,
      Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) q]
  have hConst : a + b + c + f + g + k + (p : ℝ) + (q : ℝ) ≤ C := by
    dsimp [C]
    linarith only [le_abs_self a, le_abs_self c, le_abs_self f, le_abs_self g]
  have hbL : b * Real.logb 2 ((u : ℝ) + 2) ≤ b * L := mul_le_mul_of_nonneg_left hLog₁ hb0
  change (1-loss) * (u : ℝ) - D - ε * (r : ℝ) - (C * L + C) ≤
    (oraclePrefixComplexityNat B X (pairCode (pairCode G Z) σ) : ℝ)
  change (oracleComplexity B Z : ℝ) ≤ _ at hBase
  change _ ≤ (oracleComplexity O Z : ℝ) + _ + g at hAux
  change (oraclePrefixComplexityNat B σ Z : ℝ) ≤ k * L + k at hCap
  change (oracleComplexity O (pairCode G X) : ℝ) ≤ _ at hB
  change 2 * Real.logb 2 ((oracleComplexity B G : ℝ) + 1) +
    2 * Real.logb 2 ((oracleComplexity B (pairCode G X) : ℝ) + 1) ≤ _ at hLog
  linarith only [hT,hB,hLog,hBase,hAux,hNI,hCap,hMap,hRec,hLog₁,hbL,
    hConst,mul_le_mul_of_nonneg_right hCoeff hL]

/-- `fibreDirection_information_family` with logarithmically known direction blocks. -/
theorem ssFibreDirection_information_family {ι : Type*} [Fintype ι] {m n d : ℕ}
    (hm : 0 < m) (hd : 0 < d) (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O)
    (x : ι → EuclideanSpace ℝ (Fin m)) (y : ι → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin d))
    (hO : ∀ i, LogPrecisionKnown O (euclideanAppend (x i) (y i))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ι) (η loss D ε : ℝ) (u r : ℕ),
      0 ≤ η → ENNReal.ofReal η < (staticPointDimensions (euclideanPresentation d) B z).1 →
      u ≤ r →
      (precisionComplexityNat (euclideanPresentation d) B z (dyadicRadius r) : ℝ) -
          ε * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation d) O z (dyadicRadius r) : ℝ) →
      let G := rationalEuclideanVectorCode n (realDyadicGrid (y i) u)
      let X := rationalEuclideanVectorCode m (realDyadicGrid (x i) u)
      let Z := rationalEuclideanVectorCode d (realDyadicGrid z r)
      (1-loss) * (u : ℝ) - D ≤ (oraclePrefixComplexityNat B X G : ℝ) →
      (1-loss) * (u : ℝ) - D - ε * (r : ℝ) -
        (C * Real.logb 2 ((r : ℝ) + 2) + C) ≤
        (oraclePrefixComplexityNat B X
          (pairCode (pairCode G Z) (advisedCapAdvice d hd B z η r)) : ℝ) := by
  classical
  choose C hC hI using fun i => ssFibreDirection_information hm hd B O hBO (x i) (y i) z (hO i)
  let S : ℝ := ∑ i, C i
  refine ⟨S, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
  intro i η loss D ε u r hη hdim hur hNI
  dsimp only
  intro hSlope
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := Real.logb_nonneg (by norm_num)
    (show 1 ≤ (r : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hs : C i ≤ S := Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
  exact le_trans (by linarith only [hs, mul_le_mul_of_nonneg_right hs hlog])
    (hI i η loss D ε u r hη hdim hur hNI hSlope)

/-! ### Single-scale grid comparison -/

/-- `projection_precision_lower_of_grid_comparison` with the slope hypothesis
required only at scales `u ≤ r`, inside the scale quantifier, with
logarithmic slack `S * log₂ (r+2) + S`, and with logarithmically known
direction blocks. -/
theorem ssProjection_precision_lower_of_grid_comparison
    {ι : Type*} [Fintype ι] {d m n : ℕ} (hd : 0 < d) (hm : 0 < m)
    (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O)
    (e z : EuclideanSpace ℝ (Fin d))
    (he : ‖e‖ = 1) (heO : LogPrecisionKnown O e)
    (x : ι → EuclideanSpace ℝ (Fin m)) (y : ι → EuclideanSpace ℝ (Fin n))
    (hO : ∀ i, LogPrecisionKnown O (euclideanAppend (x i) (y i)))
    (η loss S : ℝ) (hη : 0 ≤ η) (hloss : 0 ≤ loss) (hδ : 0 < 1 - loss - η) (hS : 0 ≤ S)
    (hηdim : ENNReal.ofReal η <
      (staticPointDimensions (euclideanPresentation d) B z).1)
    (c : Fin d → ℚ) (M : ℚ)
    (hc : dist (rationalEuclideanPoint c) z < 1/8)
    (hM : ‖rationalEuclideanPoint c‖ + 3 ≤ (M : ℝ))
    (hgrid : ∃ (G : ℝ) (U : ℕ), 0 ≤ G ∧
      ∀ (w : EuclideanSpace ℝ (Fin d)) (r k : ℕ) (σ : BitString),
        1 ≤ k → k ≤ r → U ≤ r - k → inner ℝ e w = inner ℝ e z →
        dist w z < 1 → dyadicRadius k ≤ dist z w → dist z w < dyadicRadius (k - 1) →
        ∃ i : ι,
          let u := r - k
          let Y := rationalEuclideanVectorCode n (realDyadicGrid (y i) u)
          let X := rationalEuclideanVectorCode m (realDyadicGrid (x i) u)
          let Z := rationalEuclideanVectorCode d (realDyadicGrid z r)
          (oraclePrefixComplexityNat B X (pairCode (pairCode Y Z) σ) : ℝ) ≤
            (advisedConditionalPrecisionComplexityNat d d hd hd B w z r r σ : ℝ) +
              G * Real.logb 2 ((r : ℝ) + 2) + G) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ (ε : ℝ) (r : ℕ),
        let L := Real.logb 2 ((r : ℝ) + 2)
        let Q := (d : ℝ) / (1 - loss - η)
        0 ≤ ε →
        dyadicRadius r ≤ 1/8 →
        ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2) * dyadicRadius r ≤ 1/2 →
        (∀ (i : ι) (u : ℕ), u ≤ r → (1 - loss) * (u : ℝ) - (S * L + S) ≤
          (oraclePrefixComplexityNat B
            (rationalEuclideanVectorCode m (realDyadicGrid (x i) u))
            (rationalEuclideanVectorCode n (realDyadicGrid (y i) u)) : ℝ)) →
        (precisionComplexityNat (euclideanPresentation d) B z (dyadicRadius r) : ℝ) -
          ε * (r : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation d) O z (dyadicRadius r) : ℝ) →
        η * (r : ℝ) - (1 + Q) * (ε * (r : ℝ)) - (H * L + H) ≤
          (precisionComplexityNat (euclideanPresentation 1) O
            (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) (dyadicRadius r) : ℝ) := by
  obtain ⟨G, U, hG, hg⟩ := hgrid
  obtain ⟨C, hC, hInf⟩ := ssFibreDirection_information_family hm hd B O hBO x y z hO
  obtain ⟨H, hH, hproj⟩ :=
    ssProjection_precision_lower_of_conditional hd B O hBO e z he heO η loss hη hδ hηdim c M hc hM
  let Q := (d : ℝ) / (1 - loss - η)
  have hQ : 0 ≤ Q := div_nonneg (Nat.cast_nonneg d) hδ.le
  let F := G + C + S + (U : ℝ)
  have hU := Nat.cast_nonneg (α := ℝ) U
  have hF : 0 ≤ F := add_nonneg (add_nonneg (add_nonneg hG hC) hS) hU
  refine ⟨H + Q * F, add_nonneg hH (mul_nonneg hQ hF), ?_⟩
  intro ε r
  dsimp only
  intro hε hr hsmall hSlope hni
  let L := Real.logb 2 ((r : ℝ) + 2)
  let σ := advisedCapAdvice d hd B z η r
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hAnn (w : EuclideanSpace ℝ (Fin d)) (k : ℕ)
      (hk : 1 ≤ k) (hkr : k ≤ r) (heq : inner ℝ e w = inner ℝ e z)
      (hunit : dist w z < 1) (hlo : dyadicRadius k ≤ dist z w)
      (hhi : dist z w < dyadicRadius (k - 1)) :
      (1 - loss) * ((r - k : ℕ) : ℝ) - ε * (r : ℝ) - (F * L + F) ≤
          (advisedConditionalPrecisionComplexityNat d d hd hd B w z r r σ : ℝ) := by
    by_cases hu : U ≤ r - k
    · obtain ⟨i, hcoded⟩ := hg w r k σ hk hkr hu heq hunit hlo hhi
      have hinf := hInf i η loss (S * L + S) ε (r-k) r hη hηdim (Nat.sub_le r k) hni
        (hSlope i (r-k) (Nat.sub_le r k))
      dsimp only [F]
      linarith only [hcoded, hinf, mul_nonneg hS hL, hU, mul_nonneg hU hL]
    · have hcast : ((r - k : ℕ) : ℝ) ≤ U := by
        exact_mod_cast (le_of_lt (lt_of_not_ge hu))
      have hmargin := mul_nonneg hloss (Nat.cast_nonneg (α := ℝ) (r-k))
      have hlog := mul_nonneg hF hL
      have hεr := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) r)
      have hpos := Nat.cast_nonneg (α := ℝ)
        (advisedConditionalPrecisionComplexityNat d d hd hd B w z r r σ)
      dsimp only [F] at hlog ⊢
      linarith only [hcast, hmargin, hlog, hεr, hpos, hG, hC, hS]
  exact hproj F ε r hF hε hr hsmall hni hAnn

/-! ### Single-scale pointwise projection inequality -/

/-- Single-scale Lutz–Stull pointwise projection inequality in ambient
dimension `2+n`, with loss zero and logarithmic slack. The direction must
have all coordinates nonzero. The slope hypothesis is only needed at the
scales `u ≤ r`, and only for the given `r`. The constant `H` depends on
`B, O, e, z, η, S` but not on `ε` or `r`. -/
theorem lutzStull_projection_singleScale {n : ℕ}
    (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O)
    (e z : EuclideanSpace ℝ (Fin (2+n)))
    (he : ‖e‖ = 1) (hne : ∀ i, e i ≠ 0)
    (heO : LogPrecisionKnown O e)
    (hO : ∀ π : Equiv.Perm (Fin (2+n)), LogPrecisionKnown O
      (LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e))
    (η S : ℝ) (hη : 0 ≤ η) (hη1 : η < 1) (hS : 0 ≤ S)
    (hηdim : ENNReal.ofReal η <
      (staticPointDimensions (euclideanPresentation (2+n)) B z).1) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ (ε : ℝ) (r : ℕ), 0 ≤ ε →
        (∀ (π : Equiv.Perm (Fin (2+n))) (u : ℕ), u ≤ r →
          let v := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
          (u : ℝ) - (S * Real.logb 2 ((r : ℝ) + 2) + S) ≤
            (oraclePrefixComplexityNat B
              (rationalEuclideanVectorCode 2 (realDyadicGrid (sphereOmittedPair v) u))
              (rationalEuclideanVectorCode n (realDyadicGrid (sphereRetainedBlock v) u)) : ℝ)) →
        (precisionComplexityNat (euclideanPresentation (2+n)) B z (dyadicRadius r) : ℝ) -
          ε * (r : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation (2+n)) O z (dyadicRadius r) : ℝ) →
        η * (r : ℝ) - (1 + ((2+n : ℕ) : ℝ) / (1 - η)) * (ε * (r : ℝ)) -
          (H * Real.logb 2 ((r : ℝ) + 2) + H) ≤
          (precisionComplexityNat realPresentation O (inner ℝ e z) (dyadicRadius r) : ℝ) := by
  let d := 2+n
  have hd : 0 < d := by dsimp [d]; omega
  let v := fun π : Equiv.Perm (Fin (2+n)) =>
    LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
  let x := fun π => sphereOmittedPair (v π)
  let y := fun π => sphereRetainedBlock (v π)
  have hOp (π : Equiv.Perm (Fin (2+n))) :
      LogPrecisionKnown O (euclideanAppend (x π) (y π)) := by
    dsimp only [x, y]
    rw [spherePair_append_retained]
    exact hO π
  have heu : ∑ i, (e i)^2 = 1 := by
    simpa only [he, one_pow, Real.norm_eq_abs, sq_abs] using
      (PiLp.norm_sq_eq_of_L2 (fun _ : Fin (2+n) => ℝ) e).symm
  obtain ⟨G, U, hG, hcmp⟩ := projectionOmitted_grid_comparison B e z hne heu
  let j := euclideanPointIndex z 4
  let c := (@Encodable.decode (Fin d → ℚ) (@Primcodable.toEncodable _ _) j).getD 0
  have hc : dist (rationalEuclideanPoint c) z < 1/8 := by
    have hj := euclideanPointIndex_spec z 4
    change dist ((euclideanPresentation d).ι j) z < dyadicRadius 4 at hj
    rw [euclideanPresentation_center_rationalVector] at hj
    exact hj.trans (by norm_num [dyadicRadius])
  obtain ⟨m, hm⟩ := exists_nat_gt (‖rationalEuclideanPoint c‖ + 3)
  let M : ℚ := m
  have hM : ‖rationalEuclideanPoint c‖ + 3 ≤ (M : ℝ) := by
    simpa only [M, Rat.cast_natCast] using hm.le
  have hgap : 0 < 1 - 0 - η := by linarith
  obtain ⟨H, hH, hproj⟩ :=
    ssProjection_precision_lower_of_grid_comparison hd (by decide : 0 < 2)
      B O hBO e z he heO x y hOp η 0 S hη le_rfl hgap hS hηdim c M hc hM
      ⟨G,U,hG,fun w r k σ _hk hkr hu heq _hunit hsep _hi =>
        hcmp w r k σ hkr hu heq hsep⟩
  obtain ⟨a, ha⟩ := precisionComplexityNat_real_euclideanOne_equiv O
  have ht : Tendsto dyadicRadius atTop (nhds (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmin : ∀ᶠ r : ℕ in atTop, dyadicRadius r ≤ 1/8 :=
    (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/8))).mono
      (fun _ h => le_of_lt h)
  have hprod : Tendsto (fun r : ℕ =>
      ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2) * dyadicRadius r) atTop (nhds (0 : ℝ)) := by
    simpa only [mul_zero] using ht.const_mul ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2)
  have hsmall : ∀ᶠ r : ℕ in atTop,
      ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2) * dyadicRadius r ≤ 1/2 :=
    (hprod.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))).mono
      (fun _ h => le_of_lt h)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmin.and hsmall)
  refine ⟨H + (a : ℝ) + N, by positivity, ?_⟩
  intro ε r hε hslope hni
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hQ : 0 ≤ ((2+n : ℕ) : ℝ) / (1 - η) := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hεr := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) r)
  have hpos := Nat.cast_nonneg (α := ℝ)
    (precisionComplexityNat realPresentation O (inner ℝ e z) (dyadicRadius r))
  by_cases hNr : N ≤ r
  · have hslope' : ∀ (π : Equiv.Perm (Fin (2+n))) (u : ℕ), u ≤ r →
        (1 - 0) * (u : ℝ) - (S * Real.logb 2 ((r : ℝ) + 2) + S) ≤
          (oraclePrefixComplexityNat B
            (rationalEuclideanVectorCode 2 (realDyadicGrid (x π) u))
            (rationalEuclideanVectorCode n (realDyadicGrid (y π) u)) : ℝ) := by
      intro π u hu
      rw [sub_zero, one_mul]
      exact hslope π u hu
    have his := hproj ε r hε (hN r hNr).1 (hN r hNr).2 hslope' hni
    have htReal :
        (precisionComplexityNat (euclideanPresentation 1) O
            (euclideanOne (inner ℝ e z)) (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat realPresentation O (inner ℝ e z) (dyadicRadius r) : ℝ) + a := by
      exact_mod_cast (ha (inner ℝ e z) r).2
    change _ ≤ (precisionComplexityNat (euclideanPresentation 1) O
      (euclideanOne (inner ℝ e z)) (dyadicRadius r) : ℝ) at his
    simp only [sub_zero] at his
    have hNn := Nat.cast_nonneg (α := ℝ) N
    linarith only [his, htReal, mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hL,
      mul_nonneg hNn hL, hNn]
  · have hrN : (r : ℝ) ≤ N := by exact_mod_cast (le_of_lt (lt_of_not_ge hNr))
    have hηr : η * (r : ℝ) ≤ r := by
      nlinarith [Nat.cast_nonneg (α := ℝ) r]
    have h1 := mul_nonneg (add_nonneg zero_le_one hQ) hεr
    have h2 := mul_nonneg (add_nonneg (add_nonneg hH (Nat.cast_nonneg (α := ℝ) a))
      (Nat.cast_nonneg (α := ℝ) N)) hL
    linarith only [hηr, hrN, h1, h2, hpos, hH, Nat.cast_nonneg (α := ℝ) a]

end Kolmogorov.PointToSet
