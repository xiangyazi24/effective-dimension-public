/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FibreBudget
import EffectiveDimension.Euclidean.ConditionalOutputMap
import EffectiveDimension.Projections.ConditionalOracleSimulation

/-! # Scalar names and the finite incidence query
A max–min scalar program yields the actual first hit at each valid
rational condition centre. Lutz–Stull, MFCS Lemma 8. -/

namespace Kolmogorov.PointToSet

open scoped Computability RealInnerProductSpace

private noncomputable def fibreDirectionCentre {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d)) (r : ℕ) : Fin d → ℚ :=
  rationalEuclideanVectorDecode d
    (natBits (euclideanCanonicalIndex d (euclideanPointIndex e r)))

private theorem fibreCanonicalCentre {d : ℕ} (i : ℕ) :
    rationalEuclideanPoint (rationalEuclideanVectorDecode d
      (natBits (euclideanCanonicalIndex d i))) = (euclideanPresentation d).ι i := by
  simp only [rationalEuclideanVectorDecode, natBits, decodeBits_natBits,
    euclideanCanonicalIndex, Encodable.encodek, Option.getD_some,
    euclideanPresentation_center_rationalVector]

private theorem fibreCanonicalCode {d : ℕ} (i : ℕ) :
    rationalEuclideanVectorCode d (rationalEuclideanVectorDecode d
      (natBits (euclideanCanonicalIndex d i))) = natBits (euclideanCanonicalIndex d i) := by
  simp only [rationalEuclideanVectorDecode, natBits, decodeBits_natBits,
    euclideanCanonicalIndex, Encodable.encodek, Option.getD_some,
    rationalEuclideanVectorCode]

private theorem fibreDirectionCentre_log {d : ℕ} (O : Set ℕ)
    (e : EuclideanSpace ℝ (Fin d)) (heO : charOracle (pointOracle e) ≤ᵀ charOracle O) :
    ∃ C : ℝ, ∀ r : ℕ,
      (oracleComplexity O (rationalEuclideanVectorCode d (fibreDirectionCentre e r)) : ℝ) ≤
        2 * Real.logb 2 ((r : ℝ) + 2) + C := by
  let P := pointOracle e
  obtain ⟨a, ha⟩ := euclideanPointIndex_complexity_log e
  obtain ⟨b, hb⟩ := oracle_monotonicity P O heO
  let f : BitString → BitString := fun s => natBits (euclideanCanonicalIndex d (decodeBits s))
  have hf : Computable f := natBits_computable.comp
    ((euclideanCanonicalIndex_computable d).comp decodeBits_computable)
  obtain ⟨c, hc⟩ := oracle_output_map_le P f hf
  refine ⟨a + (b : ℝ) + (c : ℝ), ?_⟩
  intro r
  let i := euclideanPointIndex e r
  have hf' : f (natBits i) = rationalEuclideanVectorCode d (fibreDirectionCentre e r) := by
    rw [fibreDirectionCentre, fibreCanonicalCode]
    simp [f, i, natBits]
  have hp : (oracleComplexity P (f (natBits i)) : ℝ) ≤
      (oracleNatComplexity P i : ℝ) + (c : ℝ) := by
    exact_mod_cast hc (natBits i) []
  have hm : (oracleComplexity O (f (natBits i)) : ℝ) ≤
      (oracleComplexity P (f (natBits i)) : ℝ) + (b : ℝ) := by
    exact_mod_cast hb (f (natBits i))
  have hlog : Real.logb 2 ((r : ℝ) + 1) ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  rw [← hf']
  linarith only [ha r, hp, hm, hlog]

private def fibreQuery_data (w : BitString) : BitString :=
  pairCode (decodeSecond (decodeFirst (decodeFirst w)))
    (pairCode (decodeSecond w) (decodeSecond (decodeFirst w)))

private theorem fibreQuery_data_computable : Computable fibreQuery_data := by
  have h₁ := decodeFirst_computable.comp decodeFirst_computable
  have hA := decodeSecond_computable.comp h₁
  have hB := decodeSecond_computable.comp decodeFirst_computable
  have hC := pairCode_computable.comp (decodeSecond_computable.pair hB)
  have h := pairCode_computable.comp (hA.pair hC)
  exact h

private theorem fibreQuery_composition (O : Set ℕ) :
    ∃ c : ℝ, ∀ p σ V T Y : BitString,
      (oraclePrefixComplexityNat O Y (pairCode p σ) : ℝ) ≤
        (oraclePrefixComplexityNat O T (pairCode p σ) : ℝ) +
        (oraclePrefixComplexityNat O Y (pairCode σ (pairCode V T)) : ℝ) +
        (oracleComplexity O V : ℝ) + c := by
  obtain ⟨a, ha⟩ := oracle_string_chain_in_context O
  obtain ⟨b, hb⟩ := oracle_condition_map_le O fibreQuery_data fibreQuery_data_computable
  obtain ⟨c, hc⟩ := oracle_conditional_remove_short_info O
  obtain ⟨d, hd⟩ := oracle_output_map_le O decodeSecond decodeSecond_computable
  refine ⟨a + (b : ℝ) + (c : ℝ) + (d : ℝ), ?_⟩
  intro p σ V T Y
  let P := pairCode p σ
  let Q := pairCode P T
  have hmap : oraclePrefixComplexityNat O Y (pairCode Q V) ≤
      oraclePrefixComplexityNat O Y (pairCode σ (pairCode V T)) + b := by
    simpa only [Q, P, fibreQuery_data, decodeFirst_pairCode, decodeSecond_pairCode] using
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

/-- For each rational condition centre, the scalar min gives a
rational scalar query for which the actual first hit has complexity
at most the scalar max–min plus a logarithmic cost. The first-hit
search runs under the original base oracle and unchanged finite
advice even if the scalar description uses a stronger oracle. -/
theorem fibreQuery_from_scalar_maxMin {d : ℕ} (hd : 0 < d) (B O : Set ℕ)
    (hBO : charOracle B ≤ᵀ charOracle O)
    (e z : EuclideanSpace ℝ (Fin d))
    (he : ‖e‖ = 1) (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (c : Fin d → ℚ) (M : ℚ)
    (hc : dist (rationalEuclideanPoint c) z < 1/8)
    (hM : ‖rationalEuclideanPoint c‖ + 3 ≤ (M : ℝ)) :
    ∃ C : ℝ, ∀ (σ : BitString) (r a j : ℕ),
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
          6 * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C₁, h₁⟩ := fibreSearchOutput_log_description_of_codes B c M z
  obtain ⟨C₂, h₂⟩ := fibreDirectionCentre_log O e heO
  obtain ⟨C₃, h₃⟩ := fibreQuery_composition O
  obtain ⟨C₄, h₄⟩ := oraclePrefixComplexityNat_mono_oracle_conditional B O hBO
  refine ⟨C₁+C₂+C₃+(C₄ : ℝ), ?_⟩
  intro σ r a j hr hj
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)
  obtain ⟨i, hi, hcost⟩ := advisedConditionalPrecisionComplexityNat_output_at_condition
    1 d (by decide) hd O y z r a σ j hj
  let u := rationalEuclideanVectorDecode 1 (natBits (euclideanCanonicalIndex 1 i))
  let t := u 0
  let v := fibreDirectionCentre e r
  have hvi : dist (rationalEuclideanPoint v) e < dyadicRadius r := by
    change dist (rationalEuclideanPoint (rationalEuclideanVectorDecode d
      (natBits (euclideanCanonicalIndex d (euclideanPointIndex e r))))) e < dyadicRadius r
    rw [fibreCanonicalCentre]
    exact euclideanPointIndex_spec e r
  have ht : |inner ℝ e z - (t : ℝ)| < dyadicRadius r := by
    have h' : dist (rationalEuclideanPoint u) y < dyadicRadius r := by
      rw [show rationalEuclideanPoint u = (euclideanPresentation 1).ι i from fibreCanonicalCentre i]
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
    exact fibreCanonicalCode i
  have hscalar : (oraclePrefixComplexityNat O T (pairCode p σ) : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat 1 d (by decide) hd O y z r a σ : ℝ) := by
    rw [hT]
    exact_mod_cast hcost
  have hsim : (oraclePrefixComplexityNat O word (pairCode σ (pairCode V T)) : ℝ) ≤
      (oraclePrefixComplexityNat B word (pairCode σ (pairCode V T)) : ℝ) + (C₄ : ℝ) := by
    exact_mod_cast h₄ word (pairCode σ (pairCode V T))
  change (oraclePrefixComplexityNat O word (pairCode p σ) : ℝ) ≤
    (advisedConditionalPrecisionComplexityNat 1 d (by decide) hd O y z r a σ : ℝ) +
      6 * Real.logb 2 ((r : ℝ) + 2) + (C₁ + C₂ + C₃ + (C₄ : ℝ))
  linarith only [hscalar, hsim, h₁ σ word v t r hw, h₂ r, h₃ p σ V T word]

end Kolmogorov.PointToSet
