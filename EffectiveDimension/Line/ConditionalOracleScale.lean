/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.ConditionalDimension
import EffectiveDimension.Oracle.ShortestProgram

/-!
# Full oracle versus finite conditioning, with the printed scale cost

J. H. Lutz and N. Lutz, *Algorithmic information, plane Kakeya sets, and
conditional dimension* (arXiv:1511.00442v4; ACM TOCT 2018), Lemma 4:
there is a constant `c` such that for all `x`, `y`, `r`, `s`,

  `K_r^y(x) ≤ K_{r,s}(x | y) + K(s) + c`,

and in particular `K_r^y(x) ≤ K_r(x | y) + K(r) + c`.

Here the output precision `r` and the condition precision `s` are
unrelated, and the scale costs exactly the prefix complexity of `s`
(the earlier `conditionalPrecisionComplexityNat_pointOracle_two_scales`
needs `r ≤ s` and pays `C log (s + 2)`).

The statement is oracle-relative (`A` everywhere, `A ⊕ y` on the left).
The constant may depend on the condition point `y` and the oracle `A`,
but not on `x`, `r` or `s`: in this development relative prefix
complexity is defined from an optimal machine chosen separately for each
oracle, so constants are not uniform across the oracles `A ⊕ y`. The
paper fixes one universal oracle machine, which makes `c` independent of
`y` as well.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability

private theorem condScale_monotonicityNat
    (A B : Set ℕ) (hAB : charOracle A ≤ᵀ charOracle B) :
    ∃ c : ℕ, ∀ u v : BitString,
      oraclePrefixComplexityNat B u v ≤
        oraclePrefixComplexityNat A u v + c := by
  have hUA := exists_optimalOraclePrefix_spec A
  have hUB := exists_optimalOraclePrefix_spec B
  have hD :
      IsDecompressorIn (charOracle B) (optimalOraclePrefix A) := by
    unfold IsDecompressorIn
    apply RecursiveIn.subst hUA.1
    intro g hg
    simp only [Set.mem_singleton_iff] at hg
    subst hg
    exact hAB
  obtain ⟨c, hc⟩ :=
    hUB.2.2 (optimalOraclePrefix A) hD hUA.2.1
  refine ⟨c, ?_⟩
  intro u v
  have hcast :
      (oraclePrefixComplexityNat B u v : ENat) ≤
        (oraclePrefixComplexityNat A u v : ENat) + (c : ENat) := by
    rw [oraclePrefixComplexity_coe B u v,
      oraclePrefixComplexity_coe A u v]
    exact hc u v
  exact ENat.natCast_le_natCast.mp
    (by simpa only [Nat.cast_add] using hcast)

private theorem condScale_complexity_le_conditional
    (A B : Set ℕ) (hAB : charOracle A ≤ᵀ charOracle B) :
    ∃ c : ℝ, ∀ u v : BitString,
      (oracleComplexity B u : ℝ) ≤
        (oraclePrefixComplexityNat A u v : ℝ) +
        (oracleComplexity B v : ℝ) + c := by
  obtain ⟨cm, hmono⟩ := condScale_monotonicityNat A B hAB
  obtain ⟨cp, hprojection⟩ :=
    oracle_output_map_le B decodeSecond decodeSecond_computable
  obtain ⟨cs, hchain⟩ := oracle_string_chain_quantitative B
  refine ⟨(cm : ℝ) + (cp : ℝ) + cs, ?_⟩
  intro u v
  have hprojectionNat :
      oracleComplexity B u ≤
        oracleComplexity B (pairCode v u) + cp := by
    simpa only [oracleComplexity, decodeSecond_pairCode] using
      hprojection (pairCode v u) []
  have hprojectionReal :
      (oracleComplexity B u : ℝ) ≤
        (oracleComplexity B (pairCode v u) : ℝ) + cp := by
    exact_mod_cast hprojectionNat
  have hmonoReal :
      (oraclePrefixComplexityNat B u v : ℝ) ≤
        (oraclePrefixComplexityNat A u v : ℝ) + cm := by
    exact_mod_cast hmono u v
  have hchainReal := (hchain v u).1
  linarith

/-- The canonical index of the dyadic approximation of `y` at scale `s`
costs, relative to any oracle computing `y`, at most the complexity of `s`
plus a constant. -/
private theorem condScale_pointIndex_cost
    (A : Set ℕ) {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℕ, ∀ s : ℕ,
      oracleComplexity (oracleJoin A (pointOracle y))
          (natBits (euclideanCanonicalIndex n (euclideanPointIndex y s))) ≤
        oracleComplexity (oracleJoin A (pointOracle y)) (natBits s) + c := by
  let B : Set ℕ := oracleJoin A (pointOracle y)
  let G : BitString → BitString := fun w =>
    natBits (euclideanCanonicalIndex n (euclideanPointIndex y (decodeBits w)))
  have hGy : ComputableIn {charOracle (pointOracle y)} G :=
    natBits_computable.computableIn.comp
      ((euclideanCanonicalIndex_computable n).computableIn.comp
        ((euclideanPointIndex_computableIn y).comp
          decodeBits_computable.computableIn))
  have hGB : ComputableIn {charOracle B} G := by
    refine RecursiveIn.subst hGy fun g hg => ?_
    obtain rfl := Set.mem_singleton_iff.mp hg
    exact oracle_joins_right A (pointOracle y)
  let F : BitString × BitString →. BitString := fun z => Part.some (G z.1)
  have hF : PartrecIn {charOracle B} F :=
    (hGB.comp (Computable.fst.computableIn)).partrecIn
  obtain ⟨c, hc⟩ := oracle_partial_map_le B F hF
  refine ⟨c, fun s => ?_⟩
  have hmem : natBits (euclideanCanonicalIndex n (euclideanPointIndex y s)) ∈
      F (natBits s, []) := by
    simp only [F, G, Part.mem_some_iff]
    rw [show decodeBits (natBits s) = s from decodeBits_natBits s]
  exact hc (natBits s) [] _ hmem

/-- **Lutz–Lutz (2018), Lemma 4**, oracle-relative and with arbitrary
output and condition precisions: `K_r^{A,y}(x) ≤ K^A_{r,s}(x | y) + K^A(s) + c`.
The constant depends on the oracle and the condition point only. -/
theorem precisionComplexityNat_pointOracle_le_conditional_add_scale
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (x : EuclideanSpace ℝ (Fin m)) (r s : ℕ),
        (precisionComplexityNat (euclideanPresentation m)
            (oracleJoin A (pointOracle y)) x (dyadicRadius r) : ℝ) ≤
          (conditionalPrecisionComplexityNat m n hm hn A x y r s : ℝ) +
            (oracleNatComplexity A s : ℝ) + c := by
  let B : Set ℕ := oracleJoin A (pointOracle y)
  obtain ⟨ct, htransfer⟩ :=
    condScale_complexity_le_conditional A B (oracle_joins A (pointOracle y))
  obtain ⟨cg, hindex⟩ := condScale_pointIndex_cost A y
  obtain ⟨cm, hmono⟩ := oracle_monotonicity A B (oracle_joins A (pointOracle y))
  refine ⟨max (ct + cg + cm) 0, le_max_right _ _, fun x r s => ?_⟩
  let j : ℕ := euclideanPointIndex y s
  have hj : dist ((euclideanPresentation n).ι j) y < dyadicRadius s :=
    euclideanPointIndex_spec y s
  obtain ⟨i, hi, hcondition⟩ :=
    conditionalPrecisionComplexityNat_output_for_condition
      m n hm hn A x y r s j hj
  let u : BitString := natBits (euclideanCanonicalIndex m i)
  let v : BitString := natBits (euclideanCanonicalIndex n j)
  have hconditionReal :
      (oraclePrefixComplexityNat A u v : ℝ) ≤
        (conditionalPrecisionComplexityNat m n hm hn A x y r s : ℝ) := by
    exact_mod_cast hcondition
  have houtputNat :
      precisionComplexityNat (euclideanPresentation m) B x
        (dyadicRadius r) ≤ oracleComplexity B u :=
    euclideanPrecisionComplexity_le_canonical B m x r i hi
  have houtputReal :
      (precisionComplexityNat (euclideanPresentation m) B x
        (dyadicRadius r) : ℝ) ≤ (oracleComplexity B u : ℝ) := by
    exact_mod_cast houtputNat
  have hindexReal :
      (oracleComplexity B v : ℝ) ≤ (oracleComplexity B (natBits s) : ℝ) + cg := by
    exact_mod_cast hindex s
  have hmonoReal :
      (oracleComplexity B (natBits s) : ℝ) ≤
        (oracleNatComplexity A s : ℝ) + cm := by
    have h := hmono (natBits s)
    change (oracleComplexity B (natBits s) : ℝ) ≤
      (oracleComplexity A (natBits s) : ℝ) + cm
    exact_mod_cast h
  have hmax : ct + cg + cm ≤ max (ct + cg + cm) 0 := le_max_left _ _
  have ht := htransfer u v
  change (precisionComplexityNat (euclideanPresentation m) B x
      (dyadicRadius r) : ℝ) ≤ _
  linarith

/-- **Lutz–Lutz (2018), Lemma 4**, with the unrelativized complexity `K(s)`
of the condition precision, as printed. -/
theorem precisionComplexityNat_pointOracle_le_conditional_add_plainScale
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (x : EuclideanSpace ℝ (Fin m)) (r s : ℕ),
        (precisionComplexityNat (euclideanPresentation m)
            (oracleJoin A (pointOracle y)) x (dyadicRadius r) : ℝ) ≤
          (conditionalPrecisionComplexityNat m n hm hn A x y r s : ℝ) +
            (oracleNatComplexity ∅ s : ℝ) + c := by
  obtain ⟨c, hc, h⟩ :=
    precisionComplexityNat_pointOracle_le_conditional_add_scale m n hm hn A y
  have hempty : charOracle (∅ : Set ℕ) ≤ᵀ charOracle A := by
    have he : charOracle (∅ : Set ℕ) = (fun _ : ℕ => Part.some (0 : ℕ)) := by
      funext k
      simp [charOracle]
    rw [he]
    exact (Partrec.const' (Part.some (0 : ℕ))).recursiveIn
  obtain ⟨ce, hce⟩ := oracle_monotonicity ∅ A hempty
  refine ⟨c + ce, by positivity, fun x r s => ?_⟩
  have h1 := h x r s
  have h2 : (oracleNatComplexity A s : ℝ) ≤ (oracleNatComplexity ∅ s : ℝ) + ce := by
    have h' := hce (natBits s)
    change (oracleComplexity A (natBits s) : ℝ) ≤
      (oracleComplexity ∅ (natBits s) : ℝ) + ce
    exact_mod_cast h'
  linarith

/-- The diagonal case of Lutz–Lutz (2018), Lemma 4:
`K_r^{A,y}(x) ≤ K^A_r(x | y) + K(r) + c`. -/
theorem precisionComplexityNat_pointOracle_le_conditional_add_plainScale_diag
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (x : EuclideanSpace ℝ (Fin m)) (r : ℕ),
        (precisionComplexityNat (euclideanPresentation m)
            (oracleJoin A (pointOracle y)) x (dyadicRadius r) : ℝ) ≤
          (conditionalPrecisionComplexityNat m n hm hn A x y r r : ℝ) +
            (oracleNatComplexity ∅ r : ℝ) + c := by
  obtain ⟨c, hc, h⟩ :=
    precisionComplexityNat_pointOracle_le_conditional_add_plainScale m n hm hn A y
  exact ⟨c, hc, fun x r => h x r r⟩

end Kolmogorov.PointToSet
