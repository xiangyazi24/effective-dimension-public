/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.PointToSet.ComputableMetric.DimensionAlongScales
import KolmogorovMathlib.PointToSet.Conformal.Classical.HausdorffPointToSet
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Logic.Encodable.Pi
import Mathlib.Topology.NhdsWithin

/-!
# Euclidean rational presentation and point oracles

The space `EuclideanSpace ℝ (Fin d)` carries a presentation whose centers are the rational
vectors `Fin d → ℚ` (`euclideanPresentation`). The `n`-th center is the vector decoded from `n`
by the numbering of `Fin d → ℚ` carried by its `Primcodable` structure, the numbering with
respect to which `Computable`, `Computable.encode` and `Computable.decode` are stated. With this
choice a computable map on rational vectors induces a computable map on center indices
(`euclideanPresentation_ratVectorIndex_computable`), and the induced index map sends each center
to the image of that center (`euclideanPresentation_ratVectorIndex_center`). For a point `x`, `euclideanPointIndex x r` is the least index of a
center within the dyadic radius `2⁻ʳ` of `x`, so it is a Cauchy name of `x`
(`euclideanPointIndex_spec`), and `pointOracle x` is the graph of this name
(`pointOracle_graph`).

Main results:

* `euclideanPresentation_ratVectorIndex_computable`: a computable map between spaces of rational
  vectors acts computably on center indices.
* `euclideanPointIndex_computableIn`: the Cauchy name is computable relative to `pointOracle x`.
* `euclideanPointIndex_complexity_log`: the prefix complexity of `euclideanPointIndex x r`
  relative to `pointOracle x` is at most `2 log₂ (r + 1) + c`, with `c` depending on `x` only.
* `pointOracle_precision_log`: the precision complexity of `x` at radius `2⁻ʳ`, relative to its
  own oracle, is `O(log r)`.
* `pointOracle_staticPointDimensions_upper_zero`: consequently the upper dimension of `x`
  along dyadic scales relative to `pointOracle x` is `0`.
* `precisionComplexity_oracleJoin_le`: precision complexity relative to an oracle join
  `A ⊕ B` exceeds that relative to `A` by at most an additive constant.

Reference: J. H. Lutz and N. Lutz, "Algorithmic information, plane Kakeya sets, and conditional
dimension" (arXiv:1511.00442), Section 4 (conventions for points of Euclidean space, oracles and
precision complexity).
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

noncomputable def euclideanPresentation (d : ℕ) :
    Presentation (EuclideanSpace ℝ (Fin d)) where
  ι n :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm
      (fun j : Fin d =>
        (((@Encodable.decode (Fin d → ℚ) (@Primcodable.toEncodable _ _) n).getD 0) j : ℝ))
  dense := by
    let e := EuclideanSpace.equiv (Fin d) ℝ
    have hPi :
        DenseRange (fun q : Fin d → ℚ => fun j : Fin d => (q j : ℝ)) := by
      exact DenseRange.piMap (fun _ : Fin d => Rat.denseRange_cast)
    have hCast :
        DenseRange
          (fun q : Fin d → ℚ => e.symm (fun j : Fin d => (q j : ℝ))) :=
      (e.symm.surjective.denseRange).comp hPi e.symm.continuous
    have hRange :
        Set.range
          (fun n : ℕ =>
            e.symm
              (fun j : Fin d =>
                (((@Encodable.decode (Fin d → ℚ) (@Primcodable.toEncodable _ _) n).getD 0) j : ℝ))) =
        Set.range
          (fun q : Fin d → ℚ =>
            e.symm (fun j : Fin d => (q j : ℝ))) := by
      ext z
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨q, rfl⟩
        exact ⟨@Encodable.encode (Fin d → ℚ) (@Primcodable.toEncodable _ _) q, by simp⟩
    change
      Dense
        (Set.range
          (fun n : ℕ =>
            e.symm
              (fun j : Fin d =>
                (((@Encodable.decode (Fin d → ℚ) (@Primcodable.toEncodable _ _) n).getD 0) j : ℝ))))
    rw [hRange]
    exact hCast
  complete := inferInstance

/-- A computable map `f : (Fin d → ℚ) → (Fin e → ℚ)` of rational vectors acts computably on
center indices: sending the index `n` to the index of `f` applied to the `n`-th center is a
computable function `ℕ → ℕ`. Indices are taken in the `Primcodable` numbering of rational
vectors, the one used by `euclideanPresentation`. -/
theorem euclideanPresentation_ratVectorIndex_computable {d e : ℕ}
    (f : (Fin d → ℚ) → (Fin e → ℚ)) (hf : Computable f) :
    Computable (fun n : ℕ =>
      @Encodable.encode (Fin e → ℚ) (@Primcodable.toEncodable _ _)
        (f ((@Encodable.decode (Fin d → ℚ) (@Primcodable.toEncodable _ _) n).getD 0))) :=
  Computable.encode.comp
    (hf.comp (Computable.option_getD Computable.decode (Computable.const 0)))

/-- The center of the index `n ↦ encode (f (decode n))` produced by a map `f` of rational
vectors is the vector `f` applied to the `n`-th center, cast coordinatewise to the reals. -/
theorem euclideanPresentation_ratVectorIndex_center {d e : ℕ}
    (f : (Fin d → ℚ) → (Fin e → ℚ)) (n : ℕ) :
    (euclideanPresentation e).ι
        (@Encodable.encode (Fin e → ℚ) (@Primcodable.toEncodable _ _)
          (f ((@Encodable.decode (Fin d → ℚ) (@Primcodable.toEncodable _ _) n).getD 0))) =
      (EuclideanSpace.equiv (Fin e) ℝ).symm
        (fun j : Fin e =>
          ((f ((@Encodable.decode (Fin d → ℚ) (@Primcodable.toEncodable _ _) n).getD 0) j : ℚ) :
            ℝ)) := by
  simp [euclideanPresentation]

theorem euclideanPresentation_computable_zero :
    ComputablePresentationIn (euclideanPresentation 0) (∅ : Set ℕ) := by
  refine ⟨fun _ => (0 : ℚ), (Computable.const (0 : ℚ)).computableIn, ?_⟩
  intro ij p
  have heq :
      (euclideanPresentation 0).ι ij.1 =
        (euclideanPresentation 0).ι ij.2 := by
    apply (EuclideanSpace.equiv (Fin 0) ℝ).injective
    funext j
    exact j.elim0
  simp [heq]

noncomputable def euclideanPointIndex {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (r : ℕ) : ℕ :=
  Nat.find
    (Metric.denseRange_iff.mp (euclideanPresentation d).dense x
      (dyadicRadius r) (dyadicRadius_pos r))

theorem euclideanPointIndex_spec {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) :
    IsCauchyName (euclideanPresentation d) x (euclideanPointIndex x) := by
  intro r
  rw [dist_comm]
  exact Nat.find_spec
    (Metric.denseRange_iff.mp (euclideanPresentation d).dense x
      (dyadicRadius r) (dyadicRadius_pos r))

noncomputable def pointOracle {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) : Set ℕ :=
  {z | (Nat.unpair z).2 = euclideanPointIndex x (Nat.unpair z).1}

theorem pointOracle_graph {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (r i : ℕ) :
    Nat.pair r i ∈ pointOracle x ↔ i = euclideanPointIndex x r := by
  simp [pointOracle, Nat.unpair_pair]

theorem euclideanPointIndex_computableIn {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) :
    ComputableIn {charOracle (pointOracle x)} (euclideanPointIndex x) := by
  classical
  let A := pointOracle x
  have hpair :
      Computable (fun p : ℕ × ℕ => Nat.pair p.1 p.2) :=
    (Primrec₂.natPair.comp Primrec.fst Primrec.snd).to_comp
  have hquery :
      PartrecIn {charOracle A}
        (fun p : ℕ × ℕ => charOracle A (Nat.pair p.1 p.2)) :=
    PartrecIn.comp (PartrecIn.oracle _ (Set.mem_singleton _))
      hpair.computableIn
  have htest :
      ComputableIn₂ {charOracle A}
        (fun (_ : ℕ × ℕ) (v : ℕ) => decide (v = 1)) := by
    exact
      (PrimrecPred.decide
        (PrimrecRel.comp Primrec.eq Primrec.snd
          (Primrec.const 1))).to₂.to_comp.computableIn₂
  let E : ℕ →. ℕ := fun r =>
    Nat.rfind (fun n =>
      (charOracle A (Nat.pair r n)).map (fun v => decide (v = 1)))
  have hE : PartrecIn {charOracle A} E :=
    PartrecIn.rfind (hquery.map htest).to₂
  have hmem (r : ℕ) : euclideanPointIndex x r ∈ E r := by
    apply Nat.mem_rfind.mpr
    constructor
    · simp [A, pointOracle, charOracle, Nat.unpair_pair]
    · intro m hm
      have hne : euclideanPointIndex x r ≠ m := Nat.ne_of_gt hm
      simp [A, pointOracle, charOracle, Nat.unpair_pair, hne.symm]
  exact PartrecIn.of_eq_tot hE hmem

theorem euclideanPointIndex_complexity_log {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ c : ℝ, ∀ r : ℕ,
      (oracleNatComplexity (pointOracle x) (euclideanPointIndex x r) : ℝ) ≤
        2 * Real.logb 2 ((r : ℝ) + 1) + c := by
  let A := pointOracle x
  let F : List BitString →. BitString := fun ws =>
    Part.some
      (natBits (euclideanPointIndex x
        (decodeBits (decodeSecond (ws.headD [])))))
  have hhead :
      Computable (fun ws : List BitString => ws.headD []) :=
    (Computable.option_getD Primrec.list_head?.to_comp
      (Computable.const [])).of_eq
        (fun ws => by cases ws <;> rfl)
  have hdecode :
      Computable
        (fun ws : List BitString =>
          decodeBits (decodeSecond (ws.headD []))) :=
    decodeBits_computable.comp
      (CodedFiniteDistribution.decodeSecond_primrec.to_comp.comp hhead)
  have hF : PartrecIn {charOracle A} F := by
    have hfn :
        ComputableIn {charOracle A}
          (fun ws : List BitString =>
            natBits (euclideanPointIndex x
              (decodeBits (decodeSecond (ws.headD []))))) :=
      natBits_computable.computableIn.comp
        ((euclideanPointIndex_computableIn x).comp hdecode.computableIn)
    exact hfn.partrecIn
  obtain ⟨c, hc⟩ := oracle_tuple_bounds_composition A 1 F hF
  obtain ⟨k, hk⟩ := oracle_tuple_bounds_overhead A
  refine ⟨(oracleNatComplexity A 0 : ℝ) + c + k, ?_⟩
  intro r
  have hmem :
      natBits (euclideanPointIndex x r) ∈
        F [pairCode (natBits 0) (natBits r)] := by
    simp [F, decodeSecond_pairCode, natBits]
  have hcost :=
    hc [pairCode (natBits 0) (natBits r)]
      (natBits (euclideanPointIndex x r)) rfl hmem
  have hnat :
      oracleNatComplexity A (euclideanPointIndex x r) ≤
        oraclePairComplexity A 0 r + c := by
    simpa [oracleNatComplexity, oraclePairComplexity] using hcost
  have hreal :
      (oracleNatComplexity A (euclideanPointIndex x r) : ℝ) ≤
        (oraclePairComplexity A 0 r : ℝ) + c := by
    exact_mod_cast hnat
  have hheader := hk 0 r
  linarith

theorem pointOracle_precision_le_index {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    precisionComplexity (euclideanPresentation d) (pointOracle x) x
      (dyadicRadius r) ≤
      (oracleNatComplexity (pointOracle x) (euclideanPointIndex x r) : ENat) := by
  unfold precisionComplexity
  exact iInf_le_of_le (euclideanPointIndex x r)
    (iInf_le_of_le (euclideanPointIndex_spec x r) le_rfl)

theorem pointOracle_precision_log {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ c : ℝ, ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation d) (pointOracle x) x
        (dyadicRadius r) : ℝ) ≤
      2 * Real.logb 2 ((r : ℝ) + 1) + c := by
  obtain ⟨c, hc⟩ := euclideanPointIndex_complexity_log x
  refine ⟨c, fun r => ?_⟩
  have hnat :
      precisionComplexityNat (euclideanPresentation d) (pointOracle x) x
        (dyadicRadius r) ≤
        oracleNatComplexity (pointOracle x) (euclideanPointIndex x r) := by
    unfold precisionComplexityNat
    exact
      (ENat.toNat_le_toNat
        (pointOracle_precision_le_index x r)
        (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)
  exact le_trans (by exact_mod_cast hnat) (hc r)

private theorem tendsto_log_succ_div_zero :
    Tendsto (fun r : ℕ =>
      Real.log ((r : ℝ) + 1) / (r : ℝ)) atTop (𝓝 0) := by
  have hsucc :
      Tendsto (fun r : ℕ => (r : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hleft :
      Tendsto
        (fun r : ℕ =>
          Real.log ((r : ℝ) + 1) / ((r : ℝ) + 1))
        atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hsucc).tendsto_div_nhds_zero
  have hright :
      Tendsto (fun r : ℕ => 1 + 1 / (r : ℝ)) atTop (𝓝 1) := by
    simpa using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have h := hleft.mul hright
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hrzero : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrone : (r : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem tendsto_pointOverhead_div (c : ℝ) :
    Tendsto (fun r : ℕ =>
      (2 * Real.logb 2 ((r : ℝ) + 1) + c) / (r : ℝ))
      atTop (𝓝 0) := by
  have h :
      Tendsto
        (fun r : ℕ =>
          (2 / Real.log 2) *
            (Real.log ((r : ℝ) + 1) / (r : ℝ)) +
              c / (r : ℝ))
        atTop (𝓝 ((2 / Real.log 2) * 0 + 0)) :=
    (tendsto_log_succ_div_zero.const_mul (2 / Real.log 2)).add
      (tendsto_const_div_atTop_nhds_zero_nat c)
  simp only [mul_zero, add_zero] at h
  refine h.congr (fun r => ?_)
  simp only [Real.logb]
  ring

theorem pointOracle_staticPointDimensions_upper_zero {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) :
    (staticPointDimensions (euclideanPresentation d) (pointOracle x) x).2 = 0 := by
  let P := euclideanPresentation d
  let A := pointOracle x
  obtain ⟨c, hc⟩ := pointOracle_precision_log x
  have heq :
      (staticPointDimensions P A x).2 =
        limsup (fun r : ℕ =>
          normalizedPrecisionComplexity P A x (dyadicRadius r)) atTop :=
    dimension_along_scales_upper P A x dyadicRadius
      (fun m => by unfold dyadicRadius; positivity)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      tendsto_log_dyadicRadius_succ_div
  have hbound :
      ∀ᶠ r : ℕ in atTop,
        normalizedPrecisionComplexity P A x (dyadicRadius r) ≤
          ENNReal.ofReal
            ((2 * Real.logb 2 ((r : ℝ) + 1) + c) / (r : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
    rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div P A x r hr]
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (hc r) hrpos.le)
  have htend :
      Tendsto
        (fun r : ℕ =>
          ENNReal.ofReal
            ((2 * Real.logb 2 ((r : ℝ) + 1) + c) / (r : ℝ)))
        atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_pointOverhead_div c)
  rw [heq]
  exact le_antisymm
    ((limsup_le_limsup hbound).trans htend.limsup_eq.le) bot_le

theorem precisionComplexity_oracleJoin_le
    {X : Type*} [MetricSpace X] (P : Presentation X)
    (A B : Set ℕ) :
    ∃ c : ℕ, ∀ (x : X) (δ : ℝ),
      precisionComplexity P (oracleJoin A B) x δ ≤
        precisionComplexity P A x δ + (c : ENat) := by
  obtain ⟨c, hc⟩ :=
    oracle_monotonicity A (oracleJoin A B) (oracle_joins A B)
  refine ⟨c, fun x δ => ?_⟩
  by_cases hδ : 0 < δ
  · obtain ⟨i, hi, hmin⟩ :=
      staticPointDimensions_attained P A x δ hδ
    have hcenter :
        precisionComplexity P (oracleJoin A B) x δ ≤
          (oracleNatComplexity (oracleJoin A B) i : ENat) := by
      unfold precisionComplexity
      exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
    have hnat :
        oracleNatComplexity (oracleJoin A B) i ≤
          oracleNatComplexity A i + c := by
      simpa only [oracleNatComplexity] using hc (natBits i)
    calc
      precisionComplexity P (oracleJoin A B) x δ
          ≤ (oracleNatComplexity (oracleJoin A B) i : ENat) := hcenter
      _ ≤ ((oracleNatComplexity A i + c : ℕ) : ENat) := by
        exact_mod_cast hnat
      _ = precisionComplexity P A x δ + (c : ENat) := by
        simp [hmin]
  · have htop (C : Set ℕ) :
        precisionComplexity P C x δ = ⊤ := by
      have hnone (i : ℕ) : ¬ dist (P.ι i) x < δ :=
        not_lt.mpr ((not_lt.mp hδ).trans dist_nonneg)
      simp [precisionComplexity, hnone]
    rw [htop A, htop (oracleJoin A B)]
    exact le_top

end Kolmogorov.PointToSet
