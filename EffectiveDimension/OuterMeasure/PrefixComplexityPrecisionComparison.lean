/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.LocalDimensionsAdditive
import EffectiveDimension.OuterMeasure.DyadicScaleLoss

/-!
# Rational prefix complexity and Euclidean precision complexity

Lutz–Lutz, Algorithmically Optimal Outer Measures, Observation 4.2 and
Theorem 4.10: the rational and presentation conventions differ by a
constant, uniformly over centers and positive radii.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

private theorem prefix_emptyOracle_comparison (U : Map)
    (hU : IsOptimalPrefixConditional U) :
    ∃ a b : ℕ, ∀ s : BitString,
      (KPPlain U s ≤ (oracleComplexity (∅ : Set ℕ) s : ENat) + a) ∧
      ((oracleComplexity (∅ : Set ℕ) s : ENat) ≤ KPPlain U s + b) := by
  have hV := exists_optimalOraclePrefix_spec (∅ : Set ℕ)
  have hVr := (isDecompressorIn_iff_partrecIn _ _).mp hV.1
  have hVc : RecursiveIn {fun _ : ℕ => Part.some (0 : ℕ)}
      (optimalOraclePrefix (∅ : Set ℕ)) := by
    have hchar : charOracle (∅ : Set ℕ) = fun _ : ℕ => Part.some (0 : ℕ) := by
      funext x
      simp [charOracle]
    rw [← hchar]
    exact hVr
  have hVp : Partrec (optimalOraclePrefix (∅ : Set ℕ)) :=
    hVc.partrec_of_const
  obtain ⟨a, ha⟩ := hU.invariance ⟨hVp, hV.2.1⟩
  have hUr : PartrecIn {charOracle (∅ : Set ℕ)} U :=
    Partrec.partrecIn hU.isDecompressor
  obtain ⟨b, hb⟩ := hV.2.2 U
    ((isDecompressorIn_iff_partrecIn _ _).mpr hUr) hU.isPrefixMachine
  refine ⟨a, b, fun s => ?_⟩
  constructor
  · simpa only [KPPlain, oracleComplexity, oraclePrefixComplexity_coe,
      oraclePrefixComplexity] using ha s []
  · simpa only [KPPlain, oracleComplexity, oraclePrefixComplexity_coe,
      oraclePrefixComplexity] using hb s []

private theorem decoded_rationalPoint_eq_center (n i : ℕ) :
    rationalEuclideanPoint (rationalEuclideanVectorDecode n (natBits i)) =
      (euclideanPresentation n).ι i := by
  have hi : decodeBits (natBits i) = i := decodeBits_natBits i
  simp only [rationalEuclideanVectorDecode, hi, euclideanPresentation,
    rationalEuclideanPoint]
  rfl

private theorem encoded_rationalPoint_eq_center
    (n : ℕ) (q : Fin n → ℚ) :
    (euclideanPresentation n).ι
      (@Encodable.encode (Fin n → ℚ) (@Primcodable.toEncodable _ _) q) =
        rationalEuclideanPoint q := by
  simp only [euclideanPresentation, Encodable.encodek, Option.getD_some,
    rationalEuclideanPoint]
  rfl

private theorem rational_ball_le_precision_add
    {n : ℕ} (U : Map) (a : ℕ)
    (hcomparison : ∀ s : BitString,
      KPPlain U s ≤ (oracleComplexity (∅ : Set ℕ) s : ENat) + (a : ENat)) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ), 0 < δ →
      rationalSetComplexity U (Metric.ball x δ) ≤
        (precisionComplexityNat (euclideanPresentation n) ∅ x δ : ENat) +
          (c : ENat) := by
  have hf : Computable (fun s : BitString =>
      rationalEuclideanVectorCode n (rationalEuclideanVectorDecode n s)) := by
    have h := (rationalEuclideanVectorCode_computable n).comp
      (rationalEuclideanVectorDecode_computable n)
    exact h.of_eq fun s => rfl
  obtain ⟨d, hd⟩ := oracle_output_map_le (∅ : Set ℕ) _ hf
  refine ⟨d + a, ?_⟩
  intro x δ hδ
  obtain ⟨i, hi, hmin⟩ :=
    staticPointDimensions_attained (euclideanPresentation n) (∅ : Set ℕ) x δ hδ
  let q := rationalEuclideanVectorDecode n (natBits i)
  have hqi : rationalEuclideanPoint q = (euclideanPresentation n).ι i :=
    decoded_rationalPoint_eq_center n i
  have hmem : rationalEuclideanPoint q ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, hqi]
    exact hi
  have hcost :
      oracleComplexity (∅ : Set ℕ) (rationalEuclideanVectorCode n q) ≤
        oracleNatComplexity (∅ : Set ℕ) i + d :=
    hd (natBits i) []
  have hminNat :
      precisionComplexityNat (euclideanPresentation n) ∅ x δ =
        oracleNatComplexity (∅ : Set ℕ) i := by
    simp [precisionComplexityNat, hmin]
  have hcostE :
      (oracleComplexity (∅ : Set ℕ) (rationalEuclideanVectorCode n q) : ENat) ≤
        (oracleNatComplexity (∅ : Set ℕ) i : ENat) + (d : ENat) := by
    exact_mod_cast hcost
  calc
    rationalSetComplexity U (Metric.ball x δ) ≤
        KPPlain U (rationalEuclideanVectorCode n q) :=
      iInf₂_le_of_le q hmem le_rfl
    _ ≤ (oracleComplexity (∅ : Set ℕ)
          (rationalEuclideanVectorCode n q) : ENat) + (a : ENat) :=
      hcomparison _
    _ ≤ (oracleNatComplexity (∅ : Set ℕ) i : ENat) +
          (d : ENat) + (a : ENat) :=
      add_le_add hcostE le_rfl
    _ = (precisionComplexityNat (euclideanPresentation n) ∅ x δ : ENat) +
          ((d + a : ℕ) : ENat) := by
      rw [hminNat]
      simp only [Nat.cast_add, add_assoc]

private theorem precision_ball_le_rational_add
    {n : ℕ} (U : Map) (b : ℕ)
    (hcomparison : ∀ s : BitString,
      (oracleComplexity (∅ : Set ℕ) s : ENat) ≤ KPPlain U s + (b : ENat))
    (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) (hδ : 0 < δ) :
    (precisionComplexityNat (euclideanPresentation n) ∅ x δ : ENat) ≤
      rationalSetComplexity U (Metric.ball x δ) + (b : ENat) := by
  classical
  obtain ⟨i₀, hi₀, _⟩ :=
    staticPointDimensions_attained (euclideanPresentation n) (∅ : Set ℕ) x δ hδ
  have hq₀ : rationalEuclideanPoint
      (rationalEuclideanVectorDecode n (natBits i₀)) ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, decoded_rationalPoint_eq_center]
    exact hi₀
  let _ : Nonempty
      {q : Fin n → ℚ // rationalEuclideanPoint q ∈ Metric.ball x δ} :=
    ⟨⟨rationalEuclideanVectorDecode n (natBits i₀), hq₀⟩⟩
  let f (q : {q : Fin n → ℚ //
      rationalEuclideanPoint q ∈ Metric.ball x δ}) :=
    KPPlain U (rationalEuclideanVectorCode n q.1)
  obtain ⟨q, hq⟩ := ENat.exists_eq_iInf f
  have heq : rationalSetComplexity U (Metric.ball x δ) = ⨅ q, f q := by
    exact (iInf_subtype''
      {q : Fin n → ℚ | rationalEuclideanPoint q ∈ Metric.ball x δ} _).symm
  rw [heq, ← hq]
  let i :=
    @Encodable.encode (Fin n → ℚ) (@Primcodable.toEncodable _ _) q.1
  have hnear : dist ((euclideanPresentation n).ι i) x < δ := by
    rw [show (euclideanPresentation n).ι i = rationalEuclideanPoint q.1 from
      encoded_rationalPoint_eq_center n q.1]
    exact q.2
  have hp : precisionComplexityNat (euclideanPresentation n) ∅ x δ ≤
      oracleNatComplexity (∅ : Set ℕ) i :=
    (ENat.toNat_le_toNat (iInf₂_le_of_le i hnear le_rfl)
      (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)
  calc
    (precisionComplexityNat (euclideanPresentation n) ∅ x δ : ENat) ≤
        (oracleNatComplexity (∅ : Set ℕ) i : ENat) := by
      exact_mod_cast hp
    _ ≤ f q + (b : ENat) :=
      hcomparison (rationalEuclideanVectorCode n q.1)

/-- A single additive constant compares rational prefix complexity with
empty-oracle presentation complexity on every positive-radius ball.
Lutz–Lutz, Algorithmically Optimal Outer Measures, Observation 4.2
and the complexity convention used in Theorem 4.10. -/
theorem rationalSetComplexity_ball_precisionComplexity_comparison
    {n : ℕ} (U : Map) (hU : IsOptimalPrefixConditional U) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ), 0 < δ →
      (rationalSetComplexity U (Metric.ball x δ) ≤
        (precisionComplexityNat (euclideanPresentation n) ∅ x δ : ENat) + c) ∧
      ((precisionComplexityNat (euclideanPresentation n) ∅ x δ : ENat) ≤
        rationalSetComplexity U (Metric.ball x δ) + c) := by
  obtain ⟨a, b, hab⟩ := prefix_emptyOracle_comparison U hU
  obtain ⟨c, hc⟩ :=
    rational_ball_le_precision_add (n := n) U a (fun s => (hab s).1)
  have hc_le : (c : ENat) ≤ ((c + b : ℕ) : ENat) := by
    exact_mod_cast (show c ≤ c + b by omega)
  have hb_le : (b : ENat) ≤ ((c + b : ℕ) : ENat) := by
    exact_mod_cast (show b ≤ c + b by omega)
  refine ⟨c + b, fun x δ hδ => ?_⟩
  constructor
  · exact (hc x δ hδ).trans (add_le_add le_rfl hc_le)
  · exact (precision_ball_le_rational_add U b
      (fun s => (hab s).2) x δ hδ).trans (add_le_add le_rfl hb_le)

/-- The rational complexity of a dyadic ball is bounded by its precision
complexity with the scale-description cost and a uniform constant.
Lutz–Lutz, Algorithmically Optimal Outer Measures, Observation 4.2
and Theorem 4.10. -/
theorem rationalSetComplexity_ball_le_precisionComplexity_add
    {n : ℕ} (U : Map) (hU : IsOptimalPrefixConditional U) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      rationalSetComplexity U (Metric.ball x (dyadicRadius r)) ≤
        (precisionComplexityNat (euclideanPresentation n) ∅ x
          (dyadicRadius r) : ENat) + KPPlain U (natBits r) + c := by
  obtain ⟨c, hc⟩ :=
    rationalSetComplexity_ball_precisionComplexity_comparison (n := n) U hU
  refine ⟨c, fun x r => ?_⟩
  exact ((hc x _ (dyadicRadius_pos r)).1).trans
    (add_le_add
      (le_add_of_nonneg_right (zero_le : (0 : ENat) ≤ KPPlain U (natBits r)))
      le_rfl)

/-- The precision complexity of a dyadic ball is bounded by its rational
complexity with the scale-description cost and a uniform constant.
Lutz–Lutz, Algorithmically Optimal Outer Measures, Observation 4.2
and Theorem 4.10. -/
theorem precisionComplexity_le_rationalSetComplexity_ball_add
    {n : ℕ} (U : Map) (hU : IsOptimalPrefixConditional U) :
    ∃ c : ℕ, ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℕ),
      (precisionComplexityNat (euclideanPresentation n) ∅ x
        (dyadicRadius r) : ENat) ≤
      rationalSetComplexity U (Metric.ball x (dyadicRadius r)) +
        KPPlain U (natBits r) + c := by
  obtain ⟨c, hc⟩ :=
    rationalSetComplexity_ball_precisionComplexity_comparison (n := n) U hU
  refine ⟨c, fun x r => ?_⟩
  exact ((hc x _ (dyadicRadius_pos r)).2).trans
    (add_le_add
      (le_add_of_nonneg_right (zero_le : (0 : ENat) ≤ KPPlain U (natBits r)))
      le_rfl)

/-- Prefix-complexity ball information differs sublinearly from empty-oracle
Euclidean precision complexity, with positive finite ball masses.
Lutz–Lutz, Algorithmically Optimal Outer Measures, Observation 4.2
and Theorem 4.10, equations (4.4)–(4.5). -/
theorem prefixComplexityOuterMeasure_additiveComparison
    {n : ℕ} (U : Map) (hU : IsOptimalPrefixConditional U)
    (x : EuclideanSpace ℝ (Fin n)) :
    LocalBallMassAdditiveComparison
      (prefixComplexityOuterMeasure (n := n) U) (∅ : Set ℕ) x := by
  obtain ⟨c, hc⟩ :=
    rationalSetComplexity_ball_precisionComplexity_comparison (n := n) U hU
  let P : ℕ → ℕ := fun r =>
    precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) x
      (dyadicRadius r)
  let K : ℕ → ℕ := fun r =>
    (rationalSetComplexity U (Metric.ball x (dyadicRadius r))).toNat
  have hupper (r : ℕ) :
      rationalSetComplexity U (Metric.ball x (dyadicRadius r)) ≤
        (P r : ENat) + c :=
    (hc x _ (dyadicRadius_pos r)).1
  have hlower (r : ℕ) :
      (P r : ENat) ≤
        rationalSetComplexity U (Metric.ball x (dyadicRadius r)) + c :=
    (hc x _ (dyadicRadius_pos r)).2
  have hK (r : ℕ) :
      (K r : ENat) =
        rationalSetComplexity U (Metric.ball x (dyadicRadius r)) := by
    have hfinite : (P r : ENat) + (c : ENat) ≠ ⊤ := by simp
    exact ENat.natCast_toNat
      (ne_top_of_le_ne_top hfinite (hupper r))
  have hmass (r : ℕ) :
      localBallMass (prefixComplexityOuterMeasure (n := n) U) x r =
        (2 : ℝ) ^ (-(K r : ℝ)) := by
    change (rationalSetWeight U (Metric.ball x (dyadicRadius r))).toReal = _
    rw [rationalSetWeight_eq_complexityWeight, ← hK r, complexityWeight_coe]
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
    simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hup (r : ℕ) : (K r : ℝ) ≤ (P r : ℝ) + (c : ℝ) := by
    have h := hupper r
    rw [← hK r] at h
    have hnat : K r ≤ P r + c := by exact_mod_cast h
    exact_mod_cast hnat
  have hlo (r : ℕ) : (P r : ℝ) ≤ (K r : ℝ) + (c : ℝ) := by
    have h := hlower r
    rw [← hK r] at h
    have hnat : P r ≤ K r + c := by exact_mod_cast h
    exact_mod_cast hnat
  have herror (r : ℕ) : |(K r : ℝ) - (P r : ℝ)| ≤ (c : ℝ) := by
    apply abs_le.mpr
    constructor
    · linarith only [hlo r]
    · linarith only [hup r]
  constructor
  · apply Filter.Eventually.of_forall
    intro r
    rw [hmass r]
    exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  · intro ε hε
    have hevent : ∀ᶠ r : ℕ in atTop,
        (((KPPlain U (natBits r)).toNat : ℝ) + (c : ℝ)) /
          (r : ℝ) < ε :=
      (dyadicScaleLoss_prefix_tendsto_zero U hU c).eventually
        (isOpen_Iio.mem_nhds hε)
    filter_upwards [hevent, eventually_ge_atTop (1 : ℕ)] with r hr hge
    have hrpos : (0 : ℝ) < (r : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hge)
    have hsmall :
        ((KPPlain U (natBits r)).toNat : ℝ) + (c : ℝ) <
          ε * (r : ℝ) :=
      (div_lt_iff₀ hrpos).mp hr
    have hnonneg :
        (0 : ℝ) ≤ ((KPPlain U (natBits r)).toNat : ℝ) :=
      Nat.cast_nonneg _
    have hc_le :
        (c : ℝ) ≤
          ((KPPlain U (natBits r)).toNat : ℝ) + (c : ℝ) := by
      linarith only [hnonneg]
    rw [hmass r, Real.logb_rpow (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1), neg_neg]
    exact (herror r).trans (hc_le.trans hsmall.le)

end Kolmogorov.PointToSet
