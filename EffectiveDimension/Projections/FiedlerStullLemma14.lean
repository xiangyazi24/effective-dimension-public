/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiniteFibreQuantitative
import EffectiveDimension.Products.InterleavedBinaryComplexity

/-!
# Fiedler–Stull, Lemma 14: the printed two-oracle form

J. Fiedler and D. M. Stull, *Universal sets for projections*,
arXiv:2411.16001v2, Lemma 14. The hypotheses are relative to an
oracle `B`; the conclusion compares two two-condition precision
complexities relative to the join `oracleJoin A B`:

  `K^{A,B}_{b,b,a}(x | e, x) ≤ K^{A,B}_{b,b,a}(p_e x | e, x) + O(log b)`.

`twoConditionComplexity` is the max over rational condition centres
(one for each condition) of the min over rational output centres.
The proof combines a chain decomposition through the projection
(relative to the join) with the single-oracle finite-fibre
enumeration of `FiniteFibreEnumeration` (relative to `B`).

-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

noncomputable section

/-- Two-condition precision complexity `K^O_{t,r,u}(y | e, x)`: the
maximum over rational `v` within `2^-r` of `e` and rational `q` within
`2^-u` of `x` of the minimum over rational `p` within `2^-t` of `y` of
`K^O(p | ⟨v,q⟩)`. Fiedler–Stull, Lemma 14, notation `K_{b,b,a}`. -/
def twoConditionComplexity (m n k : ℕ) (O : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m)) (e : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin k)) (t r u : ℕ) : ENat :=
  ⨆ v : Fin n → ℚ, ⨆ (_hv : dist (rationalEuclideanPoint v) e < dyadicRadius r),
  ⨆ q : Fin k → ℚ, ⨆ (_hq : dist (rationalEuclideanPoint q) x < dyadicRadius u),
  ⨅ p : Fin m → ℚ, ⨅ (_hp : dist (rationalEuclideanPoint p) y < dyadicRadius t),
    (oraclePrefixComplexityNat O (rationalEuclideanVectorCode m p)
      (pairCode (rationalEuclideanVectorCode n v)
        (rationalEuclideanVectorCode k q)) : ENat)

/-- The natural-valued two-condition precision complexity. It is the
value of `twoConditionComplexity`, which is finite
(`twoConditionComplexity_ne_top`). -/
def twoConditionComplexityNat (m n k : ℕ) (O : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m)) (e : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin k)) (t r u : ℕ) : ℕ :=
  (twoConditionComplexity m n k O y e x t r u).toNat

/-- A natural-valued infimum bounded by a finite extended natural is
attained below its `toNat`. -/
private theorem lemma14_iInf_attained {α : Type*} {S : ENat} (hS : S ≠ ⊤)
    (P : α → Prop) (g : α → ℕ)
    (h : (⨅ a : α, ⨅ (_ : P a), (g a : ENat)) ≤ S) :
    ∃ a, P a ∧ g a ≤ S.toNat := by
  by_contra hNone
  push Not at hNone
  have hLower : ((S.toNat + 1 : ℕ) : ENat) ≤ ⨅ a : α, ⨅ (_ : P a), (g a : ENat) :=
    le_iInf fun a => le_iInf fun ha => by exact_mod_cast (hNone a ha)
  have h2 : ((S.toNat + 1 : ℕ) : ENat) ≤ (S.toNat : ENat) := by
    rw [ENat.natCast_toNat hS]
    exact hLower.trans h
  have h3 := ENat.natCast_le_natCast.mp h2
  omega

/-- The two-condition precision complexity is finite. -/
theorem twoConditionComplexity_ne_top (m n k : ℕ) (O : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m)) (e : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin k)) (t r u : ℕ) :
    twoConditionComplexity m n k O y e x t r u ≠ ⊤ := by
  obtain ⟨c, hc⟩ := oracle_condition_map_le O
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  let p₀ := realDyadicGrid y (t + dyadicGridShift m)
  have hp₀ : dist (rationalEuclideanPoint p₀) y < dyadicRadius t :=
    Metric.mem_ball.mp (realDyadicGrid_mem_ball y t)
  let bound := oraclePrefixComplexityNat O (rationalEuclideanVectorCode m p₀) [] + c
  have hbound : twoConditionComplexity m n k O y e x t r u ≤ (bound : ENat) := by
    unfold twoConditionComplexity
    refine iSup_le fun v => iSup_le fun _hv => iSup_le fun q => iSup_le fun _hq => ?_
    exact (iInf₂_le p₀ hp₀).trans
      (by exact_mod_cast hc _ _)
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top bound) hbound

/-- For every admissible pair of condition centres, an admissible
output centre attains at most the two-condition complexity. -/
theorem twoConditionComplexity_attained (m n k : ℕ) (O : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m)) (e : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin k)) (t r u : ℕ)
    (v : Fin n → ℚ) (hv : dist (rationalEuclideanPoint v) e < dyadicRadius r)
    (q : Fin k → ℚ) (hq : dist (rationalEuclideanPoint q) x < dyadicRadius u) :
    ∃ p : Fin m → ℚ, dist (rationalEuclideanPoint p) y < dyadicRadius t ∧
      oraclePrefixComplexityNat O (rationalEuclideanVectorCode m p)
        (pairCode (rationalEuclideanVectorCode n v) (rationalEuclideanVectorCode k q)) ≤
      twoConditionComplexityNat m n k O y e x t r u := by
  apply lemma14_iInf_attained (twoConditionComplexity_ne_top m n k O y e x t r u)
  unfold twoConditionComplexity
  exact le_iSup_of_le v (le_iSup_of_le hv (le_iSup_of_le q (le_iSup_of_le hq le_rfl)))

/-- An admissible output centre of cost at most `N` for every pair of
admissible condition centres bounds the two-condition complexity. -/
theorem twoConditionComplexityNat_le_of_centres (m n k : ℕ) (O : Set ℕ)
    (y : EuclideanSpace ℝ (Fin m)) (e : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin k)) (t r u N : ℕ)
    (h : ∀ v : Fin n → ℚ, dist (rationalEuclideanPoint v) e < dyadicRadius r →
      ∀ q : Fin k → ℚ, dist (rationalEuclideanPoint q) x < dyadicRadius u →
      ∃ p : Fin m → ℚ, dist (rationalEuclideanPoint p) y < dyadicRadius t ∧
        oraclePrefixComplexityNat O (rationalEuclideanVectorCode m p)
          (pairCode (rationalEuclideanVectorCode n v) (rationalEuclideanVectorCode k q)) ≤ N) :
    twoConditionComplexityNat m n k O y e x t r u ≤ N := by
  have hBound : twoConditionComplexity m n k O y e x t r u ≤ (N : ENat) := by
    unfold twoConditionComplexity
    refine iSup_le fun v => iSup_le fun hv => iSup_le fun q => iSup_le fun hq => ?_
    obtain ⟨p, hp, hcost⟩ := h v hv q hq
    exact (iInf₂_le p hp).trans (by exact_mod_cast hcost)
  have hFinite := twoConditionComplexity_ne_top m n k O y e x t r u
  unfold twoConditionComplexityNat
  apply ENat.natCast_le_natCast.mp
  rw [ENat.natCast_toNat hFinite]
  exact hBound

/-- The separate-centre fibre complexity is finite. -/
private theorem lemma14_separate_ne_top (O : Set ℕ) (x e : PlanePoint) (b a : ℕ) :
    finiteFibreSeparateComplexity O x e b a ≠ ⊤ := by
  obtain ⟨c, hc⟩ := oracle_condition_map_le O
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  let i := euclideanPointIndex x b
  have hi : dist ((euclideanPresentation 2).ι i) x < dyadicRadius b :=
    euclideanPointIndex_spec x b
  let bound := oraclePrefixComplexityNat O (natBits (euclideanCanonicalIndex 2 i)) [] + c
  have hbound : finiteFibreSeparateComplexity O x e b a ≤ (bound : ENat) := by
    unfold finiteFibreSeparateComplexity
    refine iSup_le fun p => iSup_le fun _hp => iSup_le fun v => iSup_le fun _hv =>
      iSup_le fun q => iSup_le fun _hq => ?_
    exact (iInf_le_of_le i (iInf_le_of_le hi le_rfl)).trans
      (by exact_mod_cast hc _ _)
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top bound) hbound

/-- Attainment for the separate-centre fibre complexity. -/
theorem finiteFibreSeparateComplexity_attained (O : Set ℕ) (x e : PlanePoint) (b a : ℕ)
    (p : Fin 1 → ℚ)
    (hp : dist (rationalEuclideanPoint p) (euclideanOne (projectionScalar e x)) <
      dyadicRadius b)
    (v : Fin 2 → ℚ) (hv : dist (rationalEuclideanPoint v) e < dyadicRadius b)
    (q : Fin 2 → ℚ) (hq : dist (rationalEuclideanPoint q) x < dyadicRadius a) :
    ∃ i : ℕ, dist ((euclideanPresentation 2).ι i) x < dyadicRadius b ∧
      oraclePrefixComplexityNat O (natBits (euclideanCanonicalIndex 2 i))
        (pairCode (pairCode (rationalEuclideanVectorCode 1 p)
          (rationalEuclideanVectorCode 2 v)) (rationalEuclideanVectorCode 2 q)) ≤
      finiteFibreSeparateComplexityNat O x e b a := by
  apply lemma14_iInf_attained (lemma14_separate_ne_top O x e b a)
  unfold finiteFibreSeparateComplexity
  exact le_iSup_of_le p (le_iSup_of_le hp (le_iSup_of_le v (le_iSup_of_le hv
    (le_iSup_of_le q (le_iSup_of_le hq le_rfl)))))

/-- The condition rearrangement `⟨⟨E,Q⟩,V⟩ ↦ ⟨⟨V,E⟩,Q⟩`. -/
private def lemma14Rearrange (s : BitString) : BitString :=
  pairCode (pairCode (decodeSecond s) (decodeFirst (decodeFirst s)))
    (decodeSecond (decodeFirst s))

private theorem lemma14Rearrange_computable : Computable lemma14Rearrange := by
  have h1 := decodeFirst_computable.comp decodeFirst_computable
  have h2 := decodeSecond_computable.comp decodeFirst_computable
  have hin := pairCode_computable.comp (decodeSecond_computable.pair h1)
  exact (pairCode_computable.comp (hin.pair h2)).of_eq (fun _ => rfl)

/-- Chain decomposition through the projection: with the join oracle
on both sides and the separate-centre fibre information relative to
`B`. The constant depends on `A` and `B` (machine constants of the
join's optimal machine), but not on `x`, `e`, `b`, `a`.
Fiedler–Stull, Lemma 14, chain step. -/
theorem lemma14_chain_separate (A B : Set ℕ) :
    ∃ c : ℕ, ∀ (x e : PlanePoint) (b a : ℕ),
      twoConditionComplexityNat 2 2 2 (oracleJoin A B) x e x b b a ≤
        twoConditionComplexityNat 1 2 2 (oracleJoin A B)
          (euclideanOne (projectionScalar e x)) e x b b a +
        finiteFibreSeparateComplexityNat B x e b a + c := by
  let J := oracleJoin A B
  obtain ⟨co, hco⟩ := oracle_output_map_le J decodeSecond decodeSecond_computable
  obtain ⟨cch, hch⟩ := oracle_string_chain_in_context J
  obtain ⟨cg, hcg⟩ := oracle_condition_map_le J lemma14Rearrange
    lemma14Rearrange_computable
  obtain ⟨cT, hcT⟩ := oraclePrefixComplexityNat_mono_turing B J (oracle_joins_right A B)
  refine ⟨co + ⌈cch⌉₊ + cg + cT, ?_⟩
  intro x e b a
  apply twoConditionComplexityNat_le_of_centres
  intro v hv q hq
  obtain ⟨p₁, hp₁, hcost₁⟩ := twoConditionComplexity_attained 1 2 2 J
    (euclideanOne (projectionScalar e x)) e x b b a v hv q hq
  obtain ⟨i, hi, hcost₂⟩ := finiteFibreSeparateComplexity_attained B x e b a p₁ hp₁ v hv q hq
  let p₂ : Fin 2 → ℚ := (@Encodable.decode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _) i).getD 0
  refine ⟨p₂, ?_, ?_⟩
  · rw [← euclideanPresentation_center_rationalVector]
    exact hi
  · let z := pairCode (rationalEuclideanVectorCode 2 v) (rationalEuclideanVectorCode 2 q)
    let V := rationalEuclideanVectorCode 1 p₁
    let u := natBits (euclideanCanonicalIndex 2 i)
    let w := pairCode (pairCode V (rationalEuclideanVectorCode 2 v))
      (rationalEuclideanVectorCode 2 q)
    have hu : rationalEuclideanVectorCode 2 p₂ = u := rfl
    rw [hu]
    have h1 : oraclePrefixComplexityNat J u z ≤
        oraclePrefixComplexityNat J (pairCode V u) z + co := by
      simpa only [decodeSecond_pairCode] using hco (pairCode V u) z
    have h2 := (hch z V u).1
    have hg : lemma14Rearrange (pairCode z V) = w := by
      simp only [lemma14Rearrange, decodeFirst_pairCode, decodeSecond_pairCode, z, w]
    have h3 : oraclePrefixComplexityNat J u (pairCode z V) ≤
        oraclePrefixComplexityNat J u w + cg := by
      simpa only [hg] using hcg u (pairCode z V)
    have h4 := hcT u w
    have hceil : cch ≤ (⌈cch⌉₊ : ℝ) := Nat.le_ceil cch
    have h1R : (oraclePrefixComplexityNat J u z : ℝ) ≤
        (oraclePrefixComplexityNat J (pairCode V u) z : ℝ) + co := by exact_mod_cast h1
    have h3R : (oraclePrefixComplexityNat J u (pairCode z V) : ℝ) ≤
        (oraclePrefixComplexityNat J u w : ℝ) + cg := by exact_mod_cast h3
    have h4R : (oraclePrefixComplexityNat J u w : ℝ) ≤
        (oraclePrefixComplexityNat B u w : ℝ) + cT := by exact_mod_cast h4
    have hc1R : (oraclePrefixComplexityNat J V z : ℝ) ≤
        (twoConditionComplexityNat 1 2 2 J (euclideanOne (projectionScalar e x)) e x b b a : ℝ) := by
      exact_mod_cast hcost₁
    have hc2R : (oraclePrefixComplexityNat B u w : ℝ) ≤
        (finiteFibreSeparateComplexityNat B x e b a : ℝ) := by exact_mod_cast hcost₂
    have hR : (oraclePrefixComplexityNat J u z : ℝ) ≤
        ((twoConditionComplexityNat 1 2 2 J (euclideanOne (projectionScalar e x)) e x b b a +
          finiteFibreSeparateComplexityNat B x e b a + (co + ⌈cch⌉₊ + cg + cT) : ℕ) : ℝ) := by
      push_cast
      linarith only [h1R, h2, h3R, h4R, hc1R, hc2R, hceil]
    exact_mod_cast hR

/-- Unadvised precision complexity is at most the advised one with
empty advice, with no additive constant: the canonical index of an
admissible centre is itself admissible. -/
theorem lemma14_precision_le_advised_nil (O : Set ℕ) (z : PlanePoint) (t : ℕ) :
    precisionComplexityNat (euclideanPresentation 2) O z (dyadicRadius t) ≤
      advisedPrecisionComplexityNat 2 O z t [] := by
  obtain ⟨i, hi, hcost⟩ := lemma14_iInf_attained
    (advisedPrecisionComplexity_finite 2 O z t []) _ _ (le_refl _)
  have hcan : dist ((euclideanPresentation 2).ι (euclideanCanonicalIndex 2 i)) z <
      dyadicRadius t := by
    rw [euclideanCanonicalIndex_center]
    exact hi
  have hle : precisionComplexity (euclideanPresentation 2) O z (dyadicRadius t) ≤
      (oracleNatComplexity O (euclideanCanonicalIndex 2 i) : ENat) := by
    unfold precisionComplexity
    exact iInf₂_le (euclideanCanonicalIndex 2 i) hcan
  have hle' : precisionComplexity (euclideanPresentation 2) O z (dyadicRadius t) ≤
      (advisedPrecisionComplexityNat 2 O z t [] : ENat) :=
    hle.trans (by exact_mod_cast hcost)
  unfold precisionComplexityNat
  have h := ENat.toNat_le_toNat hle' (ENat.natCast_ne_top _)
  rwa [ENat.toNat_natCast] at h

private theorem lemma14_logb_dyadicRadius (n : ℕ) :
    Real.logb 2 (dyadicRadius n) = -(n : ℝ) := by
  unfold dyadicRadius
  rw [Real.logb_pow, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  ring

private theorem lemma14_log_facts (b : ℕ) (hb : 2 ≤ b) :
    1 ≤ Real.logb 2 (b : ℝ) ∧ finiteConditionedLog b ≤ Real.logb 2 (b : ℝ) + 1 := by
  have hbpos : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  constructor
  · have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hbR
    rwa [Real.logb_self_eq_one (by norm_num)] at h
  · have hshift := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (b : ℝ) + 2)
      (show (b : ℝ) + 2 ≤ 2 * (b : ℝ) by linarith)
    rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hbpos.ne',
      Real.logb_self_eq_one (by norm_num)] at hshift
    unfold finiteConditionedLog
    linarith

/-- Step 2 of the paper proof: the separate-centre fibre information
relative to `B` under the printed hypotheses (1) and (2), with the
real separation exponent `s = -log₂|x-w|`. The constants depend only
on `B` and `x`. Fiedler–Stull, Lemma 14. -/
theorem lemma14_separate_fibre_bound (B : Set ℕ) (x : PlanePoint) :
    ∃ cadv C E crm Cs : ℝ, 0 ≤ cadv ∧ 0 ≤ C ∧ 0 ≤ E ∧ 0 ≤ crm ∧ 0 ≤ Cs ∧
      ∀ (σ : ℝ) (e : PlanePoint) (η c₁ c₂ : ℝ) (a b : ℕ),
        0 < σ → 0 ≤ c₁ → ‖e‖ = 1 → 1 ≤ a → a ≤ b → 2 ≤ b →
        c₁ + cadv + 3 * C < c₂ * Real.logb 2 (b : ℝ) →
        (precisionComplexityNat (euclideanPresentation 2) B x (dyadicRadius b) : ℝ) ≤
          η * b + c₁ * Real.logb 2 (b : ℝ) →
        (∀ (w : PlanePoint) (s : ℝ), s = -Real.logb 2 (dist x w) → w ≠ x →
          dist x w < dyadicRadius a →
          projectionScalar e w = projectionScalar e x →
          (a : ℝ) < s → s ≤ (b : ℝ) →
          η * b + min (c₂ * (Real.logb 2 (b : ℝ)) ^ 2)
              (σ * ((b : ℝ) - s) - c₁ * Real.logb 2 (b : ℝ)) ≤
            (precisionComplexityNat (euclideanPresentation 2) B w (dyadicRadius b) : ℝ)) →
        (finiteFibreSeparateComplexityNat B x e b a : ℝ) ≤
          4 * c₁ * Real.logb 2 (b : ℝ) / σ +
            (4 * cadv + 2 * C * finiteFibreAllowance b) / σ +
            E * finiteFibreAllowance b + crm + Cs * finiteFibreAllowance b := by
  obtain ⟨cadvN, hadv⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat 2 B
  obtain ⟨C, hC, E, hE, hEnum⟩ := finiteFibre_enumeration_log B x
  obtain ⟨crmN, hcrm⟩ := oracle_condition_map_le B
    (fun v : BitString => pairCode v ([] : BitString))
    (pairCode_computable.comp (Computable.id.pair (Computable.const _)))
  obtain ⟨Cs, hCs, hSep⟩ := finiteFibre_separate_le_joint B
  refine ⟨cadvN, C, E, crmN, Cs, Nat.cast_nonneg _, hC, hE, Nat.cast_nonneg _, hCs, ?_⟩
  intro σ e η c₁ c₂ a b hσ hc₁ he ha hab hb hthr h1 h2
  obtain ⟨hℓ1, hLℓ⟩ := lemma14_log_facts b hb
  set ℓ := Real.logb 2 (b : ℝ) with hℓdef
  set L := finiteConditionedLog b with hLdef
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hcadv0 : (0 : ℝ) ≤ cadvN := Nat.cast_nonneg _
  set p : ℝ := c₁ * ℓ + cadvN with hpdef
  set H : ℝ := (2 * p + C * L + C) / σ with hHdef
  have hp : 0 ≤ p := by positivity
  have hL0 : 0 ≤ L := le_trans (by norm_num) (finiteConditionedLog_one_le b)
  have hH : 0 ≤ H := by positivity
  have hxadv : (advisedPrecisionComplexityNat 2 B x b [] : ℝ) ≤ η * b + p := by
    have h := hadv [] x b
    have hR : (advisedPrecisionComplexityNat 2 B x b [] : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) B x (dyadicRadius b) : ℝ) +
          cadvN := by exact_mod_cast h
    linarith only [hR, h1]
  -- the cap q exceeds the enumeration window
  have hwindow : p + C * L + C < c₂ * ℓ ^ 2 := by
    have hmul := mul_lt_mul_of_pos_right hthr (by linarith : (0 : ℝ) < ℓ)
    have hCL : C * L ≤ C * (2 * ℓ) := mul_le_mul_of_nonneg_left (by linarith) hC
    have hCℓ : C ≤ C * ℓ := by nlinarith only [hC, hℓ1]
    have hcℓ : (cadvN : ℝ) ≤ cadvN * ℓ := by nlinarith only [hcadv0, hℓ1]
    nlinarith only [hmul, hCL, hCℓ, hcℓ]
  have hFib := hEnum [] e b a H he ha hab hH (by
    intro s has hsb w hw hlow hhigh hproj hcost
    have hd : 0 < dist x w := lt_of_lt_of_le (dyadicRadius_pos s) hlow
    have hne : w ≠ x := by
      intro h
      rw [h, dist_self] at hd
      exact lt_irrefl _ hd
    have hsr_le : -Real.logb 2 (dist x w) ≤ (s : ℝ) := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (dyadicRadius_pos s) hlow
      rw [lemma14_logb_dyadicRadius] at h
      linarith
    have hsr_gt : (a : ℝ) < -Real.logb 2 (dist x w) := by
      have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hd hw
      rw [lemma14_logb_dyadicRadius] at h
      linarith
    have hsb' : (s : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsb
    have hlow2 := h2 w _ rfl hne hw hproj hsr_gt (hsr_le.trans hsb')
    have hwadv : (precisionComplexityNat (euclideanPresentation 2) B w (dyadicRadius b) : ℝ) ≤
        (advisedPrecisionComplexityNat 2 B w b [] : ℝ) := by
      exact_mod_cast lemma14_precision_le_advised_nil B w b
    have hbs : ((b - s : ℕ) : ℝ) = (b : ℝ) - s := by
      rw [Nat.cast_sub hsb]
    have hmono : σ * ((b - s : ℕ) : ℝ) - p ≤
        σ * ((b : ℝ) - -Real.logb 2 (dist x w)) - c₁ * ℓ := by
      rw [hbs]
      have := mul_le_mul_of_nonneg_left
        (show (b : ℝ) - s ≤ (b : ℝ) - -Real.logb 2 (dist x w) by linarith) hσ.le
      linarith
    have hmin : min (c₂ * ℓ ^ 2) (σ * ((b - s : ℕ) : ℝ) - p) ≤
        min (c₂ * ℓ ^ 2) (σ * ((b : ℝ) - -Real.logb 2 (dist x w)) - c₁ * ℓ) :=
      min_le_min le_rfl hmono
    have hcost' : (advisedPrecisionComplexityNat 2 B w b [] : ℝ) ≤
        η * b + p + C * L + C := by
      linarith only [hcost, hxadv]
    by_cases hm : c₂ * ℓ ^ 2 ≤ σ * ((b - s : ℕ) : ℝ) - p
    · rw [min_eq_left hm] at hmin
      exfalso
      linarith only [hmin, hlow2, hwadv, hcost', hwindow]
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hm))] at hmin
      rw [hHdef]
      apply (le_div_iff₀ hσ).2
      nlinarith only [hmin, hlow2, hwadv, hcost'])
  have hRemove := fibreCapWordRemoval_of_string_bound B x e b a [] crmN
    (fun u v => hcrm u v)
  have hRemoveR : (fibreConditionalComplexityNat B x e b a : ℝ) ≤
      (advisedFibreConditionalComplexityNat B x e b a [] : ℝ) + crmN := by
    exact_mod_cast hRemove
  have hSep' := hSep x e b a
  have hTwoH : 2 * H = 4 * c₁ * ℓ / σ + (4 * cadvN + 2 * C * finiteFibreAllowance b) / σ := by
    rw [hHdef, hpdef]
    simp only [finiteFibreAllowance, ← hLdef]
    field_simp
    ring
  simp only [finiteFibreAllowance, ← hLdef] at hSep' hTwoH ⊢
  change _ ≤ 2 * H + E * L + E at hFib
  nlinarith only [hFib, hRemoveR, hSep', hTwoH]

/-- **Fiedler–Stull, Lemma 14** (printed two-oracle form,
arXiv:2411.16001v2). Hypotheses are relative to `B`; the conclusion is
relative to `oracleJoin A B`. Here `K_{b,b,a}(y | e, x)` is
`twoConditionComplexityNat`, `p_e x` is `projectionScalar e x`, and
`log = Real.logb 2`. The coefficient `C₀` depends only on `B` and `x`;
the threshold `b₀` depends only on `A`, `B`, `x`, `c₁`, `c₂`. The
printed `K^B(η,c)` term is not needed. The printed separation exponent
`s = -log₂|x - w|` is a real number. -/
theorem fiedlerStullLemma14 (B : Set ℕ) (x : PlanePoint) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ (A : Set ℕ) (c₁ c₂ : ℝ), 0 < c₁ → 0 < c₂ →
      ∃ b₀ : ℕ, ∀ (σ : ℝ) (e : PlanePoint) (η : ℝ) (a b : ℕ),
        0 < σ → ‖e‖ = 1 → 1 ≤ a → a ≤ b → b₀ ≤ b →
        (precisionComplexityNat (euclideanPresentation 2) B x (dyadicRadius b) : ℝ) ≤
          η * b + c₁ * Real.logb 2 (b : ℝ) →
        (∀ (w : PlanePoint) (s : ℝ), s = -Real.logb 2 (dist x w) → w ≠ x →
          dist x w < dyadicRadius a →
          projectionScalar e w = projectionScalar e x →
          (a : ℝ) < s → s ≤ (b : ℝ) →
          η * b + min (c₂ * (Real.logb 2 (b : ℝ)) ^ 2)
              (σ * ((b : ℝ) - s) - c₁ * Real.logb 2 (b : ℝ)) ≤
            (precisionComplexityNat (euclideanPresentation 2) B w (dyadicRadius b) : ℝ)) →
        (twoConditionComplexityNat 2 2 2 (oracleJoin A B) x e x b b a : ℝ) ≤
          (twoConditionComplexityNat 1 2 2 (oracleJoin A B)
            (euclideanOne (projectionScalar e x)) e x b b a : ℝ) +
          ((4 * c₁ + C₀) / σ + C₀) * Real.logb 2 (b : ℝ) := by
  obtain ⟨cadv, C, E, crm, Cs, hcadv, hC, hE, hcrm, hCs, hFib⟩ :=
    lemma14_separate_fibre_bound B x
  let C₀ : ℝ := 4 * cadv + 6 * C + 3 * E + crm + 3 * Cs + 1
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨C₀, hC₀, ?_⟩
  intro A c₁ c₂ hc₁ hc₂
  obtain ⟨cA, hChain⟩ := lemma14_chain_separate A B
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max 1 (cA : ℝ)) ((c₁ + cadv + 3 * C) / c₂))
  refine ⟨2 ^ N, ?_⟩
  intro σ e η a b hσ he ha hab hb h1 h2
  have hN1 : (1 : ℝ) < N := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNcA : (cA : ℝ) < N := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNthr : (c₁ + cadv + 3 * C) / c₂ < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hN2 : 2 ≤ N := by
    have : (1 : ℕ) < N := by exact_mod_cast hN1
    omega
  have hb2 : 2 ≤ b := by
    have : 2 ≤ 2 ^ N := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hN2)
    omega
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hℓN : (N : ℝ) ≤ Real.logb 2 (b : ℝ) := by
    have hpow : (2 : ℝ) ^ N ≤ (b : ℝ) := by exact_mod_cast hb
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  obtain ⟨hℓ1, hLℓ⟩ := lemma14_log_facts b hb2
  set ℓ := Real.logb 2 (b : ℝ) with hℓdef
  have hthr : c₁ + cadv + 3 * C < c₂ * ℓ := by
    have h := (div_lt_iff₀ hc₂).1 (lt_of_lt_of_le hNthr hℓN)
    linarith
  have hF := hFib σ e η c₁ c₂ a b hσ hc₁.le he ha hab hb2 hthr h1 h2
  have hCh := hChain x e b a
  have hChR : (twoConditionComplexityNat 2 2 2 (oracleJoin A B) x e x b b a : ℝ) ≤
      (twoConditionComplexityNat 1 2 2 (oracleJoin A B)
        (euclideanOne (projectionScalar e x)) e x b b a : ℝ) +
      (finiteFibreSeparateComplexityNat B x e b a : ℝ) + cA := by
    exact_mod_cast hCh
  set U := finiteFibreAllowance b with hUdef
  have hU : U ≤ 3 * ℓ := by
    simp only [hUdef, finiteFibreAllowance]
    linarith
  have hU0 : 0 ≤ U := by
    simp only [hUdef, finiteFibreAllowance]
    linarith [finiteConditionedLog_one_le b]
  have hcAℓ : (cA : ℝ) ≤ ℓ := by linarith
  -- the 1/σ part
  have hnum : 4 * cadv + 2 * C * U ≤ (C₀ - 3 * E - crm - 3 * Cs - 1) * ℓ := by
    have h1' : 2 * C * U ≤ 2 * C * (3 * ℓ) := mul_le_mul_of_nonneg_left hU (by positivity)
    have h2' : cadv ≤ cadv * ℓ := by nlinarith only [hcadv, hℓ1]
    simp only [C₀]
    nlinarith only [h1', h2']
  have hnum' : 4 * cadv + 2 * C * U ≤ C₀ * ℓ := by
    have : 0 ≤ (3 * E + crm + 3 * Cs + 1) * ℓ := by positivity
    nlinarith only [hnum, this]
  have hdiv : (4 * cadv + 2 * C * U) / σ ≤ C₀ * ℓ / σ :=
    div_le_div_of_nonneg_right hnum' hσ.le
  -- the remaining part
  have hrest : E * U + crm + Cs * U + cA ≤ C₀ * ℓ := by
    have hEU : E * U ≤ E * (3 * ℓ) := mul_le_mul_of_nonneg_left hU hE
    have hCsU : Cs * U ≤ Cs * (3 * ℓ) := mul_le_mul_of_nonneg_left hU hCs
    have hcrmℓ : crm ≤ crm * ℓ := by nlinarith only [hcrm, hℓ1]
    have hrest0 : 0 ≤ (4 * cadv + 6 * C) * ℓ := by positivity
    simp only [C₀]
    nlinarith only [hEU, hCsU, hcrmℓ, hcAℓ, hrest0]
  have hsplit : ((4 * c₁ + C₀) / σ + C₀) * ℓ = 4 * c₁ * ℓ / σ + C₀ * ℓ / σ + C₀ * ℓ := by
    field_simp
  rw [hsplit]
  linarith only [hChR, hF, hdiv, hrest]

/-- Step 2 of the paper proof with the literal competitor window
`|bits b| + 2 log₂(|bits b|+1) + C` (coefficient `1` in front of `log₂ b`).
The constants depend only on `B` and `x`. Fiedler–Stull, Lemma 14. -/
theorem lemma14_separate_fibre_bound_literal (B : Set ℕ) (x : PlanePoint) :
    ∃ cadv C E crm Cs : ℝ, 0 ≤ cadv ∧ 0 ≤ C ∧ 0 ≤ E ∧ 0 ≤ crm ∧ 0 ≤ Cs ∧
      ∀ (σ : ℝ) (e : PlanePoint) (η c₁ c₂ : ℝ) (a b : ℕ),
        0 < σ → 0 ≤ c₁ → ‖e‖ = 1 → 1 ≤ a → a ≤ b → 2 ≤ b →
        c₁ * Real.logb 2 (b : ℝ) + cadv + literalPrecisionLength b + C <
          c₂ * (Real.logb 2 (b : ℝ)) ^ 2 →
        (precisionComplexityNat (euclideanPresentation 2) B x (dyadicRadius b) : ℝ) ≤
          η * b + c₁ * Real.logb 2 (b : ℝ) →
        (∀ (w : PlanePoint) (s : ℝ), s = -Real.logb 2 (dist x w) → w ≠ x →
          dist x w < dyadicRadius a →
          projectionScalar e w = projectionScalar e x →
          (a : ℝ) < s → s ≤ (b : ℝ) →
          η * b + min (c₂ * (Real.logb 2 (b : ℝ)) ^ 2)
              (σ * ((b : ℝ) - s) - c₁ * Real.logb 2 (b : ℝ)) ≤
            (precisionComplexityNat (euclideanPresentation 2) B w (dyadicRadius b) : ℝ)) →
        (finiteFibreSeparateComplexityNat B x e b a : ℝ) ≤
          4 * c₁ * Real.logb 2 (b : ℝ) / σ +
            (4 * cadv + 2 * literalPrecisionLength b + 2 * C) / σ +
            E * finiteFibreAllowance b + crm + Cs * finiteFibreAllowance b := by
  obtain ⟨cadvN, hadv⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat 2 B
  obtain ⟨C, hC, E, hE, hEnum⟩ := finiteFibre_enumeration_literal B x
  obtain ⟨crmN, hcrm⟩ := oracle_condition_map_le B
    (fun v : BitString => pairCode v ([] : BitString))
    (pairCode_computable.comp (Computable.id.pair (Computable.const _)))
  obtain ⟨Cs, hCs, hSep⟩ := finiteFibre_separate_le_joint B
  refine ⟨cadvN, C, E, crmN, Cs, Nat.cast_nonneg _, hC, hE, Nat.cast_nonneg _, hCs, ?_⟩
  intro σ e η c₁ c₂ a b hσ hc₁ he ha hab hb hwindow h1 h2
  obtain ⟨hℓ1, hLℓ⟩ := lemma14_log_facts b hb
  set ℓ := Real.logb 2 (b : ℝ) with hℓdef
  set L := finiteConditionedLog b with hLdef
  set W := literalPrecisionLength b with hWdef
  have hW0 : 0 ≤ W := literalPrecisionLength_nonneg b
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hcadv0 : (0 : ℝ) ≤ cadvN := Nat.cast_nonneg _
  set p : ℝ := c₁ * ℓ + cadvN with hpdef
  set H : ℝ := (2 * p + W + C) / σ with hHdef
  have hp : 0 ≤ p := by positivity
  have hH : 0 ≤ H := by positivity
  have hxadv : (advisedPrecisionComplexityNat 2 B x b [] : ℝ) ≤ η * b + p := by
    have h := hadv [] x b
    have hR : (advisedPrecisionComplexityNat 2 B x b [] : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) B x (dyadicRadius b) : ℝ) +
          cadvN := by exact_mod_cast h
    linarith only [hR, h1]
  have hFib := hEnum [] e b a H he ha hab hH (by
    intro s has hsb w hw hlow hhigh hproj hcost
    have hd : 0 < dist x w := lt_of_lt_of_le (dyadicRadius_pos s) hlow
    have hne : w ≠ x := by
      intro h
      rw [h, dist_self] at hd
      exact lt_irrefl _ hd
    have hsr_le : -Real.logb 2 (dist x w) ≤ (s : ℝ) := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (dyadicRadius_pos s) hlow
      rw [lemma14_logb_dyadicRadius] at h
      linarith
    have hsr_gt : (a : ℝ) < -Real.logb 2 (dist x w) := by
      have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hd hw
      rw [lemma14_logb_dyadicRadius] at h
      linarith
    have hsb' : (s : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsb
    have hlow2 := h2 w _ rfl hne hw hproj hsr_gt (hsr_le.trans hsb')
    have hwadv : (precisionComplexityNat (euclideanPresentation 2) B w (dyadicRadius b) : ℝ) ≤
        (advisedPrecisionComplexityNat 2 B w b [] : ℝ) := by
      exact_mod_cast lemma14_precision_le_advised_nil B w b
    have hbs : ((b - s : ℕ) : ℝ) = (b : ℝ) - s := by
      rw [Nat.cast_sub hsb]
    have hmono : σ * ((b - s : ℕ) : ℝ) - p ≤
        σ * ((b : ℝ) - -Real.logb 2 (dist x w)) - c₁ * ℓ := by
      rw [hbs]
      have := mul_le_mul_of_nonneg_left
        (show (b : ℝ) - s ≤ (b : ℝ) - -Real.logb 2 (dist x w) by linarith) hσ.le
      linarith
    have hmin : min (c₂ * ℓ ^ 2) (σ * ((b - s : ℕ) : ℝ) - p) ≤
        min (c₂ * ℓ ^ 2) (σ * ((b : ℝ) - -Real.logb 2 (dist x w)) - c₁ * ℓ) :=
      min_le_min le_rfl hmono
    have hcost' : (advisedPrecisionComplexityNat 2 B w b [] : ℝ) ≤
        η * b + p + W + C := by
      linarith only [hcost, hxadv]
    by_cases hm : c₂ * ℓ ^ 2 ≤ σ * ((b - s : ℕ) : ℝ) - p
    · rw [min_eq_left hm] at hmin
      exfalso
      linarith only [hmin, hlow2, hwadv, hcost', hwindow]
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hm))] at hmin
      rw [hHdef]
      apply (le_div_iff₀ hσ).2
      nlinarith only [hmin, hlow2, hwadv, hcost'])
  have hRemove := fibreCapWordRemoval_of_string_bound B x e b a [] crmN
    (fun u v => hcrm u v)
  have hRemoveR : (fibreConditionalComplexityNat B x e b a : ℝ) ≤
      (advisedFibreConditionalComplexityNat B x e b a [] : ℝ) + crmN := by
    exact_mod_cast hRemove
  have hSep' := hSep x e b a
  have hTwoH : 2 * H = 4 * c₁ * ℓ / σ + (4 * cadvN + 2 * W + 2 * C) / σ := by
    rw [hHdef, hpdef]
    field_simp
    ring
  simp only [finiteFibreAllowance, ← hLdef] at hSep' ⊢
  change _ ≤ 2 * H + E * L + E at hFib
  nlinarith only [hFib, hRemoveR, hSep', hTwoH]

/-- `4 log₂(ℓ+3) + K ≤ 2ℓ` for all large `ℓ`. -/
private theorem lemma14_literal_eventually (K : ℝ) :
    ∃ X : ℝ, ∀ ℓ : ℝ, X ≤ ℓ → 4 * Real.logb 2 (ℓ + 3) + K ≤ 2 * ℓ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := Real.isLittleO_log_id_atTop.bound (c := Real.log 2 / 4) (by positivity)
  have h' := (Filter.tendsto_atTop_add_const_right Filter.atTop (3 : ℝ)
    Filter.tendsto_id).eventually h
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1
    (h'.and (Filter.eventually_ge_atTop (max 1 (K + 3))))
  refine ⟨X, fun ℓ hℓ => ?_⟩
  obtain ⟨hb, hge⟩ := hX ℓ hℓ
  have hℓ1 : 1 ≤ ℓ := le_trans (le_max_left _ _) hge
  have hℓK : K + 3 ≤ ℓ := le_trans (le_max_right _ _) hge
  have hpos : 0 < ℓ + 3 := by linarith
  simp only [id, Real.norm_eq_abs, abs_of_pos hpos] at hb
  have hlogpos : 0 ≤ Real.log (ℓ + 3) := Real.log_nonneg (by linarith)
  rw [abs_of_nonneg hlogpos] at hb
  have hlb : 4 * Real.logb 2 (ℓ + 3) ≤ ℓ + 3 := by
    rw [Real.logb, mul_div_assoc']
    rw [div_le_iff₀ hlog2]
    nlinarith only [hb, hlog2]
  linarith

/-- **Fiedler–Stull, Lemma 14**, printed coefficient. Same statement as
`fiedlerStullLemma14`, with the printed coefficient `4(c₁+1)/σ` in front of
`log₂ b` (plus a constant `C₀` depending only on `B` and `x`). The
improvement comes from the literal precision header in the enumeration
window (`finiteFibre_enumeration_literal`). The printed `K^B(η,c)` term is not
needed. -/
theorem fiedlerStullLemma14_printed (B : Set ℕ) (x : PlanePoint) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ (A : Set ℕ) (c₁ c₂ : ℝ), 0 < c₁ → 0 < c₂ →
      ∃ b₀ : ℕ, ∀ (σ : ℝ) (e : PlanePoint) (η : ℝ) (a b : ℕ),
        0 < σ → ‖e‖ = 1 → 1 ≤ a → a ≤ b → b₀ ≤ b →
        (precisionComplexityNat (euclideanPresentation 2) B x (dyadicRadius b) : ℝ) ≤
          η * b + c₁ * Real.logb 2 (b : ℝ) →
        (∀ (w : PlanePoint) (s : ℝ), s = -Real.logb 2 (dist x w) → w ≠ x →
          dist x w < dyadicRadius a →
          projectionScalar e w = projectionScalar e x →
          (a : ℝ) < s → s ≤ (b : ℝ) →
          η * b + min (c₂ * (Real.logb 2 (b : ℝ)) ^ 2)
              (σ * ((b : ℝ) - s) - c₁ * Real.logb 2 (b : ℝ)) ≤
            (precisionComplexityNat (euclideanPresentation 2) B w (dyadicRadius b) : ℝ)) →
        (twoConditionComplexityNat 2 2 2 (oracleJoin A B) x e x b b a : ℝ) ≤
          (twoConditionComplexityNat 1 2 2 (oracleJoin A B)
            (euclideanOne (projectionScalar e x)) e x b b a : ℝ) +
          (4 * (c₁ + 1) / σ + C₀) * Real.logb 2 (b : ℝ) := by
  obtain ⟨cadv, C, E, crm, Cs, hcadv, hC, hE, hcrm, hCs, hFib⟩ :=
    lemma14_separate_fibre_bound_literal B x
  let C₀ : ℝ := 3 * E + crm + 3 * Cs + 1
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨C₀, hC₀, ?_⟩
  intro A c₁ c₂ hc₁ hc₂
  obtain ⟨cA, hChain⟩ := lemma14_chain_separate A B
  obtain ⟨X, hX⟩ := lemma14_literal_eventually (4 + 4 * cadv + 2 * C)
  obtain ⟨N, hN⟩ := exists_nat_gt
    (max (max (max 1 (cA : ℝ)) ((c₁ + cadv + C + 2) / c₂)) X)
  refine ⟨2 ^ N, ?_⟩
  intro σ e η a b hσ he ha hab hb h1 h2
  have hmax1 := le_max_left (max (max 1 (cA : ℝ)) ((c₁ + cadv + C + 2) / c₂)) X
  have hmaxX := le_max_right (max (max 1 (cA : ℝ)) ((c₁ + cadv + C + 2) / c₂)) X
  have hN1 : (1 : ℝ) < N := lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hmax1)) hN
  have hNcA : (cA : ℝ) < N := lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hmax1)) hN
  have hNthr : (c₁ + cadv + C + 2) / c₂ < N :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) hmax1) hN
  have hNX : X < N := lt_of_le_of_lt hmaxX hN
  have hN2 : 2 ≤ N := by
    have : (1 : ℕ) < N := by exact_mod_cast hN1
    omega
  have hb2 : 2 ≤ b := by
    have : 2 ≤ 2 ^ N := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hN2)
    omega
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hℓN : (N : ℝ) ≤ Real.logb 2 (b : ℝ) := by
    have hpow : (2 : ℝ) ^ N ≤ (b : ℝ) := by exact_mod_cast hb
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  obtain ⟨hℓ1, hLℓ⟩ := lemma14_log_facts b hb2
  set ℓ := Real.logb 2 (b : ℝ) with hℓdef
  -- the literal window is at most `ℓ + 2 + 2 log₂(ℓ+3)`
  set W := literalPrecisionLength b with hWdef
  have hlen : ((natBits b).length : ℝ) ≤ ℓ + 2 := by
    have h := length_bits_le_logb_add_one b
    have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (b : ℝ) + 1)
      (show (b : ℝ) + 1 ≤ 2 * (b : ℝ) by
        have : (2 : ℝ) ≤ b := by exact_mod_cast hb2
        linarith)
    rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hbpos.ne',
      Real.logb_self_eq_one (by norm_num)] at hmono
    simp only [natBits]
    linarith
  have hlenlog : Real.logb 2 (((natBits b).length : ℝ) + 1) ≤ Real.logb 2 (ℓ + 3) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) (natBits b).length; linarith) (by linarith)
  have hW : W ≤ ℓ + 2 + 2 * Real.logb 2 (ℓ + 3) := by
    simp only [hWdef, literalPrecisionLength]
    linarith
  have hXℓ := hX ℓ (le_trans hNX.le hℓN)
  have hWnum : 4 * cadv + 2 * W + 2 * C ≤ 4 * ℓ := by linarith
  have hW2 : W ≤ 2 * ℓ := by
    have : 0 ≤ 4 * cadv + 2 * C := by positivity
    linarith
  have hthr : c₁ + cadv + C + 2 < c₂ * ℓ := by
    have h := (div_lt_iff₀ hc₂).1 (lt_of_lt_of_le hNthr hℓN)
    linarith
  have hwindow : c₁ * ℓ + cadv + W + C < c₂ * ℓ ^ 2 := by
    have hmul := mul_lt_mul_of_pos_right hthr (by linarith : (0 : ℝ) < ℓ)
    have hCℓ : C ≤ C * ℓ := by nlinarith only [hC, hℓ1]
    have hcℓ : cadv ≤ cadv * ℓ := by nlinarith only [hcadv, hℓ1]
    nlinarith only [hmul, hCℓ, hcℓ, hW2]
  have hF := hFib σ e η c₁ c₂ a b hσ hc₁.le he ha hab hb2 hwindow h1 h2
  have hCh := hChain x e b a
  have hChR : (twoConditionComplexityNat 2 2 2 (oracleJoin A B) x e x b b a : ℝ) ≤
      (twoConditionComplexityNat 1 2 2 (oracleJoin A B)
        (euclideanOne (projectionScalar e x)) e x b b a : ℝ) +
      (finiteFibreSeparateComplexityNat B x e b a : ℝ) + cA := by
    exact_mod_cast hCh
  set U := finiteFibreAllowance b with hUdef
  have hU : U ≤ 3 * ℓ := by
    simp only [hUdef, finiteFibreAllowance]
    linarith
  have hcAℓ : (cA : ℝ) ≤ ℓ := by linarith
  have hdiv : (4 * cadv + 2 * W + 2 * C) / σ ≤ 4 * ℓ / σ :=
    div_le_div_of_nonneg_right hWnum hσ.le
  have hrest : E * U + crm + Cs * U + cA ≤ C₀ * ℓ := by
    have hEU : E * U ≤ E * (3 * ℓ) := mul_le_mul_of_nonneg_left hU hE
    have hCsU : Cs * U ≤ Cs * (3 * ℓ) := mul_le_mul_of_nonneg_left hU hCs
    have hcrmℓ : crm ≤ crm * ℓ := by nlinarith only [hcrm, hℓ1]
    simp only [C₀]
    nlinarith only [hEU, hCsU, hcrmℓ, hcAℓ]
  have hsplit : (4 * (c₁ + 1) / σ + C₀) * ℓ = 4 * c₁ * ℓ / σ + 4 * ℓ / σ + C₀ * ℓ := by
    field_simp
  rw [hsplit]
  linarith only [hChR, hF, hdiv, hrest]

end

end Kolmogorov.PointToSet
