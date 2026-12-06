/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiniteFibreYellowTeal
import EffectiveDimension.Euclidean.PointChainTheorem

/-!
# Separate finite condition centres for planar fibres

Fiedler--Stull, Universal Sets for Projections, Lemma 11.
The projection scalar and normal are supplied independently at
precision b, and the spatial condition is supplied at precision a.
Bounded signed offsets determine the scalar and normal grids;
a bounded refinement of their concatenation gives a legal joint
condition at precision b. The output precision is not changed.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

noncomputable section

private theorem separateFibre_allowance_one (b : ℕ) : 1 ≤ finiteFibreAllowance b := by
  unfold finiteFibreAllowance finiteConditionedLog
  have : 0 ≤ Real.logb 2 ((b : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)])
  linarith

private theorem separateFibre_constant_log (b : ℕ) (d : ℝ) :
    d ≤ |d| * finiteFibreAllowance b :=
  (le_abs_self d).trans (by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (separateFibre_allowance_one b) (abs_nonneg d))

private theorem separateFibre_joint_finite
    (A : Set ℕ) (x v : PlanePoint) (b a : ℕ) :
    fibreConditionalComplexity A x v b a ≠ ⊤ := by
  obtain ⟨c, hc⟩ :=
    oracle_condition_map_le A
      (fun _ : BitString => ([] : BitString)) (Computable.const [])
  let i : ℕ := euclideanPointIndex x b
  have hi :
      dist ((euclideanPresentation 2).ι i) x < dyadicRadius b :=
    euclideanPointIndex_spec x b
  let B : ℕ :=
    oracleNatComplexity A (euclideanCanonicalIndex 2 i) + c
  have hcost (j k : ℕ) :
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex 2 i))
        (pairCode
          (natBits (euclideanCanonicalIndex 3 j))
          (natBits (euclideanCanonicalIndex 2 k))) ≤ B := by
    simpa only [B, oracleNatComplexity, oracleComplexity] using
      hc (natBits (euclideanCanonicalIndex 2 i))
        (pairCode
          (natBits (euclideanCanonicalIndex 3 j))
          (natBits (euclideanCanonicalIndex 2 k)))
  have hbound :
      fibreConditionalComplexity A x v b a ≤ (B : ENat) := by
    unfold fibreConditionalComplexity
    refine iSup_le fun j => iSup_le fun _hj =>
      iSup_le fun k => iSup_le fun _hk => ?_
    exact
      (iInf_le_of_le i (iInf_le_of_le hi le_rfl)).trans
        (by exact_mod_cast hcost j k)
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top B) hbound

private theorem separateFibre_joint_output
    (A : Set ℕ) (z e : PlanePoint) (r a : ℕ)
    (j k : ℕ)
    (hj : dist ((euclideanPresentation 3).ι j)
      (euclideanAppend (euclideanOne (projectionScalar e z)) e) <
        dyadicRadius r)
    (hk : dist ((euclideanPresentation 2).ι k) z <
      dyadicRadius a) :
    ∃ i : ℕ,
      dist ((euclideanPresentation 2).ι i) z < dyadicRadius r ∧
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex 2 i))
        (pairCode
          (natBits (euclideanCanonicalIndex 3 j))
          (natBits (euclideanCanonicalIndex 2 k))) ≤
        fibreConditionalComplexityNat A z e r a := by
  classical
  let B := fibreConditionalComplexityNat A z e r a
  have hFinite :=
    separateFibre_joint_finite A z e r a
  by_contra hNone
  have hLower (i : ℕ)
      (hi : dist ((euclideanPresentation 2).ι i) z <
        dyadicRadius r) :
      B + 1 ≤ oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex 2 i))
        (pairCode
          (natBits (euclideanCanonicalIndex 3 j))
          (natBits (euclideanCanonicalIndex 2 k))) := by
    have hNot :
        ¬ oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex 2 i))
          (pairCode
          (natBits (euclideanCanonicalIndex 3 j))
          (natBits (euclideanCanonicalIndex 2 k))) ≤ B := by
      intro hcost
      exact hNone ⟨i, hi, hcost⟩
    omega
  have hInner :
      (B + 1 : ENat) ≤
        (⨅ i : ℕ, ⨅ (_hi :
          dist ((euclideanPresentation 2).ι i) z < dyadicRadius r),
          (oraclePrefixComplexityNat A
            (natBits (euclideanCanonicalIndex 2 i))
            (pairCode
          (natBits (euclideanCanonicalIndex 3 j))
          (natBits (euclideanCanonicalIndex 2 k))) : ENat)) := by
    refine le_iInf fun i => le_iInf fun hi => ?_
    exact_mod_cast hLower i hi
  have hTotal :
      (B + 1 : ENat) ≤
        fibreConditionalComplexity A z e r a := by
    unfold fibreConditionalComplexity
    exact le_iSup_of_le j (le_iSup_of_le hj
      (le_iSup_of_le k (le_iSup_of_le hk hInner)))
  have hEq :
      fibreConditionalComplexity A z e r a =
        (B : ENat) := by
    dsimp only [B, fibreConditionalComplexityNat]
    exact (ENat.natCast_toNat hFinite).symm
  rw [hEq] at hTotal
  have hImpossible : B + 1 ≤ B := ENat.natCast_le_natCast.mp hTotal
  omega

private theorem separateFibre_canonical_rational (d : ℕ) (q : Fin d → ℚ) :
    natBits (euclideanCanonicalIndex d (decodeBits (rationalEuclideanVectorCode d q))) =
      rationalEuclideanVectorCode d q := by
  rw [euclideanCanonicalIndex_rationalVectorCode]
  unfold rationalEuclideanVectorCode
  have h : decodeBits (natBits (@Encodable.encode (Fin d → ℚ) (@Primcodable.toEncodable _ _) q)) =
      @Encodable.encode (Fin d → ℚ) (@Primcodable.toEncodable _ _) q := decodeBits_natBits _
  rw [h]

private abbrev FibreConditionOffsets :=
  Fin (nearbyAdviceBound 1+1) ×
    Fin (nearbyAdviceBound 2+1) × Fin (refinementAdviceBound 3+1)

private def separateFibreCondition
    (i : FibreConditionOffsets) (u : BitString × ℕ) : BitString :=
  let p := rationalConditionalNearbyCode 1 (decodeFirst (decodeFirst u.1)) u.2 i.1.val
  let e := rationalConditionalNearbyCode 2 (decodeSecond (decodeFirst u.1)) u.2 i.2.1.val
  let j := rationalEuclideanJoinCode 1 2 (pairCode p e)
  pairCode (rationalConditionalRefinementCode 3 j u.2 i.2.2.val) (decodeSecond u.1)

private theorem separateFibreCondition_computable (i : FibreConditionOffsets) :
    Computable (separateFibreCondition i) := by
  have hword : Computable (@Prod.fst BitString ℕ) := Computable.fst
  have hscale : Computable (@Prod.snd BitString ℕ) := Computable.snd
  have hpair := decodeFirst_computable.comp hword
  have hspatial := decodeSecond_computable.comp hword
  have hscalar := decodeFirst_computable.comp hpair
  have hdirection := decodeSecond_computable.comp hpair
  have hp := (rationalConditionalNearbyCode_computable 1).comp
    ((hscalar.pair hscale).pair (Computable.const i.1.val))
  have he := (rationalConditionalNearbyCode_computable 2).comp
    ((hdirection.pair hscale).pair (Computable.const i.2.1.val))
  have hj := (rationalEuclideanJoinCode_computable 1 2).comp
    (pairCode_computable.comp (hp.pair he))
  have hfine := (rationalConditionalRefinementCode_computable 3).comp
    ((hj.pair hscale).pair (Computable.const i.2.2.val))
  have h := pairCode_computable.comp (hfine.pair hspatial)
  exact h.of_eq (fun _ => rfl)

private theorem separateFibreCondition_exists (x e : PlanePoint) (b : ℕ)
    (p : Fin 1 → ℚ) (v q : Fin 2 → ℚ)
    (hp : dist (rationalEuclideanPoint p) (euclideanOne (projectionScalar e x)) < dyadicRadius b)
    (hv : dist (rationalEuclideanPoint v) e < dyadicRadius b) :
    ∃ i : FibreConditionOffsets,
      separateFibreCondition i
        (pairCode (pairCode (rationalEuclideanVectorCode 1 p)
          (rationalEuclideanVectorCode 2 v)) (rationalEuclideanVectorCode 2 q), b) =
      pairCode
        (rationalEuclideanVectorCode 3 (realDyadicGrid
          (euclideanAppend (euclideanOne (projectionScalar e x)) e) (b+dyadicGridShift 3)))
        (rationalEuclideanVectorCode 2 q) := by
  obtain ⟨ip,hip,hpCode⟩ := rationalConditionalNearbyCode_exists
    (euclideanOne (projectionScalar e x)) p b (Metric.mem_ball.mpr hp)
  obtain ⟨iv,hiv,hvCode⟩ := rationalConditionalNearbyCode_exists
    e v b (Metric.mem_ball.mpr hv)
  let y := euclideanAppend (euclideanOne (projectionScalar e x)) e
  obtain ⟨ij,hij,hjCode⟩ := rationalConditionalRefinementCode_exists y b
  let i : FibreConditionOffsets :=
    (⟨ip, Nat.lt_add_right 1 hip⟩, ⟨iv, Nat.lt_add_right 1 hiv⟩,
      ⟨ij, Nat.lt_add_right 1 hij⟩)
  refine ⟨i,?_⟩
  dsimp only [separateFibreCondition,i]
  simp only [decodeFirst_pairCode,decodeSecond_pairCode,hpCode,hvCode]
  have hjoin :
      rationalEuclideanJoinCode 1 2
        (pairCode (rationalEuclideanVectorCode 1
          (realDyadicGrid (euclideanOne (projectionScalar e x)) b))
          (rationalEuclideanVectorCode 2 (realDyadicGrid e b))) =
        rationalEuclideanVectorCode 3 (realDyadicGrid y b) := by
    simp only [rationalEuclideanJoinCode,decodeFirst_pairCode,decodeSecond_pairCode,
      rationalEuclideanVectorDecode_code,y,realDyadicGrid_append]
  rw [hjoin,hjCode]

/-- The maximum over independent rational projection, direction and
spatial condition centres, with a minimum over legal output centres.
Fiedler--Stull, Lemma 11. -/
def finiteFibreSeparateComplexity (A : Set ℕ) (x e : PlanePoint)
    (b a : ℕ) : ENat :=
  ⨆ p : Fin 1 → ℚ, ⨆ (_hp :
    dist (rationalEuclideanPoint p) (euclideanOne (projectionScalar e x)) < dyadicRadius b),
  ⨆ v : Fin 2 → ℚ, ⨆ (_hv : dist (rationalEuclideanPoint v) e < dyadicRadius b),
  ⨆ q : Fin 2 → ℚ, ⨆ (_hq : dist (rationalEuclideanPoint q) x < dyadicRadius a),
  ⨅ i : ℕ, ⨅ (_hi : dist ((euclideanPresentation 2).ι i) x < dyadicRadius b),
    (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex 2 i))
      (pairCode (pairCode (rationalEuclideanVectorCode 1 p)
        (rationalEuclideanVectorCode 2 v)) (rationalEuclideanVectorCode 2 q)) : ENat)

/-- The natural-valued independent-centre conditional complexity.
Fiedler--Stull, Lemma 11. -/
def finiteFibreSeparateComplexityNat (A : Set ℕ) (x e : PlanePoint)
    (b a : ℕ) : ℕ := (finiteFibreSeparateComplexity A x e b a).toNat

/-- Independent finite conditions can be converted to an admissible
joint centre at logarithmic cost. The output precision remains b.
Fiedler--Stull, Lemma 11. -/
theorem finiteFibre_separate_le_joint (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x e : PlanePoint) (b a : ℕ),
        (finiteFibreSeparateComplexityNat A x e b a : ℝ) ≤
          (fibreConditionalComplexityNat A x e b a : ℝ) + C*finiteFibreAllowance b := by
  obtain ⟨c,hc⟩ := oracle_condition_precision_finite_cost A
    separateFibreCondition separateFibreCondition_computable
  let C : ℝ := |c|+3
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro x e b a
  let E := (fibreConditionalComplexityNat A x e b a : ℝ)+(|c|+2)*finiteFibreAllowance b
  have hU := separateFibre_allowance_one b
  have hE : 0 ≤ E := by
    dsimp only [E]
    positivity
  let B : ℕ := ⌈E⌉₊
  have hBE : E ≤ (B : ℝ) := Nat.le_ceil E
  have hB : (B : ℝ) < E+1 := Nat.ceil_lt_add_one hE
  have hLog : Real.logb 2 ((b : ℝ)+1) ≤ finiteConditionedLog b := by
    unfold finiteConditionedLog
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    linarith
  have hConst : c ≤ |c| * finiteFibreAllowance b := separateFibre_constant_log b c
  have hBound : finiteFibreSeparateComplexity A x e b a ≤ (B : ENat) := by
    unfold finiteFibreSeparateComplexity
    refine iSup_le fun p => iSup_le fun hp => iSup_le fun v => iSup_le fun hv =>
      iSup_le fun q => iSup_le fun hq => ?_
    obtain ⟨offset,hoffset⟩ := separateFibreCondition_exists x e b p v q hp hv
    let y := euclideanAppend (euclideanOne (projectionScalar e x)) e
    let grid := realDyadicGrid y (b+dyadicGridShift 3)
    let j := decodeBits (rationalEuclideanVectorCode 3 grid)
    let k := decodeBits (rationalEuclideanVectorCode 2 q)
    have hj : dist ((euclideanPresentation 3).ι j) y < dyadicRadius b := by
      change dist ((euclideanPresentation 3).ι (decodeBits
        (rationalEuclideanVectorCode 3 grid))) y < dyadicRadius b
      rw [euclideanPresentation_rationalVectorCode_center]
      exact Metric.mem_ball.mp (realDyadicGrid_mem_ball y b)
    have hk : dist ((euclideanPresentation 2).ι k) x < dyadicRadius a := by
      change dist ((euclideanPresentation 2).ι (decodeBits
        (rationalEuclideanVectorCode 2 q))) x < dyadicRadius a
      rw [euclideanPresentation_rationalVectorCode_center]
      exact hq
    obtain ⟨i,hi,hcost⟩ := separateFibre_joint_output A x e b a j k hj hk
    let u := natBits (euclideanCanonicalIndex 2 i)
    let w := pairCode (pairCode (rationalEuclideanVectorCode 1 p)
      (rationalEuclideanVectorCode 2 v)) (rationalEuclideanVectorCode 2 q)
    have hjCode : natBits (euclideanCanonicalIndex 3 j) =
        rationalEuclideanVectorCode 3 grid := separateFibre_canonical_rational 3 grid
    have hkCode : natBits (euclideanCanonicalIndex 2 k) =
        rationalEuclideanVectorCode 2 q := separateFibre_canonical_rational 2 q
    rw [hjCode,hkCode] at hcost
    have hcostR :
        (oraclePrefixComplexityNat A u
          (pairCode (rationalEuclideanVectorCode 3 grid) (rationalEuclideanVectorCode 2 q)) : ℝ) ≤
            (fibreConditionalComplexityNat A x e b a : ℝ) := by
      exact_mod_cast hcost
    have hmap := hc offset u w b
    change (oraclePrefixComplexityNat A u w : ℝ) ≤
      (oraclePrefixComplexityNat A u (separateFibreCondition offset (w,b)) : ℝ)+
        2*Real.logb 2 ((b : ℝ)+1)+c at hmap
    change separateFibreCondition offset (w,b) =
      pairCode (rationalEuclideanVectorCode 3 grid) (rationalEuclideanVectorCode 2 q) at hoffset
    rw [hoffset] at hmap
    have hLogU : finiteConditionedLog b ≤ finiteFibreAllowance b := by
      unfold finiteFibreAllowance
      linarith
    have hcostE : (oraclePrefixComplexityNat A u w : ℝ) ≤ E := by
      dsimp only [E]
      nlinarith only [hmap,hcostR,hLog,hLogU,hConst]
    have hnat : oraclePrefixComplexityNat A u w ≤ B := by
      exact_mod_cast hcostE.trans hBE
    exact (iInf_le_of_le i (iInf_le_of_le hi le_rfl)).trans (by exact_mod_cast hnat)
  have hFinite : finiteFibreSeparateComplexity A x e b a ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top B) hBound
  have hNat : finiteFibreSeparateComplexityNat A x e b a ≤ B := by
    unfold finiteFibreSeparateComplexityNat
    apply ENat.natCast_le_natCast.mp
    rw [ENat.natCast_toNat hFinite]
    exact hBound
  have hReal : (finiteFibreSeparateComplexityNat A x e b a : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast hNat
  dsimp only [E] at hB
  dsimp only [C]
  nlinarith only [hReal,hB,hU]

/-- Fiedler--Stull, Lemma 11, at natural precision endpoints, with
independent finite condition balls and logarithmic error. -/
theorem finiteFibre_separate_yellow_teal_log (A : Set ℕ) (x : PlanePoint)
    (σ c : ℝ) (hσ : 0 < σ) (hc : 0 ≤ c) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (e : PlanePoint) (a b : ℕ), ‖e‖ = 1 → 1 ≤ a → a ≤ b →
        (∀ u : ℕ, u ≤ b-a →
          σ*(u : ℝ)-c*finiteFibreAllowance b ≤ finiteFibreConditionCost A e x u b) →
        ((∀ s : ℕ, a ≤ s → s ≤ b →
            σ*((s-a : ℕ) : ℝ)-c*finiteFibreAllowance b ≤ finiteFibreConditionCost A x x s a) →
          (finiteFibreSeparateComplexityNat A x e b a : ℝ) ≤
            finiteFibreConditionCost A x x b a-σ*((b-a : ℕ) : ℝ)+D*finiteFibreAllowance b) ∧
        ((∀ s : ℕ, a ≤ s → s ≤ b →
            finiteFibreConditionCost A x x b s ≤ σ*((b-s : ℕ) : ℝ)+c*finiteFibreAllowance b) →
          (finiteFibreSeparateComplexityNat A x e b a : ℝ) ≤ D*finiteFibreAllowance b) := by
  obtain ⟨D,hD,hColor⟩ := finiteFibre_yellow_teal_log A x σ c hσ hc
  obtain ⟨C,hC,hSeparate⟩ := finiteFibre_separate_le_joint A
  refine ⟨D+C,add_nonneg hD hC,?_⟩
  intro e a b he ha hab hDir
  have h := hColor e a b he ha hab hDir
  have hsep := hSeparate x e b a
  constructor
  · intro hYellow
    have hy := h.1 hYellow
    nlinarith only [hy,hsep]
  · intro hTeal
    have ht := h.2 hTeal
    nlinarith only [ht,hsep]

end

end Kolmogorov.PointToSet
