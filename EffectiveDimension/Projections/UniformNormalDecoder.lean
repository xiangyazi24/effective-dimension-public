/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.ConditionalOutputMap
import EffectiveDimension.Projections.UniformNormalRow
import EffectiveDimension.Projections.NormalCoarseTransfer
import EffectiveDimension.Projections.NormalNearbyCoarse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform rational normal recovery on planar fibres

The finite family of rational normal reconstructions implements
the signed normal argument of Lutz–Stull (2018), MFCS Lemma 9.
The finite mesh compensates for the constant in the annular
stability estimate; the self-delimiting precision and the finite
choice are charged uniformly before the normal direction and
advice are chosen.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability

noncomputable section

private abbrev NormalDecoderChoices :=
  Bool × Fin (nearbyAdviceBound 2) × (Fin 2 → Fin (2 ^ 12))

private def normalDecoderScale (n : ℕ) : ℚ :=
  (2 : ℚ) ^ ((Nat.unpair n).1 - (Nat.unpair n).2) / 32

private def normalDecoderInverseScale (n : ℕ) : ℚ :=
  32 * ((2 : ℚ) ^ ((Nat.unpair n).1 - (Nat.unpair n).2))⁻¹

@[simp] private theorem normalDecoderScale_pair (r k : ℕ) :
    normalDecoderScale (Nat.pair r k) =
      (2 : ℚ) ^ (r - k) / 32 := by
  simp [normalDecoderScale]

@[simp] private theorem normalDecoderInverseScale_pair (r k : ℕ) :
    normalDecoderInverseScale (Nat.pair r k) =
      32 * ((2 : ℚ) ^ (r - k))⁻¹ := by
  simp [normalDecoderInverseScale]

/-- The rational vector decoded by the normal code at paired
precision: nearby grid, bounded fine digits, and inverse scaling.
Lutz–Stull (2018), MFCS Lemma 9. -/
private def normalDecoderPairVector
    (a : NormalDecoderChoices) (r k : ℕ)
    (q₁ q₂ : Fin 2 → ℚ) : Fin 2 → ℚ :=
  let raw := rationalNormalFromCenters q₁ q₂ r a.1
  let scaled : Fin 2 → ℚ :=
    fun j => raw j * ((2 : ℚ) ^ (r - k) / 32)
  let near := rationalConditionalNearbyCode 2
    (rationalEuclideanVectorCode 2 scaled) 0 a.2.1.val
  fun j =>
    (rationalEuclideanVectorDecode 2 near j +
      ((a.2.2 j).val : ℚ) * ((2 : ℚ) ^ 12)⁻¹) *
      (32 * ((2 : ℚ) ^ (r - k))⁻¹)

private def normalDecoderCode
    (a : NormalDecoderChoices) (n : ℕ)
    (p q : BitString) : BitString :=
  let raw := rationalNormalFromCenters
    (rationalEuclideanVectorDecode 2 p)
    (rationalEuclideanVectorDecode 2 q)
    (Nat.unpair n).1 a.1
  let scaled : Fin 2 → ℚ :=
    fun j => raw j * normalDecoderScale n
  let near := rationalConditionalNearbyCode 2
    (rationalEuclideanVectorCode 2 scaled) 0 a.2.1.val
  rationalEuclideanVectorCode 2
    (fun j =>
      (rationalEuclideanVectorDecode 2 near j +
        ((a.2.2 j).val : ℚ) * ((2 : ℚ) ^ 12)⁻¹) *
        normalDecoderInverseScale n)

/-- At a paired precision, the normal code is the explicit rational
vector obtained from the nearby grid and its bounded fine digits.
Lutz–Stull (2018), MFCS Lemma 9. -/
private theorem normalDecoderCode_eq
    (a : NormalDecoderChoices) (r k : ℕ)
    (q₁ q₂ : Fin 2 → ℚ) :
    normalDecoderCode a (Nat.pair r k)
        (rationalEuclideanVectorCode 2 q₁)
        (rationalEuclideanVectorCode 2 q₂) =
      rationalEuclideanVectorCode 2
        (normalDecoderPairVector a r k q₁ q₂) := by
  unfold normalDecoderCode normalDecoderPairVector
  rw [normalDecoderScale_pair, normalDecoderInverseScale_pair]
  simp only [Nat.unpair_pair, rationalEuclideanVectorDecode_code]

/-- Positive rational powers of two are computable. -/
private theorem normalDecoderPow_computable :
    Computable (fun r : ℕ => (2 : ℚ) ^ r) := by
  have h := computable_nat_to_rat.comp comp_pow
  exact h.of_eq fun r => by
    simp only [Nat.cast_pow, Nat.cast_ofNat]

private theorem normalDecoderScale_computable :
    Computable normalDecoderScale := by
  have hpair := Primrec.unpair.to_comp
  have hfirst := (Computable.fst :
    Computable (fun p : ℕ × ℕ => p.1)).comp hpair
  have hsecond := (Computable.snd :
    Computable (fun p : ℕ × ℕ => p.2)).comp hpair
  have hsub := Computable₂.comp Primrec.nat_sub.to_comp
    hfirst hsecond
  have hpow := normalDecoderPow_computable.comp hsub
  have h := computable₂_ratMul.comp
    hpow (Computable.const ((32 : ℚ)⁻¹))
  exact h.of_eq (fun n => by
    simp only [normalDecoderScale, div_eq_mul_inv])

private theorem normalDecoderInverseScale_computable :
    Computable normalDecoderInverseScale := by
  have hpair := Primrec.unpair.to_comp
  have hfirst := (Computable.fst :
    Computable (fun p : ℕ × ℕ => p.1)).comp hpair
  have hsecond := (Computable.snd :
    Computable (fun p : ℕ × ℕ => p.2)).comp hpair
  have hsub := Computable₂.comp Primrec.nat_sub.to_comp
    hfirst hsecond
  have hpow := computable_rational_dyadic_unit.comp hsub
  have h := computable₂_ratMul.comp
    (Computable.const (32 : ℚ)) hpow
  exact h.of_eq (fun n => by
    simp only [normalDecoderInverseScale])

private theorem normalDecoderCode_computable
    (a : NormalDecoderChoices) :
    Computable (fun u : (ℕ × BitString) × BitString =>
      normalDecoderCode a u.1.1 u.1.2 u.2) := by
  let T := (ℕ × BitString) × BitString
  have hn : Computable (fun u : T => u.1.1) := by
    have h := (Computable.fst :
      Computable (fun u : ℕ × BitString => u.1)).comp
        (Computable.fst : Computable (fun u : T => u.1))
    exact h
  have hp : Computable (fun u : T => u.1.2) := by
    have h := (Computable.snd :
      Computable (fun u : ℕ × BitString => u.2)).comp
        (Computable.fst : Computable (fun u : T => u.1))
    exact h
  have hq : Computable (fun u : T => u.2) :=
    Computable.snd
  have hr : Computable (fun u : T =>
      (Nat.unpair u.1.1).1) := by
    have h := (Computable.fst :
      Computable (fun n : ℕ × ℕ => n.1)).comp
        (Primrec.unpair.to_comp.comp hn)
    exact h
  have hleft := (rationalEuclideanVectorDecode_computable 2).comp hp
  have hright := (rationalEuclideanVectorDecode_computable 2).comp hq
  have hnormal := rationalNormalFromCenters_computable.comp
    ((hleft.pair hright).pair
      (hr.pair (Computable.const a.1)))
  have hscale := normalDecoderScale_computable.comp hn
  have hscaled : Computable (fun u : T =>
      fun j : Fin 2 =>
        rationalNormalFromCenters
          (rationalEuclideanVectorDecode 2 u.1.2)
          (rationalEuclideanVectorDecode 2 u.2)
          (Nat.unpair u.1.1).1 a.1 j *
          normalDecoderScale u.1.1) := by
    apply computable_rational_coordinates
    intro j
    have heval := Computable.fin_app.comp hnormal
      (Computable.const j)
    exact computable₂_ratMul.comp heval hscale
  have hscaledCode :=
    (rationalEuclideanVectorCode_computable 2).comp hscaled
  have hnear := (rationalConditionalNearbyCode_computable 2).comp
    ((hscaledCode.pair (Computable.const (0 : ℕ))).pair
      (Computable.const a.2.1.val))
  have hnearVector :=
    (rationalEuclideanVectorDecode_computable 2).comp hnear
  have hfine : Computable (fun u : T => fun j : Fin 2 =>
      rationalEuclideanVectorDecode 2
        (rationalConditionalNearbyCode 2
          (rationalEuclideanVectorCode 2
            (fun i =>
              rationalNormalFromCenters
                (rationalEuclideanVectorDecode 2 u.1.2)
                (rationalEuclideanVectorDecode 2 u.2)
                (Nat.unpair u.1.1).1 a.1 i *
                normalDecoderScale u.1.1))
          0 a.2.1.val) j +
        ((a.2.2 j).val : ℚ) * ((2 : ℚ) ^ 12)⁻¹) := by
    apply computable_rational_coordinates
    intro j
    have hcoord := Computable.fin_app.comp hnearVector
      (Computable.const j)
    exact computable₂_ratAdd.comp hcoord
      (Computable.const _)
  have hinv := normalDecoderInverseScale_computable.comp hn
  have hback : Computable (fun u : T => fun j : Fin 2 =>
      (rationalEuclideanVectorDecode 2
        (rationalConditionalNearbyCode 2
          (rationalEuclideanVectorCode 2
            (fun i =>
              rationalNormalFromCenters
                (rationalEuclideanVectorDecode 2 u.1.2)
                (rationalEuclideanVectorDecode 2 u.2)
                (Nat.unpair u.1.1).1 a.1 i *
                normalDecoderScale u.1.1))
          0 a.2.1.val) j +
        ((a.2.2 j).val : ℚ) * ((2 : ℚ) ^ 12)⁻¹) *
        normalDecoderInverseScale u.1.1) := by
    apply computable_rational_coordinates
    intro j
    have hcoord := Computable.fin_app.comp hfine
      (Computable.const j)
    exact computable₂_ratMul.comp hcoord hinv
  have h := (rationalEuclideanVectorCode_computable 2).comp hback
  exact h.of_eq (fun u => by
    simp only [normalDecoderCode])

private theorem normalDecoder_dist_smul (c : ℝ)
    (x y : PlanePoint) :
    dist (c • x) (c • y) = |c| * dist x y := by
  rw [dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_eq_abs, dist_eq_norm]

private theorem normalDecoder_rationalPoint_smul
    (v : Fin 2 → ℚ) (c : ℚ) :
    rationalEuclideanPoint (fun j => v j * c) =
      (c : ℝ) • rationalEuclideanPoint v := by
  apply PiLp.ext
  intro j
  simp [rationalEuclideanPoint]
  ring

private theorem normalDecoder_canonical_center (i : ℕ) :
    rationalEuclideanPoint
        (rationalEuclideanVectorDecode 2
          (natBits (euclideanCanonicalIndex 2 i))) =
      (euclideanPresentation 2).ι i := by
  calc
    rationalEuclideanPoint
        (rationalEuclideanVectorDecode 2
          (natBits (euclideanCanonicalIndex 2 i))) =
        (euclideanPresentation 2).ι (euclideanCanonicalIndex 2 i) := by
          rw [euclideanPresentation_center_rationalVector]
          have hm : decodeBits (natBits (euclideanCanonicalIndex 2 i)) =
              euclideanCanonicalIndex 2 i := decodeBits_natBits _
          simp only [rationalEuclideanVectorDecode, hm]
          rfl
    _ = (euclideanPresentation 2).ι i :=
      euclideanCanonicalIndex_center 2 i

private theorem normalDecoder_scale_radius (b : ℕ) :
    ((2 : ℝ) ^ b / 32) * (16 * dyadicRadius b) =
      (1 : ℝ) / 2 := by
  have hrad : dyadicRadius b = (1 / (2 : ℝ)) ^ b := by
    simp [dyadicRadius]
  have hproduct :
      (2 : ℝ) ^ b * (1 / 2 : ℝ) ^ b = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hrad]
  calc
    ((2 : ℝ) ^ b / 32) * (16 * (1 / 2 : ℝ) ^ b) =
        ((2 : ℝ) ^ b * (1 / 2 : ℝ) ^ b) * (16 / 32) := by ring
    _ = (1 : ℝ) / 2 := by rw [hproduct]; norm_num

/-- The dyadic annulus gives the normal reconstruction error
at sixteen times the requested normal radius.
Lutz–Stull (2018), MFCS Lemma 9, signed normal recovery. -/
theorem planarNormalFromCenters_annular_radius
    (z w e : PlanePoint) (he : ‖e‖ = 1)
    (q₁ q₂ : Fin 2 → ℚ) (r k : ℕ)
    (hk : 1 ≤ k) (hkr : k + 3 ≤ r)
    (hprojection : projectionScalar e w = projectionScalar e z)
    (hlow : dyadicRadius k ≤ dist z w)
    (hhigh : dist z w < dyadicRadius (k - 1))
    (hq₁ : dist (rationalEuclideanPoint q₁) w ≤ dyadicRadius r)
    (hq₂ : dist (rationalEuclideanPoint q₂) z ≤ dyadicRadius r) :
    ∃ sign : Bool,
      dist (rationalEuclideanPoint
        (rationalNormalFromCenters q₁ q₂ r sign)) e ≤
          16 * dyadicRadius (r - k) := by
  obtain ⟨sign, hsign⟩ :=
    planarNormalFromCenters_annular z w e he q₁ q₂
      r k hk hkr hprojection hlow hhigh hq₁ hq₂
  refine ⟨sign, ?_⟩
  rw [dist_eq_norm]
  have hkr' : k ≤ r := by omega
  have hsplit : r = (k - 1) + (r - k) + 1 := by omega
  have hpow : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
  have hbpow : (2 : ℝ) ^ (r - k) ≠ 0 := by positivity
  have hrad : dyadicRadius (r - k) =
      (1 / (2 : ℝ)) ^ (r - k) := by
    simp [dyadicRadius]
  have hproduct :
      (2 : ℝ) ^ (r - k) * (1 / 2 : ℝ) ^ (r - k) = 1 := by
    rw [← mul_pow]
    norm_num
  have heq :
      32 * (2 : ℝ) ^ (k - 1) / (2 : ℝ) ^ r =
        16 * dyadicRadius (r - k) := by
    conv_lhs => rw [hsplit, pow_succ, pow_add]
    rw [hrad]
    field_simp [hpow, hbpow]
    calc
      32 = ((2 : ℝ) ^ (r - k) *
          (1 / 2 : ℝ) ^ (r - k)) * (2 * 16) := by
        rw [hproduct]
        norm_num
      _ = (2 : ℝ) ^ (r - k) * 2 * 16 *
          (1 / 2 : ℝ) ^ (r - k) := by ring
  exact hsign.trans_eq heq

private theorem normalDecoder_geometry
    (z w e : PlanePoint) (he : ‖e‖ = 1)
    (q₁ q₂ : Fin 2 → ℚ) (r k : ℕ)
    (hk : 1 ≤ k) (hkr : k + 3 ≤ r)
    (hprojection : projectionScalar e w = projectionScalar e z)
    (hlow : dyadicRadius k ≤ dist z w)
    (hhigh : dist z w < dyadicRadius (k - 1))
    (hq₁ : dist (rationalEuclideanPoint q₁) w ≤ dyadicRadius r)
    (hq₂ : dist (rationalEuclideanPoint q₂) z ≤ dyadicRadius r) :
    ∃ a : NormalDecoderChoices,
      dist ((euclideanPresentation 2).ι
        (decodeBits
          (normalDecoderCode a (Nat.pair r k)
            (rationalEuclideanVectorCode 2 q₁)
            (rationalEuclideanVectorCode 2 q₂)))) e <
        dyadicRadius (r - k) := by
  classical
  obtain ⟨sign, hsign⟩ :=
    planarNormalFromCenters_annular_radius
      z w e he q₁ q₂ r k hk hkr hprojection hlow hhigh hq₁ hq₂
  let b : ℕ := r - k
  let raw : Fin 2 → ℚ := rationalNormalFromCenters q₁ q₂ r sign
  let s : ℝ := (2 : ℝ) ^ b / 32
  let t : ℝ := 32 / (2 : ℝ) ^ b
  let scaledE : PlanePoint := s • e
  let scaled : Fin 2 → ℚ :=
    fun j => raw j * ((2 : ℚ) ^ b / 32)
  have hs : 0 < s := by dsimp [s]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hpoint :
      rationalEuclideanPoint scaled =
        s • rationalEuclideanPoint raw := by
    simpa only [scaled, s, Rat.cast_div,
      Rat.cast_pow, Rat.cast_ofNat] using
      normalDecoder_rationalPoint_smul raw
        ((2 : ℚ) ^ b / 32)
  have hscaleError :
      s * (16 * dyadicRadius b) = (1 : ℝ) / 2 := by
    dsimp only [s]
    exact normalDecoder_scale_radius b
  have hball :
      rationalEuclideanPoint scaled ∈
        Metric.ball scaledE (dyadicRadius 0) := by
    apply Metric.mem_ball.mpr
    rw [hpoint]
    change dist (s • rationalEuclideanPoint raw) (s • e) <
      dyadicRadius 0
    rw [normalDecoder_dist_smul, abs_of_pos hs]
    calc
      s * dist (rationalEuclideanPoint raw) e ≤
          s * (16 * dyadicRadius b) :=
        mul_le_mul_of_nonneg_left hsign hs.le
      _ = (1 : ℝ) / 2 := hscaleError
      _ < dyadicRadius 0 := by norm_num [dyadicRadius]
  obtain ⟨offset, hOffset, hNear⟩ :=
    rationalConditionalNearbyCode_exists scaledE scaled 0 hball
  obtain ⟨δ, hδ, hNumerators⟩ :=
    realDyadicGrid_precision_refinement scaledE 0 12
  let near : Fin (nearbyAdviceBound 2) := ⟨offset, hOffset⟩
  let digits : Fin 2 → Fin (2 ^ 12) :=
    fun j => ⟨(δ j).toNat, by
      have hNat : ((δ j).toNat : ℤ) = δ j :=
        Int.toNat_of_nonneg (hδ j).1
      have hBound : ((δ j).toNat : ℤ) < (2 : ℤ) ^ 12 := by
        rw [hNat]
        exact (hδ j).2
      exact_mod_cast hBound⟩
  let a : NormalDecoderChoices := (sign, near, digits)
  have hNearDecode :
      rationalEuclideanVectorDecode 2
        (rationalConditionalNearbyCode 2
          (rationalEuclideanVectorCode 2 scaled) 0 offset) =
        realDyadicGrid scaledE 0 := by
    rw [hNear]
    exact rationalEuclideanVectorDecode_code 2 _
  have hDigits (j : Fin 2) :
      ((digits j).val : ℚ) = (δ j : ℚ) := by
    have hNat : ((δ j).toNat : ℤ) = δ j :=
      Int.toNat_of_nonneg (hδ j).1
    exact_mod_cast hNat
  have hFine :
      (fun j : Fin 2 =>
        realDyadicGrid scaledE 0 j +
          ((digits j).val : ℚ) * ((2 : ℚ) ^ 12)⁻¹) =
        realDyadicGrid scaledE 12 := by
    funext j
    have hNumCast :
        (⌊scaledE j * (2 : ℝ) ^ 12⌋ : ℚ) =
          (⌊scaledE j * (2 : ℝ) ^ 0⌋ : ℚ) *
            (2 : ℚ) ^ 12 + (δ j : ℚ) := by
      have hNum := hNumerators j
      norm_num at hNum ⊢
      exact_mod_cast hNum
    simp only [realDyadicGrid, realDyadicFloor]
    rw [hDigits j]
    simp only [pow_zero, mul_one, div_one]
    rw [hNumCast]
    have hp : (2 : ℚ) ^ 12 ≠ 0 := by positivity
    field_simp [hp]
  let back : Fin 2 → ℚ :=
    fun j => realDyadicGrid scaledE 12 j *
      (32 * ((2 : ℚ) ^ b)⁻¹)
  have hNearDecode' := hNearDecode
  simp only [scaled, raw, b] at hNearDecode'
  have hVector :
      normalDecoderPairVector a r k q₁ q₂ = back := by
    funext j
    simp only [normalDecoderPairVector, a, near]
    rw [hNearDecode', congrFun hFine j]
  have hCode :
      normalDecoderCode a (Nat.pair r k)
        (rationalEuclideanVectorCode 2 q₁)
        (rationalEuclideanVectorCode 2 q₂) =
          rationalEuclideanVectorCode 2 back := by
    rw [normalDecoderCode_eq, hVector]
  have hBackPoint :
      rationalEuclideanPoint back =
        t • rationalEuclideanPoint
          (realDyadicGrid scaledE 12) := by
    have h := normalDecoder_rationalPoint_smul
      (realDyadicGrid scaledE 12)
      (32 * ((2 : ℚ) ^ b)⁻¹)
    have hc : (((32 * ((2 : ℚ) ^ b)⁻¹ : ℚ)) : ℝ) = t := by
      dsimp only [t]
      push_cast
      ring
    rw [← hc]
    exact h
  have hTarget : t • scaledE = e := by
    dsimp only [scaledE]
    rw [smul_smul]
    have hts : t * s = 1 := by
      dsimp [t, s]
      have hp : (2 : ℝ) ^ b ≠ 0 := by positivity
      field_simp [hp]
    rw [hts, one_smul]
  have hGrid :=
    realDyadicGrid_dist_le scaledE 12
  have hsqrt : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hsmall :
      t * (Real.sqrt 2 * dyadicRadius 12) <
        dyadicRadius b := by
    have hp : 0 < (2 : ℝ) ^ b := by positivity
    have hTwelve : dyadicRadius 12 = (1 : ℝ) / 4096 := by
      norm_num [dyadicRadius]
    have hRadius : dyadicRadius b = 1 / (2 : ℝ) ^ b := by
      simp [dyadicRadius]
    rw [hTwelve, hRadius]
    dsimp [t]
    apply (lt_div_iff₀ hp).mpr
    have hcancel :
        (32 / (2 : ℝ) ^ b) *
            (Real.sqrt 2 * (1 / 4096)) * (2 : ℝ) ^ b =
          Real.sqrt 2 / 128 := by
      field_simp
      ring
    rw [hcancel]
    linarith only [hsqrt]
  refine ⟨a, ?_⟩
  rw [hCode, euclideanPresentation_rationalVectorCode_center]
  calc
    dist (rationalEuclideanPoint back) e =
        t * dist
          (rationalEuclideanPoint (realDyadicGrid scaledE 12))
          scaledE := by
            rw [hBackPoint, ← hTarget,
              normalDecoder_dist_smul, abs_of_pos ht]
    _ ≤ t * (Real.sqrt 2 * dyadicRadius 12) :=
      mul_le_mul_of_nonneg_left hGrid ht.le
    _ < dyadicRadius (r - k) := by
      simpa only [b] using hsmall

private def normalDecoderCanonicalCode
    (a : NormalDecoderChoices) (n : ℕ)
    (p y : BitString) : BitString :=
  natBits (euclideanCanonicalIndex 2
    (decodeBits (normalDecoderCode a n p (decodeFirst y))))

private theorem normalDecoderCanonicalCode_computable
    (a : NormalDecoderChoices) :
    Computable (fun u : (ℕ × BitString) × BitString =>
      normalDecoderCanonicalCode a u.1.1 u.1.2 u.2) := by
  let T := (ℕ × BitString) × BitString
  have hfirst : Computable (fun u : T => u.1) :=
    Computable.fst
  have hsecond : Computable (fun u : T => u.2) :=
    Computable.snd
  have hargs : Computable (fun u : T =>
      (u.1, decodeFirst u.2)) :=
    hfirst.pair (decodeFirst_computable.comp hsecond)
  have hdecoder :=
    (normalDecoderCode_computable a).comp hargs
  have hdecoded := decodeBits_computable.comp hdecoder
  have hindexed := (euclideanCanonicalIndex_computable 2).comp hdecoded
  have hencoded := natBits_computable.comp hindexed
  exact hencoded.of_eq (fun u => by
    simp only [normalDecoderCanonicalCode, natBits])

private theorem normalDecoderCanonicalCode_finite_cost
    (B : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : NormalDecoderChoices) (n : ℕ)
        (p y : BitString),
        (oraclePrefixComplexityNat B
          (normalDecoderCanonicalCode a n p y) y : ℝ) ≤
        (oraclePrefixComplexityNat B p y : ℝ) +
          2 * Real.logb 2 ((n : ℝ) + 2) + C := by
  classical
  let cost : NormalDecoderChoices → ℝ := fun a =>
    Classical.choose
      (oracle_output_parameter_condition_map_le B
        (normalDecoderCanonicalCode a)
        (normalDecoderCanonicalCode_computable a))
  have hcost (a : NormalDecoderChoices) :
      0 ≤ cost a ∧
      ∀ (n : ℕ) (p y : BitString),
        (oraclePrefixComplexityNat B
          (normalDecoderCanonicalCode a n p y) y : ℝ) ≤
        (oraclePrefixComplexityNat B p y : ℝ) +
          2 * Real.logb 2 ((n : ℝ) + 2) + cost a :=
    Classical.choose_spec
      (oracle_output_parameter_condition_map_le B
        (normalDecoderCanonicalCode a)
        (normalDecoderCanonicalCode_computable a))
  let C : ℝ := ∑ a : NormalDecoderChoices, cost a
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact Finset.sum_nonneg (fun a _ => (hcost a).1)
  refine ⟨C, hC, ?_⟩
  intro a n p y
  have hmem : a ∈ (Finset.univ : Finset NormalDecoderChoices) :=
    Finset.mem_univ a
  have hCa : cost a ≤ C := by
    dsimp only [C]
    exact Finset.single_le_sum
      (fun b _ => (hcost b).1) hmem
  have hh := (hcost a).2 n p y
  linarith only [hh, hCa]

private theorem normalDecoder_pair_log_bound
    (r k : ℕ) (hkr : k ≤ r) :
    Real.logb 2 ((Nat.pair r k : ℝ) + 2) ≤
      2 * Real.logb 2 ((r : ℝ) + 2) := by
  have hpair := Nat.pair_lt_max_add_one_sq r k
  have hNat : Nat.pair r k + 2 ≤ (r + 2) ^ 2 := by
    rw [max_eq_left hkr] at hpair
    have hside : (r + 1) ^ 2 + 1 ≤ (r + 2) ^ 2 := by
      nlinarith
    omega
  have hReal :
      (Nat.pair r k : ℝ) + 2 ≤ ((r : ℝ) + 2) ^ 2 := by
    exact_mod_cast hNat
  have hlog :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity) hReal
  rw [Real.logb_pow] at hlog
  norm_num at hlog
  exact hlog

/-- A single coefficient bounds the conditional information needed
to recover any unit normal to an annular planar projection fibre,
uniformly in the direction, advice and competing point.
Lutz–Stull (2018), MFCS Lemma 9, normal decoding (P1);
Lutz–Lutz (2018), Theorem 3 and Appendix A. -/
theorem planar_normal_decoder_uniform
    (B : Set ℕ) (z : PlanePoint) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ e : PlanePoint, ‖e‖ = 1 →
        ∀ (σ : BitString) (r k : ℕ),
          1 ≤ k → k + 3 ≤ r →
          ∀ w : PlanePoint,
            projectionScalar e w = projectionScalar e z →
            dyadicRadius k ≤ dist z w →
            dist z w < dyadicRadius (k - 1) →
            (advisedConditionalPrecisionComplexityNat
              2 2 (by decide) (by decide)
              B e z (r - k) r σ : ℝ) ≤
              (advisedConditionalPrecisionComplexityNat
                2 2 (by decide) (by decide)
                B w z r r σ : ℝ) +
                D * Real.logb 2 ((r : ℝ) + 2) + D := by
  obtain ⟨C, hC, hCode⟩ :=
    normalDecoderCanonicalCode_finite_cost B
  let D : ℝ := C + 5
  have hD : 0 ≤ D := by dsimp [D]; linarith only [hC]
  refine ⟨D, hD, ?_⟩
  intro e he σ r k hk hkr w hprojection hlow hhigh
  have hkr' : k ≤ r := by omega
  have hLog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have harg : (1 : ℝ) ≤ (r : ℝ) + 2 := by linarith
    exact harg
  have hPair := normalDecoder_pair_log_bound r k hkr'
  let L : ℝ := 4 * Real.logb 2 ((r : ℝ) + 2) + C
  have hL : 0 ≤ L := by
    dsimp only [L]
    positivity
  let overhead : ℕ := ⌈L⌉₊
  have hLower : L ≤ (overhead : ℝ) := by
    dsimp only [overhead]
    exact Nat.le_ceil L
  have hUpper : (overhead : ℝ) < L + 1 := by
    dsimp only [overhead]
    exact Nat.ceil_lt_add_one hL
  have hEach (j : ℕ)
      (hj : dist ((euclideanPresentation 2).ι j) z <
        dyadicRadius r) :
      ∃ i : ℕ,
        dist ((euclideanPresentation 2).ι i) e <
          dyadicRadius (r - k) ∧
        oraclePrefixComplexityNat B
          (natBits (euclideanCanonicalIndex 2 i))
          (pairCode (natBits (euclideanCanonicalIndex 2 j)) σ) ≤
        advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide)
          B w z r r σ + overhead := by
    obtain ⟨p, hp, hcost⟩ :=
      advisedConditionalPrecisionComplexityNat_output_at_condition
        2 2 (by decide) (by decide)
        B w z r r σ j hj
    let pCode := natBits (euclideanCanonicalIndex 2 p)
    let qCode := natBits (euclideanCanonicalIndex 2 j)
    let q₁ : Fin 2 → ℚ := rationalEuclideanVectorDecode 2 pCode
    let q₂ : Fin 2 → ℚ := rationalEuclideanVectorDecode 2 qCode
    have hq₁ : dist (rationalEuclideanPoint q₁) w ≤
        dyadicRadius r := by
      dsimp only [q₁, pCode]
      rw [normalDecoder_canonical_center]
      exact hp.le
    have hq₂ : dist (rationalEuclideanPoint q₂) z ≤
        dyadicRadius r := by
      dsimp only [q₂, qCode]
      rw [normalDecoder_canonical_center]
      exact hj.le
    obtain ⟨a, ha⟩ :=
      normalDecoder_geometry z w e he q₁ q₂ r k
        hk hkr hprojection hlow hhigh hq₁ hq₂
    have hcodeEq :
        normalDecoderCode a (Nat.pair r k) pCode qCode =
          normalDecoderCode a (Nat.pair r k)
            (rationalEuclideanVectorCode 2 q₁)
            (rationalEuclideanVectorCode 2 q₂) := by
      simp only [normalDecoderCode,
        rationalEuclideanVectorDecode_code, q₁, q₂]
    let i : ℕ :=
      decodeBits (normalDecoderCode a (Nat.pair r k) pCode qCode)
    have hi : dist ((euclideanPresentation 2).ι i) e <
        dyadicRadius (r - k) := by
      simpa only [i, hcodeEq] using ha
    have hMapAt := hCode a (Nat.pair r k) pCode
      (pairCode qCode σ)
    have hMapped :
        (oraclePrefixComplexityNat B
          (natBits (euclideanCanonicalIndex 2 i))
          (pairCode qCode σ) : ℝ) ≤
        (oraclePrefixComplexityNat B pCode
          (pairCode qCode σ) : ℝ) + L := by
      simp only [normalDecoderCanonicalCode,
        decodeFirst_pairCode] at hMapAt
      dsimp only [L]
      linarith only [hMapAt, hPair]
    have hSource :
        (oraclePrefixComplexityNat B pCode
          (pairCode qCode σ) : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide)
          B w z r r σ : ℝ) := by
      exact_mod_cast hcost
    have hCostReal :
        (oraclePrefixComplexityNat B
          (natBits (euclideanCanonicalIndex 2 i))
          (pairCode qCode σ) : ℝ) ≤
        ((advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide)
          B w z r r σ + overhead : ℕ) : ℝ) := by
      push_cast
      linarith only [hMapped, hSource, hLower]
    have hCostNat :
        oraclePrefixComplexityNat B
          (natBits (euclideanCanonicalIndex 2 i))
          (pairCode qCode σ) ≤
        advisedConditionalPrecisionComplexityNat
          2 2 (by decide) (by decide)
          B w z r r σ + overhead := by
      exact_mod_cast hCostReal
    exact ⟨i, hi, hCostNat⟩
  have hNat :=
    advisedConditionalPrecisionComplexityNat_le_of_centers
      2 2 (by decide) (by decide)
      B e z (r - k) r σ
      (advisedConditionalPrecisionComplexityNat
        2 2 (by decide) (by decide)
        B w z r r σ + overhead)
      hEach
  have hReal :
      (advisedConditionalPrecisionComplexityNat
        2 2 (by decide) (by decide)
        B e z (r - k) r σ : ℝ) ≤
      (advisedConditionalPrecisionComplexityNat
        2 2 (by decide) (by decide)
        B w z r r σ : ℝ) + (overhead : ℝ) := by
    exact_mod_cast hNat
  have hCeiling :
      (overhead : ℝ) ≤
        4 * Real.logb 2 ((r : ℝ) + 2) + C + 1 := by
    dsimp only [L] at hUpper
    linarith only [hUpper]
  have hDominates :
      4 * Real.logb 2 ((r : ℝ) + 2) + C + 1 ≤
        D * Real.logb 2 ((r : ℝ) + 2) + D := by
    have hh : 0 ≤ (C + 1) *
        Real.logb 2 ((r : ℝ) + 2) :=
      mul_nonneg (by linarith only [hC]) hLog
    dsimp only [D]
    nlinarith only [hh]
  linarith only [hReal, hCeiling, hDominates]

/-- A uniform nearby-point comparison at the same coarse precision.
This is the coarse information comparison (P5) in
Lutz–Stull (2018), MFCS Lemma 9; Lutz–Lutz (2018),
Theorem 3, dyadic grid offsets. -/
def PlanarNearbyCoarseBound (B : Set ℕ) (z : PlanePoint) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧
    ∀ (σ : BitString) (k : ℕ) (w : PlanePoint),
      1 ≤ k →
      dist z w < dyadicRadius (k - 1) →
      (advisedPrecisionComplexityNat 2 B z k σ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 B w k σ : ℝ) +
          D * Real.logb 2 ((k : ℝ) + 2) + D

/-- Uniform normal decoding, coarse condition transfer,
two-scale symmetry and nearby coarse-point comparison imply
all four uniform conditional inequalities.
Lutz–Stull (2018), MFCS Lemma 9, (P1)–(P5);
Lutz–Stull (2020), Lemma 2.6(ii). -/
theorem planarNormalConditionalBoundsUniform_of_P5
    (B : Set ℕ) (z : PlanePoint)
    (hP5 : PlanarNearbyCoarseBound B z) :
    PlanarNormalConditionalBoundsUniform B z := by
  obtain ⟨D₁, hD₁, hDecode⟩ :=
    planar_normal_decoder_uniform B z
  obtain ⟨D₃, hD₃, hTransfer⟩ :=
    advisedConditionalPrecision_coarse_transfer B
  obtain ⟨D₄, hD₄, hSymmetry⟩ :=
    planar_normal_coarse_symmetry_uniform_annular B z
  obtain ⟨D₅, hD₅, hNear⟩ := hP5
  let D : ℝ := D₁ + D₃ + D₄ + D₅
  have hD : 0 ≤ D := by
    dsimp only [D]
    linarith only [hD₁, hD₃, hD₄, hD₅]
  have hFirst : D₁ ≤ D := by
    dsimp only [D]
    linarith only [hD₃, hD₄, hD₅]
  have hSecond : D₃ ≤ D := by
    dsimp only [D]
    linarith only [hD₁, hD₄, hD₅]
  have hThird : D₄ ≤ D := by
    dsimp only [D]
    linarith only [hD₁, hD₃, hD₅]
  have hFourth : D₅ ≤ D := by
    dsimp only [D]
    linarith only [hD₁, hD₃, hD₄]
  refine ⟨D, hD, ?_⟩
  intro e he σ r k hk hkr w hprojection hlow hhigh
  have hkr' : k ≤ r := by omega
  have hLog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg
      (by norm_num : (1 : ℝ) < 2)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have harg : (1 : ℝ) ≤ (r : ℝ) + 2 := by linarith
    exact harg
  have hLogMono :
      Real.logb 2 ((k : ℝ) + 2) ≤
        Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
    exact_mod_cast (Nat.add_le_add_right hkr' 2)
  have hDecodeAt :=
    hDecode e he σ r k hk hkr w hprojection hlow hhigh
  have hTransferAt :=
    hTransfer σ r k z w hk hkr' hhigh
  have hSymmetryAt :=
    hSymmetry e he σ r k hk hkr w hprojection hlow hhigh
  have hNearAt :=
    hNear σ k w hk hhigh
  have hLogNear :
      D₅ * Real.logb 2 ((k : ℝ) + 2) ≤
        D₅ * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left hLogMono hD₅
  have hScaledFirst :=
    mul_le_mul_of_nonneg_right hFirst hLog
  have hScaledSecond :=
    mul_le_mul_of_nonneg_right hSecond hLog
  have hScaledThird :=
    mul_le_mul_of_nonneg_right hThird hLog
  have hScaledFourth :=
    mul_le_mul_of_nonneg_right hFourth hLog
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hDecodeAt, hScaledFirst, hFirst]
  · linarith only [hTransferAt, hScaledSecond, hSecond]
  · linarith only [hSymmetryAt, hScaledThird, hThird]
  · linarith only [hNearAt, hLogNear,
      hScaledFourth, hFourth]

/-- The uniform normal-information row follows from the
uniform conditional comparisons when the nearby coarse-point
inequality is supplied.
Lutz–Stull (2018), MFCS Lemma 9, normal-information row. -/
theorem planar_normal_row_uniform_of_P5
    (B : Set ℕ) (z : PlanePoint)
    (hP5 : PlanarNearbyCoarseBound B z) :
    PlanarNormalInformationRowUniform B z :=
  planar_normal_row_uniform_of_conditional_bounds B z
    (planarNormalConditionalBoundsUniform_of_P5 B z hP5)

/-- The nearby coarse-point comparison holds at every planar point:
the special case r = k of `advisedPrecisionComplexity_nearby_coarse`.
Lutz–Stull (2018), MFCS Lemma 9, (P5). -/
theorem planarNearbyCoarseBound_holds
    (B : Set ℕ) (z : PlanePoint) :
    PlanarNearbyCoarseBound B z := by
  obtain ⟨D, hD, hNear⟩ := advisedPrecisionComplexity_nearby_coarse B z
  exact ⟨D, hD, fun σ k w _ hclose => hNear σ k k w le_rfl hclose⟩

/-- The uniform normal-information row: one constant chosen before
the unit direction. Lutz–Stull (2018), MFCS Lemma 9;
Stull, Theorem 13, Section 3.1. -/
theorem planar_normal_row_uniform
    (B : Set ℕ) (z : PlanePoint) :
    PlanarNormalInformationRowUniform B z :=
  planar_normal_row_uniform_of_P5 B z (planarNearbyCoarseBound_holds B z)

end

end Kolmogorov.PointToSet

