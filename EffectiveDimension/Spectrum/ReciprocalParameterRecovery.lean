/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.ReciprocalSlopeRecovery

/-!
# Line parameter recovery from a reciprocal continuation

An approximation to the incident point determines rational approximations
to the slope and intercept with logarithmic metadata. See Stull,
arXiv:2102.00134, Lemma 20(3).
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

/-- Two rational coordinates assembled as a planar parameter
vector. Stull (2022), Lemma 20(3), parameter coding. -/
def reciprocalRecoveryParameterVector (p : ℚ × ℚ) : Fin 2 → ℚ :=
  fun i => if i = 0 then p.1 else p.2

/-- Decode a two-dimensional rational condition into a slope
approximation and an intercept approximation, with three
fixed finite neighbor indices and a packed output precision.
Stull (2022), Lemma 20(3), rational reconstruction. -/
def reciprocalParameterRecoveryCode
    (lamQ aSmall : ℚ) (threshold K : ℕ)
    (z : ((BitString × BitString) × ℕ) × ℕ) : BitString :=
  let p : Fin 2 → ℚ :=
    rationalEuclideanVectorDecode 2 z.1.1.1
  let r : ℕ := (Nat.unpair z.1.2).1
  let S : ℕ := (Nat.unpair z.1.2).2
  let t : ℕ := r - S
  let e : ℕ := (Nat.unpair z.2).1
  let f : ℕ := (Nat.unpair (Nat.unpair z.2).2).1
  let g : ℕ := (Nat.unpair (Nat.unpair z.2).2).2
  let qA : ℚ :=
    reciprocalSlopeEstimate lamQ aSmall threshold (p 0) S t e
  let qB : ℚ := p 1 - qA * p 0
  rationalEuclideanVectorCode 2
    (reciprocalRecoveryParameterVector
      (reciprocalDyadicCorrection qA t 2 K f,
        reciprocalDyadicCorrection qB t 2 K g))

/-- The finite reciprocal parameter recovery program is
computable uniformly in both rational condition coordinates,
packed output precision and copy-start index, and bounded
neighbor code. Stull (2022), Lemma 20(3). -/
theorem reciprocalParameterRecoveryCode_computable
    (lamQ aSmall : ℚ) (threshold K : ℕ) :
    Computable (reciprocalParameterRecoveryCode
      lamQ aSmall threshold K) := by
  let T := ((BitString × BitString) × ℕ) × ℕ
  have houter : Computable (@Prod.fst ((BitString × BitString) × ℕ) ℕ) :=
    Computable.fst
  have hinner : Computable (fun z : T => z.1.1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst (BitString × BitString) ℕ)).comp houter
    exact h
  have hw : Computable (fun z : T => z.1.1.1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst BitString BitString)).comp hinner
    exact h
  have hn : Computable (fun z : T => z.1.2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd (BitString × BitString) ℕ)).comp houter
    exact h
  have ha : Computable (fun z : T => z.2) := Computable.snd
  have hp : Computable (fun z : T =>
      rationalEuclideanVectorDecode 2 z.1.1.1) := by
    have h := (rationalEuclideanVectorDecode_computable 2).comp hw
    exact h
  have hx : Computable (fun z : T =>
      rationalEuclideanVectorDecode 2 z.1.1.1 0) := by
    have h := Computable.fin_app.comp hp
      (Computable.const (0 : Fin 2))
    exact h
  have hy : Computable (fun z : T =>
      rationalEuclideanVectorDecode 2 z.1.1.1 1) := by
    have h := Computable.fin_app.comp hp
      (Computable.const (1 : Fin 2))
    exact h
  have hparams : Computable (fun z : T => Nat.unpair z.1.2) := by
    have h := Primrec.unpair.to_comp.comp hn
    exact h
  have hr : Computable (fun z : T => (Nat.unpair z.1.2).1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst ℕ ℕ)).comp hparams
    exact h
  have hS : Computable (fun z : T => (Nat.unpair z.1.2).2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd ℕ ℕ)).comp hparams
    exact h
  have ht : Computable (fun z : T =>
      (Nat.unpair z.1.2).1 - (Nat.unpair z.1.2).2) := by
    have h := Primrec.nat_sub.to_comp.comp hr hS
    exact h
  have hadvice : Computable (fun z : T => Nat.unpair z.2) := by
    have h := Primrec.unpair.to_comp.comp ha
    exact h
  have he : Computable (fun z : T =>
      (Nat.unpair z.2).1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst ℕ ℕ)).comp hadvice
    exact h
  have hsecond : Computable (fun z : T =>
      (Nat.unpair z.2).2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd ℕ ℕ)).comp hadvice
    exact h
  have hpair : Computable (fun z : T =>
      Nat.unpair (Nat.unpair z.2).2) := by
    have h := Primrec.unpair.to_comp.comp hsecond
    exact h
  have hf : Computable (fun z : T =>
      (Nat.unpair (Nat.unpair z.2).2).1) := by
    have h := (Computable.fst :
      Computable (@Prod.fst ℕ ℕ)).comp hpair
    exact h
  have hg : Computable (fun z : T =>
      (Nat.unpair (Nat.unpair z.2).2).2) := by
    have h := (Computable.snd :
      Computable (@Prod.snd ℕ ℕ)).comp hpair
    exact h
  have hSlope : Computable (fun z : T =>
      reciprocalSlopeEstimate lamQ aSmall threshold
        (rationalEuclideanVectorDecode 2 z.1.1.1 0)
        (Nat.unpair z.1.2).2
        ((Nat.unpair z.1.2).1 - (Nat.unpair z.1.2).2)
        (Nat.unpair z.2).1) := by
    have hargs := ((hx.pair hS).pair ht).pair he
    have h := (reciprocalSlopeEstimate_computable
      lamQ aSmall threshold).comp hargs
    exact h
  have hIntercept : Computable (fun z : T =>
      rationalEuclideanVectorDecode 2 z.1.1.1 1 -
        (reciprocalSlopeEstimate lamQ aSmall threshold
          (rationalEuclideanVectorDecode 2 z.1.1.1 0)
          (Nat.unpair z.1.2).2
          ((Nat.unpair z.1.2).1 - (Nat.unpair z.1.2).2)
          (Nat.unpair z.2).1) *
          rationalEuclideanVectorDecode 2 z.1.1.1 0) := by
    have h := computable₂_ratSub.comp hy
      (computable₂_ratMul.comp hSlope hx)
    exact h
  have hSlopeCorrect : Computable (fun z : T =>
      reciprocalDyadicCorrection
        (reciprocalSlopeEstimate lamQ aSmall threshold
          (rationalEuclideanVectorDecode 2 z.1.1.1 0)
          (Nat.unpair z.1.2).2
          ((Nat.unpair z.1.2).1 - (Nat.unpair z.1.2).2)
          (Nat.unpair z.2).1)
        ((Nat.unpair z.1.2).1 - (Nat.unpair z.1.2).2)
        2 K (Nat.unpair (Nat.unpair z.2).2).1) := by
    have h := (reciprocalDyadicCorrection_computable 2 K).comp
      ((hSlope.pair ht).pair hf)
    exact h
  have hInterceptCorrect : Computable (fun z : T =>
      reciprocalDyadicCorrection
        (rationalEuclideanVectorDecode 2 z.1.1.1 1 -
          (reciprocalSlopeEstimate lamQ aSmall threshold
            (rationalEuclideanVectorDecode 2 z.1.1.1 0)
            (Nat.unpair z.1.2).2
            ((Nat.unpair z.1.2).1 - (Nat.unpair z.1.2).2)
            (Nat.unpair z.2).1) *
            rationalEuclideanVectorDecode 2 z.1.1.1 0)
        ((Nat.unpair z.1.2).1 - (Nat.unpair z.1.2).2)
        2 K (Nat.unpair (Nat.unpair z.2).2).2) := by
    have h := (reciprocalDyadicCorrection_computable 2 K).comp
      ((hIntercept.pair ht).pair hg)
    exact h
  have hv : Computable (fun z : T =>
      reciprocalRecoveryParameterVector
        (reciprocalDyadicCorrection
          (reciprocalSlopeEstimate lamQ aSmall threshold
            (rationalEuclideanVectorDecode 2 z.1.1.1 0)
            (Nat.unpair z.1.2).2
            ((Nat.unpair z.1.2).1 - (Nat.unpair z.1.2).2)
            (Nat.unpair z.2).1)
          ((Nat.unpair z.1.2).1 - (Nat.unpair z.1.2).2)
          2 K (Nat.unpair (Nat.unpair z.2).2).1,
         reciprocalDyadicCorrection
          (rationalEuclideanVectorDecode 2 z.1.1.1 1 -
            (reciprocalSlopeEstimate lamQ aSmall threshold
              (rationalEuclideanVectorDecode 2 z.1.1.1 0)
              (Nat.unpair z.1.2).2
              ((Nat.unpair z.1.2).1 - (Nat.unpair z.1.2).2)
              (Nat.unpair z.2).1) *
              rationalEuclideanVectorDecode 2 z.1.1.1 0)
          ((Nat.unpair z.1.2).1 - (Nat.unpair z.1.2).2)
          2 K (Nat.unpair (Nat.unpair z.2).2).2)) := by
    apply computable_rational_coordinates
    intro j
    fin_cases j
    · simpa [reciprocalRecoveryParameterVector] using
        hSlopeCorrect
    · simpa [reciprocalRecoveryParameterVector] using
        hInterceptCorrect
  have h := (rationalEuclideanVectorCode_computable 2).comp hv
  exact h.of_eq (fun _ => rfl)

/-- Three finite bounded neighboring integers can be packed
into a single finite advice bound depending only on the line,
not the stage or precision. Stull (2022), Lemma 20(3). -/
theorem reciprocalRecovery_triple_advice_bound
    (K e f g : ℕ)
    (he : e < 7) (hf : f < 2 * K + 1) (hg : g < 2 * K + 1) :
    Nat.pair e (Nat.pair f g) <
      (max 7 (2 * K + 1) + 2) ^ 4 := by
  let M : ℕ := max 7 (2 * K + 1) + 2
  have heM : e + 1 ≤ M := by dsimp only [M]; omega
  have hfM : f + 1 ≤ M := by dsimp only [M]; omega
  have hgM : g + 1 ≤ M := by dsimp only [M]; omega
  have hpairFG : Nat.pair f g + 1 ≤ M ^ 2 := by
    have h := Nat.pair_lt_max_add_one_sq f g
    have hmax : max f g + 1 ≤ M := by omega
    have hp := Nat.pow_le_pow_left hmax 2
    omega
  have hM : M ≤ M ^ 2 := by
    have hpos : 1 ≤ M := by dsimp only [M]; omega
    nlinarith only [hpos]
  have hmaxFG : max e (Nat.pair f g) + 1 ≤ M ^ 2 := by
    omega
  have hp := Nat.pair_lt_max_add_one_sq e (Nat.pair f g)
  have hquad := Nat.pow_le_pow_left hmaxFG 2
  calc
    Nat.pair e (Nat.pair f g) <
        (max e (Nat.pair f g) + 1) ^ 2 := hp
    _ ≤ (M ^ 2) ^ 2 := hquad
    _ = M ^ 4 := by ring


/-- The ordinate of a rational condition and a coarse recovered
slope give a rational intercept within a fixed number of
output dyadic cells. Stull (2022), Lemma 20(3). -/
theorem reciprocalRecovery_intercept_bound
    (a b x qA pX pY : ℝ) (r t : ℕ) (B : ℝ)
    (hB : 0 ≤ B)
    (hx : 0 ≤ x ∧ x < 1)
    (ht : t ≤ r)
    (hnearX : dist pX x < dyadicRadius r)
    (hnearY : dist pY (a * x + b) < dyadicRadius r)
    (hSlope : |qA - a| ≤ B * dyadicRadius t) :
    |(pY - qA * pX) - b| ≤
      (|a| + 2 * B + 1) * dyadicRadius t := by
  have hxAbs : |x| ≤ 1 := by
    rw [abs_of_nonneg hx.1]
    exact hx.2.le
  have hradR : dyadicRadius r ≤ dyadicRadius t :=
    dyadicRadius_antitone ht
  have hradT : dyadicRadius t ≤ 1 := by
    simpa only [dyadicRadius, pow_zero] using
      dyadicRadius_antitone (Nat.zero_le t)
  have hqAbs : |qA| ≤ |a| + B := by
    have hh := abs_add_le a (qA - a)
    have hbound :
        |qA - a| ≤ B := hSlope.trans
      (mul_le_of_le_one_right hB hradT)
    have heq : a + (qA - a) = qA := by ring
    rw [heq] at hh
    linarith only [hh, hbound]
  have hxError :
      |x - pX| < dyadicRadius r := by
    simpa only [Real.dist_eq, abs_sub_comm] using hnearX
  have hyError :
      |a * x + b - pY| < dyadicRadius r := by
    simpa only [Real.dist_eq, abs_sub_comm] using hnearY
  have hprod :
      |qA| * |x - pX| ≤ (|a| + B) * dyadicRadius t := by
    have hfirst :=
      mul_le_mul_of_nonneg_left hxError.le (abs_nonneg qA)
    have hsecond :=
      mul_le_mul_of_nonneg_right hqAbs (dyadicRadius_pos r).le
    have hthird :=
      mul_le_mul_of_nonneg_left hradR
        (by positivity : 0 ≤ |a| + B)
    nlinarith only [hfirst, hsecond, hthird]
  have hInt :=
    slopeInsertion_intercept_error_unit
      a b x qA pX pY hxAbs
  have hSlope' : |a - qA| ≤ B * dyadicRadius t := by
    simpa only [abs_sub_comm] using hSlope
  have hresult :
      |b - (pY - qA * pX)| ≤
        (|a| + 2 * B + 1) * dyadicRadius t := by
    have hpos : 0 ≤ dyadicRadius t :=
      (dyadicRadius_pos t).le
    nlinarith only [hInt, hyError.le, hSlope',
      hprod, hradR, hpos]
  simpa only [abs_sub_comm] using hresult

/-- Independently correcting two rational parameter coordinates
at precision t+2 yields one rational planar point strictly inside
the output t-ball. Stull (2022), Lemma 20(3), finite offsets. -/
theorem reciprocalRecovery_plane_correction
    (a b : ℝ) (qA qB : ℚ) (t K : ℕ) (B : ℝ)
    (hB : 0 ≤ B) (hK : B * 4 + 2 ≤ (K : ℝ))
    (hA : |(qA : ℝ) - a| ≤ B * dyadicRadius t)
    (hBnear : |(qB : ℝ) - b| ≤ B * dyadicRadius t) :
    ∃ f g : ℕ, f < 2 * K + 1 ∧ g < 2 * K + 1 ∧
      dist
        (rationalEuclideanPoint
          (reciprocalRecoveryParameterVector
            (reciprocalDyadicCorrection qA t 2 K f,
              reciprocalDyadicCorrection qB t 2 K g)))
        (lineParameters a b) < dyadicRadius t := by
  obtain ⟨f, hf, hfnear⟩ :=
    reciprocalDyadicCorrection_exists a qA t 2 K B
      hB (by norm_num [pow_two] at hK ⊢; exact hK) hA
  obtain ⟨g, hg, hgnear⟩ :=
    reciprocalDyadicCorrection_exists b qB t 2 K B
      hB (by norm_num [pow_two] at hK ⊢; exact hK) hBnear
  let u : ℚ := reciprocalDyadicCorrection qA t 2 K f
  let v : ℚ := reciprocalDyadicCorrection qB t 2 K g
  have hrad : dyadicRadius (t + 2) = dyadicRadius t / 4 := by
    simp [dyadicRadius, pow_add]
    ring
  have hfAbs : |(u : ℝ) - a| < dyadicRadius (t + 2) := by
    simpa only [u, Real.dist_eq] using hfnear
  have hgAbs : |(v : ℝ) - b| < dyadicRadius (t + 2) := by
    simpa only [v, Real.dist_eq] using hgnear
  have hradPos : 0 < dyadicRadius (t + 2) :=
    dyadicRadius_pos _
  have hfSq : ((u : ℝ) - a) ^ 2 <
      (dyadicRadius (t + 2)) ^ 2 := by
    have hh :=
      (sq_lt_sq₀ (abs_nonneg _) hradPos.le).mpr hfAbs
    simpa only [sq_abs] using hh
  have hgSq : ((v : ℝ) - b) ^ 2 <
      (dyadicRadius (t + 2)) ^ 2 := by
    have hh :=
      (sq_lt_sq₀ (abs_nonneg _) hradPos.le).mpr hgAbs
    simpa only [sq_abs] using hh
  have hDistSq :
      dist
        (rationalEuclideanPoint
          (reciprocalRecoveryParameterVector (u, v)))
        (lineParameters a b) ^ 2 =
        ((u : ℝ) - a) ^ 2 + ((v : ℝ) - b) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [rationalEuclideanPoint_apply,
      reciprocalRecoveryParameterVector,
      lineParameters_zero, lineParameters_one,
      Real.dist_eq, sq_abs]
  have hradTPos : 0 < dyadicRadius t := dyadicRadius_pos t
  have hbound :
      dist (rationalEuclideanPoint
        (reciprocalRecoveryParameterVector (u, v)))
        (lineParameters a b) < dyadicRadius t := by
    rw [hrad] at hfSq hgSq
    have hdistNonneg :
        0 ≤ dist (rationalEuclideanPoint
          (reciprocalRecoveryParameterVector (u, v)))
          (lineParameters a b) := dist_nonneg
    nlinarith only [hDistSq, hfSq, hgSq,
      hdistNonneg, hradTPos]
  exact ⟨f, g, hf, hg, by simpa only [u, v] using hbound⟩


/-- With all reciprocal bits copied, an r-precision line point
determines the parameters at output precision r−S.
The reconstruction budget is uniform over the intercept.
Stull (2022), Lemma 20(3). -/
theorem reciprocalContinuation_parameter_recovery_uniform
    (a β lam : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (hlam : a * β = lam) (hDyadic : ∃ e : ℤ, ∃ k : ℕ,
      lam = (e : ℝ) * ((2 : ℝ)^k)⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (b : ℝ) (w : BitString) (H m r : ℕ),
        0 < H → m ≤ H → w.length = H - m →
        H - m ≤ r → r ≤ H →
        (conditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) ∅
          (lineParameters a b)
          (linePoint a b
            (reciprocalContinuationAbscissa β w H m))
          (r - (H - m)) r : ℝ) ≤
            C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨lamQ, hlamQ⟩ :=
    reciprocalRecovery_rational_multiplier lam hDyadic
  have hlamQ' : (lamQ : ℝ) = a * β := by
    rw [hlamQ, ← hlam]
  obtain ⟨aSmall, threshold, B, hB, hNear⟩ :=
    reciprocalSlopeEstimate_near a β hβ lamQ hlamQ'
  let Btotal : ℝ := |a| + 2 * B + 2
  have hBtotal : 0 ≤ Btotal := by
    dsimp only [Btotal]
    positivity
  have hBmon : B ≤ Btotal := by
    dsimp only [Btotal]
    linarith only [hB, abs_nonneg a]
  have hBinter : |a| + 2 * B + 1 ≤ Btotal := by
    dsimp only [Btotal]
    linarith
  let K : ℕ := Nat.ceil (Btotal * 4 + 2)
  have hK : Btotal * 4 + 2 ≤ (K : ℝ) :=
    Nat.le_ceil _
  let adviceBound : ℕ := (max 7 (2 * K + 1) + 2) ^ 4
  obtain ⟨cRec, hcRec, hRec⟩ :=
    conditionalPrecisionComplexityNat_le_of_reconstruction
      ∅ 2 2 (by decide) (by decide)
      (reciprocalParameterRecoveryCode lamQ aSmall threshold K)
      (reciprocalParameterRecoveryCode_computable
        lamQ aSmall threshold K)
      adviceBound
  let C : ℝ := 2 * cRec + 1
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro b w H m r _hH hm hw hr0 hr1
  let S : ℕ := H - m
  let t : ℕ := r - S
  let x : ℝ := reciprocalContinuationAbscissa β w H m
  let metadata : ℕ := Nat.pair r S
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hSr : S ≤ r := hr0
  have htr : t ≤ r := by dsimp only [t]; omega
  have hxBound : 0 ≤ x ∧ x < 1 := by
    simpa only [x] using
      reciprocalContinuationAbscissa_bounds
        β hβ m m H le_rfl hm w hw
  have hReconstruct :
      ∀ j : ℕ,
        dist ((euclideanPresentation 2).ι j)
          (linePoint a b x) < dyadicRadius r →
        ∃ index < adviceBound, ∃ q : Fin 2 → ℚ,
          reciprocalParameterRecoveryCode lamQ aSmall threshold K
            (((natBits (euclideanCanonicalIndex 2 j), []), metadata), index) =
              rationalEuclideanVectorCode 2 q ∧
          dist (rationalEuclideanPoint q) (lineParameters a b) <
            dyadicRadius t := by
    intro j hj
    let p : Fin 2 → ℚ :=
      (@Encodable.decode (Fin 2 → ℚ)
        (@Primcodable.toEncodable _ _) j).getD 0
    have hp :
        dist (rationalEuclideanPoint p)
          (linePoint a b x) < dyadicRadius r := by
      simpa only [p, euclideanPresentation_center_rationalVector]
        using hj
    have hpX :
        dist (p 0 : ℝ) x < dyadicRadius r := by
      have hh := euclidean_coordinate_dist_le
        (rationalEuclideanPoint p) (linePoint a b x) (0 : Fin 2)
      simpa only [rationalEuclideanPoint_apply, linePoint_zero] using
        hh.trans_lt hp
    have hpY :
        dist (p 1 : ℝ) (a * x + b) < dyadicRadius r := by
      have hh := euclidean_coordinate_dist_le
        (rationalEuclideanPoint p) (linePoint a b x) (1 : Fin 2)
      simpa only [rationalEuclideanPoint_apply, linePoint_one] using
        hh.trans_lt hp
    let J : ℤ := (Kolmogorov.bitsNum w : ℤ)
    have hscaled :
        |(p 0 : ℝ) * (2 : ℝ) ^ S -
          ((J : ℝ) + β)| < 2 * dyadicRadius t := by
      simpa only [S, t, J, x] using
        reciprocalRecovery_parameter_condition β hβ
          w H m r hm hw hr0 hr1 (p 0) hpX
    obtain ⟨e, he, hSlope⟩ :=
      hNear (p 0) S t J hscaled
    let qA : ℚ :=
      reciprocalSlopeEstimate lamQ aSmall threshold
        (p 0) S t e
    let qB : ℚ := p 1 - qA * p 0
    have hA :
        |(qA : ℝ) - a| ≤
          Btotal * dyadicRadius t := by
      have hh : |(qA : ℝ) - a| ≤ B * dyadicRadius t := by
        simpa only [qA] using hSlope
      have hmul :=
        mul_le_mul_of_nonneg_right hBmon
          (dyadicRadius_pos t).le
      exact hh.trans hmul
    have hIntercept :
        |(qB : ℝ) - b| ≤
          Btotal * dyadicRadius t := by
      have hh : |(qB : ℝ) - b| ≤
          (|a| + 2 * B + 1) * dyadicRadius t := by
        have hInter :=
          reciprocalRecovery_intercept_bound
            a b x (qA : ℝ) (p 0 : ℝ) (p 1 : ℝ)
            r t B hB hxBound htr hpX hpY
            (by simpa only [abs_sub_comm, qA] using hSlope)
        have hcast :
            (qB : ℝ) = (p 1 : ℝ) - (qA : ℝ) * (p 0 : ℝ) := by
          dsimp only [qB]
          push_cast
          ring
        rw [hcast]
        exact hInter
      have hmul :=
        mul_le_mul_of_nonneg_right hBinter
          (dyadicRadius_pos t).le
      exact hh.trans hmul
    obtain ⟨f, g, hf, hg, hCorrect⟩ :=
      reciprocalRecovery_plane_correction
        a b qA qB t K Btotal hBtotal hK hA hIntercept
    let q : Fin 2 → ℚ :=
      reciprocalRecoveryParameterVector
        (reciprocalDyadicCorrection qA t 2 K f,
          reciprocalDyadicCorrection qB t 2 K g)
    have hBound : Nat.pair e (Nat.pair f g) < adviceBound := by
      simpa only [adviceBound] using
        reciprocalRecovery_triple_advice_bound K e f g he hf hg
    refine ⟨Nat.pair e (Nat.pair f g), hBound, q, ?_, ?_⟩
    · have hword :
          natBits (euclideanCanonicalIndex 2 j) =
            rationalEuclideanVectorCode 2 p := by
        rfl
      simp only [reciprocalParameterRecoveryCode,
        metadata, Nat.unpair_pair, hword,
        rationalEuclideanVectorDecode_code, q, qA, qB, S, t]
    · simpa only [q, qA, qB] using hCorrect
  have hCost :=
    hRec (lineParameters a b) (linePoint a b x)
      ([] : BitString) metadata t r hReconstruct
  have hL : 0 ≤ L := by
    dsimp only [L]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr]
  have hPair :
      Real.logb 2 ((metadata : ℝ) + 2) ≤ 2 * L := by
    simpa only [metadata, L] using
      reciprocalRecovery_pair_log_bound r S hSr
  have hPairScaled :=
    mul_le_mul_of_nonneg_left hPair hcRec
  have hTwo : Real.logb 2 (2 : ℝ) = 1 :=
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
  have hRaw :
      (conditionalPrecisionComplexityNat 2 2
        (by decide) (by decide) ∅
        (lineParameters a b) (linePoint a b x)
        t r : ℝ) ≤
          cRec * Real.logb 2 ((metadata : ℝ) + 2) +
            2 * cRec := by
    simp only [List.length_nil, Nat.cast_zero, zero_add,
      hTwo, mul_one] at hCost
    linarith only [hCost]
  have hCoeff : 2 * cRec ≤ C := by
    dsimp only [C]
    linarith only [hcRec]
  have hCoeffScaled :=
    mul_le_mul_of_nonneg_right hCoeff hL
  change
    (conditionalPrecisionComplexityNat 2 2
      (by decide) (by decide) ∅
      (lineParameters a b) (linePoint a b x)
      t r : ℝ) ≤ C * L + C
  linarith only [hRaw, hPairScaled, hCoeffScaled, hCoeff]

/-- The full reciprocal continuation determines the parameters at precision
`r - S` with logarithmic metadata. Stull (2022), Lemma 20(3). -/
theorem reciprocalContinuation_parameter_recovery
    (a b β lam : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (hlam : a * β = lam) (hDyadic : ∃ e : ℤ, ∃ k : ℕ,
      lam = (e : ℝ) * ((2 : ℝ)^k)⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (w : BitString) (H m r : ℕ),
        0 < H → m ≤ H → w.length = H - m →
        H - m ≤ r → r ≤ H →
        (conditionalPrecisionComplexityNat 2 2
          (by decide) (by decide) ∅
          (lineParameters a b)
          (linePoint a b
            (reciprocalContinuationAbscissa β w H m))
          (r - (H - m)) r : ℝ) ≤
            C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C, hC, hBound⟩ :=
    reciprocalContinuation_parameter_recovery_uniform a β lam hβ hlam hDyadic
  exact ⟨C, hC, hBound b⟩

end Kolmogorov.PointToSet
