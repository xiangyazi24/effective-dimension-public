/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma29Ordinary
import EffectiveDimension.Projections.FiedlerStull2408Preliminaries
import EffectiveDimension.UniformOracle.CapOracleBase
import EffectiveDimension.Euclidean.ConditionPrecision
import EffectiveDimension.Euclidean.ConditionalOutputSensitivity

/-!
# Fiedler–Stull (arXiv:2408.00889v2), Lemma 29

Lemma 12, including its unit-displacement endpoint and upward-rounded
direction precision, is supplied by FiedlerStull2408Preliminaries.
Lemma 29 has an ordinary (not base-oracle-relative) joint projection
penalty. The strict chord domain uses the floor of the negative binary
logarithm of the separation. The unit-chord endpoint follows by scaling
all three points by one half and paying the precision shifts.
-/

namespace Kolmogorov.PointToSet

open scoped Computability RealInnerProductSpace BigOperators

noncomputable section

-- The contracted named equality binder is a logical premise used in
-- hChord below, not a dependency of the subsequent result type.
-- Retain its exact name and scope the syntactic unused-binder exception
-- to this declaration alone.
set_option linter.unusedVariables false in
/-- Fiedler–Stull (arXiv:2408.00889v2), Lemma 29, equation (24),
on the strict chord domain: the coarse information of the target
and the conditional information of the pin are bounded by the
competitor information and the ordinary joint projection penalty,
with one logarithmic constant for the fixed oracle and points. -/
theorem fiedlerStull2408_lemma29 (A : Set ℕ) (x y : PlanePoint) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (z : PlanePoint) (r : ℕ) (hyz : y ≠ z)
        (heq : dist x y = dist x z)
        (hsmall : dist y z < 1) (hr : dyadicRadius r ≤ dist y z),
        let t := pinnedChordDyadicPrecision y z hyz r hsmall hr
        let u := euclideanAppend
          (euclideanOne (projectionScalar (pinnedChordDirection y z) x))
          (pinnedChordDirection y z)
        (precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius t) : ℝ) +
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A x y (r-t) r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A z (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide)
          ∅ x u (r-t) (r-t) : ℝ) +
        c * Real.logb 2 ((r : ℝ)+2) + c := by
  obtain ⟨c, hc, hChord⟩ := pinnedLemma29_at_points_ordinary A x y
  obtain ⟨d, hd⟩ := fsl15r_conditional_le_advised_nil 2 2 (by decide) (by decide) A
  obtain ⟨e, he⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat 2 A
  refine ⟨c + (d : ℝ) + (e : ℝ), by positivity, ?_⟩
  intro z r hyz heq hsmall hr t u
  have h₁ := hChord z [] r hyz heq hsmall hr
  have h₂ :
      (precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius t) : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A y t [] : ℝ) := by
    exact_mod_cast precisionComplexityNat_le_advisedPrecisionComplexityNat_nil 2 A y t
  have h₃ :
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A x y (r-t) r : ℝ) ≤
        (advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A x y (r-t) r [] : ℝ) + d := by
    exact_mod_cast hd x y (r-t) r
  have h₄ :
      (advisedPrecisionComplexityNat 2 A z r [] : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A z (dyadicRadius r) : ℝ) + e := by
    exact_mod_cast he [] z r
  have hL := capLogScale_nonneg r
  have hD := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hL
  have hE := mul_nonneg (Nat.cast_nonneg (α := ℝ) e) hL
  dsimp only [t, u] at h₂ h₃ ⊢
  rw [add_mul, add_mul]
  linarith only [h₁, h₂, h₃, h₄, hD, hE]

private def chordDiagonal {d : ℕ} (a : Fin d → ℚ)
    (p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => (a j : ℝ) * p j)

private def chordDiagonalCode (d : ℕ) (a : Fin d → ℚ)
    (w : BitString) : BitString :=
  rationalEuclideanVectorCode d
    (fun j => a j * rationalEuclideanVectorDecode d w j)

private theorem chordDiagonalCode_computable (d : ℕ) (a : Fin d → ℚ) :
    Computable (chordDiagonalCode d a) := by
  have hv : Computable (fun w : BitString => fun j : Fin d =>
      a j * rationalEuclideanVectorDecode d w j) := by
    apply computable_rational_coordinates
    intro j
    have heval : Computable (fun w : BitString =>
        rationalEuclideanVectorDecode d w j) :=
      Computable.fin_app.comp (rationalEuclideanVectorDecode_computable d)
        (Computable.const j)
    exact computable₂_ratMul.comp (Computable.const (a j)) heval
  exact (rationalEuclideanVectorCode_computable d).comp hv

private theorem chordDiagonal_rational {d : ℕ} (a p : Fin d → ℚ) :
    rationalEuclideanPoint (fun j => a j * p j) =
      chordDiagonal a (rationalEuclideanPoint p) := by
  apply PiLp.ext
  intro j
  simp [chordDiagonal, rationalEuclideanPoint_apply, Rat.cast_mul]

private theorem chordDiagonal_const {d : ℕ} (a : ℚ)
    (p : EuclideanSpace ℝ (Fin d)) :
    chordDiagonal (fun _ : Fin d => a) p = (a : ℝ) • p := by
  apply PiLp.ext
  intro j
  rfl

private theorem chordDiagonal_dist_le {d : ℕ} (a : Fin d → ℚ)
    (L : ℝ) (hL : 0 ≤ L) (ha : ∀ j, |(a j : ℝ)| ≤ L)
    (p q : EuclideanSpace ℝ (Fin d)) :
    dist (chordDiagonal a p) (chordDiagonal a q) ≤ L * dist p q := by
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg hL dist_nonneg)).mp
  calc
    dist (chordDiagonal a p) (chordDiagonal a q) ^ 2 =
        ∑ j : Fin d, dist (chordDiagonal a p j) (chordDiagonal a q j) ^ 2 :=
      EuclideanSpace.dist_sq_eq _ _
    _ ≤ ∑ j : Fin d, (L * dist (p j) (q j)) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      apply (sq_le_sq₀ dist_nonneg (mul_nonneg hL dist_nonneg)).mpr
      simp only [chordDiagonal, PiLp.toLp_apply, Real.dist_eq, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right (ha j) (abs_nonneg _)
    _ = L ^ 2 * ∑ j : Fin d, dist (p j) (q j) ^ 2 := by
      simp only [mul_pow, Finset.mul_sum]
    _ = (L * dist p q) ^ 2 := by
      rw [mul_pow, EuclideanSpace.dist_sq_eq]

-- A single rational diagonal map transports output centers at any pair
-- of precisions for which the indicated ball inclusion holds.
private theorem chordDiagonal_precision (d : ℕ) (A : Set ℕ)
    (a : Fin d → ℚ) :
    ∃ c : ℕ, ∀ (x x' : EuclideanSpace ℝ (Fin d)) (r s : ℕ),
      (∀ p : EuclideanSpace ℝ (Fin d), dist p x' < dyadicRadius s →
        dist (chordDiagonal a p) x < dyadicRadius r) →
      precisionComplexityNat (euclideanPresentation d) A x (dyadicRadius r) ≤
        precisionComplexityNat (euclideanPresentation d) A x' (dyadicRadius s) + c := by
  obtain ⟨c, hc⟩ := euclideanPrecisionComplexity_canonical_attained A d
  obtain ⟨e, he⟩ := oracle_output_map_le A
    (chordDiagonalCode d a) (chordDiagonalCode_computable d a)
  refine ⟨c+e, ?_⟩
  intro x x' r s hball
  obtain ⟨i, hi, hcost⟩ := hc x' s
  let p : Fin d → ℚ :=
    (@Encodable.decode (Fin d → ℚ) (@Primcodable.toEncodable _ _) i).getD 0
  have hp : dist (rationalEuclideanPoint p) x' < dyadicRadius s := by
    rw [euclideanPresentation_center_rationalVector] at hi
    exact hi
  have hp' : dist (rationalEuclideanPoint (fun j => a j * p j)) x < dyadicRadius r := by
    rw [chordDiagonal_rational]
    exact hball _ hp
  have h₁ := euclideanPrecisionComplexity_le_rationalVectorCode A d x r _ hp'
  have h₂ := he (rationalEuclideanVectorCode d p) []
  simp only [chordDiagonalCode, rationalEuclideanVectorDecode_code] at h₂
  change oracleComplexity A (rationalEuclideanVectorCode d (fun j => a j * p j)) ≤
    oracleComplexity A (rationalEuclideanVectorCode d p) + e at h₂
  have h₃ : oracleComplexity A (rationalEuclideanVectorCode d p) ≤
      precisionComplexityNat (euclideanPresentation d) A x' (dyadicRadius s) + c :=
    hcost
  omega

-- Transport a conditional complexity by independent rational diagonal
-- maps on outputs and conditions. The latter map goes from the desired
-- condition ball to the source condition ball (the supremum direction).
private theorem chordDiagonal_conditional
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (a : Fin m → ℚ) (b : Fin n → ℚ) :
    ∃ c : ℕ,
      ∀ (x x' : EuclideanSpace ℝ (Fin m))
        (y y' : EuclideanSpace ℝ (Fin n)) (r s r' s' : ℕ),
        (∀ p : EuclideanSpace ℝ (Fin m), dist p x' < dyadicRadius r' →
          dist (chordDiagonal a p) x < dyadicRadius r) →
        (∀ q : EuclideanSpace ℝ (Fin n), dist q y < dyadicRadius s →
          dist (chordDiagonal b q) y' < dyadicRadius s') →
        conditionalPrecisionComplexityNat m n hm hn A x y r s ≤
          conditionalPrecisionComplexityNat m n hm hn A x' y' r' s' + c := by
  obtain ⟨d, hd⟩ := oracle_output_map_le A
    (chordDiagonalCode m a) (chordDiagonalCode_computable m a)
  obtain ⟨e, he⟩ := oracle_condition_map_le A
    (chordDiagonalCode n b) (chordDiagonalCode_computable n b)
  refine ⟨d+e, ?_⟩
  intro x x' y y' r s r' s' hout hin
  apply conditionalPrecisionComplexityNat_le_of_approximants
  intro j hj
  let q : Fin n → ℚ :=
    (@Encodable.decode (Fin n → ℚ) (@Primcodable.toEncodable _ _) j).getD 0
  let q' : Fin n → ℚ := fun k => b k * q k
  let j' := decodeBits (rationalEuclideanVectorCode n q')
  have hq : dist (rationalEuclideanPoint q) y < dyadicRadius s := by
    rw [euclideanPresentation_center_rationalVector] at hj
    exact hj
  have hj' : dist ((euclideanPresentation n).ι j') y' < dyadicRadius s' := by
    dsimp only [j']
    rw [euclideanPresentation_rationalVectorCode_center]
    change dist (rationalEuclideanPoint (fun k => b k * q k)) y' < dyadicRadius s'
    rw [chordDiagonal_rational]
    exact hin _ hq
  have hqcode : natBits (euclideanCanonicalIndex n j) =
      rationalEuclideanVectorCode n q := rfl
  have hj'code : natBits (euclideanCanonicalIndex n j') =
      rationalEuclideanVectorCode n q' := by
    dsimp only [j']
    rw [euclideanCanonicalIndex_rationalVectorCode]
    exact congrArg natBits (decodeBits_natBits _)
  have hfixed : fixedConditionPrecisionComplexityNat m A x' r'
      (rationalEuclideanVectorCode n q') ≤
      conditionalPrecisionComplexityNat m n hm hn A x' y' r' s' := by
    rw [← hj'code]
    unfold fixedConditionPrecisionComplexityNat conditionalPrecisionComplexityNat
    apply ENat.toNat_le_toNat ?_
      (conditionalPrecisionComplexity_finite m n hm hn A x' y' r' s')
    rw [conditionalPrecisionComplexity_eq_iSup_perCondition]
    exact le_iSup_of_le j' (le_iSup_of_le hj' le_rfl)
  obtain ⟨p, hp, hmin⟩ := fixedConditionPrecisionComplexityNat_attained
    m A x' r' (rationalEuclideanVectorCode n q')
  let v : Fin m → ℚ := fun k => a k * p k
  let i := decodeBits (rationalEuclideanVectorCode m v)
  have hi : dist ((euclideanPresentation m).ι i) x < dyadicRadius r := by
    dsimp only [i]
    rw [euclideanPresentation_rationalVectorCode_center]
    change dist (rationalEuclideanPoint (fun k => a k * p k)) x < dyadicRadius r
    rw [chordDiagonal_rational]
    exact hout _ hp
  have hicode : natBits (euclideanCanonicalIndex m i) =
      rationalEuclideanVectorCode m v := by
    dsimp only [i]
    rw [euclideanCanonicalIndex_rationalVectorCode]
    exact congrArg natBits (decodeBits_natBits _)
  have h₁ := hd (rationalEuclideanVectorCode m p) (rationalEuclideanVectorCode n q')
  simp only [chordDiagonalCode, rationalEuclideanVectorDecode_code] at h₁
  change oraclePrefixComplexityNat A (rationalEuclideanVectorCode m v)
      (rationalEuclideanVectorCode n q') ≤
    oraclePrefixComplexityNat A (rationalEuclideanVectorCode m p)
      (rationalEuclideanVectorCode n q') + d at h₁
  have h₂ := he (rationalEuclideanVectorCode m v) (rationalEuclideanVectorCode n q)
  simp only [chordDiagonalCode, rationalEuclideanVectorDecode_code] at h₂
  change oraclePrefixComplexityNat A (rationalEuclideanVectorCode m v)
      (rationalEuclideanVectorCode n q) ≤
    oraclePrefixComplexityNat A (rationalEuclideanVectorCode m v)
      (rationalEuclideanVectorCode n q') + e at h₂
  refine ⟨i, hi, ?_⟩
  change oraclePrefixComplexityNat A
    (natBits (euclideanCanonicalIndex m i)) (natBits (euclideanCanonicalIndex n j)) ≤ _
  rw [hicode, hqcode]
  calc
    _ ≤ oraclePrefixComplexityNat A (rationalEuclideanVectorCode m v)
        (rationalEuclideanVectorCode n q') + e := h₂
    _ ≤ oraclePrefixComplexityNat A (rationalEuclideanVectorCode m p)
        (rationalEuclideanVectorCode n q') + d + e := Nat.add_le_add_right h₁ e
    _ ≤ _ := by rw [← hmin]; omega

/-- Fiedler–Stull (arXiv:2408.00889v2), Lemma 29, equation (24),
at the unit-chord endpoint. The separation precision is zero,
so both precisions of the ordinary joint projection penalty are r.
The coefficient is uniform in the competitor and precision. -/
theorem fiedlerStull2408_lemma29_unit (A : Set ℕ) (x y : PlanePoint) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (z : PlanePoint) (r : ℕ),
      dist x y = dist x z → dist y z = 1 →
      let u := euclideanAppend
        (euclideanOne (projectionScalar (pinnedChordDirection y z) x))
        (pinnedChordDirection y z)
      (precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius 0) : ℝ) +
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x y r r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A z (dyadicRadius r) : ℝ) +
        (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide) ∅ x u r r : ℝ) +
        c * Real.logb 2 ((r : ℝ)+2) + c := by
  let xh : PlanePoint := (1/2 : ℝ) • x
  let yh : PlanePoint := (1/2 : ℝ) • y
  let b : Fin 3 → ℚ := fun j => if j = 0 then 2 else 1
  obtain ⟨c, hc, hChord⟩ := fiedlerStull2408_lemma29 A xh yh
  obtain ⟨d, hd⟩ := chordDiagonal_conditional 2 2 (by decide) (by decide) A
    (fun _ => 2) (fun _ => 1/2)
  obtain ⟨e, he⟩ := chordDiagonal_precision 2 A (fun _ => 1/2)
  obtain ⟨f, hf⟩ := chordDiagonal_conditional 2 3 (by decide) (by decide) ∅
    (fun _ => 1/2) b
  obtain ⟨S, hS, hOut⟩ := conditionalPrecisionComplexityNat_output_sensitivity
    2 2 (by decide) (by decide) A
  obtain ⟨I, hInc⟩ := conditionalPrecisionNat_condition_increment
    2 3 (by decide) (by decide) (∅ : Set ℕ)
  obtain ⟨P, hP⟩ := oracleNatComplexity_log_bound (∅ : Set ℕ)
  let Y : ℝ := precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius 0)
  let K : ℝ := 2*c + 2*S + |I| + |P| + d + e + f + Y + 12
  refine ⟨K, by dsimp [K,Y]; positivity, ?_⟩
  intro z r heq hunit u
  let zh : PlanePoint := (1/2 : ℝ) • z
  have hScaleDist (v : ℝ) (hv : 0 ≤ v) (p q : PlanePoint) :
      dist (v • p) (v • q) = v * dist p q := by
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hv]
  have hRadius (s : ℕ) : dyadicRadius (s+1) = dyadicRadius s / 2 := by
    simp only [dyadicRadius, pow_succ, div_eq_mul_inv]
  have hHalf (p : PlanePoint) :
      chordDiagonal (fun _ : Fin 2 => (1/2 : ℚ)) p = (1/2 : ℝ) • p := by
    rw [chordDiagonal_const]; norm_num
  have hDouble (p : PlanePoint) :
      chordDiagonal (fun _ : Fin 2 => (2 : ℚ)) p = (2 : ℝ) • p := by
    rw [chordDiagonal_const]; norm_num
  have hHalfBall (p w : PlanePoint) (s : ℕ) (hp : dist p w < dyadicRadius s) :
      dist (chordDiagonal (fun _ : Fin 2 => (1/2 : ℚ)) p) ((1/2 : ℝ) • w) <
        dyadicRadius (s+1) := by
    rw [hHalf, hScaleDist _ (by norm_num), hRadius]
    linarith only [hp]
  have hsep : dist yh zh = (1/2 : ℝ) := by
    dsimp only [yh, zh]
    rw [hScaleDist _ (by norm_num), hunit]
    ring
  have heq' : dist xh yh = dist xh zh := by
    dsimp only [xh,yh,zh]
    rw [hScaleDist _ (by norm_num), hScaleDist _ (by norm_num), heq]
  have hne : yh ≠ zh := by
    intro h
    rw [h, dist_self] at hsep
    norm_num at hsep
  have hsmall : dist yh zh < 1 := by rw [hsep]; norm_num
  have hsepRad : dist yh zh = dyadicRadius 1 := by
    rw [hsep]
    norm_num [dyadicRadius]
  have hr' : dyadicRadius (r+1) ≤ dist yh zh := by
    rw [hsepRad]
    exact dyadicRadius_antitone (by omega)
  have ht : pinnedChordDyadicPrecision yh zh hne (r+1) hsmall hr' = 1 := by
    have h := pinnedChordDyadicPrecision_log yh zh hne (r+1) hsmall hr'
    dsimp only at h
    rw [hsepRad, neg_logb_dyadicRadius] at h
    have hle : pinnedChordDyadicPrecision yh zh hne (r+1) hsmall hr' ≤ 1 := by
      exact_mod_cast h.1
    have hpos : 0 < pinnedChordDyadicPrecision yh zh hne (r+1) hsmall hr' := by
      by_contra! hn
      have hzero : pinnedChordDyadicPrecision yh zh hne (r+1) hsmall hr' = 0 := by omega
      rw [hzero] at h
      norm_num at h
    omega
  have hdir : pinnedChordDirection yh zh = pinnedChordDirection y z := by
    have hn : ‖y-z‖ = 1 := by simpa only [dist_eq_norm] using hunit
    have hn' : ‖yh-zh‖ = 1/2 := by simpa only [dist_eq_norm] using hsep
    have hs : yh-zh = (1/2 : ℝ) • (y-z) := by simp only [yh,zh,smul_sub]
    unfold pinnedChordDirection pinnedRadialDirection
    rw [hn, hn', hs, smul_smul]
    norm_num
  have hscalar : projectionScalar (pinnedChordDirection yh zh) xh =
      (1/2 : ℝ) * projectionScalar (pinnedChordDirection y z) x := by
    rw [hdir]
    change inner ℝ (pinnedChordDirection y z) ((1/2 : ℝ) • x) = _
    exact real_inner_smul_right _ _ _
  let uh := euclideanAppend
    (euclideanOne (projectionScalar (pinnedChordDirection yh zh) xh))
    (pinnedChordDirection yh zh)
  have hBack : chordDiagonal b uh = u := by
    apply PiLp.ext
    intro j
    change chordDiagonal b uh j = u j
    refine Fin.addCases (m := 1) (n := 2)
      (motive := fun k => chordDiagonal b uh k = u k) ?_ ?_ j
    · intro i
      change (b (Fin.castAdd 2 i) : ℝ) * uh (Fin.castAdd 2 i) =
        u (Fin.castAdd 2 i)
      have hi : Fin.castAdd 2 i = (0 : Fin 3) := by
        apply Fin.ext
        change i.val = 0
        omega
      have hb : (b (Fin.castAdd 2 i) : ℝ) = 2 := by
        rw [hi]
        norm_num [b]
      rw [hb]
      simp only [uh,u,euclideanAppend_castAdd,hscalar]
      change 2 * ((1/2 : ℝ) * projectionScalar (pinnedChordDirection y z) x) =
        projectionScalar (pinnedChordDirection y z) x
      ring
    · intro i
      change (b (Fin.natAdd 1 i) : ℝ) * uh (Fin.natAdd 1 i) =
        u (Fin.natAdd 1 i)
      have hi : Fin.natAdd 1 i ≠ (0 : Fin 3) := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      have hb : (b (Fin.natAdd 1 i) : ℝ) = 1 := by
        simp [b,hi]
      rw [hb, one_mul]
      simp only [uh,u,euclideanAppend_natAdd,hdir]
  have hxDouble : (2 : ℝ) • xh = x := by
    norm_num [xh,smul_smul]
  have hLeftNat := hd x xh y yh r r (r+1) (r+1) (by
    intro p hp
    rw [hDouble, ← hxDouble, hScaleDist _ (by norm_num)]
    rw [hRadius] at hp
    linarith only [hp]) (by
    intro q hq
    exact hHalfBall q y r hq)
  have hLeft :
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A x y r r : ℝ) ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A xh yh (r+1) (r+1) : ℝ) + d := by exact_mod_cast hLeftNat
  have hZNat := he zh z (r+1) r (by
    intro p hp
    exact hHalfBall p z r hp)
  have hZ :
      (precisionComplexityNat (euclideanPresentation 2) A zh (dyadicRadius (r+1)) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A z (dyadicRadius r) : ℝ) + e := by
    exact_mod_cast hZNat
  have hRightNat := hf xh x uh u r (r+1) r r (by
    intro p hp
    exact (hHalfBall p x r hp).trans_le (dyadicRadius_antitone (by omega))) (by
    intro q hq
    have h := chordDiagonal_dist_le b 2 (by norm_num)
      (fun j => by by_cases hj : j = 0 <;> norm_num [b,hj]) q uh
    rw [hBack] at h
    rw [hRadius] at hq
    linarith only [h,hq])
  have hRight :
      (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide) ∅ xh uh r (r+1) : ℝ) ≤
        (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide) ∅ x u r r : ℝ) + f := by
    exact_mod_cast hRightNat
  have hrt : r+1-1 = r := by omega
  have hrow := hChord zh (r+1) hne heq' hsmall hr'
  dsimp only at hrow
  simp only [ht,hrt,Nat.cast_add,Nat.cast_one] at hrow
  change (precisionComplexityNat (euclideanPresentation 2) A yh (dyadicRadius 1) : ℝ) +
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A xh yh r (r+1) : ℝ) ≤
    (precisionComplexityNat (euclideanPresentation 2) A zh (dyadicRadius (r+1)) : ℝ) +
      (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide) ∅ xh uh r r : ℝ) +
      c * Real.logb 2 ((r : ℝ)+1+2) + c at hrow
  have harg : (r : ℝ)+1+2 = (r : ℝ)+3 := by ring
  rw [harg] at hrow
  have hCoarse : 0 ≤ (precisionComplexityNat (euclideanPresentation 2) A yh
      (dyadicRadius 1) : ℝ) := Nat.cast_nonneg _
  have hFine := hOut xh yh r (r+1) 1
  norm_num at hFine
  have hFine' :
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A xh yh (r+1) (r+1) : ℝ) ≤
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A xh yh r (r+1) : ℝ) + 2 + S * Real.logb 2 ((r : ℝ)+3) + S := by
    simpa only [harg] using hFine
  let L := Real.logb 2 ((r : ℝ)+2)
  have hL : 0 ≤ L := capLogScale_nonneg r
  have hlog2 : Real.logb 2 2 = 1 := by
    unfold Real.logb
    exact div_self (ne_of_gt (Real.log_pos (by norm_num)))
  have hShift : Real.logb 2 ((r : ℝ)+3) ≤ L+1 := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (show 0 < (r : ℝ)+3 by positivity)
      (show (r : ℝ)+3 ≤ 2*((r : ℝ)+2) by linarith [Nat.cast_nonneg (α := ℝ) r])
    rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0)
      (show (r : ℝ)+2 ≠ 0 by positivity), hlog2] at h
    dsimp only [L]
    linarith only [h]
  -- The condition refinement is by exactly one bit of precision.
  -- Its header is bounded using the existing natural-number code estimate.
  have hp : Nat.pair r 1 + 1 ≤ (r+2)^2 := by
    exact (Nat.succ_le_of_lt (Nat.pair_lt_max_add_one_sq r 1)).trans
      (Nat.pow_le_pow_left (by omega) _)
  have hp' : (Nat.pair r 1 : ℝ)+1 ≤ ((r : ℝ)+2)^2 := by exact_mod_cast hp
  have hpl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (show 0 < (Nat.pair r 1 : ℝ)+1 by positivity) hp'
  rw [Real.logb_pow] at hpl
  norm_num at hpl
  have hPair : (oracleNatComplexity ∅ (Nat.pair r 1) : ℝ) ≤ 4*L+P := by
    dsimp only [L]
    linarith only [hpl,hP (Nat.pair r 1)]
  have hCondition := (hInc xh uh r r 1).2
  norm_num [hlog2] at hCondition
  have hCS := mul_le_mul_of_nonneg_left hShift hc
  have hSS := mul_le_mul_of_nonneg_left hShift hS
  have hCoeff : c+S+4 ≤ K := by
    dsimp only [K]
    linarith only [hc,hS,abs_nonneg I,abs_nonneg P,
      Nat.cast_nonneg (α := ℝ) d,Nat.cast_nonneg (α := ℝ) e,
      Nat.cast_nonneg (α := ℝ) f,show 0 ≤ Y from Nat.cast_nonneg _]
  have hConst : 2*c+2*S+7+d+e+f+I+P+Y ≤ K := by
    dsimp only [K]
    linarith only [le_abs_self I,le_abs_self P]
  have hMul := mul_le_mul_of_nonneg_right hCoeff hL
  change Y + _ ≤ _ + _ + K*L+K
  linarith only [hrow,hCoarse,hLeft,hZ,hRight,hFine',hCondition,
    hPair,hCS,hSS,hConst,hMul]

end

end Kolmogorov.PointToSet

