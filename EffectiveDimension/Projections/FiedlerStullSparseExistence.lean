/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullRegularFamilies
import EffectiveDimension.Projections.OptimalOracleProjectionAngle
import EffectiveDimension.Hamel.SparseBinaryCovers
import EffectiveDimension.Spectrum.SlopeRandomness
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sparse direction sets for regular projections

Fiedler--Stull, Universal Sets for Projections, Lemma 18 and
Theorem 24. Complementary binary masks split the unit interval.
A Kraft estimate for plane precision balls provides a direction
with bounded deficiency relative to the number of retained digits.
Sparse interval covers give lower box dimension zero.
-/

namespace Kolmogorov.PointToSet

open Classical
open MeasureTheory
open scoped ENNReal Computability Topology

noncomputable section

/-- The dyadic open-ball formulation of lower box dimension zero. -/
def HasLowerBoxDimensionZero (D : Set PlanePoint) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ∃ S : Finset PlanePoint,
    (S.card : ℝ) ≤ (2 : ℝ) ^ (ε * (n : ℝ)) ∧
    D ⊆ ⋃ x ∈ S, Metric.ball x ((2 : ℝ) ^ (-(n : ℤ)))

/-- Number of erased fractional digits strictly below precision r. -/
def fiedlerStullErasedCount (M : Set ℕ) (r : ℕ) : ℕ :=
  ((Finset.range r).filter (fun i => i ∈ M)).card

/-- Number of retained fractional digits strictly below precision r. -/
def fiedlerStullRetainedCount (M : Set ℕ) (r : ℕ) : ℕ :=
  r - fiedlerStullErasedCount M r

theorem fsErasedCount_le (M : Set ℕ) (r : ℕ) :
    fiedlerStullErasedCount M r ≤ r := by
  unfold fiedlerStullErasedCount
  simpa only [Finset.card_range] using
    (Finset.card_filter_le (Finset.range r) (fun i => i ∈ M))

private theorem fsBinarySummable (w : ℕ → Bool) :
    Summable (fun i : ℕ =>
      (if w i then (1 : ℝ) else 0) / 2 ^ (i + 1)) := by
  let d : ℕ → Fin 2 := fun i => if w i then 1 else 0
  have h :
      (fun i : ℕ => (if w i then (1 : ℝ) else 0) / 2 ^ (i + 1)) =
        Real.ofDigitsTerm d := by
    funext i
    cases hw : w i <;>
      simp [d, Real.ofDigitsTerm, hw, div_eq_mul_inv]
  rw [h]
  exact Real.summable_ofDigitsTerm

/-- Every real in the half-open unit interval is the sum of
its two complementary binary images. -/
theorem fiedlerStull_binaryImage_split (M : Set ℕ) (x : ℝ)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∃ t ∈ binaryImage Mᶜ, ∃ v ∈ binaryImage M, x = t + v := by
  let w : ℕ → Bool := signedBinaryBit x
  let w₁ : ℕ → Bool := fun i => if i ∈ Mᶜ then w i else false
  let w₂ : ℕ → Bool := fun i => if i ∈ M then w i else false
  refine ⟨binaryReal w₁,
    ⟨w, by
      apply congrArg binaryReal
      funext i
      by_cases h : i ∈ M <;> simp [w₁, h]⟩,
    binaryReal w₂,
    ⟨w, by
      apply congrArg binaryReal
      funext i
      by_cases h : i ∈ M <;> simp [w₂, h]⟩, ?_⟩
  calc
    x = binaryReal w := (binaryReal_signedBinaryBit x hx.1 hx.2).symm
    _ = binaryReal w₁ + binaryReal w₂ := by
      unfold binaryReal
      rw [← (fsBinarySummable w₁).tsum_add (fsBinarySummable w₂)]
      apply tsum_congr
      intro i
      by_cases hi : i ∈ M <;> simp [w₁, w₂, hi]

theorem fsAngle_norm (t : ℝ) :
    ‖stullProjectionAngle t‖ = 1 := by
  have hs : ‖stullProjectionAngle t‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [stullProjectionAngle, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith only [hs, norm_nonneg (stullProjectionAngle t)]

private theorem fsAngle_dist_sq (a b : ℝ) :
    dist (stullProjectionAngle a) (stullProjectionAngle b) ^ 2 =
      4 * (Real.sin ((a-b)/2)) ^ 2 := by
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
  have hc := Real.cos_two_mul ((a-b)/2)
  rw [show 2*((a-b)/2)=a-b by ring, Real.cos_sub] at hc
  simp [stullProjectionAngle, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith only [hc, Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b,
    Real.sin_sq_add_cos_sq ((a-b)/2)]

private theorem fsAngle_dist (a b : ℝ) :
    dist (stullProjectionAngle a) (stullProjectionAngle b) =
      2 * |Real.sin ((a-b)/2)| := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).1
  rw [fsAngle_dist_sq, mul_pow, sq_abs]
  norm_num

theorem fsAngle_forward (a b : ℝ) :
    dist (stullProjectionAngle a) (stullProjectionAngle b) ≤ dist a b := by
  rw [fsAngle_dist, Real.dist_eq]
  have hs : |Real.sin ((a-b)/2)| ≤ |(a-b)/2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))] at hs
  linarith only [hs]

private theorem fsAngle_inverse {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    dist a b ≤ Real.pi * dist (stullProjectionAngle a) (stullProjectionAngle b) := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hab : |(a-b)/2| ≤ Real.pi/2 := by
    apply abs_le.mpr
    exact ⟨by linarith [ha.1,hb.2], by linarith [hb.1,ha.2]⟩
  have hs := Real.mul_abs_le_abs_sin hab
  rw [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))] at hs
  have hmul := (div_le_iff₀ hp).1
    (show |a-b| / Real.pi ≤ |Real.sin ((a-b)/2)| from by
      convert hs using 1
      ring)
  rw [Real.dist_eq, fsAngle_dist]
  nlinarith only [hmul, mul_nonneg hp.le (abs_nonneg (Real.sin ((a-b)/2)))]

/-- Pullback of a direction ball along the complementary binary
splitting relation. No measurable-choice premise is needed. -/
def fiedlerStullSplitBall (M : Set ℕ) (q : PlanePoint) (r : ℕ) : Set ℝ :=
  {x | ∃ t ∈ binaryImage Mᶜ, ∃ v ∈ binaryImage M,
    x = t + v ∧ dist (stullProjectionAngle t) q < dyadicRadius r}

private theorem fsRadius_mul_count (M : Set ℕ) (r : ℕ) :
    (2 : ℝ) ^ fiedlerStullErasedCount M r * (17 * dyadicRadius r) =
      17 * dyadicRadius (fiedlerStullRetainedCount M r) := by
  let c := fiedlerStullErasedCount M r
  have hc : c ≤ r := fsErasedCount_le M r
  have hp : (2 : ℝ) ^ r = (2 : ℝ) ^ c * (2 : ℝ) ^ (r-c) := by
    rw [← pow_add, Nat.add_sub_of_le hc]
  change (2 : ℝ) ^ c * (17 * ((2 : ℝ)⁻¹ ^ r)) =
    17 * ((2 : ℝ)⁻¹ ^ (r-c))
  simp only [inv_pow]
  rw [hp]
  field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Uniform outer-measure bound for a ball pulled back through the
complementary splitting relation. -/
theorem fiedlerStull_splitBall_volume_le
    (M : Set ℕ) (q : PlanePoint) (r : ℕ) :
    (volume : Measure ℝ) (fiedlerStullSplitBall M q r) ≤
      17 * (2 : ℝ≥0∞)⁻¹ ^ fiedlerStullRetainedCount M r := by
  rcases Set.eq_empty_or_nonempty (fiedlerStullSplitBall M q r) with he | ⟨x₀,hx₀⟩
  · rw [he, measure_empty]
    exact bot_le
  obtain ⟨t₀,ht₀,v₀,_hv₀,_hx₀eq,ht₀q⟩ := hx₀
  have ht₀I := binaryImage_subset_Icc Mᶜ ht₀
  let ρ := dyadicRadius r
  obtain ⟨L,hL,W,hW,hcover,_hdiam⟩ := binaryImage_level_cover M r
  choose d hd using hW
  let V : Fin L → Set ℝ := fun j =>
    Set.Icc (d j+t₀-8*ρ) (d j+t₀+9*ρ)
  have hsub : fiedlerStullSplitBall M q r ⊆ ⋃ j, V j := by
    intro x hx
    obtain ⟨t,ht,v,hv,rfl,htq⟩ := hx
    have htI := binaryImage_subset_Icc Mᶜ ht
    have htri := dist_triangle (stullProjectionAngle t) q (stullProjectionAngle t₀)
    rw [dist_comm q (stullProjectionAngle t₀)] at htri
    have hdist : dist t t₀ ≤ 8*ρ := by
      calc
        _ ≤ Real.pi * dist (stullProjectionAngle t) (stullProjectionAngle t₀) :=
          fsAngle_inverse htI ht₀I
        _ ≤ 4 * dist (stullProjectionAngle t) (stullProjectionAngle t₀) :=
          mul_le_mul_of_nonneg_right Real.pi_lt_four.le dist_nonneg
        _ ≤ 8*ρ := by
          change dist (stullProjectionAngle t) q < ρ at htq
          change dist (stullProjectionAngle t₀) q < ρ at ht₀q
          linarith only [htri,htq,ht₀q]
    rw [Real.dist_eq] at hdist
    obtain ⟨htlo,hthi⟩ := abs_le.mp hdist
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hcover hv)
    rw [hd j] at hj
    change d j ≤ v ∧ v ≤ d j+ρ at hj
    apply Set.mem_iUnion.mpr
    refine ⟨j, ?_⟩
    change d j+t₀-8*ρ ≤ t+v ∧ t+v ≤ d j+t₀+9*ρ
    exact ⟨by linarith only [htlo,hj.1], by linarith only [hthi,hj.2]⟩
  have hV (j : Fin L) :
      (volume : Measure ℝ) (V j) = ENNReal.ofReal (17*ρ) := by
    change (volume : Measure ℝ) (Set.Icc (d j+t₀-8*ρ) (d j+t₀+9*ρ)) = _
    rw [Real.volume_Icc]
    congr 1
    ring
  have hL' : (L : ℝ) ≤ (2 : ℝ) ^ fiedlerStullErasedCount M r := by
    exact_mod_cast hL
  have hρ : 0 ≤ 17*ρ := mul_nonneg (by norm_num) (dyadicRadius_pos r).le
  calc
    (volume : Measure ℝ) (fiedlerStullSplitBall M q r) ≤
        (volume : Measure ℝ) (⋃ j, V j) := measure_mono hsub
    _ ≤ ∑' j, (volume : Measure ℝ) (V j) := measure_iUnion_le _
    _ = ENNReal.ofReal ((L : ℝ)*(17*ρ)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg L)]
      simp [hV, tsum_fintype, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ fiedlerStullErasedCount M r * (17*ρ)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hL' hρ)
    _ = 17 * (2 : ℝ≥0∞)⁻¹ ^ fiedlerStullRetainedCount M r := by
      change ENNReal.ofReal ((2 : ℝ) ^ fiedlerStullErasedCount M r *
        (17*dyadicRadius r)) = _
      rw [fsRadius_mul_count, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 17),
        dyadicRadius, ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num

/-- For an arbitrary erased mask, every oracle has a direction on
the masked arc whose precision complexity has absolute deficiency
at most five relative to the retained-digit count. -/
theorem exists_fiedlerStull_maskedDirection (M : Set ℕ) (A : Set ℕ) :
    ∃ t ∈ binaryImage Mᶜ, ∀ r : ℕ,
      fiedlerStullRetainedCount M r ≤
        precisionComplexityNat (euclideanPresentation 2) A
          (stullProjectionAngle t) (dyadicRadius r) + 5 := by
  let P := euclideanPresentation 2
  let k (i : ℕ) := oracleNatComplexity A i
  let U (i : ℕ) : Set ℝ :=
    if h : ∃ r : ℕ, k i + 5 ≤ fiedlerStullRetainedCount M r then
      fiedlerStullSplitBall M (P.ι i) (Nat.find h)
    else ∅
  let H : ℝ≥0∞ := 17 * (2 : ℝ≥0∞)⁻¹ ^ 5
  have hU (i : ℕ) :
      (volume : Measure ℝ) (U i) ≤ H * (2 : ℝ≥0∞)⁻¹ ^ k i := by
    dsimp only [U]
    split_ifs with hi
    · have hs := Nat.find_spec hi
      have hp : (2 : ℝ≥0∞)⁻¹ ^ fiedlerStullRetainedCount M (Nat.find hi) ≤
          (2 : ℝ≥0∞)⁻¹ ^ (k i+5) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
      calc
        _ ≤ 17 * (2 : ℝ≥0∞)⁻¹ ^ fiedlerStullRetainedCount M (Nat.find hi) :=
          fiedlerStull_splitBall_volume_le M _ _
        _ ≤ 17 * (2 : ℝ≥0∞)⁻¹ ^ (k i+5) := by gcongr
        _ = H * (2 : ℝ≥0∞)⁻¹ ^ k i := by
          dsimp only [H]
          rw [pow_add]
          ac_rfl
    · simp
  have hmeasure : (volume : Measure ℝ) (⋃ i, U i) ≤ H := by
    calc
      _ ≤ ∑' i, (volume : Measure ℝ) (U i) := measure_iUnion_le _
      _ ≤ ∑' i, H * (2 : ℝ≥0∞)⁻¹ ^ k i := ENNReal.tsum_le_tsum hU
      _ = H * ∑' i, (2 : ℝ≥0∞)⁻¹ ^ k i := ENNReal.tsum_mul_left
      _ ≤ H * 1 := by
        gcongr
        exact oracle_kraft A
      _ = H := mul_one _
  have hproper : ¬ Set.Ico (0 : ℝ) 1 ⊆ ⋃ i, U i := by
    intro hsub
    have hmono := (measure_mono (μ := (volume : Measure ℝ)) hsub).trans hmeasure
    rw [Real.volume_Ico] at hmono
    have hbad : (1 : ℝ≥0∞) ≤ H := by simpa using hmono
    dsimp only [H] at hbad
    have hlt : (17 : ℝ≥0∞) * 2⁻¹ ^ 5 < 1 := by
      have h2 : (2 : ℝ≥0∞)⁻¹ ^ 5 = ((32 : ℝ≥0∞))⁻¹ := by
        rw [← ENNReal.inv_pow]; norm_num
      rw [h2, ← div_eq_mul_inv]
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    exact absurd hbad (not_le.mpr hlt)
  obtain ⟨x,hx,havoid⟩ := Set.not_subset.mp hproper
  obtain ⟨t,ht,v,hv,hxsum⟩ := fiedlerStull_binaryImage_split M x hx
  refine ⟨t,ht,?_⟩
  intro r
  obtain ⟨i,hi,hki⟩ := staticPointDimensions_attained P A
    (stullProjectionAngle t) (dyadicRadius r) (dyadicRadius_pos r)
  have hcost : precisionComplexityNat P A (stullProjectionAngle t)
      (dyadicRadius r) = k i := by
    unfold precisionComplexityNat
    rw [hki, ENat.toNat_natCast]
  change fiedlerStullRetainedCount M r ≤
    precisionComplexityNat P A (stullProjectionAngle t) (dyadicRadius r)+5
  rw [hcost]
  by_contra! hbad
  have hr : k i+5 ≤ fiedlerStullRetainedCount M r := hbad.le
  have hex : ∃ s : ℕ, k i+5 ≤ fiedlerStullRetainedCount M s := ⟨r,hr⟩
  have hmin : Nat.find hex ≤ r := Nat.find_le hr
  have hmem : x ∈ U i := by
    dsimp only [U]
    split_ifs
    · exact ⟨t,ht,v,hv,hxsum,by
        rw [dist_comm]
        exact hi.trans_le (dyadicRadius_antitone hmin)⟩
  exact havoid (Set.mem_iUnion.mpr ⟨i,hmem⟩)

/-- The erased mask of Lemma 18, in zero-based fractional-bit indices. -/
def fiedlerStullZeroBlockMask : Set ℕ :=
  {i | ∃ n : ℕ, fiedlerStullSparsePrecision n ≤ i ∧
    i < fiedlerStullSparseEnd n}

/-- Directions in the short arc whose fractional parameter bits
are supported outside the erased blocks. -/
def fiedlerStullZeroBlockDirections : Set PlanePoint :=
  stullProjectionAngle '' binaryImage fiedlerStullZeroBlockMaskᶜ

theorem fsPrecision_ge (n : ℕ) :
    n+2 ≤ fiedlerStullSparsePrecision n := by
  induction n with
  | zero => norm_num [fiedlerStullSparsePrecision]
  | succ n ih =>
    have h : fiedlerStullSparsePrecision n < fiedlerStullSparsePrecision (n+1) :=
      fiedlerStullSparsePrecision_strictMono (Nat.lt_succ_self n)
    omega

private theorem fsEnd_mono : Monotone fiedlerStullSparseEnd := by
  intro n m h
  unfold fiedlerStullSparseEnd
  exact Nat.mul_le_mul (Nat.succ_le_succ h)
    (fiedlerStullSparsePrecision_strictMono.monotone h)

private theorem fsPrecision_le_end (n : ℕ) :
    fiedlerStullSparsePrecision n ≤ fiedlerStullSparseEnd n := by
  unfold fiedlerStullSparseEnd
  simpa only [one_mul] using
    Nat.mul_le_mul_right (fiedlerStullSparsePrecision n)
      (show 1 ≤ n+1 by omega)

theorem fsSquare_le_pow (m : ℕ) (hm : 4 ≤ m) :
    m^2 ≤ 2^m := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  subst m
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 4+(k+1) = (4+k)+1 by omega, pow_succ]
    have hs : ((4+k)+1)^2 ≤ 2*(4+k)^2 := by nlinarith
    exact hs.trans (by omega)

private theorem fsEnd_le_pow (n : ℕ) :
    fiedlerStullSparseEnd n ≤ 2^fiedlerStullSparsePrecision n := by
  cases n with
  | zero => norm_num [fiedlerStullSparseEnd, fiedlerStullSparsePrecision]
  | succ n =>
    apply (fiedlerStullSparseEnd_le_square (n+1)).trans
    apply fsSquare_le_pow
    have h := fiedlerStullSparsePrecision_strictMono.monotone
      (show 1 ≤ n+1 by omega)
    have h₁ : fiedlerStullSparsePrecision 1 = 16 := by
      norm_num [fiedlerStullSparsePrecision]
    omega

private theorem fsErased_before_first (u : ℕ)
    (hu : u ≤ fiedlerStullSparsePrecision 0) :
    fiedlerStullErasedCount fiedlerStullZeroBlockMask u = 0 := by
  unfold fiedlerStullErasedCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hir,him⟩ := Finset.mem_filter.mp hi
  have hiu := Finset.mem_range.mp hir
  obtain ⟨k,hk,_⟩ := him
  have h := fiedlerStullSparsePrecision_strictMono.monotone
    (Nat.zero_le k)
  omega

theorem fsErased_before_next (n u : ℕ)
    (hu : u ≤ fiedlerStullSparsePrecision (n+1)) :
    fiedlerStullErasedCount fiedlerStullZeroBlockMask u ≤
      fiedlerStullSparseEnd n := by
  unfold fiedlerStullErasedCount
  have hsub : (Finset.range u).filter
      (fun i => i ∈ fiedlerStullZeroBlockMask) ⊆
      Finset.range (fiedlerStullSparseEnd n) := by
    intro i hi
    obtain ⟨hir,him⟩ := Finset.mem_filter.mp hi
    have hiu := Finset.mem_range.mp hir
    obtain ⟨k,hka,hkb⟩ := him
    have hkn : k ≤ n := by
      by_contra! h
      have hle := fiedlerStullSparsePrecision_strictMono.monotone
        (show n+1 ≤ k by omega)
      omega
    exact Finset.mem_range.mpr (hkb.trans_le (fsEnd_mono hkn))
  simpa only [Finset.card_range] using Finset.card_le_card hsub

theorem fsAllowance_one (r : ℕ) : 1 ≤ finiteFibreAllowance r := by
  have h := finiteConditionedLog_one_le r
  unfold finiteFibreAllowance
  linarith

theorem fsErased_before_log (n u : ℕ)
    (hu : u ≤ fiedlerStullSparsePrecision n) :
    (fiedlerStullErasedCount fiedlerStullZeroBlockMask u : ℝ) ≤
      finiteFibreAllowance (fiedlerStullSparsePrecision n) := by
  cases n with
  | zero =>
    rw [fsErased_before_first u hu, Nat.cast_zero]
    exact (by norm_num : (0 : ℝ) ≤ 1).trans (fsAllowance_one _)
  | succ n =>
    have hnat := (fsErased_before_next n u hu).trans (fsEnd_le_pow n)
    have hcast : (fiedlerStullErasedCount fiedlerStullZeroBlockMask u : ℝ) ≤
        (2 : ℝ)^fiedlerStullSparsePrecision n := by exact_mod_cast hnat
    have heq : Real.logb 2 (fiedlerStullSparsePrecision (n+1) : ℝ) =
        (2 : ℝ)^fiedlerStullSparsePrecision n := by
      change Real.logb 2 ((2^(2^fiedlerStullSparsePrecision n) : ℕ) : ℝ) = _
      push_cast
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
        mul_one]
      norm_num
    have hlog := Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (show 0 < (fiedlerStullSparsePrecision (n+1) : ℝ) by
        have h := fsPrecision_ge (n+1)
        exact_mod_cast (show 0 < fiedlerStullSparsePrecision (n+1) by omega))
      (show (fiedlerStullSparsePrecision (n+1) : ℝ) ≤
        (fiedlerStullSparsePrecision (n+1) : ℝ)+2 by linarith)
    rw [heq] at hlog
    unfold finiteFibreAllowance finiteConditionedLog
    linarith only [hcast,hlog]

/-- All directions in the sparse family lie on the unit circle. -/
theorem fiedlerStullZeroBlockDirections_unit :
    ∀ e ∈ fiedlerStullZeroBlockDirections, ‖e‖ = 1 := by
  rintro _ ⟨t,_ht,rfl⟩
  exact fsAngle_norm t

/-- The erased-block family realizes the all-oracle sparse
direction profile of Lemma 18. -/
theorem fiedlerStullZeroBlockDirections_profile :
    FiedlerStullProfileFamily fiedlerStullZeroBlockDirections 1
      fiedlerStullSparsePrecision fiedlerStullSparseEnd := by
  intro A
  obtain ⟨t,ht,hK⟩ := exists_fiedlerStull_maskedDirection
    fiedlerStullZeroBlockMask A
  let e := stullProjectionAngle t
  refine ⟨e, ⟨t,ht,rfl⟩, fsAngle_norm t, 6, by norm_num, ?_⟩
  have hlower (u : ℕ) :
      (u : ℝ) - (fiedlerStullErasedCount fiedlerStullZeroBlockMask u : ℝ) - 5 ≤
        finiteFibrePointCost A e u := by
    have h := hK u
    have hc := fsErasedCount_le fiedlerStullZeroBlockMask u
    have hcast :
        ((u - fiedlerStullErasedCount fiedlerStullZeroBlockMask u : ℕ) : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius u) : ℝ)+5 := by
      exact_mod_cast h
    rw [Nat.cast_sub hc] at hcast
    change _ ≤ (precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius u) : ℝ)
    linarith only [hcast]
  intro n
  constructor
  · intro u hu
    have hcount := fsErased_before_log n u hu
    have hone := fsAllowance_one (fiedlerStullSparsePrecision n)
    linarith only [hlower u,hcount,hone]
  · intro u _hbu hua
    have hcount : (fiedlerStullErasedCount fiedlerStullZeroBlockMask u : ℝ) ≤
        (fiedlerStullSparseEnd n : ℝ) := by
      exact_mod_cast fsErased_before_next n u hua
    have hone := fsAllowance_one u
    linarith only [hlower u,hcount,hone]

private theorem fsRetained_end_le (n : ℕ) :
    ((Finset.range (fiedlerStullSparseEnd n)).filter
      (fun i => i ∈ fiedlerStullZeroBlockMaskᶜ)).card ≤
        fiedlerStullSparsePrecision n := by
  have hsub : (Finset.range (fiedlerStullSparseEnd n)).filter
      (fun i => i ∈ fiedlerStullZeroBlockMaskᶜ) ⊆
      Finset.range (fiedlerStullSparsePrecision n) := by
    intro i hi
    obtain ⟨hir,him⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_range.mpr
    by_contra! h
    exact him ⟨n,h,Finset.mem_range.mp hir⟩
  simpa only [Finset.card_range] using Finset.card_le_card hsub

/-- The sparse direction family has arbitrarily fine dyadic
open-ball covers at every positive exponent. -/
theorem fiedlerStullZeroBlockDirections_lowerBox :
    HasLowerBoxDimensionZero fiedlerStullZeroBlockDirections := by
  intro ε hε N
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  let n := max N m
  let a := fiedlerStullSparsePrecision n
  let b := fiedlerStullSparseEnd n
  let r := b-1
  have ha : n+2 ≤ a := fsPrecision_ge n
  have hab : a ≤ b := fsPrecision_le_end n
  have hb : b = n*a+a := by
    change (n+1)*a = n*a+a
    ring
  have hr : n ≤ r := by omega
  have hNr : N ≤ r := (le_max_left N m).trans hr
  have hn : (1 : ℝ) ≤ ε*(n : ℝ) := by
    have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N m
    have hh := (div_lt_iff₀ hε).mp (hm.trans_le hmn)
    linarith only [hh]
  have hnr : n*a ≤ r := by omega
  have hnrR : (n : ℝ)*(a : ℝ) ≤ (r : ℝ) := by exact_mod_cast hnr
  have hexp : (a : ℝ) ≤ ε*(r : ℝ) := by
    calc
      _ = 1*(a : ℝ) := by ring
      _ ≤ (ε*(n : ℝ))*(a : ℝ) :=
        mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg a)
      _ = ε*((n : ℝ)*(a : ℝ)) := by ring
      _ ≤ ε*(r : ℝ) := mul_le_mul_of_nonneg_left hnrR hε.le
  obtain ⟨L,hL,W,hW,hcover,_hdiam⟩ :=
    binaryImage_level_cover fiedlerStullZeroBlockMaskᶜ b
  choose d hd using hW
  let S : Finset PlanePoint :=
    Finset.univ.image (fun j : Fin L => stullProjectionAngle (d j))
  have hcard : S.card ≤ L := by
    calc
      S.card ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_image_le
      _ = L := by simp
  have hbound : S.card ≤ 2^a := by
    apply hcard.trans (hL.trans ?_)
    have h := fsRetained_end_le n
    change ((Finset.range b).filter
      (fun i => i ∈ fiedlerStullZeroBlockMaskᶜ)).card ≤ a at h
    exact Nat.pow_le_pow_right (by norm_num) (by convert h)
  have hboundR : (S.card : ℝ) ≤ (2 : ℝ)^a := by exact_mod_cast hbound
  have hpow : (2 : ℝ)^a ≤ (2 : ℝ)^(ε*(r : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  refine ⟨r,hNr,S,hboundR.trans hpow,?_⟩
  have hbr : b = r+1 := by omega
  have hrad : dyadicRadius b < dyadicRadius r := by
    rw [hbr]
    change ((2 : ℝ)⁻¹)^(r+1) < ((2 : ℝ)⁻¹)^r
    rw [pow_succ]
    have hp : 0 < ((2 : ℝ)⁻¹)^r := by positivity
    calc
      _ < ((2 : ℝ)⁻¹)^r*1 :=
        mul_lt_mul_of_pos_left (by norm_num) hp
      _ = _ := mul_one _
  have hzpow : (2 : ℝ)^(-(r : ℤ)) = dyadicRadius r := by
    simp [dyadicRadius, zpow_neg, inv_pow]
  rw [hzpow]
  rintro e ⟨t,ht,rfl⟩
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hcover ht)
  rw [hd j] at hj
  have hdist : dist t (d j) ≤ dyadicRadius b := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj.1)]
    change t-d j ≤ (2 : ℝ)⁻¹ ^ b
    linarith only [hj.2]
  apply Set.mem_iUnion.mpr
  refine ⟨stullProjectionAngle (d j), Set.mem_iUnion.mpr ⟨?_,?_⟩⟩
  · exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  · exact Metric.mem_ball.mpr ((fsAngle_forward t (d j)).trans_lt
      (hdist.trans_lt hrad))

/-- Lemma 18: a fixed lower-box-zero family realizes the required
sparse precision profile for every oracle. -/
theorem exists_fiedlerStull_zeroBlockDirections :
    ∃ D : Set PlanePoint, HasLowerBoxDimensionZero D ∧
      (∀ e ∈ D, ‖e‖ = 1) ∧
      FiedlerStullProfileFamily D 1
        fiedlerStullSparsePrecision fiedlerStullSparseEnd := by
  exact ⟨fiedlerStullZeroBlockDirections,
    fiedlerStullZeroBlockDirections_lowerBox,
    fiedlerStullZeroBlockDirections_unit,
    fiedlerStullZeroBlockDirections_profile⟩

/-- Theorem 24: a lower-box-zero family of unit directions is
universal for AD-regular planar sets. -/
theorem fiedlerStullTheoremTwentyFour :
    ∃ D : Set PlanePoint, HasLowerBoxDimensionZero D ∧
      (∀ e ∈ D, ‖e‖ = 1) ∧
      ∀ (E : Set PlanePoint) (α C : ℝ), IsADRegular E α C →
        ∃ e ∈ D, dimH (projectionImage e E) = min (dimH E) 1 := by
  obtain ⟨D,hbox,hunit,hprofile⟩ := exists_fiedlerStull_zeroBlockDirections
  refine ⟨D,hbox,hunit,?_⟩
  intro E α C hE
  obtain ⟨e,he,_heunit,hproj⟩ :=
    fiedlerStullTheoremTwentyFour_of_profile D hprofile E α C hE
  exact ⟨e,he,hproj⟩

end

end Kolmogorov.PointToSet
