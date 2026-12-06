/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformNormalDecoder
import EffectiveDimension.UniformOracle.CapOracleBase
import EffectiveDimension.Euclidean.ConditionalOutputSensitivity
import EffectiveDimension.Projections.LutzStullLemmaA2
import EffectiveDimension.Projections.NormalNearbyCoarse

/-!
# Fiedler–Stull, Lemma 15, repaired form with approximate projections

Fiedler–Stull, *Universal sets for projections* (arXiv 2411.16001v2),
Lemma 15, cited from Lutz–Stull: if `p_e x = p_e w` up to precision `b`
then `K^A_b(w) ≥ K^A_b(x) + K^A_{b−a,b}(e | x) + O(log b)` with
`a = −log |x − w|`.  The fine source term `K^A_b(x)` makes the print false
(`fiedlerStull_lemma15_printed_false`).

`fiedlerStull_lemma15_approximateProjection` proves the repaired statement with the
coarse term `K^A_k(x)`, under the printed approximate hypothesis
`|p_e w − p_e x| < 2^{-b}` (the paper leaves "up to precision" undefined),
with `k = ⌈a⌉` the integer separation scale and `1 ≤ k ≤ b` (the range in
which the paper uses the lemma, inside Lemma 14).  The constant depends on
`A` and `x` only.

Proof: move `w` onto the fibre line `{p_e = p_e x}` keeping its distance
to `x` (`fsl15r_straighten`); the moved point `w'` is within
`2·2^{-b}` of `w`, so `K_{b−2}(w') ≤ K_b(w)`.  The exact-fibre row
`planar_normal_row_uniform` at precision `b − 2` gives the bound up to a
two-step precision shift of the conditional term, paid by output
sensitivity.  When `b < k + 5` the conditional term is `O(log b)` and the
nearby-coarse comparison bounds `K_k(x)` by `K_b(w)`.
-/

namespace Kolmogorov.PointToSet

/-- Conditional precision complexity is at most the advised one with
empty advice, up to a constant. -/
theorem fsl15r_conditional_le_advised_nil (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℕ, ∀ (y : EuclideanSpace ℝ (Fin m)) (p : EuclideanSpace ℝ (Fin n)) (t r : ℕ),
      conditionalPrecisionComplexityNat m n hm hn A y p t r ≤
        advisedConditionalPrecisionComplexityNat m n hm hn A y p t r [] + c := by
  obtain ⟨c, hc⟩ := oracle_condition_map_le A (fun w : BitString => pairCode w [])
    (pairCode_computable.comp (Computable.id.pair (Computable.const [])))
  refine ⟨c, fun y p t r => ?_⟩
  have h : conditionalPrecisionComplexity m n hm hn A y p t r ≤
      advisedConditionalPrecisionComplexity m n hm hn A y p t r [] + (c : ENat) := by
    unfold conditionalPrecisionComplexity advisedConditionalPrecisionComplexity
    refine iSup₂_le fun j hj => ?_
    refine le_trans ?_ (add_le_add (le_iSup₂_of_le j hj le_rfl) le_rfl)
    rw [ENat.iInf_add]
    refine le_iInf fun i => ?_
    rw [ENat.iInf_add]
    refine le_iInf fun hi => ?_
    refine iInf₂_le_of_le i hi ?_
    have := hc (natBits (euclideanCanonicalIndex m i)) (natBits (euclideanCanonicalIndex n j))
    simp only [oracleConditionalIndexComplexity]
    exact_mod_cast this
  unfold conditionalPrecisionComplexityNat advisedConditionalPrecisionComplexityNat
  have hfin := advisedConditionalPrecisionComplexity_finite m n hm hn A y p t r []
  have := ENat.toNat_le_toNat h (by simpa using hfin)
  rwa [ENat.toNat_add hfin (ENat.natCast_ne_top c), ENat.toNat_natCast] at this

/-- Ball inclusion transfers precision complexity. -/
theorem fsl15r_precision_le_of_ball {d : ℕ} (A : Set ℕ) (y z : EuclideanSpace ℝ (Fin d))
    (s t : ℕ) (h : ∀ q : EuclideanSpace ℝ (Fin d), dist q z < dyadicRadius s →
      dist q y < dyadicRadius t) :
    precisionComplexityNat (euclideanPresentation d) A y (dyadicRadius t) ≤
      precisionComplexityNat (euclideanPresentation d) A z (dyadicRadius s) := by
  obtain ⟨i, hi, hmin⟩ := staticPointDimensions_attained (euclideanPresentation d) A z
    (dyadicRadius s) (dyadicRadius_pos s)
  have hcenter : precisionComplexity (euclideanPresentation d) A y (dyadicRadius t) ≤
      (oracleNatComplexity A i : ENat) := by
    unfold precisionComplexity
    exact iInf_le_of_le i (iInf_le_of_le (h _ hi) le_rfl)
  have h1 : precisionComplexityNat (euclideanPresentation d) A y (dyadicRadius t) ≤
      oracleNatComplexity A i := by
    unfold precisionComplexityNat
    exact (ENat.toNat_le_toNat hcenter (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)
  have h2 : precisionComplexityNat (euclideanPresentation d) A z (dyadicRadius s) =
      oracleNatComplexity A i := by
    simp [precisionComplexityNat, hmin]
  omega

/-- A coarser condition can only raise conditional precision complexity. -/
theorem fsl15r_conditional_condition_mono (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (t s s' : ℕ) (hs : s' ≤ s) :
    conditionalPrecisionComplexityNat m n hm hn A x y t s ≤
      conditionalPrecisionComplexityNat m n hm hn A x y t s' := by
  unfold conditionalPrecisionComplexityNat
  refine ENat.toNat_le_toNat ?_ (conditionalPrecisionComplexity_finite m n hm hn A x y t s')
  unfold conditionalPrecisionComplexity
  refine iSup₂_le fun j hj => le_iSup₂_of_le j (lt_of_lt_of_le hj ?_) le_rfl
  unfold dyadicRadius
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hs

/-- The rational corner `(±1/2, ±1/2)` selected by a sign pattern. -/
def fsl15rCorner (b : Fin 2 → Bool) : Fin 2 → ℚ := fun j => if b j then 1 / 2 else -1 / 2

/-- Points of the closed unit ball have bounded complexity at precision `0`. -/
theorem fsl15r_unitBall_precision_zero (A : Set ℕ) :
    ∃ C : ℕ, ∀ e : PlanePoint, ‖e‖ ≤ 1 →
      precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius 0) ≤ C := by
  classical
  let idx : (Fin 2 → Bool) → ℕ := fun b =>
    @Encodable.encode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _) (fsl15rCorner b)
  refine ⟨Finset.univ.sup (fun b => oracleNatComplexity A (idx b)), fun e he => ?_⟩
  let b : Fin 2 → Bool := fun j => decide (0 ≤ e j)
  have hcenter : (euclideanPresentation 2).ι (idx b) = rationalEuclideanPoint (fsl15rCorner b) := by
    rw [euclideanPresentation_center_rationalVector]
    simp only [idx, Encodable.encodek, Option.getD_some]
  have hcoord : ∀ j : Fin 2, |e j| ≤ 1 := by
    intro j
    have := PiLp.norm_apply_le e j
    simpa [Real.norm_eq_abs] using this.trans he
  have hterm : ∀ j : Fin 2, dist (rationalEuclideanPoint (fsl15rCorner b) j) (e j) ≤ 1 / 2 := by
    intro j
    rw [rationalEuclideanPoint_apply, Real.dist_eq]
    have hj := hcoord j
    simp only [fsl15rCorner, b]
    by_cases h0 : 0 ≤ e j
    · simp only [h0, decide_true, ite_true]
      push_cast
      rw [abs_le]; constructor <;> linarith [abs_le.mp hj]
    · simp only [h0, decide_false, Bool.false_eq_true, ite_false]
      push_cast
      rw [abs_le]; constructor <;> linarith [abs_le.mp hj, not_le.mp h0]
  have hdist : dist ((euclideanPresentation 2).ι (idx b)) e < dyadicRadius 0 := by
    rw [hcenter, EuclideanSpace.dist_eq, dyadicRadius, pow_zero]
    rw [Real.sqrt_lt' (by norm_num), Fin.sum_univ_two]
    have h0 := hterm 0
    have h1 := hterm 1
    have n0 := dist_nonneg (x := rationalEuclideanPoint (fsl15rCorner b) 0) (y := e 0)
    have n1 := dist_nonneg (x := rationalEuclideanPoint (fsl15rCorner b) 1) (y := e 1)
    nlinarith
  have hle : precisionComplexity (euclideanPresentation 2) A e (dyadicRadius 0) ≤
      (oracleNatComplexity A (idx b) : ENat) := by
    unfold precisionComplexity
    exact iInf_le_of_le (idx b) (iInf_le_of_le hdist le_rfl)
  have h1 : precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius 0) ≤
      oracleNatComplexity A (idx b) := by
    unfold precisionComplexityNat
    exact (ENat.toNat_le_toNat hle (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)
  exact h1.trans (Finset.le_sup (f := fun b => oracleNatComplexity A (idx b)) (Finset.mem_univ b))

/-- Moving a point onto the fibre line of `x` without changing its distance to `x`. -/
theorem fsl15r_straighten (x w e : PlanePoint) (he : ‖e‖ = 1)
    (hα : |projectionScalar e w - projectionScalar e x| < dist x w) :
    ∃ w' : PlanePoint, projectionScalar e w' = projectionScalar e x ∧ dist x w' = dist x w ∧
      dist w w' ≤ 2 * |projectionScalar e w - projectionScalar e x| := by
  set α := projectionScalar e w - projectionScalar e x with hαdef
  set u : PlanePoint := w - x with hu
  have hαu : inner ℝ e u = α := by
    simp only [u, hαdef, projectionScalar, inner_sub_right]
  set v : PlanePoint := u - α • e with hv
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hev : inner ℝ e v = 0 := by
    simp only [v, inner_sub_right, inner_smul_right, hαu, hee]; ring
  have hR : dist x w = ‖u‖ := by rw [dist_comm, dist_eq_norm]
  have hpyth : ‖u‖ ^ 2 = α ^ 2 + ‖v‖ ^ 2 := by
    have huv : u = α • e + v := by simp [v]
    rw [huv, norm_add_sq_real, inner_smul_left, hev, norm_smul, he]
    simp [Real.norm_eq_abs, sq_abs]
  have hvpos : 0 < ‖v‖ := by
    rcases (norm_nonneg v).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hpyth
      have : ‖u‖ ^ 2 = |α| ^ 2 := by rw [sq_abs]; linarith
      have h2 : ‖u‖ = |α| := by
        have := (sq_eq_sq₀ (norm_nonneg u) (abs_nonneg α)).1 this
        exact this
      rw [hR] at hα; linarith
  set R := ‖u‖
  set c : ℝ := R / ‖v‖
  refine ⟨x + c • v, ?_, ?_, ?_⟩
  · simp only [projectionScalar, inner_add_right, inner_smul_right, hev, mul_zero, add_zero]
  · rw [hR, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    simp only [c]; field_simp
  · have hw : w = x + u := by simp [u]
    have hdiff : w - (x + c • v) = α • e + (1 - c) • v := by
      rw [hw]; simp only [v, smul_sub, sub_smul, one_smul]; abel
    rw [dist_eq_norm, hdiff]
    have hsq : ‖α • e + (1 - c) • v‖ ^ 2 = α ^ 2 + (‖v‖ - R) ^ 2 := by
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, hev, norm_smul, norm_smul, he]
      simp only [Real.norm_eq_abs, conj_trivial, mul_zero, add_zero, mul_one, sq_abs]
      have : (1 - c) * ‖v‖ = ‖v‖ - R := by simp only [c]; field_simp
      rw [mul_pow, ← this]; ring_nf; rw [sq_abs]; ring
    have hRv : ‖v‖ ≤ R := by
      have : ‖v‖ ^ 2 ≤ R ^ 2 := by simp only [R]; nlinarith [sq_nonneg α]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 this
    have hRα : R - ‖v‖ ≤ |α| := by
      have hR0 : 0 ≤ R := norm_nonneg _
      nlinarith [sq_abs α, abs_nonneg α, hpyth]
    have hbound : ‖α • e + (1 - c) • v‖ ^ 2 ≤ (2 * |α|) ^ 2 := by
      rw [hsq]
      have : (‖v‖ - R) ^ 2 ≤ |α| ^ 2 := by
        exact sq_le_sq' (by linarith) (by linarith)
      nlinarith [sq_abs α]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 hbound

private theorem fsl15r_logb_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.logb 2 (a + 2) ≤ Real.logb 2 (b + 2) :=
  Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

private theorem fsl15r_logb_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ Real.logb 2 (a + 2) :=
  Real.logb_nonneg (by norm_num) (by linarith)

/-- **Fiedler–Stull, Lemma 15, repaired** (arXiv 2411.16001v2, citing
Lutz–Stull).  If `p_e x = p_e w` up to precision `b`, read as
`|p_e w − p_e x| < 2^{-b}`, and the separation scale of `x` and `w` is
the integer `k = ⌈−log₂ |x − w|⌉` with `1 ≤ k ≤ b`, then
`K^A_b(w) ≥ K^A_k(x) + K^A_{b−k,b}(e | x) − O(log b)`.

The printed source term `K^A_b(x)` is false (`fiedlerStull_lemma15_printed_false`); the coarse term `K^A_k(x)` is the
repair.  The constant depends on `A` and `x` only, and is uniform in the
unit direction `e`. -/
theorem fiedlerStull_lemma15_approximateProjection (A : Set ℕ) (x : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : PlanePoint, ‖e‖ = 1 → ∀ (b k : ℕ) (w : PlanePoint),
      1 ≤ k → k ≤ b →
      |projectionScalar e w - projectionScalar e x| < dyadicRadius b →
      dyadicRadius k ≤ dist x w → dist x w < dyadicRadius (k - 1) →
      (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius k) : ℝ) +
          (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e x (b - k) b : ℝ) -
          C * Real.logb 2 ((b : ℝ) + 2) - C ≤
        (precisionComplexityNat (euclideanPresentation 2) A w (dyadicRadius b) : ℝ) := by
  obtain ⟨Crow, hCrow, hrow⟩ := planar_normal_row_uniform A x
  obtain ⟨cN, hN⟩ := fsl15r_conditional_le_advised_nil 2 2 (by decide) (by decide) A
  obtain ⟨cI, hI⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat 2 A
  obtain ⟨Cos, hCos, hOS⟩ :=
    conditionalPrecisionComplexityNat_output_sensitivity 2 2 (by decide) (by decide) A
  obtain ⟨D5, hD5, hP5⟩ := advisedPrecisionComplexity_nearby_coarse A x
  obtain ⟨cT, hT⟩ :=
    conditionalPrecisionComplexityNat_le_precisionComplexityNat_twoScale 2 2 (by decide)
      (by decide) A
  obtain ⟨C0, hC0⟩ := fsl15r_unitBall_precision_zero A
  refine ⟨Crow + cN + cI + 4 + 2 * Cos + D5 + cT + C0 + 8, by positivity, ?_⟩
  intro e he b k w hk1 hkb hα hlo hhi
  set L := Real.logb 2 ((b : ℝ) + 2) with hL
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hL0 : 0 ≤ L := fsl15r_logb_nonneg hb0
  have hxK := precisionComplexityNat_le_advisedPrecisionComplexityNat_nil 2 A x k
  have hxK' : (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius k) : ℝ) ≤
      advisedPrecisionComplexityNat 2 A x k [] := by exact_mod_cast hxK
  rcases Nat.lt_or_ge b (k + 5) with hsmall | hbig
  · -- low output precision for the direction
    have h1 := hP5 [] b k w hkb hhi
    have h2 : (advisedPrecisionComplexityNat 2 A w k [] : ℝ) ≤
        precisionComplexityNat (euclideanPresentation 2) A w (dyadicRadius k) + cI := by
      exact_mod_cast hI [] w k
    have h3 : (precisionComplexityNat (euclideanPresentation 2) A w (dyadicRadius k) : ℝ) ≤
        precisionComplexityNat (euclideanPresentation 2) A w (dyadicRadius b) := by
      have := fsl15r_precision_le_of_ball A w w b k (fun q hq => lt_of_lt_of_le hq (by
        unfold dyadicRadius; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hkb))
      exact_mod_cast this
    have h4 := hOS e x 0 b (b - k)
    rw [zero_add] at h4
    have h5 : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e x 0 b : ℝ) ≤
        precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius 0) + cT := by
      exact_mod_cast hT e x 0 b
    have h6 : (precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius 0) : ℝ) ≤ C0 := by
      exact_mod_cast hC0 e he.le
    have hbk : ((b - k : ℕ) : ℝ) ≤ 4 := by
      have : b - k ≤ 4 := by omega
      exact_mod_cast this
    have hlog4 : Real.logb 2 ((0 : ℝ) + ((b - k : ℕ) : ℝ) + 2) ≤ L := by
      have := fsl15r_logb_mono (a := ((b - k : ℕ) : ℝ)) (b := b) (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.sub_le b k)
      simpa using this
    have hCosL := mul_le_mul_of_nonneg_left hlog4 hCos
    push_cast at h4
    nlinarith [mul_nonneg hCrow hL0, mul_nonneg (Nat.cast_nonneg (α := ℝ) cN) hL0,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) cI) hL0, mul_nonneg hCos hL0,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) cT) hL0, mul_nonneg (Nat.cast_nonneg (α := ℝ) C0) hL0,
      Nat.cast_nonneg (α := ℝ) cN, Nat.cast_nonneg (α := ℝ) cI, Nat.cast_nonneg (α := ℝ) cT,
      Nat.cast_nonneg (α := ℝ) C0, mul_nonneg hD5 hL0]
  · -- main case: straighten `w` onto the fibre line and apply the uniform row
    have hrad : dyadicRadius b ≤ dyadicRadius k := by
      unfold dyadicRadius; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hkb
    obtain ⟨w', hw'p, hw'd, hww'⟩ := fsl15r_straighten x w e he
      (lt_of_lt_of_le hα (hrad.trans hlo))
    have hr := hrow e he [] (b - 2) k hk1 (by omega) w' hw'p (by rw [hw'd]; exact hlo)
      (by rw [hw'd]; exact hhi)
    have h1 : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e x (b - 2 - k)
        (b - 2) : ℝ) ≤
        advisedConditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e x (b - 2 - k)
          (b - 2) [] + cN := by exact_mod_cast hN e x (b - 2 - k) (b - 2)
    have h2 : (advisedPrecisionComplexityNat 2 A w' (b - 2) [] : ℝ) ≤
        precisionComplexityNat (euclideanPresentation 2) A w' (dyadicRadius (b - 2)) + cI := by
      exact_mod_cast hI [] w' (b - 2)
    have h3 : (precisionComplexityNat (euclideanPresentation 2) A w' (dyadicRadius (b - 2)) : ℝ) ≤
        precisionComplexityNat (euclideanPresentation 2) A w (dyadicRadius b) := by
      have hrb : dyadicRadius (b - 2) = 4 * dyadicRadius b := by
        unfold dyadicRadius
        have : b = (b - 2) + 2 := by omega
        conv_rhs => rw [this, pow_add]
        norm_num; ring
      have := fsl15r_precision_le_of_ball A w' w b (b - 2) (fun q hq => by
        have := dist_triangle q w w'
        rw [hrb]; linarith [abs_nonneg (projectionScalar e w - projectionScalar e x),
          dyadicRadius_pos b])
      exact_mod_cast this
    have h4 : (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e x (b - k) b : ℝ) ≤
        conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A e x (b - k) (b - 2) := by
      exact_mod_cast fsl15r_conditional_condition_mono 2 2 (by decide) (by decide) A e x (b - k)
        b (b - 2) (Nat.sub_le b 2)
    have h5 := hOS e x (b - 2 - k) (b - 2) 2
    have hbk : b - 2 - k + 2 = b - k := by omega
    rw [hbk] at h5
    have hlog1 : Real.logb 2 (((b - 2 - k : ℕ) : ℝ) + 2 + 2) ≤ L := by
      have := fsl15r_logb_mono (a := ((b - 2 - k : ℕ) : ℝ) + 2) (b := b) (by positivity)
        (by have : b - 2 - k + 2 ≤ b := by omega
            exact_mod_cast this)
      simpa [add_assoc] using this
    have hlog2 : Real.logb 2 (((b - 2 : ℕ) : ℝ) + 2) ≤ L :=
      fsl15r_logb_mono (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le b 2)
    have hCosL := mul_le_mul_of_nonneg_left hlog1 hCos
    have hCrowL := mul_le_mul_of_nonneg_left hlog2 hCrow
    push_cast at h5
    nlinarith [mul_nonneg hCrow hL0, mul_nonneg (Nat.cast_nonneg (α := ℝ) cN) hL0,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) cI) hL0, mul_nonneg hCos hL0,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) cT) hL0, mul_nonneg (Nat.cast_nonneg (α := ℝ) C0) hL0,
      Nat.cast_nonneg (α := ℝ) cN, Nat.cast_nonneg (α := ℝ) cI, Nat.cast_nonneg (α := ℝ) cT,
      Nat.cast_nonneg (α := ℝ) C0, mul_nonneg hD5 hL0]

end Kolmogorov.PointToSet
