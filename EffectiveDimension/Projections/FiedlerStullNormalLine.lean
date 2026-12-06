/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiniteFibreYellowTeal
import EffectiveDimension.Projections.LocalCodeRecovery

/-!
# Fibre information along the normal line

Fiedler–Stull, *Pinned distances of planar sets with low dimension*
(arXiv 2408.00889), Lemma 16: this module proves the joint-centre form
of the four-precision fibre bound, `b - a + O(log (b + 2))`.
Here the projection scalar and direction share a single rational centre
in the three-dimensional Euclidean ball of radius `2^-b`; the coarse
point has its own centre at precision `a`.

The paper's independently chosen scalar and direction centres are handled
by `finiteFibre_separate_le_joint` in `FiniteFibreSeparateCentres.lean`.
That conversion adds only a logarithmic cost at the same output precision,
so the paper's bound follows with leading coefficient one on `b - a`
and a larger logarithmic constant.

Given the projection scalar and the direction at precision `b`, and
the point at precision `a`, the normal coordinate `p_{e⊥} x` is known
to within `O(2^-a)`. A one-dimensional dyadic offset of about `b - a`
bits fixes it at precision `b`, and a constant planar correction
lands on the output grid.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

noncomputable section

/-- The normal-line candidate of Fiedler–Stull (2408.00889), Lemma 16:
the decoded scalar and direction `v`,
the coarse point `y`, and a one-dimensional dyadic offset `m` at
precision `b` around the coarse normal coordinate. -/
def normalLineCentre (v : Fin 3 → ℚ) (y : Fin 2 → ℚ) (b a K m : ℕ) : Fin 2 → ℚ :=
  let q := v 1 * y 1 - v 2 * y 0
  let s := rationalDyadicFloor q b +
    ((m : ℚ) - ((K * 2^(b-a) : ℕ) : ℚ)) * ((2 : ℚ)^b)⁻¹
  fun i => if i = 0 then v 0 * v 1 - s * v 2 else v 0 * v 2 + s * v 1

private theorem normal_floor_displacement (x : ℝ) (q : ℚ) (p N : ℕ)
    (h : |(q : ℝ) * (2 : ℝ)^p - x * (2 : ℝ)^p| + 1 ≤ (N : ℝ)) :
    ∃ e : ℤ, -(N : ℤ) ≤ e ∧ e ≤ (N : ℤ) ∧
      ⌊x * (2 : ℝ)^p⌋ = ⌊(q : ℝ) * (2 : ℝ)^p⌋ + e := by
  let X := x * (2 : ℝ)^p
  let Qr := (q : ℝ) * (2 : ℝ)^p
  let a : ℤ := ⌊X⌋
  let b : ℤ := ⌊Qr⌋
  have hdist : |Qr-X| + 1 ≤ (N : ℝ) := h
  have h₁ := (abs_le.mp (show |Qr-X| ≤ (N : ℝ)-1 by linarith)).1
  have h₂ := (abs_le.mp (show |Qr-X| ≤ (N : ℝ)-1 by linarith)).2
  have hA := Int.floor_le X
  have hA' := Int.lt_floor_add_one X
  have hB := Int.floor_le Qr
  have hB' := Int.lt_floor_add_one Qr
  have hl : -(N : ℝ) ≤ (a : ℝ) - (b : ℝ) := by dsimp only [a,b]; linarith
  have hu : (a : ℝ) - (b : ℝ) ≤ (N : ℝ) := by dsimp only [a,b]; linarith
  exact ⟨a-b, by exact_mod_cast hl, by exact_mod_cast hu, by change a = b+(a-b); omega⟩

private theorem plane_dist_le_two (w z : PlanePoint) (δ : ℝ)
    (h0 : |w 0 - z 0| ≤ δ) (h1 : |w 1 - z 1| ≤ δ) : dist w z ≤ 2*δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h0
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  rw [Real.sqrt_le_left (by positivity)]
  have a0 := sq_abs (w 0 - z 0)
  have a1 := sq_abs (w 1 - z 1)
  have b0 : |w 0 - z 0|^2 ≤ δ^2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have b1 : |w 1 - z 1|^2 ≤ δ^2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith

private theorem plane_coord_abs_le (z : PlanePoint) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  have h := euclidean_coordinate_dist_le z 0 i
  simpa [Real.dist_eq] using h

/-- The geometry of 2408 Lemma 16: some offset below `2K·2^(b-a)+1`
puts the candidate within `(8‖z‖+8)·2^-b` of the point. -/
theorem normalLineCentre_close (z e : PlanePoint) (he : ‖e‖ = 1)
    (v : Fin 3 → ℚ) (y : Fin 2 → ℚ) (a b K : ℕ) (hab : a ≤ b)
    (hK : 4*‖z‖+5 ≤ (K : ℝ))
    (hv : dist (rationalEuclideanPoint v)
      (euclideanAppend (euclideanOne (projectionScalar e z)) e) < dyadicRadius b)
    (hy : dist (rationalEuclideanPoint y) z < dyadicRadius a) :
    ∃ m : ℕ, m ≤ 2*(K*2^(b-a)) ∧
      dist (rationalEuclideanPoint (normalLineCentre v y b a K m)) z ≤
        (8*‖z‖+8) * dyadicRadius b := by
  set Z := ‖z‖ with hZ
  have hZ0 : 0 ≤ Z := norm_nonneg z
  set ρ := dyadicRadius b with hρ
  set ρa := dyadicRadius a with hρa
  have hρ0 : 0 < ρ := dyadicRadius_pos b
  have hρle : ρ ≤ ρa := dyadicRadius_antitone hab
  have hρa1 : ρa ≤ 1 := by
    rw [hρa]; unfold dyadicRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  -- coordinate errors of the condition centres
  have hv0 : |(v 0 : ℝ) - projectionScalar e z| < ρ := by
    have h := euclidean_coordinate_dist_le (rationalEuclideanPoint v)
      (euclideanAppend (euclideanOne (projectionScalar e z)) e) (Fin.castAdd 2 (0 : Fin 1))
    rw [euclideanAppend_castAdd, rationalEuclideanPoint_apply] at h
    have h' := h.trans_lt hv
    rw [Real.dist_eq] at h'
    exact h'
  have hv1 : |(v 1 : ℝ) - e 0| < ρ := by
    have h := euclidean_coordinate_dist_le (rationalEuclideanPoint v)
      (euclideanAppend (euclideanOne (projectionScalar e z)) e) (Fin.natAdd 1 (0 : Fin 2))
    rw [euclideanAppend_natAdd, rationalEuclideanPoint_apply] at h
    have h' := h.trans_lt hv
    rw [Real.dist_eq] at h'
    exact h'
  have hv2 : |(v 2 : ℝ) - e 1| < ρ := by
    have h := euclidean_coordinate_dist_le (rationalEuclideanPoint v)
      (euclideanAppend (euclideanOne (projectionScalar e z)) e) (Fin.natAdd 1 (1 : Fin 2))
    rw [euclideanAppend_natAdd, rationalEuclideanPoint_apply] at h
    have h' := h.trans_lt hv
    rw [Real.dist_eq] at h'
    exact h'
  have hy0 : |(y 0 : ℝ) - z 0| < ρa := by
    have h := (euclidean_coordinate_dist_le _ _ (0 : Fin 2)).trans_lt hy
    simpa [Real.dist_eq] using h
  have hy1 : |(y 1 : ℝ) - z 1| < ρa := by
    have h := (euclidean_coordinate_dist_le _ _ (1 : Fin 2)).trans_lt hy
    simpa [Real.dist_eq] using h
  have he0 : |e 0| ≤ 1 := by simpa [he] using plane_coord_abs_le e 0
  have he1 : |e 1| ≤ 1 := by simpa [he] using plane_coord_abs_le e 1
  have hz0 : |z 0| ≤ Z := plane_coord_abs_le z 0
  have hz1 : |z 1| ≤ Z := plane_coord_abs_le z 1
  have hunit : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_eq e
    rw [he, Fin.sum_univ_two] at h
    have h2 := congrArg (· ^ 2) h
    simp only [one_pow, Real.norm_eq_abs, sq_abs] at h2
    rw [Real.sq_sqrt (by positivity)] at h2
    linarith
  set P := projectionScalar e z with hP
  have hPdef : P = e 0 * z 0 + e 1 * z 1 := by
    rw [hP]; unfold projectionScalar
    simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
  set Q : ℝ := e 0 * z 1 - e 1 * z 0 with hQ
  have hprod (i j : Fin 2) : |e i * z j| ≤ Z := by
    rw [abs_mul]
    have hei : |e i| ≤ 1 := by simpa [he] using plane_coord_abs_le e i
    simpa using mul_le_mul hei (plane_coord_abs_le z j) (abs_nonneg _) zero_le_one
  have hPb : |P| ≤ 2*Z := by
    rw [hPdef]
    have h1 := abs_add_le (e 0 * z 0) (e 1 * z 1)
    linarith [hprod 0 0, hprod 1 1]
  have hQb : |Q| ≤ 2*Z := by
    rw [hQ]
    have h1 := abs_sub (e 0 * z 1) (e 1 * z 0)
    linarith [hprod 0 1, hprod 1 0]
  have hzrec0 : z 0 = P * e 0 - Q * e 1 := by
    rw [hPdef, hQ]; linear_combination (-(z 0)) * hunit
  have hzrec1 : z 1 = P * e 1 + Q * e 0 := by
    rw [hPdef, hQ]; linear_combination (-(z 1)) * hunit
  have habs (t : ℝ) (u : ℝ) (h : |t - u| < ρ) (hu : |u| ≤ 1) : |t| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub t u
    have : ρ ≤ 1 := hρle.trans hρa1
    linarith
  have hv1b := habs _ _ hv1 he0
  have hv2b := habs _ _ hv2 he1
  -- the coarse normal coordinate
  set q : ℚ := v 1 * y 1 - v 2 * y 0 with hq
  have hqQ : |(q : ℝ) - Q| ≤ (4+2*Z)*ρa := by
    have hexp : (q : ℝ) - Q = (v 1 : ℝ) * ((y 1 : ℝ) - z 1) + ((v 1 : ℝ) - e 0) * z 1
        - ((v 2 : ℝ) * ((y 0 : ℝ) - z 0) + ((v 2 : ℝ) - e 1) * z 0) := by
      rw [hq, hQ]; push_cast; ring
    rw [hexp]
    have hρa0 : 0 ≤ ρa := hρ0.le.trans hρle
    have t1 : |(v 1 : ℝ) * ((y 1 : ℝ) - z 1)| ≤ 2*ρa := by
      rw [abs_mul]; exact mul_le_mul hv1b hy1.le (abs_nonneg _) (by norm_num)
    have t2 : |((v 1 : ℝ) - e 0) * z 1| ≤ Z*ρa := by
      rw [abs_mul, mul_comm Z]
      exact mul_le_mul (hv1.le.trans hρle) hz1 (abs_nonneg _) hρa0
    have t3 : |(v 2 : ℝ) * ((y 0 : ℝ) - z 0)| ≤ 2*ρa := by
      rw [abs_mul]; exact mul_le_mul hv2b hy0.le (abs_nonneg _) (by norm_num)
    have t4 : |((v 2 : ℝ) - e 1) * z 0| ≤ Z*ρa := by
      rw [abs_mul, mul_comm Z]
      exact mul_le_mul (hv2.le.trans hρle) hz0 (abs_nonneg _) hρa0
    have s1 := abs_sub ((v 1 : ℝ) * ((y 1 : ℝ) - z 1) + ((v 1 : ℝ) - e 0) * z 1)
      ((v 2 : ℝ) * ((y 0 : ℝ) - z 0) + ((v 2 : ℝ) - e 1) * z 0)
    have s2 := abs_add_le ((v 1 : ℝ) * ((y 1 : ℝ) - z 1)) (((v 1 : ℝ) - e 0) * z 1)
    have s3 := abs_add_le ((v 2 : ℝ) * ((y 0 : ℝ) - z 0)) (((v 2 : ℝ) - e 1) * z 0)
    linarith
  -- the offset
  set N : ℕ := K * 2^(b-a) with hN
  have hscale : ρa * (2 : ℝ)^b = (2 : ℝ)^(b-a) := by
    rw [hρa]; unfold dyadicRadius
    have hb : b = a + (b-a) := by omega
    conv_lhs => rw [hb]
    rw [pow_add, inv_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hdisp : |(q : ℝ) * (2 : ℝ)^b - Q * (2 : ℝ)^b| + 1 ≤ (N : ℝ) := by
    rw [← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2^b)]
    have h := mul_le_mul_of_nonneg_right hqQ (by positivity : (0 : ℝ) ≤ 2^b)
    rw [mul_assoc, hscale] at h
    have hone : (1 : ℝ) ≤ 2^(b-a) := one_le_pow₀ (by norm_num)
    have hKs := mul_le_mul_of_nonneg_right hK (by positivity : (0 : ℝ) ≤ 2^(b-a))
    have hZX := mul_nonneg hZ0 (by positivity : (0 : ℝ) ≤ 2^(b-a))
    have hNe : ((N : ℕ) : ℝ) = (K : ℝ) * 2^(b-a) := by rw [hN]; push_cast; ring
    rw [hNe]
    have e1 : (4 + 2*Z) * (2 : ℝ)^(b-a) = 4 * 2^(b-a) + 2 * (Z * 2^(b-a)) := by ring
    have e2 : (4*Z + 5) * (2 : ℝ)^(b-a) = 4 * (Z * 2^(b-a)) + 5 * 2^(b-a) := by ring
    linarith
  obtain ⟨δ, hδl, hδu, hδ⟩ := normal_floor_displacement Q q b N hdisp
  let m : ℕ := (δ + (N : ℤ)).toNat
  have hm : (m : ℤ) = δ + N := Int.toNat_of_nonneg (by omega)
  have hm2 : m ≤ 2*N := by
    have h' : (m : ℤ) ≤ 2*(N : ℤ) := by rw [hm]; linarith
    exact_mod_cast h'
  refine ⟨m, hm2, ?_⟩
  -- the reconstructed normal coordinate
  set s : ℚ := rationalDyadicFloor q b + ((m : ℚ) - (N : ℚ)) * ((2 : ℚ)^b)⁻¹ with hs
  have hsval : (s : ℝ) = (⌊Q * (2 : ℝ)^b⌋ : ℝ) / (2 : ℝ)^b := by
    have hmq : (m : ℚ) - (N : ℚ) = (δ : ℚ) := by
      exact_mod_cast (show (m : ℤ) - (N : ℤ) = δ by rw [hm]; ring)
    have hf : ⌊(q : ℝ) * (2 : ℝ)^b⌋ = ⌊q * (2 : ℚ)^b⌋ := by norm_cast
    rw [hs, hmq, hδ, hf]
    simp only [rationalDyadicFloor]
    push_cast
    field_simp
  have hsQ : |(s : ℝ) - Q| ≤ ρ := by
    set X : ℝ := Q * (2 : ℝ)^b with hX
    have h2 : (0 : ℝ) < 2^b := by positivity
    have hρdef : ρ = 1 / (2 : ℝ)^b := by
      rw [hρ]; unfold dyadicRadius; rw [inv_pow, one_div]
    have hdiff : (s : ℝ) - Q = ((⌊X⌋ : ℝ) - X) * ρ := by
      rw [hsval, hρdef, hX]; field_simp
    rw [hdiff, abs_mul, abs_of_pos hρ0]
    have hfl : |(⌊X⌋ : ℝ) - X| ≤ 1 :=
      abs_le.2 ⟨by linarith [Int.lt_floor_add_one X], by linarith [Int.floor_le X]⟩
    exact mul_le_of_le_one_left hρ0.le hfl
  -- the candidate coordinates
  have hw0 : (normalLineCentre v y b a K m 0 : ℝ) = (v 0 : ℝ) * v 1 - (s : ℝ) * v 2 := by
    simp [normalLineCentre, hs, hq, hN]
  have hw1 : (normalLineCentre v y b a K m 1 : ℝ) = (v 0 : ℝ) * v 2 + (s : ℝ) * v 1 := by
    simp [normalLineCentre, hs, hq, hN]
  have hv0b : |(v 0 : ℝ)| ≤ 2*Z + 1 := by
    have := abs_sub_abs_le_abs_sub (v 0 : ℝ) P
    have : ρ ≤ 1 := hρle.trans hρa1
    linarith
  have bound (a1 a2 c2 : ℝ) (P' : ℝ) (hP' : |P'| ≤ 2*Z) (h1 : |a1 - P'| ≤ ρ)
      (h2 : |a2 - c2| ≤ ρ) (ha2 : |a2| ≤ 2) :
      |a1 * a2 - P' * c2| ≤ (2*Z + 2) * ρ := by
    have hexp : a1 * a2 - P' * c2 = (a1 - P') * a2 + P' * (a2 - c2) := by ring
    rw [hexp]
    have u1 : |(a1 - P') * a2| ≤ ρ * 2 := by
      rw [abs_mul]; exact mul_le_mul h1 ha2 (abs_nonneg _) hρ0.le
    have u2 : |P' * (a2 - c2)| ≤ 2*Z * ρ := by
      rw [abs_mul]; exact mul_le_mul hP' h2 (abs_nonneg _) (by positivity)
    have := abs_add_le ((a1 - P') * a2) (P' * (a2 - c2))
    linarith
  have b1 := bound (v 0) (v 1) (e 0) P hPb hv0.le hv1.le hv1b
  have b2 := bound (s) (v 2) (e 1) Q hQb hsQ hv2.le hv2b
  have b3 := bound (v 0) (v 2) (e 1) P hPb hv0.le hv2.le hv2b
  have b4 := bound (s) (v 1) (e 0) Q hQb hsQ hv1.le hv1b
  have hc0 : |(rationalEuclideanPoint (normalLineCentre v y b a K m)) 0 - z 0| ≤
      (4*Z + 4) * ρ := by
    rw [rationalEuclideanPoint_apply, hw0, hzrec0]
    have hexp : (v 0 : ℝ) * v 1 - (s : ℝ) * v 2 - (P * e 0 - Q * e 1) =
        ((v 0 : ℝ) * v 1 - P * e 0) - ((s : ℝ) * v 2 - Q * e 1) := by ring
    rw [hexp]
    have := abs_sub ((v 0 : ℝ) * v 1 - P * e 0) ((s : ℝ) * v 2 - Q * e 1)
    linarith
  have hc1 : |(rationalEuclideanPoint (normalLineCentre v y b a K m)) 1 - z 1| ≤
      (4*Z + 4) * ρ := by
    rw [rationalEuclideanPoint_apply, hw1, hzrec1]
    have hexp : (v 0 : ℝ) * v 2 + (s : ℝ) * v 1 - (P * e 1 + Q * e 0) =
        ((v 0 : ℝ) * v 2 - P * e 1) + ((s : ℝ) * v 1 - Q * e 0) := by ring
    rw [hexp]
    have := abs_add_le ((v 0 : ℝ) * v 2 - P * e 1) ((s : ℝ) * v 1 - Q * e 0)
    linarith
  have := plane_dist_le_two _ z _ hc0 hc1
  linarith


/-- The decoder of 2408 Lemma 16. The payload carries the precisions,
the constant planar correction and the raw normal offset; the condition
carries the scalar–direction centre and the coarse point centre. -/
def normalLineRead (K K' : ℕ) (u : BitString × BitString) : BitString :=
  let hdr := decodeFirst u.1
  let rest := decodeSecond hdr
  localVariableOffsetCode K'
    (rationalEuclideanVectorCode 2
      (normalLineCentre (rationalEuclideanVectorDecode 3 (decodeFirst u.2))
        (rationalEuclideanVectorDecode 2 (decodeSecond u.2))
        (decodeBits (decodeFirst hdr)) (decodeBits (decodeFirst rest)) K
        (decodeBits (decodeSecond u.1))))
    (decodeBits (decodeFirst hdr)) (decodeBits (decodeFirst hdr))
    (decodeBits (decodeSecond (decodeSecond (decodeSecond rest))))

/-- The rational normal-line candidate is uniformly computable in its
centres, precisions and offset for a fixed radius multiplier
(Fiedler–Stull, 2408.00889, Lemma 16). -/
theorem normalLineCentre_computable (K : ℕ) :
    Computable (fun w : ((Fin 3 → ℚ) × (Fin 2 → ℚ)) × ((ℕ × ℕ) × ℕ) =>
      normalLineCentre w.1.1 w.1.2 w.2.1.1 w.2.1.2 K w.2.2) := by
  let T := ((Fin 3 → ℚ) × (Fin 2 → ℚ)) × ((ℕ × ℕ) × ℕ)
  have hV : Computable (fun w : T => w.1.1) := Computable.fst.comp Computable.fst
  have hY : Computable (fun w : T => w.1.2) := Computable.snd.comp Computable.fst
  have hb : Computable (fun w : T => w.2.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.snd)
  have ha : Computable (fun w : T => w.2.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.snd)
  have hm : Computable (fun w : T => w.2.2) := Computable.snd.comp Computable.snd
  have hv (i : Fin 3) : Computable (fun w : T => w.1.1 i) :=
    Computable.fin_app.comp hV (Computable.const i)
  have hy (i : Fin 2) : Computable (fun w : T => w.1.2 i) :=
    Computable.fin_app.comp hY (Computable.const i)
  have hq := ComputableReals.computable_ratSub.comp
    (computable₂_ratMul.comp (hv 1) (hy 1)) (computable₂_ratMul.comp (hv 2) (hy 0))
  have hfloor := rationalDyadicFloor_computable.comp (hq.pair hb)
  have hdiff := Primrec.nat_sub.to_comp.comp hb ha
  have hN := Primrec.nat_mul.to_comp.comp (Computable.const K)
    (nat_pow_primrec₂.to_comp.comp (Computable.const 2) hdiff)
  have hgap := ComputableReals.computable_ratSub.comp
    (ComputableReals.computable_natCastRat.comp hm)
    (ComputableReals.computable_natCastRat.comp hN)
  have hS := computable₂_ratAdd.comp hfloor
    (computable₂_ratMul.comp hgap (computable_rational_dyadic_unit.comp hb))
  have hcoord (i : Fin 2) : Computable (fun w : T =>
      normalLineCentre w.1.1 w.1.2 w.2.1.1 w.2.1.2 K w.2.2 i) := by
    by_cases hi : i = 0
    · have h := ComputableReals.computable_ratSub.comp
        (computable₂_ratMul.comp (hv 0) (hv 1)) (computable₂_ratMul.comp hS (hv 2))
      exact h.of_eq (fun w => by simp only [normalLineCentre, hi, ite_true])
    · have h := computable₂_ratAdd.comp
        (computable₂_ratMul.comp (hv 0) (hv 2)) (computable₂_ratMul.comp hS (hv 1))
      exact h.of_eq (fun w => by simp only [normalLineCentre, hi, ite_false])
  exact computable_rational_coordinates _ hcoord

private def normalLineReadCondition (w : BitString) : (Fin 3 → ℚ) × (Fin 2 → ℚ) :=
  (rationalEuclideanVectorDecode 3 (decodeFirst w),
    rationalEuclideanVectorDecode 2 (decodeSecond w))

private theorem normalLineReadCondition_computable : Computable normalLineReadCondition := by
  have hv := (rationalEuclideanVectorDecode_computable 3).comp decodeFirst_computable
  have hy := (rationalEuclideanVectorDecode_computable 2).comp decodeSecond_computable
  exact (hv.pair hy).of_eq (fun _ => rfl)

private def normalLineReadParameters (w : BitString) : (ℕ × ℕ) × ℕ :=
  let hdr := decodeFirst w
  let rest := decodeSecond hdr
  ((decodeBits (decodeFirst hdr), decodeBits (decodeFirst rest)),
    decodeBits (decodeSecond w))

private theorem normalLineReadParameters_computable : Computable normalLineReadParameters := by
  have hdr := decodeFirst_computable
  have rest := decodeSecond_computable.comp hdr
  have firstNat := decodeBits_computable.comp decodeFirst_computable
  have hb := firstNat.comp hdr
  have ha := firstNat.comp rest
  have hm := decodeBits_computable.comp decodeSecond_computable
  exact ((hb.pair ha).pair hm).of_eq (fun _ => rfl)

private def normalLineReadCorrection (w : BitString) : ℕ :=
  decodeBits (decodeSecond (decodeSecond (decodeSecond (decodeSecond (decodeFirst w)))))

private theorem normalLineReadCorrection_computable : Computable normalLineReadCorrection := by
  have h₀ := decodeFirst_computable
  have h₁ := decodeSecond_computable.comp h₀
  have h₂ := decodeSecond_computable.comp h₁
  have h₃ := decodeSecond_computable.comp h₂
  have h₄ := decodeSecond_computable.comp h₃
  exact (decodeBits_computable.comp h₄).of_eq (fun _ => rfl)

private def normalLineReadCentreCode (K : ℕ) (u : BitString × BitString) : BitString :=
  let v := normalLineReadCondition u.2
  let p := normalLineReadParameters u.1
  rationalEuclideanVectorCode 2
    (normalLineCentre v.1 v.2 p.1.1 p.1.2 K p.2)

private theorem normalLineReadCentreCode_computable (K : ℕ) :
    Computable (normalLineReadCentreCode K) := by
  have hc : Computable (fun u : BitString × BitString => normalLineReadCondition u.2) :=
    normalLineReadCondition_computable.comp Computable.snd
  have hp : Computable (fun u : BitString × BitString => normalLineReadParameters u.1) :=
    normalLineReadParameters_computable.comp Computable.fst
  have hdata : Computable (fun u : BitString × BitString =>
      (normalLineReadCondition u.2, normalLineReadParameters u.1)) :=
    hc.pair hp
  have hcentre := (normalLineCentre_computable K).comp hdata
  exact ((rationalEuclideanVectorCode_computable 2).comp hcentre).of_eq (fun _ => rfl)

private def normalLineReadOffsetInput (K : ℕ) (u : BitString × BitString) :
    ((BitString × ℕ) × ℕ) × ℕ :=
  let b := (normalLineReadParameters u.1).1.1
  (((normalLineReadCentreCode K u, b), b), normalLineReadCorrection u.1)

private theorem normalLineReadOffsetInput_computable (K : ℕ) :
    Computable (normalLineReadOffsetInput K) := by
  have hp : Computable (fun u : BitString × BitString => normalLineReadParameters u.1) :=
    normalLineReadParameters_computable.comp Computable.fst
  have hba : Computable (fun u : BitString × BitString => (normalLineReadParameters u.1).1) :=
    Computable.fst.comp hp
  have hb : Computable (fun u : BitString × BitString => (normalLineReadParameters u.1).1.1) :=
    Computable.fst.comp hba
  have hc : Computable (fun u : BitString × BitString => normalLineReadCorrection u.1) :=
    normalLineReadCorrection_computable.comp Computable.fst
  have hcode := normalLineReadCentreCode_computable K
  exact (((hcode.pair hb).pair hb).pair hc).of_eq (fun _ => rfl)

/-- The normal-line decoder of Fiedler–Stull (2408.00889), Lemma 16, is
computable for each fixed pair of offset bounds. -/
theorem normalLineRead_computable (K K' : ℕ) : Computable (normalLineRead K K') := by
  have h := (localVariableOffsetCode_computable K').comp (normalLineReadOffsetInput_computable K)
  exact h.of_eq (fun u => by
    simp only [normalLineReadOffsetInput, normalLineReadCentreCode,
      normalLineReadCondition, normalLineReadParameters, normalLineReadCorrection, normalLineRead])

/-- The payload and condition reconstruct the rational normal-line centre
and its fine-grid correction (Fiedler–Stull, 2408.00889, Lemma 16). -/
theorem normalLineRead_spec (K K' b a c m : ℕ) (j k : BitString) :
    normalLineRead K K' (localPayload b a a 0 c (natBits m), pairCode j k) =
      localVariableOffsetCode K'
        (rationalEuclideanVectorCode 2
          (normalLineCentre (rationalEuclideanVectorDecode 3 j)
            (rationalEuclideanVectorDecode 2 k) b a K m)) b b c := by
  simp [normalLineRead, localPayload, decodeFirst_pairCode, decodeSecond_pairCode,
    natBits, decodeBits_natBits]

private theorem fibreConditionalComplexityNat_le_of_real_centres
    (A : Set ℕ) (z e : PlanePoint) (r a : ℕ) (E : ℝ) (hE : 0 ≤ E)
    (h : ∀ (j : ℕ),
      dist ((euclideanPresentation 3).ι j)
        (euclideanAppend (euclideanOne (projectionScalar e z)) e) < dyadicRadius r →
      ∀ (k : ℕ), dist ((euclideanPresentation 2).ι k) z < dyadicRadius a →
        ∃ i : ℕ, dist ((euclideanPresentation 2).ι i) z < dyadicRadius r ∧
          (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex 2 i))
            (pairCode (natBits (euclideanCanonicalIndex 3 j))
              (natBits (euclideanCanonicalIndex 2 k))) : ℝ) ≤ E) :
    (fibreConditionalComplexityNat A z e r a : ℝ) ≤ E + 1 := by
  let B : ℕ := ⌈E⌉₊
  have hUpper : (B : ℝ) < E + 1 := Nat.ceil_lt_add_one hE
  have hBound : fibreConditionalComplexity A z e r a ≤ (B : ENat) := by
    unfold fibreConditionalComplexity
    refine iSup_le fun j => iSup_le fun hj => iSup_le fun k => iSup_le fun hk => ?_
    obtain ⟨i, hi, hcost⟩ := h j hj k hk
    have hcostN : oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex 2 i))
        (pairCode (natBits (euclideanCanonicalIndex 3 j))
          (natBits (euclideanCanonicalIndex 2 k))) ≤ B := by
      have := hcost.trans (Nat.le_ceil E)
      exact_mod_cast this
    exact (iInf_le_of_le i (iInf_le_of_le hi le_rfl)).trans (by exact_mod_cast hcostN)
  have hFinite : fibreConditionalComplexity A z e r a ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top B) hBound
  have hN : fibreConditionalComplexityNat A z e r a ≤ B := by
    change (fibreConditionalComplexity A z e r a).toNat ≤ B
    apply ENat.natCast_le_natCast.mp
    rw [ENat.natCast_toNat hFinite]
    exact hBound
  have : (fibreConditionalComplexityNat A z e r a : ℝ) ≤ B := by exact_mod_cast hN
  linarith

/-- **Fiedler–Stull (arXiv 2408.00889), Lemma 16, joint-centre form.**
The four-precision cost `fibreConditionalComplexityNat`, with a single
three-dimensional centre for the projection scalar and direction at
precision `b` and a separate point centre at precision `a`, is at most
`b - a` plus a logarithmic term. The constant depends only on the oracle
and the point, uniformly in the unit direction and both precisions.

This statement does not directly quantify over independently chosen scalar
and direction centres. The existing conversion `finiteFibre_separate_le_joint`
in `FiniteFibreSeparateCentres.lean` bounds that separate-centre cost by
the joint-centre cost plus a logarithmic allowance. Consequently the paper's
bound follows with the same leading coefficient one on `b - a` and a
larger logarithmic constant. -/
theorem fiedlerStull2408_lemma16 (A : Set ℕ) (x : PlanePoint) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (e : PlanePoint) (a b : ℕ), ‖e‖ = 1 → a ≤ b →
      (fibreConditionalComplexityNat A x e b a : ℝ) ≤
        ((b - a : ℕ) : ℝ) + D * finiteFibreAllowance b := by
  obtain ⟨K, hK⟩ := exists_nat_ge (4*‖x‖+5)
  set M : ℝ := 8*‖x‖+8 with hM
  obtain ⟨K', hK'⟩ := exists_nat_ge (M * (2 : ℝ)^(dyadicGridShift 2) + 2)
  obtain ⟨c₀, hc₀⟩ := oracle_output_condition_map_le A
    (fun aux cond => normalLineRead K K' (aux, cond)) (normalLineRead_computable K K')
  set L : ℝ := Real.logb 2 ((2 : ℝ)*K+1) with hL
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num)
    (by have := Nat.cast_nonneg (α := ℝ) K; linarith)
  set B : ℝ := L + 1 + ((2*K'+1)^2 : ℕ) with hB
  have hB1 : 1 ≤ B := by rw [hB]; have := Nat.cast_nonneg (α := ℝ) ((2*K'+1)^2); linarith
  have hLB : L + 1 ≤ B := by
    have := Nat.cast_nonneg (α := ℝ) ((2*K'+1)^2); linarith
  obtain ⟨d, hd, hPay⟩ := localPayload_cost A B hB1
  refine ⟨d + L + 3 + c₀, by positivity, ?_⟩
  intro e a b he hab
  have hlogb : 0 ≤ Real.logb 2 ((b : ℝ)+2) := Real.logb_nonneg (by norm_num)
    (by have := Nat.cast_nonneg (α := ℝ) b; linarith)
  have hE0 : 0 ≤ ((b - a : ℕ) : ℝ) + L + 1 + d * Real.logb 2 ((b : ℝ)+2) + d + c₀ := by
    positivity
  have hf := fibreConditionalComplexityNat_le_of_real_centres A x e b a _ hE0 (by
    intro j hj k hk
    let j0 := natBits (euclideanCanonicalIndex 3 j)
    let k0 := natBits (euclideanCanonicalIndex 2 k)
    have hv : dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 3 j0))
        (euclideanAppend (euclideanOne (projectionScalar e x)) e) < dyadicRadius b := by
      rw [localDecode_index_center]; exact hj
    have hy : dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 k0)) x <
        dyadicRadius a := by
      rw [localDecode_index_center]; exact hk
    obtain ⟨m, hm, hclose⟩ := normalLineCentre_close x e he _ _ a b K hab hK hv hy
    set Ycode := rationalEuclideanVectorCode 2
      (normalLineCentre (rationalEuclideanVectorDecode 3 j0)
        (rationalEuclideanVectorDecode 2 k0) b a K m) with hYcode
    have hnear : dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 Ycode)) x ≤
        M * dyadicRadius (b) := by
      rw [hYcode, rationalEuclideanVectorDecode_code]; exact hclose
    obtain ⟨c, hc, hcode⟩ := localVariableOffsetCode_exists x Ycode M K' b b le_rfl hK' hnear
    obtain ⟨i, hball, hcanon⟩ := localGrid_precision_index x b
    refine ⟨i, hball, ?_⟩
    let aux := localPayload b a a 0 c (natBits m)
    let cond := pairCode j0 k0
    have hout : normalLineRead K K' (aux, cond) = natBits (euclideanCanonicalIndex 2 i) := by
      rw [hcanon, ← hcode, hYcode]
      exact normalLineRead_spec K K' b a c m j0 k0
    have h1 := hc₀ aux cond
    simp only [hout] at h1
    have hcR : (c : ℝ) ≤ ((2*K'+1)^2 : ℕ) := by
      have : (c : ℝ) < (((2 * localOffsetRadius K' b b + 1)^2 : ℕ) : ℝ) := by exact_mod_cast hc
      simpa [localOffsetRadius] using this.le
    have hb2 : (1 : ℝ) ≤ (b : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) b; linarith
    have hBb : B ≤ B * ((b : ℝ)+2) := le_mul_of_one_le_right (by linarith) hb2
    -- the raw offset length
    have hmlen : ((natBits m).length : ℝ) ≤ ((b - a : ℕ) : ℝ) + L + 1 := by
      have hlen := length_bits_le_logb_add_one m
      have hmR : (m : ℝ) + 1 ≤ ((2 : ℝ)*K+1) * 2^(b-a) := by
        have : (m : ℝ) ≤ 2*((K : ℝ)*2^(b-a)) := by exact_mod_cast hm
        have hone : (1 : ℝ) ≤ 2^(b-a) := one_le_pow₀ (by norm_num)
        nlinarith
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hmR
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
      simp only [natBits]
      linarith
    have hraw : ((natBits m).length : ℝ) ≤ B * ((b : ℝ)+2) := by
      have hba : ((b - a : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.sub_le b a
      have p1 : L ≤ ((b : ℝ)+2) * L := le_mul_of_one_le_left hL0 hb2
      have p2 : ((b : ℝ)+2) * (L+1) ≤ ((b : ℝ)+2) * B :=
        mul_le_mul_of_nonneg_left hLB (by linarith)
      have p3 : ((b : ℝ)+2) * (L+1) = ((b : ℝ)+2) * L + ((b : ℝ)+2) := by ring
      have p4 : B * ((b : ℝ)+2) = ((b : ℝ)+2) * B := by ring
      linarith
    have hpay := hPay b a a 0 c (natBits m) cond hab hab (by simp; positivity)
      (by have : (0 : ℝ) ≤ ((2*K'+1)^2 : ℕ) := Nat.cast_nonneg _
          have : ((2*K'+1)^2 : ℕ) ≤ B := by rw [hB]; linarith
          linarith) hraw
    have h1R : (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex 2 i)) cond : ℝ) ≤
        (oraclePrefixComplexityNat A aux cond : ℝ) + c₀ := by exact_mod_cast h1
    change (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex 2 i)) cond : ℝ) ≤ _
    linarith)
  have hU : finiteFibreAllowance b = Real.logb 2 ((b : ℝ)+2) + 1 := rfl
  rw [hU]
  have hc0 : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
  nlinarith

end

end Kolmogorov.PointToSet
