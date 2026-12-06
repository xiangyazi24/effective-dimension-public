/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.ReconstructionCoding
import EffectiveDimension.Products.BlockSwap
import EffectiveDimension.SelfSimilar.ComputableCompactSets

/-!
# Computable bi-Lipschitz maps preserve effective point dimensions

N. Lutz, *Fractal intersections and products via algorithmic dimension*
(MFCS 2017; TOCT 2021), Lemma 4: if `f` is computable and bi-Lipschitz,
then `dim^A (f x) = dim^A x` and `Dim^A (f x) = Dim^A x` for every oracle
`A` and every point `x`.

A map `f : ℝᵐ → ℝᵈ` is *rationally computable* when a computable
function `g` sends a rational point `p` and a precision `k` to a rational
point within `2^{-k}` of `f p`. For continuous maps (in particular for
Lipschitz maps) this is the standard notion of a computable function
on Euclidean space restricted to rational inputs; together with the
Lipschitz modulus it determines `f` everywhere.

* `RationallyComputableMap.pointDimensions_le_of_lipschitz`: a rationally
  computable Lipschitz map does not increase either point dimension.
* `RationallyComputableMap.pointDimensions_le_of_antilipschitz`: a
  rationally computable bi-Lipschitz map does not decrease them; the
  inverse is evaluated by a finite search over a dyadic grid.
* `RationallyComputableMap.pointDimensions_eq_of_biLipschitz`: the
  equalities of Lemma 4, for maps between Euclidean spaces of possibly
  different dimensions.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators NNReal

noncomputable section

/-- A map between Euclidean spaces whose values at rational points are
computably approximable to any dyadic precision. -/
def RationallyComputableMap (m d : ℕ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ g : (Fin m → ℚ) × ℕ → (Fin d → ℚ), Computable g ∧
    ∀ (p : Fin m → ℚ) (k : ℕ),
      dist (rationalEuclideanPoint (g (p, k)))
        (f (rationalEuclideanPoint p)) < dyadicRadius k

private theorem biLip_decode_canonical_center (d i : ℕ) :
    rationalEuclideanPoint
        (rationalEuclideanVectorDecode d
          (natBits (euclideanCanonicalIndex d i))) =
      (euclideanPresentation d).ι i := by
  calc
    rationalEuclideanPoint
        (rationalEuclideanVectorDecode d
          (natBits (euclideanCanonicalIndex d i))) =
        (euclideanPresentation d).ι (euclideanCanonicalIndex d i) := by
          rw [euclideanPresentation_center_rationalVector]
          have hm : decodeBits (natBits (euclideanCanonicalIndex d i)) =
              euclideanCanonicalIndex d i := decodeBits_natBits _
          simp only [rationalEuclideanVectorDecode, hm]
          rfl
    _ = (euclideanPresentation d).ι i :=
      euclideanCanonicalIndex_center d i

private theorem exists_le_two_pow (L : ℝ≥0) : ∃ c : ℕ, (L : ℝ) ≤ 2 ^ c := by
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (L : ℝ) (by norm_num : (1 : ℝ) < 2)
  exact ⟨c, hc.le⟩

private theorem dyadicRadius_add' (a b : ℕ) :
    dyadicRadius (a + b) = dyadicRadius a * dyadicRadius b := by
  simp only [dyadicRadius, pow_add]

private theorem two_pow_mul_dyadicRadius (c : ℕ) :
    (2 : ℝ) ^ c * dyadicRadius c = 1 := by
  simp only [dyadicRadius, ← mul_pow]
  norm_num

/-! ### Rational squared distances -/

private def biLipTail {n : ℕ} (q : Fin (n + 1) → ℚ) : Fin n → ℚ :=
  fun i => q i.succ

private theorem biLipTail_computable (n : ℕ) :
    Computable (@biLipTail n) := by
  apply Primrec.to_comp
  rw [Primrec.fin_curry]
  exact Primrec.fin_app.comp Primrec.fst
    ((Primrec.dom_finite (fun i : Fin n => i.succ)).comp Primrec.snd)

private def biLipSqDist :
    {n : ℕ} → (Fin n → ℚ) → (Fin n → ℚ) → ℚ
  | 0, _, _ => 0
  | _ + 1, q, r =>
      (q 0 - r 0) * (q 0 - r 0) + biLipSqDist (biLipTail q) (biLipTail r)

private theorem biLipSqDist_computable (n : ℕ) :
    Computable (fun qr : (Fin n → ℚ) × (Fin n → ℚ) =>
      biLipSqDist qr.1 qr.2) := by
  induction n with
  | zero =>
      exact (Computable.const (0 : ℚ)).of_eq fun qr => by
        simp [biLipSqDist]
  | succ n ih =>
      have hf : Computable
          (fun qr : (Fin (n + 1) → ℚ) × (Fin (n + 1) → ℚ) =>
            qr.1) := Computable.fst
      have hg : Computable
          (fun qr : (Fin (n + 1) → ℚ) × (Fin (n + 1) → ℚ) =>
            qr.2) := Computable.snd
      have hz : Computable
          (fun _ : (Fin (n + 1) → ℚ) × (Fin (n + 1) → ℚ) =>
            (0 : Fin (n + 1))) := Computable.const 0
      have hq := Primrec.fin_app.to_comp.comp hf hz
      have hr := Primrec.fin_app.to_comp.comp hg hz
      have htq := (biLipTail_computable n).comp hf
      have htr := (biLipTail_computable n).comp hg
      have hdiff := computable₂_ratSub.comp hq hr
      have hsq := computable₂_ratMul.comp hdiff hdiff
      have htail := ih.comp (htq.pair htr)
      have h := computable₂_ratAdd.comp hsq htail
      exact h.of_eq fun qr => by
        simp only [biLipSqDist]
        rfl

private theorem biLipSqDist_cast {n : ℕ} (q r : Fin n → ℚ) :
    ((biLipSqDist q r : ℚ) : ℝ) =
      ∑ i : Fin n, ((q i : ℝ) - (r i : ℝ)) ^ 2 := by
  induction n with
  | zero => simp [biLipSqDist]
  | succ n ih =>
      rw [Fin.sum_univ_succ]
      simp only [biLipSqDist, Rat.cast_add, Rat.cast_mul, Rat.cast_sub]
      rw [ih (biLipTail q) (biLipTail r)]
      simp only [biLipTail]
      ring

private theorem dist_rationalEuclideanPoint_lt_iff {n : ℕ}
    (q r : Fin n → ℚ) {δ : ℚ} (hδ : 0 < δ) :
    dist (rationalEuclideanPoint q) (rationalEuclideanPoint r) < δ ↔
      biLipSqDist q r < δ * δ := by
  have hδr : (0 : ℝ) < δ := by exact_mod_cast hδ
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hδr]
  have hsum : ∑ i : Fin n,
      dist (rationalEuclideanPoint q i) (rationalEuclideanPoint r i) ^ 2 =
      ((biLipSqDist q r : ℚ) : ℝ) := by
    rw [biLipSqDist_cast]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rationalEuclideanPoint_apply, rationalEuclideanPoint_apply,
      Real.dist_eq, sq_abs]
  rw [hsum, pow_two]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

/-! ### Forward direction: Lipschitz maps do not increase dimension -/

private def biLipForwardCode (m d : ℕ)
    (g : (Fin m → ℚ) × ℕ → (Fin d → ℚ))
    (v : ((BitString × BitString) × ℕ) × ℕ) : BitString :=
  rationalEuclideanVectorCode d
    (g (rationalEuclideanVectorDecode m v.1.1.1, v.1.2 + 1))

private theorem biLipForwardCode_computable (m d : ℕ)
    (g : (Fin m → ℚ) × ℕ → (Fin d → ℚ)) (hg : Computable g) :
    Computable (biLipForwardCode m d g) := by
  have hs : Computable
      (fun v : ((BitString × BitString) × ℕ) × ℕ => v.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hn : Computable
      (fun v : ((BitString × BitString) × ℕ) × ℕ => v.1.2 + 1) :=
    Computable.succ.comp (Computable.snd.comp Computable.fst)
  have hdec := (rationalEuclideanVectorDecode_computable m).comp hs
  have hval := hg.comp (hdec.pair hn)
  exact ((rationalEuclideanVectorCode_computable d).comp hval).of_eq
    fun _ => rfl

/-- A rationally computable Lipschitz map does not increase the
oracle-relative dyadic precision cost by more than a logarithmic term.
N. Lutz (2017), Lemma 4. -/
theorem RationallyComputableMap.precision_le_of_lipschitz
    {m d : ℕ} {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    (hf : RationallyComputableMap m d f) {L : ℝ≥0}
    (hL : LipschitzWith L f) (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : EuclideanSpace ℝ (Fin m)) (r : ℕ),
      (precisionComplexityNat (euclideanPresentation d) A (f x)
          (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation m) A x
          (dyadicRadius r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨g, hg, hgf⟩ := hf
  obtain ⟨c, hc⟩ := exists_le_two_pow L
  obtain ⟨C₁, hC₁, hrec⟩ :=
    precisionComplexityNat_le_of_reconstruction A m d
      (biLipForwardCode m d g) (biLipForwardCode_computable m d g hg) 1
  obtain ⟨C₂, hC₂, hrefine⟩ := precisionComplexityNat_refine_const A m (c + 1)
  refine ⟨2 * C₁ + C₂, by positivity, fun x r => ?_⟩
  have hstep := hrec x (f x) [] r (r + (c + 1)) r (by
    intro i hi
    refine ⟨0, Nat.one_pos, g (rationalEuclideanVectorDecode m
      (natBits (euclideanCanonicalIndex m i)), r + 1), rfl, ?_⟩
    have hcenter := biLip_decode_canonical_center m i
    have happrox := hgf (rationalEuclideanVectorDecode m
      (natBits (euclideanCanonicalIndex m i))) (r + 1)
    rw [hcenter] at happrox
    have hlip : dist (f ((euclideanPresentation m).ι i)) (f x) ≤
        (L : ℝ) * dist ((euclideanPresentation m).ι i) x :=
      hL.dist_le_mul _ _
    have hsplit : dyadicRadius (r + (c + 1)) =
        dyadicRadius (r + 1) * dyadicRadius c := by
      rw [show r + (c + 1) = (r + 1) + c by omega, dyadicRadius_add']
    have hLsmall : (L : ℝ) * dyadicRadius (r + (c + 1)) ≤
        dyadicRadius (r + 1) := by
      rw [hsplit]
      have hpos := dyadicRadius_pos (r + 1)
      have hcpos := dyadicRadius_pos c
      calc (L : ℝ) * (dyadicRadius (r + 1) * dyadicRadius c)
          ≤ (2 : ℝ) ^ c * (dyadicRadius (r + 1) * dyadicRadius c) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ = dyadicRadius (r + 1) * ((2 : ℝ) ^ c * dyadicRadius c) := by ring
        _ = dyadicRadius (r + 1) := by
            rw [two_pow_mul_dyadicRadius, mul_one]
    have hhalf : dyadicRadius (r + 1) + dyadicRadius (r + 1) =
        dyadicRadius r := by
      simp only [dyadicRadius, pow_succ]
      ring
    have hLnn : (0 : ℝ) ≤ L := L.2
    calc dist (rationalEuclideanPoint (g (rationalEuclideanVectorDecode m
            (natBits (euclideanCanonicalIndex m i)), r + 1))) (f x)
        ≤ dist (rationalEuclideanPoint (g (rationalEuclideanVectorDecode m
            (natBits (euclideanCanonicalIndex m i)), r + 1)))
            (f ((euclideanPresentation m).ι i)) +
          dist (f ((euclideanPresentation m).ι i)) (f x) :=
          dist_triangle _ _ _
      _ < dyadicRadius (r + 1) + (L : ℝ) * dyadicRadius (r + (c + 1)) := by
          have h2 : (L : ℝ) * dist ((euclideanPresentation m).ι i) x ≤
              (L : ℝ) * dyadicRadius (r + (c + 1)) :=
            mul_le_mul_of_nonneg_left hi.le hLnn
          linarith
      _ ≤ dyadicRadius r := by linarith)
  have hr := hrefine x r
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      linarith)
  simp only [List.length_nil, Nat.cast_zero, zero_add] at hstep
  have hlog2' : Real.logb 2 (2 : ℝ) = 1 := by simp
  rw [hlog2'] at hstep
  nlinarith

/-- A rationally computable Lipschitz map does not increase either
oracle-relative point dimension. N. Lutz (2017), Lemma 4. -/
theorem RationallyComputableMap.pointDimensions_le_of_lipschitz
    {m d : ℕ} {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    (hf : RationallyComputableMap m d f) {L : ℝ≥0}
    (hL : LipschitzWith L f) (A : Set ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    (staticPointDimensions (euclideanPresentation d) A (f x)).1 ≤
      (staticPointDimensions (euclideanPresentation m) A x).1 ∧
    (staticPointDimensions (euclideanPresentation d) A (f x)).2 ≤
      (staticPointDimensions (euclideanPresentation m) A x).2 := by
  obtain ⟨C, -, hC⟩ := hf.precision_le_of_lipschitz hL A
  exact euclideanPointDimensions_le_of_logarithmic_precision d m A
    (f x) x C (hC x)

/-! ### Reverse direction: inverting by a grid search -/

/-- Grid points whose computed image is within `2^{-(n+a+1)}` of the
rational target `q'`. -/
private def biLipCandidates (m d B a b : ℕ)
    (g : (Fin m → ℚ) × ℕ → (Fin d → ℚ))
    (q' : Fin d → ℚ) (n : ℕ) : List (Fin m → ℚ) :=
  (rationalCubeGrid m B (n + a + b + 3 + dyadicGridShift m)).filter
    (fun p => decide (biLipSqDist (g (p, n + a + 3)) q' <
      halfPowQ (n + a + 1) * halfPowQ (n + a + 1)))

private def biLipReverseCode (m d B a b : ℕ)
    (g : (Fin m → ℚ) × ℕ → (Fin d → ℚ))
    (v : ((BitString × BitString) × ℕ) × ℕ) : BitString :=
  rationalEuclideanVectorCode m
    (biLipCandidates m d B a b g
      (rationalEuclideanVectorDecode d v.1.1.1) v.1.2).headI

private theorem biLipReverseCode_computable (m d B a b : ℕ)
    (g : (Fin m → ℚ) × ℕ → (Fin d → ℚ)) (hg : Computable g) :
    Computable (biLipReverseCode m d B a b g) := by
  have hs : Computable
      (fun v : ((BitString × BitString) × ℕ) × ℕ => v.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hn : Computable
      (fun v : ((BitString × BitString) × ℕ) × ℕ => v.1.2) :=
    Computable.snd.comp Computable.fst
  have hdec := (rationalEuclideanVectorDecode_computable d).comp hs
  -- the list of grid points
  have hprec : Computable (fun v : ((BitString × BitString) × ℕ) × ℕ =>
      v.1.2 + a + b + 3 + dyadicGridShift m) := by
    have h1 := Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp
        (Primrec.nat_add.comp Primrec.id (Primrec.const a))
        (Primrec.const b)) (Primrec.const 3))
      (Primrec.const (dyadicGridShift m))
    exact h1.to_comp.comp hn
  have hgrid := (rationalCubeGrid_computable m B).comp hprec
  -- the filter predicate
  let P : (((BitString × BitString) × ℕ) × ℕ) → (Fin m → ℚ) → Bool :=
    fun v p => decide (biLipSqDist
      (g (p, v.1.2 + a + 3)) (rationalEuclideanVectorDecode d v.1.1.1) <
        halfPowQ (v.1.2 + a + 1) * halfPowQ (v.1.2 + a + 1))
  have hP : Computable₂ P := by
    have hv : Computable (fun z : (((BitString × BitString) × ℕ) × ℕ) ×
        (Fin m → ℚ) => z.1) := Computable.fst
    have hp : Computable (fun z : (((BitString × BitString) × ℕ) × ℕ) ×
        (Fin m → ℚ) => z.2) := Computable.snd
    have hnz := hn.comp hv
    have hk : Computable (fun z : (((BitString × BitString) × ℕ) × ℕ) ×
        (Fin m → ℚ) => z.1.1.2 + a + 3) :=
      (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.id
        (Primrec.const a)) (Primrec.const 3)).to_comp.comp hnz
    have hk' : Computable (fun z : (((BitString × BitString) × ℕ) × ℕ) ×
        (Fin m → ℚ) => z.1.1.2 + a + 1) :=
      (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.id
        (Primrec.const a)) (Primrec.const 1)).to_comp.comp hnz
    have himg := hg.comp (hp.pair hk)
    have hq := hdec.comp hv
    have hsq := (biLipSqDist_computable d).comp (himg.pair hq)
    have hh := halfPowQ_computable.comp hk'
    have hthr := computable₂_ratMul.comp hh hh
    have h := ComputableReals.primrec_ratLt.decide.to_comp.comp hsq hthr
    exact h.to₂
  have hfilter := computable_list_filter hgrid hP
  have hhead := Primrec.list_headI.to_comp.comp hfilter
  exact ((rationalEuclideanVectorCode_computable m).comp hhead).of_eq
    fun _ => rfl

/-- A rationally computable bi-Lipschitz map does not decrease the
oracle-relative dyadic precision cost by more than a logarithmic term,
at each fixed point. N. Lutz (2017), Lemma 4. -/
theorem RationallyComputableMap.precision_le_of_antilipschitz
    {m d : ℕ} {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    (hf : RationallyComputableMap m d f) {L K : ℝ≥0}
    (hL : LipschitzWith L f) (hK : AntilipschitzWith K f) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation m) A x
          (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation d) A (f x)
          (dyadicRadius r) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨g, hg, hgf⟩ := hf
  obtain ⟨a, ha⟩ := exists_le_two_pow K
  obtain ⟨b, hb⟩ := exists_le_two_pow L
  -- a bounding cube for x
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ i, x i ∈ Set.Icc (-(B : ℝ)) B := by
    obtain ⟨B, hB⟩ := exists_nat_ge (‖x‖)
    refine ⟨B, fun i => ?_⟩
    have h : |x i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    exact abs_le.mp (h.trans hB)
  obtain ⟨C₁, hC₁, hrec⟩ :=
    precisionComplexityNat_le_of_reconstruction A d m
      (biLipReverseCode m d B a b g)
      (biLipReverseCode_computable m d B a b g hg) 1
  obtain ⟨C₂, hC₂, hrefine⟩ := precisionComplexityNat_refine_const A d (a + 3)
  refine ⟨2 * C₁ + C₂, by positivity, fun r => ?_⟩
  have hLnn : (0 : ℝ) ≤ L := L.2
  have hKnn : (0 : ℝ) ≤ K := K.2
  have hstep := hrec (f x) x [] r (r + (a + 3)) r (by
    intro i hi
    refine ⟨0, Nat.one_pos, _, rfl, ?_⟩
    set q' : Fin d → ℚ := rationalEuclideanVectorDecode d
      (natBits (euclideanCanonicalIndex d i)) with hq'
    have hcenter : rationalEuclideanPoint q' = (euclideanPresentation d).ι i :=
      biLip_decode_canonical_center d i
    have hq'x : dist (rationalEuclideanPoint q') (f x) <
        dyadicRadius (r + a + 3) := by
      rw [hcenter]
      simpa [show r + (a + 3) = r + a + 3 by omega] using hi
    set cands := biLipCandidates m d B a b g q' r with hcands
    -- the grid point next to x passes the test
    set s : ℕ := r + a + b + 3 + dyadicGridShift m with hs
    set p₀ : Fin m → ℚ := realDyadicGrid x s with hp₀
    have hp₀grid : p₀ ∈ rationalCubeGrid m B s :=
      rationalCubeGrid_mem_of_coordinates m B s p₀ fun i =>
        realDyadicFloor_mem_rationalLineGrid B s (x i) (hB i)
    have hp₀x : dist (rationalEuclideanPoint p₀) x <
        dyadicRadius (r + a + b + 3) := by
      have h := realDyadicGrid_mem_ball x (r + a + b + 3)
      simpa [hs, hp₀] using h
    have hthr_pos : (0 : ℚ) < halfPowQ (r + a + 1) := by
      unfold halfPowQ
      positivity
    have hthr_cast : ((halfPowQ (r + a + 1) : ℚ) : ℝ) =
        dyadicRadius (r + a + 1) := halfPowQ_cast _
    have hquarter : dyadicRadius (r + a + 3) * 4 = dyadicRadius (r + a + 1) := by
      simp only [dyadicRadius, show r + a + 3 = (r + a + 1) + 2 by omega,
        pow_add]
      norm_num
      ring
    have hpass : p₀ ∈ cands := by
      rw [hcands, biLipCandidates, List.mem_filter]
      refine ⟨hp₀grid, ?_⟩
      rw [decide_eq_true_eq, ← dist_rationalEuclideanPoint_lt_iff _ _ hthr_pos,
        hthr_cast]
      have h1 := hgf p₀ (r + a + 3)
      have h2 : dist (f (rationalEuclideanPoint p₀)) (f x) ≤
          (L : ℝ) * dist (rationalEuclideanPoint p₀) x := hL.dist_le_mul _ _
      have h3 : (L : ℝ) * dist (rationalEuclideanPoint p₀) x ≤
          dyadicRadius (r + a + 3) := by
        have hsplit : dyadicRadius (r + a + b + 3) =
            dyadicRadius (r + a + 3) * dyadicRadius b := by
          rw [show r + a + b + 3 = (r + a + 3) + b by omega, dyadicRadius_add']
        calc (L : ℝ) * dist (rationalEuclideanPoint p₀) x
            ≤ (2 : ℝ) ^ b * dyadicRadius (r + a + b + 3) :=
              mul_le_mul hb hp₀x.le dist_nonneg (by positivity)
          _ = dyadicRadius (r + a + 3) := by
              rw [hsplit]
              calc (2 : ℝ) ^ b * (dyadicRadius (r + a + 3) * dyadicRadius b)
                  = dyadicRadius (r + a + 3) * ((2 : ℝ) ^ b * dyadicRadius b) := by
                    ring
                _ = dyadicRadius (r + a + 3) := by
                    rw [two_pow_mul_dyadicRadius, mul_one]
      have h4 := dist_triangle (rationalEuclideanPoint (g (p₀, r + a + 3)))
        (f (rationalEuclideanPoint p₀)) (rationalEuclideanPoint q')
      have h5 := dist_triangle (f (rationalEuclideanPoint p₀)) (f x)
        (rationalEuclideanPoint q')
      have h6 := dist_comm (rationalEuclideanPoint q') (f x)
      have hpos := dyadicRadius_pos (r + a + 3)
      linarith
    -- the chosen point is the head of the nonempty candidate list
    have hne : cands ≠ [] := List.ne_nil_of_mem hpass
    have hhead : cands.headI ∈ cands := by
      obtain ⟨p, l, hpl⟩ := List.exists_cons_of_ne_nil hne
      rw [hpl]
      exact List.mem_cons_self
    have hmemf : ∀ p ∈ cands, dist (rationalEuclideanPoint (g (p, r + a + 3)))
        (rationalEuclideanPoint q') < dyadicRadius (r + a + 1) := by
      intro p hpc
      rw [hcands, biLipCandidates, List.mem_filter, decide_eq_true_eq,
        ← dist_rationalEuclideanPoint_lt_iff _ _ hthr_pos, hthr_cast] at hpc
      exact hpc.2
    set p := (biLipCandidates m d B a b g q' r).headI with hp
    have htest : dist (rationalEuclideanPoint (g (p, r + a + 3)))
        (rationalEuclideanPoint q') < dyadicRadius (r + a + 1) :=
      hmemf p hhead
    have h1 := hgf p (r + a + 3)
    have h4 := dist_triangle (f (rationalEuclideanPoint p))
      (rationalEuclideanPoint (g (p, r + a + 3))) (f x)
    have h5 := dist_triangle (rationalEuclideanPoint (g (p, r + a + 3)))
      (rationalEuclideanPoint q') (f x)
    have h6 := dist_comm (rationalEuclideanPoint (g (p, r + a + 3)))
      (f (rationalEuclideanPoint p))
    have himg : dist (f (rationalEuclideanPoint p)) (f x) <
        6 * dyadicRadius (r + a + 3) := by
      have hpos := dyadicRadius_pos (r + a + 3)
      linarith
    have hanti : dist (rationalEuclideanPoint p) x ≤
        (K : ℝ) * dist (f (rationalEuclideanPoint p)) (f x) :=
      hK.le_mul_dist _ _
    have hsplit : dyadicRadius (r + a + 3) =
        dyadicRadius r * dyadicRadius a * dyadicRadius 3 := by
      rw [show r + a + 3 = (r + a) + 3 by omega, dyadicRadius_add',
        dyadicRadius_add']
    have hthree : dyadicRadius 3 = 1 / 8 := by
      simp only [dyadicRadius]
      norm_num
    have hrpos := dyadicRadius_pos r
    have hapos := dyadicRadius_pos a
    have hKbound : (K : ℝ) * dist (f (rationalEuclideanPoint p)) (f x) ≤
        (2 : ℝ) ^ a * (6 * dyadicRadius (r + a + 3)) :=
      mul_le_mul ha himg.le dist_nonneg (by positivity)
    have hfinal : (2 : ℝ) ^ a * (6 * dyadicRadius (r + a + 3)) =
        (3 / 4) * dyadicRadius r := by
      rw [hsplit, hthree]
      have h2a := two_pow_mul_dyadicRadius a
      calc (2 : ℝ) ^ a * (6 * (dyadicRadius r * dyadicRadius a * (1 / 8)))
          = (3 / 4) * dyadicRadius r * ((2 : ℝ) ^ a * dyadicRadius a) := by ring
        _ = (3 / 4) * dyadicRadius r := by rw [h2a, mul_one]
    show dist (rationalEuclideanPoint
      (biLipCandidates m d B a b g
        (rationalEuclideanVectorDecode d
          (natBits (euclideanCanonicalIndex d i))) r).headI) x < dyadicRadius r
    rw [← hq', ← hp]
    linarith)
  have hr := hrefine (f x) r
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      linarith)
  simp only [List.length_nil, Nat.cast_zero, zero_add] at hstep
  have hlog2' : Real.logb 2 (2 : ℝ) = 1 := by simp
  rw [hlog2'] at hstep
  nlinarith

/-- A rationally computable bi-Lipschitz map does not decrease either
oracle-relative point dimension. N. Lutz (2017), Lemma 4. -/
theorem RationallyComputableMap.pointDimensions_le_of_antilipschitz
    {m d : ℕ} {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    (hf : RationallyComputableMap m d f) {L K : ℝ≥0}
    (hL : LipschitzWith L f) (hK : AntilipschitzWith K f) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    (staticPointDimensions (euclideanPresentation m) A x).1 ≤
      (staticPointDimensions (euclideanPresentation d) A (f x)).1 ∧
    (staticPointDimensions (euclideanPresentation m) A x).2 ≤
      (staticPointDimensions (euclideanPresentation d) A (f x)).2 := by
  obtain ⟨C, -, hC⟩ := hf.precision_le_of_antilipschitz hL hK A x
  exact euclideanPointDimensions_le_of_logarithmic_precision m d A
    x (f x) C hC

/-- **N. Lutz (2017), Lemma 4.** A computable bi-Lipschitz map between
Euclidean spaces preserves both oracle-relative effective point
dimensions: `dim^A (f x) = dim^A x` and `Dim^A (f x) = Dim^A x` for every
oracle `A` and every point `x`. -/
theorem RationallyComputableMap.pointDimensions_eq_of_biLipschitz
    {m d : ℕ} {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    (hf : RationallyComputableMap m d f) {L K : ℝ≥0}
    (hL : LipschitzWith L f) (hK : AntilipschitzWith K f) (A : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    (staticPointDimensions (euclideanPresentation d) A (f x)).1 =
      (staticPointDimensions (euclideanPresentation m) A x).1 ∧
    (staticPointDimensions (euclideanPresentation d) A (f x)).2 =
      (staticPointDimensions (euclideanPresentation m) A x).2 := by
  have h₁ := hf.pointDimensions_le_of_lipschitz hL A x
  have h₂ := hf.pointDimensions_le_of_antilipschitz hL hK A x
  exact ⟨le_antisymm h₁.1 h₂.1, le_antisymm h₁.2 h₂.2⟩

end

end Kolmogorov.PointToSet
