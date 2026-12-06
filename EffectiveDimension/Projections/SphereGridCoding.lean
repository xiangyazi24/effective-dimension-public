/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.SphereGridCodingComputable

/-!
# Effective coding of integer sphere cells

Uniform enumeration and rank descriptions for the closed dyadic shell.
Lutz--Stull, Projection Theorems Using Effective Dimension, Theorem 4.4.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

/-- Integer floor cell of a Euclidean point at scale r.
Lutz--Stull, Theorem 4.4, sphere coding. -/
noncomputable def sphereGridCellOfPoint {m : ℕ}
    (x : EuclideanSpace ℝ (Fin m)) (r : ℕ) : SphereGridCell m :=
  fun i => ⌊x i * (2 : ℝ) ^ r⌋

/-- The rational lower corner decoded from the floor-cell word is the
existing signed dyadic grid point.
Lutz--Stull, Theorem 4.4, grid coding reduction. -/
theorem sphereGridRationalCode_cellOfPoint {m : ℕ}
    (x : EuclideanSpace ℝ (Fin m)) (r : ℕ) :
    sphereGridRationalCode m
      (sphereGridCellWord (sphereGridCellOfPoint x r), r) =
      rationalEuclideanVectorCode m (realDyadicGrid x r) := by
  change rationalEuclideanVectorCode m
      (fun i : Fin m =>
        ((sphereGridDecodedCell m
          (sphereGridCellWord (sphereGridCellOfPoint x r)) i : ℤ) : ℚ) /
          (2 : ℚ) ^ r) =
      rationalEuclideanVectorCode m (realDyadicGrid x r)
  apply congrArg (rationalEuclideanVectorCode m)
  funext i
  simp [sphereGridCellOfPoint, realDyadicGrid, realDyadicFloor,
    sphereGridDecodedCell_word]

private theorem sphereGridNearAbs_bounds_real
    (z : ℝ) (k : ℤ) (hk : (k : ℝ) ≤ z) (hz : z ≤ (k : ℝ) + 1) :
    (sphereGridNearAbs k : ℝ) ≤ |z| ∧
      |z| ≤ sphereGridNearAbs k + 1 := by
  by_cases hnon : 0 ≤ k
  · have hnear := sphereGridNearAbs_of_nonneg k hnon
    have hInt : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hnon
    have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast hInt
    have hz0 : 0 ≤ z := by
      have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast hnon
      linarith only [hk, hk0]
    rw [hnear, abs_of_nonneg hz0, hcast]
    constructor <;> linarith only [hk, hz]
  · have hneg : k < 0 := lt_of_not_ge hnon
    have hnear := sphereGridNearAbs_of_neg k hneg
    have hInt : (((-k - 1).toNat : ℕ) : ℤ) = -k - 1 :=
      Int.toNat_of_nonneg (by omega)
    have hcast : (((-k - 1).toNat : ℕ) : ℝ) =
        -(k : ℝ) - 1 := by exact_mod_cast hInt
    have hkone : k + 1 ≤ 0 := by omega
    have hkoneReal : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast hkone
    have hz0 : z ≤ 0 := by linarith only [hz, hkoneReal]
    rw [hnear, abs_of_nonpos hz0, hcast]
    constructor <;> linarith only [hk, hz]

/-- The floor cell of a unit-sphere point passes the closed-box shell
test at every scale. Lutz--Stull, Theorem 4.4, sphere coding. -/
theorem sphereGridCellOfPoint_admissible (d r : ℕ)
    (e : EuclideanSpace ℝ (Fin (d + 1)))
    (he : e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    SphereGridAdmissible r (sphereGridCellOfPoint e r) := by
  let P : ℝ := (2 : ℝ) ^ r
  have hP : 0 < P := by positivity
  have hfloor (i : Fin (d + 1)) :
      ((sphereGridCellOfPoint e r i : ℤ) : ℝ) ≤ e i * P ∧
        e i * P ≤ ((sphereGridCellOfPoint e r i : ℤ) : ℝ) + 1 := by
    constructor
    · dsimp [sphereGridCellOfPoint]
      exact Int.floor_le _
    · dsimp [sphereGridCellOfPoint]
      exact (Int.lt_floor_add_one _).le
  have hcoord (i : Fin (d + 1)) :
      (sphereGridNearAbs (sphereGridCellOfPoint e r i) : ℝ) ≤
          |e i * P| ∧
        |e i * P| ≤
          sphereGridNearAbs (sphereGridCellOfPoint e r i) + 1 :=
    sphereGridNearAbs_bounds_real _ _ (hfloor i).1 (hfloor i).2
  have hsphere : ∑ i : Fin (d + 1), (e i) ^ 2 = 1 := by
    have hnorm : ‖e‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using he
    have hsq := PiLp.norm_sq_eq_of_L2
      (fun _ : Fin (d + 1) => ℝ) e
    rw [hnorm, one_pow] at hsq
    simpa only [Real.norm_eq_abs, sq_abs] using hsq.symm
  have hscaled :
      ∑ i : Fin (d + 1), |e i * P| ^ 2 = P ^ 2 := by
    simp_rw [abs_mul, abs_of_pos hP, mul_pow, sq_abs]
    rw [← Finset.sum_mul, hsphere, one_mul]
  constructor
  · have hsum :
        (sphereGridMinSquare (sphereGridCellOfPoint e r) : ℝ) ≤ P ^ 2 := by
      rw [← hscaled]
      unfold sphereGridMinSquare
      push_cast
      apply Finset.sum_le_sum
      intro i _
      have hi := (hcoord i).1
      nlinarith [abs_nonneg (e i * P)]
    have hreal :
        (sphereGridMinSquare (sphereGridCellOfPoint e r) : ℝ) ≤
          (sphereGridScale r : ℝ) ^ 2 := by
      simpa [P, sphereGridScale] using hsum
    exact_mod_cast hreal
  · have hsum :
        P ^ 2 ≤
          (sphereGridMaxSquare (sphereGridCellOfPoint e r) : ℝ) := by
      rw [← hscaled]
      unfold sphereGridMaxSquare
      push_cast
      apply Finset.sum_le_sum
      intro i _
      have hi := (hcoord i).2
      nlinarith [abs_nonneg (e i * P)]
    have hreal :
        (sphereGridScale r : ℝ) ^ 2 ≤
          (sphereGridMaxSquare (sphereGridCellOfPoint e r) : ℝ) := by
      simpa [P, sphereGridScale] using hsum
    exact_mod_cast hreal

/-- Enumeration rank of an admissible cell is bounded by the
cardinality of the concrete finite sphere-grid family.
Lutz--Stull, Theorem 4.4, index coding. -/
theorem sphereGridCell_enumRank_le_card (m r : ℕ)
    {Q : SphereGridCell m} (hQ : SphereGridAdmissible r Q) :
    enumRank (∅ : Set ℕ) (sphereGridCellRelation m)
        (sphereGridCellRelation_uniformlyRE m)
        (natBits r) (sphereGridCellWord Q) ≤
      (sphereGridCells m r).card := by
  have hbound :
      enumRank (∅ : Set ℕ) (sphereGridCellRelation m)
          (sphereGridCellRelation_uniformlyRE m)
          (natBits r) (sphereGridCellWord Q) ≤
        (sphereGridCells m (decodeBits (natBits r))).card := by
    refine enumRank_le_card (∅ : Set ℕ)
      (sphereGridCellRelation m) (sphereGridCellRelation_uniformlyRE m)
      (sphereGridDecodedCell m)
      (fun a => sphereGridCells m (decodeBits a)) ?_ ?_ (natBits r)
      (sphereGridCellWord Q) ?_
    · intro a w hw
      change sphereGridCellRelation m a w at hw
      exact mem_sphereGridCells.mpr hw.2
    · intro a u v hu hv huv
      change sphereGridCellRelation m a u at hu
      change sphereGridCellRelation m a v at hv
      rcases hu with ⟨hu, _⟩
      rcases hv with ⟨hv, _⟩
      calc
        u = sphereGridCellWord (sphereGridDecodedCell m u) := hu
        _ = sphereGridCellWord (sphereGridDecodedCell m v) := by rw [huv]
        _ = v := hv.symm
    · exact sphereGridCellRelation_word hQ
  have hbits : decodeBits (natBits r) = r := by
    simp [natBits]
  rw [hbits] at hbound
  exact hbound

/-- The one-based enumeration rank of the floor cell of a sphere point
has the codimension-one exponential bound.
Lutz--Stull, Theorem 4.4, sphere index coding. -/
theorem sphereGridCellOfPoint_rank_le (d r : ℕ) (hd : 0 < d)
    (e : EuclideanSpace ℝ (Fin (d + 1)))
    (he : e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    enumRank (∅ : Set ℕ) (sphereGridCellRelation (d + 1))
        (sphereGridCellRelation_uniformlyRE (d + 1))
        (natBits r) (sphereGridCellWord (sphereGridCellOfPoint e r)) ≤
      sphereGridCountingConstant d * 2 ^ (d * r) := by
  have hadm := sphereGridCellOfPoint_admissible d r e he
  exact (sphereGridCell_enumRank_le_card (d + 1) r hadm).trans
    (sphereGridCells_card_le d r hd)

/-- A framed scale/rank description gives the cell word with a uniform
additive constant before all scales and sphere points.
Lutz--Stull, Theorem 4.4, sphere index coding. -/
theorem sphereGridCellWord_rank_complexity (d : ℕ) :
    ∃ c : ℕ, ∀ r (Q : SphereGridCell (d + 1)),
      SphereGridAdmissible r Q →
      oracleComplexity (∅ : Set ℕ) (sphereGridCellWord Q) ≤
        oracleComplexity (∅ : Set ℕ)
          (pairCode (natBits r)
            (natBits
              (enumRank (∅ : Set ℕ)
                (sphereGridCellRelation (d + 1))
                (sphereGridCellRelation_uniformlyRE (d + 1))
                (natBits r) (sphereGridCellWord Q)))) + c := by
  obtain ⟨c, hc⟩ := oracleComplexity_le_framed_enumRank
    (∅ : Set ℕ) (sphereGridCellRelation (d + 1))
    (sphereGridCellRelation_uniformlyRE (d + 1))
  refine ⟨c, ?_⟩
  intro r Q hQ
  exact hc (natBits r) (sphereGridCellWord Q)
    (sphereGridCellRelation_word hQ)

/-- Literal complexity of a framed scale/rank code is bounded by its
bit length plus a logarithmic self-delimiting overhead.
Lutz--Stull, Theorem 4.4, sphere index coding. -/
theorem sphereGridFramedRank_literal :
    ∃ c : ℝ, ∀ r k : ℕ,
      (oracleComplexity (∅ : Set ℕ)
        (pairCode (natBits r) (natBits k)) : ℝ) ≤
      2 * ((Nat.bits r).length : ℝ) +
        ((Nat.bits k).length : ℝ) + 1 +
        2 * Real.logb 2
          (2 * ((Nat.bits r).length : ℝ) +
            ((Nat.bits k).length : ℝ) + 2) + c := by
  obtain ⟨c, hc⟩ := oracleComplexity_le_length_add_log (∅ : Set ℕ)
  refine ⟨c, ?_⟩
  intro r k
  have h := hc (pairCode (natBits r) (natBits k))
  have hlenNat :
      (pairCode (natBits r) (natBits k)).length =
        2 * (Nat.bits r).length + (Nat.bits k).length + 1 := by
    simp only [length_pairCode, natBits]
    omega
  have hlen :
      ((pairCode (natBits r) (natBits k)).length : ℝ) =
        2 * ((Nat.bits r).length : ℝ) +
          ((Nat.bits k).length : ℝ) + 1 := by
    exact_mod_cast hlenNat
  rw [hlen] at h
  convert h using 1; ring

/-- For fixed sphere dimension d, a rank below
C_d 2^(d r) has at most d r + O_d(1) binary digits.
Lutz--Stull, Theorem 4.4, sphere index coding. -/
private theorem sphereGrid_add_two_le_two_pow_succ (n : ℕ) :
    n + 2 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      calc
        n + 1 + 2 ≤ 2 * (n + 2) := by omega
        _ ≤ 2 * 2 ^ (n + 1) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1 + 1) := by rw [pow_succ]; ring

/-- Binary length of the one-based sphere-cell rank is bounded by
the codimension times the scale, up to a dimensional constant.
Lutz--Stull, Theorem 4.4, index coding. -/
theorem sphereGridRank_bits_le (d : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ r k : ℕ,
      0 < k →
      k ≤ sphereGridCountingConstant d * 2 ^ (d * r) →
      ((Nat.bits k).length : ℝ) ≤ d * (r : ℝ) + c := by
  let C : ℝ :=
    Real.logb 2 (sphereGridCountingConstant d + 1 : ℝ) + 2
  have hC : 0 ≤ C := by
    have hc : (1 : ℝ) ≤ sphereGridCountingConstant d + 1 := by
      have hn : (0 : ℝ) ≤ (sphereGridCountingConstant d : ℝ) :=
        Nat.cast_nonneg _
      linarith only [hn]
    have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hc
    dsimp only [C]
    linarith only [hlog]
  refine ⟨C, hC, ?_⟩
  intro r k hk hkbound
  have hlen := length_bits_le_logb_add_one k
  have hpow : 1 ≤ (2 : ℕ) ^ (d * r) := by
    have hpos : 0 < (2 : ℕ) ^ (d * r) := pow_pos (by decide) (d * r)
    omega
  have hkrNat :
      k + 1 ≤ (sphereGridCountingConstant d + 1) * 2 ^ (d * r) := by
    nlinarith only [hkbound, hpow]
  have hkr : (k : ℝ) + 1 ≤
      (sphereGridCountingConstant d + 1 : ℝ) *
        (2 : ℝ) ^ (d * r) := by
    exact_mod_cast hkrNat
  have hlog := Real.logb_le_logb_of_le
    (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < (k : ℝ) + 1) hkr
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
  push_cast at hlog
  dsimp only [C]
  nlinarith only [hlen, hlog]

/-- For fixed d, framed rank codes below the sphere-cell count have
complexity at most d*r + O_d(log(r+2)).
Lutz--Stull, Theorem 4.4, sphere index coding. -/
theorem sphereGridFramedRank_complexity (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r k : ℕ,
      0 < k →
      k ≤ sphereGridCountingConstant d * 2 ^ (d * r) →
      (oracleComplexity (∅ : Set ℕ)
        (pairCode (natBits r) (natBits k)) : ℝ) ≤
        d * (r : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cLit, hLit⟩ := sphereGridFramedRank_literal
  obtain ⟨cRank, hcRank0, hRank⟩ := sphereGridRank_bits_le d
  let Ld := Real.logb 2 ((d : ℝ) + 4)
  let Lc := Real.logb 2 (cRank + 5)
  let C : ℝ := max (32 + |cLit| + cRank + 4 * Ld + 4 * Lc) 1
  have hC : 0 ≤ C := le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro r k hk hkbound
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hkbits := hRank r k hk hkbound
  have hrbits := length_bits_le_logb_add_one r
  have hLd : 0 ≤ Ld := by
    dsimp only [Ld]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith only [hd0]
  have hLc : 0 ≤ Lc := by
    dsimp only [Lc]
    exact Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by linarith only [hcRank0])
  have hL : 1 ≤ L := by
    dsimp [L]
    calc
      1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 ((r : ℝ) + 2) :=
        Real.logb_le_logb_of_le (by norm_num)
          (by norm_num) (by have h : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith)
  have hrlog :
      Real.logb 2 ((r : ℝ) + 1) ≤ L := by
    dsimp [L]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    linarith
  have hrbitsL : ((Nat.bits r).length : ℝ) ≤ L + 1 := by
    linarith only [hrbits, hrlog]
  have hlogr : L ≤ (r : ℝ) + 1 := by
    have hp : (r : ℝ) + 2 ≤ (2 : ℝ) ^ (r + 1) := by
      exact_mod_cast sphereGrid_add_two_le_two_pow_succ r
    dsimp [L]
    calc
      Real.logb 2 ((r : ℝ) + 2) ≤ Real.logb 2 ((2 : ℝ) ^ (r + 1)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hp
      _ = (r : ℝ) + 1 := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        push_cast
        ring
  have hpair :
      2 * ((Nat.bits r).length : ℝ) +
          ((Nat.bits k).length : ℝ) + 2 ≤
        ((d : ℝ) + 4) * ((r : ℝ) + 2) + cRank + 4 := by
    nlinarith only [hrbitsL, hkbits, hlogr,
      Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) r]
  let X := ((d : ℝ) + 4) * ((r : ℝ) + 2)
  have hX : 1 ≤ X := by
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hdr := mul_nonneg hd0 hr0
    dsimp [X]
    nlinarith
  have hprod : cRank + 4 ≤ X * (cRank + 4) := by
    have h := mul_le_mul_of_nonneg_right hX
      (show (0 : ℝ) ≤ cRank + 4 by linarith only [hcRank0])
    nlinarith only [h]
  have hdom :
      2 * ((Nat.bits r).length : ℝ) +
        ((Nat.bits k).length : ℝ) + 2 ≤ X * (cRank + 5) := by
    dsimp only [X] at hprod hpair ⊢
    nlinarith only [hpair, hprod]
  have hlogPair :
      Real.logb 2
          (2 * ((Nat.bits r).length : ℝ) +
            ((Nat.bits k).length : ℝ) + 2) ≤
        Ld + L + Lc := by
    calc
      Real.logb 2
          (2 * ((Nat.bits r).length : ℝ) +
            ((Nat.bits k).length : ℝ) + 2) ≤
          Real.logb 2 (X * (cRank + 5)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hdom
      _ = Ld + L + Lc := by
        dsimp only [X, Ld, L, Lc]
        rw [Real.logb_mul (by positivity) (by positivity),
          Real.logb_mul (by positivity) (by positivity)]
  have hlit := hLit r k
  have hCmain : 32 + |cLit| + cRank + 4 * Ld + 4 * Lc ≤ C :=
    le_max_left _ _
  have hcLit : cLit ≤ |cLit| := le_abs_self cLit
  have hcoef : (4 : ℝ) ≤ C := by
    linarith only [hCmain, abs_nonneg cLit, hcRank0, hLd, hLc]
  have hscaled := mul_le_mul_of_nonneg_right hcoef
    (show (0 : ℝ) ≤ L by linarith only [hL])
  have hconst : cRank + cLit + 4 + 2 * Ld + 2 * Lc ≤ C := by
    linarith only [hCmain, hcLit, hLd, hLc]
  dsimp only [L] at hscaled hlogPair hrbitsL
  linarith only [hlit, hkbits, hrbitsL, hlogPair, hscaled, hconst]

/-- A point on the unit sphere in ambient dimension d+1 has
unrelativized precision complexity at most
d*r + O_d(log(r+2)), uniformly in the point and precision.
Equivalently, with ambient dimension n=d+1, the coefficient is
(n-1)r. Lutz--Stull, Theorem 4.4, sphere-grid coding ingredient. -/
theorem sphere_precisionComplexity_upper (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (e : EuclideanSpace ℝ (Fin (d + 1))) (r : ℕ),
        e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
        (precisionComplexityNat (euclideanPresentation (d + 1))
          (∅ : Set ℕ) e (dyadicRadius r) : ℝ) ≤
          d * (r : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cRank, hcRank⟩ := sphereGridCellWord_rank_complexity d
  obtain ⟨CRank, hCRank0, hCRank⟩ := sphereGridFramedRank_complexity d
  obtain ⟨cGrid, hcGrid⟩ := sphereGridRationalCode_complexity (d + 1)
  let shift : ℕ := dyadicGridShift (d + 1)
  let C : ℝ :=
    (CRank + 2) * ((shift : ℝ) + 4) +
      ((d : ℝ) + 1) * ((shift : ℝ) + 1) +
      |cGrid| + (cRank : ℝ) + 16
  have hC : 0 ≤ C := by
    dsimp only [C]
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hs0 : (0 : ℝ) ≤ shift := Nat.cast_nonneg shift
    positivity
  refine ⟨C, hC, ?_⟩
  intro e r he
  let R : ℕ := r + shift
  let Q := sphereGridCellOfPoint e R
  let rank := enumRank (∅ : Set ℕ)
    (sphereGridCellRelation (d + 1))
    (sphereGridCellRelation_uniformlyRE (d + 1))
    (natBits R) (sphereGridCellWord Q)
  have hQ : SphereGridAdmissible R Q := by
    dsimp only [Q, R]
    exact sphereGridCellOfPoint_admissible d (r + shift) e he
  have hrankPos : 0 < rank := by
    apply enumRank_pos
    simpa only [R] using
      (sphereGridCellRelation_word (m := d + 1) (r := R) hQ)
  have hrankBound :
      rank ≤ sphereGridCountingConstant d * 2 ^ (d * R) := by
    dsimp only [rank, Q, R]
    exact sphereGridCellOfPoint_rank_le d (r + shift) hd e he
  have hcell := hcRank R Q hQ
  have hframe := hCRank R rank hrankPos hrankBound
  have hcellNat :
      (oracleComplexity (∅ : Set ℕ) (sphereGridCellWord Q) : ℝ) ≤
        (oracleComplexity (∅ : Set ℕ)
          (pairCode (natBits R) (natBits rank)) : ℝ) +
          (cRank : ℝ) := by
    exact_mod_cast hcell
  have hcellReal :
      (oracleComplexity (∅ : Set ℕ) (sphereGridCellWord Q) : ℝ) ≤
        (d : ℝ) * (R : ℝ) +
          CRank * Real.logb 2 ((R : ℝ) + 2) + CRank + cRank := by
    linarith only [hcellNat, hframe]
  have hrcode := hcGrid (sphereGridCellWord Q) R
  have hgrid :
      precisionComplexityNat (euclideanPresentation (d + 1))
          (∅ : Set ℕ) e (dyadicRadius r) ≤
        oracleComplexity (∅ : Set ℕ)
          (sphereGridRationalCode (d + 1)
            (sphereGridCellWord Q, R)) := by
    rw [sphereGridRationalCode_cellOfPoint]
    exact euclideanPrecisionComplexity_le_fineGridCode
      (∅ : Set ℕ) e r
  have hgridReal :
      (precisionComplexityNat (euclideanPresentation (d + 1))
          (∅ : Set ℕ) e (dyadicRadius r) : ℝ) ≤
        (oracleComplexity (∅ : Set ℕ)
          (sphereGridRationalCode (d + 1)
            (sphereGridCellWord Q, R)) : ℝ) := by
    exact_mod_cast hgrid
  have hbase :
      (precisionComplexityNat (euclideanPresentation (d + 1))
          (∅ : Set ℕ) e (dyadicRadius r) : ℝ) ≤
        (d : ℝ) * (R : ℝ) +
          CRank * Real.logb 2 ((R : ℝ) + 2) + CRank + cRank +
          2 * Real.logb 2 ((R : ℝ) + 1) + cGrid := by
    linarith only [hgridReal, hcellReal, hrcode]
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 1 ≤ L := by
    dsimp only [L]
    calc
      1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 ((r : ℝ) + 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num)
          (by have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith)
  have hRcast : (R : ℝ) = (r : ℝ) + (shift : ℝ) := by
    simp only [R, Nat.cast_add]
  have hRprod :
      (d : ℝ) * (R : ℝ) =
        (d : ℝ) * (r : ℝ) + (d : ℝ) * (shift : ℝ) := by
    calc
      (d : ℝ) * (R : ℝ) =
          (d : ℝ) * ((r : ℝ) + (shift : ℝ)) := by rw [hRcast]
      _ = (d : ℝ) * (r : ℝ) + (d : ℝ) * (shift : ℝ) :=
        mul_add _ _ _
  have hRlog :
      Real.logb 2 ((R : ℝ) + 2) ≤
        L + Real.logb 2 ((shift : ℝ) + 2) := by
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hs0 : (0 : ℝ) ≤ shift := Nat.cast_nonneg shift
    have hm := mul_nonneg hr0 hs0
    have hdom :
        (R : ℝ) + 2 ≤ ((r : ℝ) + 2) * ((shift : ℝ) + 2) := by
      rw [hRcast]
      nlinarith only [hr0, hs0, hm]
    dsimp only [L]
    calc
      Real.logb 2 ((R : ℝ) + 2) ≤
          Real.logb 2 (((r : ℝ) + 2) * ((shift : ℝ) + 2)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hdom
      _ = Real.logb 2 ((r : ℝ) + 2) +
          Real.logb 2 ((shift : ℝ) + 2) := by
        rw [Real.logb_mul (by positivity) (by positivity)]
  have hlog1 :
      Real.logb 2 ((R : ℝ) + 1) ≤
        Real.logb 2 ((R : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    linarith
  have hshiftlog :
      Real.logb 2 ((shift : ℝ) + 2) ≤ (shift : ℝ) + 1 := by
    have hp : (shift : ℝ) + 2 ≤ (2 : ℝ) ^ (shift + 1) := by
      exact_mod_cast sphereGrid_add_two_le_two_pow_succ shift
    calc
      Real.logb 2 ((shift : ℝ) + 2) ≤
          Real.logb 2 ((2 : ℝ) ^ (shift + 1)) :=
        Real.logb_le_logb_of_le (by norm_num)
          (by positivity : (0 : ℝ) < (shift : ℝ) + 2) hp
      _ = (shift : ℝ) + 1 := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        push_cast
        ring
  have hlogUpper :
      Real.logb 2 ((R : ℝ) + 2) ≤ L + (shift : ℝ) + 2 := by
    linarith only [hRlog, hshiftlog]
  have hlogMult := mul_le_mul_of_nonneg_left hlogUpper
    (show (0 : ℝ) ≤ CRank + 2 by linarith only [hCRank0])
  have hlogComb :
      CRank * Real.logb 2 ((R : ℝ) + 2) +
          2 * Real.logb 2 ((R : ℝ) + 1) ≤
        (CRank + 2) * Real.logb 2 ((R : ℝ) + 2) := by
    have h := mul_le_mul_of_nonneg_left hlog1 (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith only [h]
  have hestimate :
      (precisionComplexityNat (euclideanPresentation (d + 1))
          (∅ : Set ℕ) e (dyadicRadius r) : ℝ) ≤
        (d : ℝ) * (r : ℝ) + (CRank + 2) * L +
          (CRank + 2) * ((shift : ℝ) + 2) +
          CRank + cRank + cGrid + (d : ℝ) * (shift : ℝ) := by
    nlinarith only [hbase, hlogComb, hlogMult, hRprod]
  have hcoef : CRank + 2 ≤ C := by
    have hs0 : (0 : ℝ) ≤ shift := Nat.cast_nonneg shift
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hmul : 0 ≤ (CRank + 2) * ((shift : ℝ) + 3) :=
      mul_nonneg (by linarith only [hCRank0]) (by positivity)
    have hdprod : 0 ≤ ((d : ℝ) + 1) * ((shift : ℝ) + 1) :=
      mul_nonneg (by linarith only [hd0]) (by linarith only [hs0])
    dsimp only [C]
    have hcR : (0 : ℝ) ≤ (cRank : ℝ) := Nat.cast_nonneg cRank
    nlinarith only [hmul, hdprod, abs_nonneg cGrid, hcR]
  have hconst :
      (CRank + 2) * ((shift : ℝ) + 2) + CRank + cRank +
        |cGrid| + (d : ℝ) * (shift : ℝ) ≤ C := by
    have hs0 : (0 : ℝ) ≤ shift := Nat.cast_nonneg shift
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    dsimp only [C]
    nlinarith only [hCRank0, hs0, hd0]
  have hscaled := mul_le_mul_of_nonneg_right hcoef
    (show (0 : ℝ) ≤ L by linarith only [hL])
  linarith only [hestimate, hscaled, hconst, le_abs_self cGrid]

end Kolmogorov.PointToSet
