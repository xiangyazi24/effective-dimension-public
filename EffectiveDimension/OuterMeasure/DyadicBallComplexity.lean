/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.DyadicCoding

/-! # Complexity transport between intersecting dyadic balls and cubes -/

namespace Kolmogorov.PointToSet

open ComputableReals
open scoped ENNReal

private noncomputable def offsetCorner {n : ℕ} (s : ℕ) (m : Fin n → ℤ) :
    Fin n → ℚ := fun i => (m i : ℚ) / (2 : ℚ)^s

private theorem offsetCorner_mem {n : ℕ} (s : ℕ) (m : Fin n → ℤ) :
    rationalEuclideanPoint (offsetCorner s m) ∈ dyadicCube s m := by
  rw [mem_dyadicCube_iff]
  intro i
  simp only [rationalEuclideanPoint_apply, offsetCorner, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_pow, Rat.cast_ofNat]
  rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ)^s ≠ 0)]
  exact ⟨le_rfl, by linarith⟩

private noncomputable def offsetGrid {n : ℕ} (d : Fin n → ℤ) (q : Fin n → ℚ) (s : ℕ) :
    Fin n → ℚ := fun i => rationalDyadicFloor (q i) s + (d i : ℚ) * (1 / (2 : ℚ)^s)

private theorem offsetGrid_eq {n : ℕ} (d : Fin n → ℤ) (q : Fin n → ℚ) (s : ℕ) :
    offsetGrid d q s =
      offsetCorner s (fun i => dyadicCubeAddress s (rationalEuclideanPoint q) i + d i) := by
  funext i
  have h : ⌊q i * (2 : ℚ)^s⌋ = dyadicCubeAddress s (rationalEuclideanPoint q) i := by
    rw [← Rat.floor_cast (α := ℝ)]
    simp [dyadicCubeAddress, rationalEuclideanPoint_apply, mul_comm]
  simp only [offsetGrid, rationalDyadicFloor, h, offsetCorner, Int.cast_add]
  ring

private theorem offsetReciprocal_computable : Computable (fun r : ℕ => 1 / (2 : ℚ)^r) := by
  refine computable_of_num_den (Computable.const (1 : ℤ)) comp_pow
    (fun r => pow_pos (by decide) r) (fun r => ?_)
  simp only [Int.cast_one, Nat.cast_pow, Nat.cast_ofNat]

private theorem offsetGrid_comp_vector {α : Type*} [Primcodable α] {n : ℕ}
    (f : α → Fin n → ℚ) (hf : ∀ j : Fin n, Computable (fun a => f a j)) :
    Computable f := by
  have hv : Computable (fun a : α => List.Vector.ofFn (fun j : Fin n => f a j)) :=
    Computable.vector_ofFn hf
  have h := Primrec.vector_get'.to_comp.comp hv
  exact h.of_eq (fun a => by
    funext j
    simp only [List.Vector.get_ofFn])

private theorem offsetGrid_coord_computable {n : ℕ} (d : Fin n → ℤ) (i : Fin n) :
    Computable (fun p : (Fin n → ℚ) × ℕ => offsetGrid d p.1 p.2 i) := by
  have hq : Computable (fun p : (Fin n → ℚ) × ℕ => p.1 i) :=
    Computable.fin_app.comp Computable.fst (Computable.const i)
  have hs : Computable (fun p : (Fin n → ℚ) × ℕ => p.2) := Computable.snd
  have hfloor := rationalDyadicFloor_computable.comp (hq.pair hs)
  have hscale := offsetReciprocal_computable.comp hs
  have ho := computable₂_ratMul.comp (Computable.const (d i : ℚ)) hscale
  exact computable₂_ratAdd.comp hfloor ho

private theorem offsetGrid_computable {n : ℕ} (d : Fin n → ℤ) :
    Computable (fun p : (Fin n → ℚ) × ℕ => offsetGrid d p.1 p.2) :=
  offsetGrid_comp_vector _ (offsetGrid_coord_computable d)

private noncomputable def offsetRecode {n : ℕ} (d : Fin n → ℤ) (j : ℕ)
    (z : BitString) : BitString :=
  rationalEuclideanVectorCode n
    (offsetGrid d (rationalEuclideanVectorDecode n (decodeFirst z)) (decodeBits (decodeSecond z) + j))

private theorem offsetRecode_computable {n : ℕ} (d : Fin n → ℤ) (j : ℕ) :
    Computable (offsetRecode d j) := by
  have hq : Computable (fun z : BitString => rationalEuclideanVectorDecode n (decodeFirst z)) :=
    (rationalEuclideanVectorDecode_computable n).comp decodeFirst_computable
  have hr : Computable (fun z : BitString => decodeBits (decodeSecond z)) :=
    decodeBits_computable.comp decodeSecond_computable
  have hs : Computable (fun z : BitString => decodeBits (decodeSecond z) + j) :=
    Computable₂.comp Primrec.nat_add.to_comp hr (Computable.const j)
  have hg := (offsetGrid_computable d).comp (hq.pair hs)
  exact (rationalEuclideanVectorCode_computable n).comp hg

private theorem offsetGrid_KP_le {n : ℕ} (U : Map) (hU : IsOptimalPrefixConditional U)
    (d : Fin n → ℤ) (j : ℕ) :
    ∃ c : ℕ, ∀ (q : Fin n → ℚ) (r : ℕ),
      KPPlain U (rationalEuclideanVectorCode n (offsetGrid d q (r + j))) ≤
        KPPlain U (rationalEuclideanVectorCode n q) + KPPlain U (natBits r) + c := by
  obtain ⟨a, ha⟩ := KPPlain_map_le U hU (offsetRecode d j) (offsetRecode_computable d j)
  obtain ⟨b, hb⟩ := KPPair_le_KPPlain_add_KPPlain U hU
  refine ⟨b + a, fun q r => ?_⟩
  let x := rationalEuclideanVectorCode n q
  let y := natBits r
  have he : offsetRecode d j (pairCode x y) =
      rationalEuclideanVectorCode n (offsetGrid d q (r + j)) := by
    have hr : decodeBits (natBits r) = r := decodeBits_natBits r
    simp only [offsetRecode, x, y, decodeFirst_pairCode, decodeSecond_pairCode,
      rationalEuclideanVectorDecode_code, hr]
  rw [← he]
  calc
    _ ≤ KPPair U x y + (a : ENat) := ha _
    _ ≤ (KPPlain U x + KPPlain U y + (b : ENat)) + a :=
      add_le_add_left (hb x y) _
    _ = _ := by dsimp [x, y]; push_cast; ac_rfl

private theorem offsetGrid_KP_le_uniform {n : ℕ} (U : Map)
    (hU : IsOptimalPrefixConditional U) (K j : ℕ) :
    ∃ c : ℕ, ∀ (d : Fin n → ℤ), (∀ i, |d i| ≤ (K : ℤ)) →
      ∀ (q : Fin n → ℚ) (r : ℕ),
        KPPlain U (rationalEuclideanVectorCode n (offsetGrid d q (r + j))) ≤
          KPPlain U (rationalEuclideanVectorCode n q) + KPPlain U (natBits r) + c := by
  classical
  let S : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(K : ℤ)) (K : ℤ)
  choose c hc using (fun d : Fin n → ℤ => offsetGrid_KP_le U hU d j)
  refine ⟨S.sup c, fun d hd q r => (hc d q r).trans ?_⟩
  have hm : d ∈ S := by
    simp only [S, Fintype.mem_piFinset, Finset.mem_Icc]
    exact fun i => abs_le.mp (hd i)
  have hsup : c d ≤ S.sup c := Finset.le_sup hm
  gcongr

private theorem rationalSetComplexity_le_of_point_transport
    {n : ℕ} (U : Map) {S T : Set (EuclideanSpace ℝ (Fin n))} (a : ENat)
    (h : ∀ q : Fin n → ℚ, rationalEuclideanPoint q ∈ S →
      ∃ p : Fin n → ℚ, rationalEuclideanPoint p ∈ T ∧
        KPPlain U (rationalEuclideanVectorCode n p) ≤
          KPPlain U (rationalEuclideanVectorCode n q) + a) :
    rationalSetComplexity U T ≤ rationalSetComplexity U S + a := by
  by_cases he : Nonempty {q : Fin n → ℚ // rationalEuclideanPoint q ∈ S}
  · let _ : Nonempty {q : Fin n → ℚ // rationalEuclideanPoint q ∈ S} := he
    let f (q : {q : Fin n → ℚ // rationalEuclideanPoint q ∈ S}) :=
      KPPlain U (rationalEuclideanVectorCode n q.1)
    obtain ⟨q, hq⟩ := ENat.exists_eq_iInf f
    have heq : rationalSetComplexity U S = ⨅ q, f q := by
      exact (iInf_subtype'' {q : Fin n → ℚ | rationalEuclideanPoint q ∈ S} _).symm
    obtain ⟨p, hp, hk⟩ := h q.1 q.2
    rw [heq, ← hq]
    exact (iInf_le_of_le p (iInf_le _ hp)).trans hk
  · have hs (q : Fin n → ℚ) : rationalEuclideanPoint q ∉ S := fun hq => he ⟨⟨q, hq⟩⟩
    have heq : rationalSetComplexity U S = ⊤ := by simp [rationalSetComplexity, hs]
    simp [heq]

private theorem address_gap_le_of_scaled_coord {n : ℕ} (s : ℕ) (K : ℤ)
    {a b : EuclideanSpace ℝ (Fin n)} (i : Fin n)
    (h : (2 : ℝ)^s * |a i - b i| ≤ (K : ℝ)) :
    |dyadicCubeAddress s a i - dyadicCubeAddress s b i| ≤ K := by
  have hp : 0 < (2 : ℝ)^s := by positivity
  rw [← abs_of_pos hp, ← abs_mul, mul_sub, abs_le] at h
  have h₁ := Int.floor_mono
    (show (2 : ℝ)^s * a i ≤ (2 : ℝ)^s * b i + (K : ℝ) by linarith only [h.2])
  have h₂ := Int.floor_mono
    (show (2 : ℝ)^s * b i ≤ (2 : ℝ)^s * a i + (K : ℝ) by linarith only [h.1])
  rw [Int.floor_add_intCast] at h₁ h₂
  unfold dyadicCubeAddress
  rw [abs_le]
  omega

private theorem address_gap_le_of_same_cube {n r : ℕ} {m : Fin n → ℤ}
    {a b : EuclideanSpace ℝ (Fin n)} (ha : a ∈ dyadicCube r m) (hb : b ∈ dyadicCube r m)
    (j : ℕ) (i : Fin n) :
    |dyadicCubeAddress (r + j) a i - dyadicCubeAddress (r + j) b i| ≤ (2 : ℤ)^j := by
  apply address_gap_le_of_scaled_coord
  refine (mul_le_mul_of_nonneg_left (abs_coord_sub_lt_of_mem_dyadicCube ha hb i).le
    (by positivity)).trans ?_
  rw [Int.cast_pow, Int.cast_ofNat, pow_add]
  field_simp
  exact le_rfl

private theorem dyadic_precision_le_add_scale
    {n : ℕ} (U : Map) (hU : IsOptimalPrefixConditional U) (j K : ℕ) :
    ∃ c : ℕ, ∀ (S T : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ) (m : Fin n → ℤ),
      dyadicCube (r + j) m ⊆ T →
      (∀ q : Fin n → ℚ, rationalEuclideanPoint q ∈ S →
        ∀ i, |m i - dyadicCubeAddress (r + j) (rationalEuclideanPoint q) i| ≤ (K : ℤ)) →
      rationalSetComplexity U T ≤ rationalSetComplexity U S + KPPlain U (natBits r) + c := by
  obtain ⟨c, hc⟩ := offsetGrid_KP_le_uniform (n := n) U hU K j
  refine ⟨c, fun S T r m hT hnear => ?_⟩
  rw [add_assoc]
  apply rationalSetComplexity_le_of_point_transport
  intro q hq
  let d := fun i => m i - dyadicCubeAddress (r + j) (rationalEuclideanPoint q) i
  refine ⟨offsetGrid d q (r + j), hT ?_, ?_⟩
  · rw [offsetGrid_eq]
    convert offsetCorner_mem (r + j) m using 3
    funext i
    dsimp [d]
    omega
  · rw [← add_assoc]
    exact hc d (hnear q hq) q r

/-- Scale-offset form of Lutz–Lutz Lemma 4.7 in the ball-to-cube direction:
from a ball description one can describe any intersecting cube, paying for
the ball's precision once and a constant depending on the offset and dimension. -/
theorem rationalSetComplexity_dyadicCube_le_ball_add_scale
    (n k : ℕ) (U : Map) (hU : IsOptimalPrefixConditional U) :
    ∃ c : ℕ, ∀ (r : ℕ) (m : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)),
      (dyadicCube (r + k) m ∩ Metric.ball x (1 / (2 : ℝ)^r)).Nonempty →
      rationalSetComplexity U (dyadicCube (r + k) m) ≤
        rationalSetComplexity U (Metric.ball x (1 / (2 : ℝ)^r)) + KPPlain U (natBits r) + c := by
  obtain ⟨c, hc⟩ := dyadic_precision_le_add_scale (n := n) U hU k (2^k + 2^k)
  refine ⟨c, fun r m x he => hc _ _ r m (fun _ hy => hy) ?_⟩
  intro q hq i
  have hy := abs_sub_dyadicCubeAddress_le_of_inter_ball r k he i
  have hq' := abs_sub_dyadicCubeAddress_le_of_inter_ball r k
    ⟨rationalEuclideanPoint q, mem_dyadicCube_address _ _, hq⟩ i
  push_cast
  rw [show m i - dyadicCubeAddress (r + k) (rationalEuclideanPoint q) i =
    (m i - dyadicCubeAddress (r + k) x i) +
      -(dyadicCubeAddress (r + k) (rationalEuclideanPoint q) i - dyadicCubeAddress (r + k) x i)
    by omega]
  exact (abs_add_le _ _).trans (add_le_add hy (by rwa [abs_neg]))

/-- Scale-offset form of Lutz–Lutz Lemma 4.7 in the cube-to-ball direction.
The constant is uniform over all translated cubes, ball centers and scales. -/
theorem rationalSetComplexity_ball_le_dyadicCube_add_scale
    (n k : ℕ) (U : Map) (hU : IsOptimalPrefixConditional U) :
    ∃ c : ℕ, ∀ (r : ℕ) (m : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)),
      (dyadicCube (r + k) m ∩ Metric.ball x (1 / (2 : ℝ)^r)).Nonempty →
      rationalSetComplexity U (Metric.ball x (1 / (2 : ℝ)^r)) ≤
        rationalSetComplexity U (dyadicCube (r + k) m) + KPPlain U (natBits r) + c := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (n : ℝ) < (2 : ℝ)^j :=
    pow_unbounded_of_one_lt (n : ℝ) (by norm_num)
  have hn : (n : ℝ) < (2 : ℝ)^(j + k) :=
    hj.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  obtain ⟨c, hc⟩ := dyadic_precision_le_add_scale (n := n) U hU (j + k)
    (2^(j + k) + 2^j)
  refine ⟨c, fun r m x he => hc _ _ r _ (dyadicCube_address_subset_ball r (j + k) hn x) ?_⟩
  obtain ⟨y, hym, hyb⟩ := he
  intro q hq i
  have hy := abs_sub_dyadicCubeAddress_le_of_inter_ball r (j + k)
    ⟨y, mem_dyadicCube_address _ _, hyb⟩ i
  have hz := address_gap_le_of_same_cube hym hq j i
  rw [show r + k + j = r + (j + k) by omega] at hz
  push_cast
  rw [show dyadicCubeAddress (r + (j + k)) x i -
    dyadicCubeAddress (r + (j + k)) (rationalEuclideanPoint q) i =
    -(dyadicCubeAddress (r + (j + k)) y i - dyadicCubeAddress (r + (j + k)) x i) +
      (dyadicCubeAddress (r + (j + k)) y i -
        dyadicCubeAddress (r + (j + k)) (rationalEuclideanPoint q) i) by omega]
  exact (abs_add_le _ _).trans (add_le_add (by rwa [abs_neg]) hz)

/-- The precision-(r+1) ball inscribed in a precision-r cube has rational
set complexity at most that of the cube plus the precision-r coding loss. -/
theorem rationalSetComplexity_inscribedBall_le_dyadicCube_add_scale
    (n : ℕ) (U : Map) (hU : IsOptimalPrefixConditional U) :
    ∃ c : ℕ, ∀ (r : ℕ) (m : Fin n → ℤ),
      rationalSetComplexity U (Metric.ball (dyadicCubeCenter r m) (1 / (2 : ℝ)^(r + 1))) ≤
        rationalSetComplexity U (dyadicCube r m) + KPPlain U (natBits r) + c := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (n : ℝ) < (2 : ℝ)^j :=
    pow_unbounded_of_one_lt (n : ℝ) (by norm_num)
  obtain ⟨c, hc⟩ := dyadic_precision_le_add_scale (n := n) U hU (1+j) (2^(1+j))
  refine ⟨c, fun r m => ?_⟩
  have hctr : dyadicCubeCenter r m ∈ dyadicCube r m := by
    apply ball_dyadicCubeCenter_succ_subset r m
    apply Metric.mem_ball_self
    positivity
  have hsub := dyadicCube_address_subset_ball (r + 1) j hj (dyadicCubeCenter r m)
  rw [Nat.add_assoc] at hsub
  apply hc _ _ r _ hsub
  intro q hq i
  have he := address_gap_le_of_same_cube hctr hq (1+j) i
  exact_mod_cast he

private theorem offset_complexityWeight_add (a b : ENat) :
    complexityWeight (a + b) = complexityWeight a * complexityWeight b := by
  induction a using ENat.recTopCoe with
  | top => rw [top_add, complexityWeight_top, zero_mul]
  | coe k =>
    induction b using ENat.recTopCoe with
    | top => rw [add_top, complexityWeight_top, mul_zero]
    | coe m => rw [← Nat.cast_add, complexityWeight_coe, complexityWeight_coe,
          complexityWeight_coe, pow_add]

private theorem offset_weight_le_of_complexity {n : ℕ} (U : Map)
    {S T : Set (EuclideanSpace ℝ (Fin n))} {r c : ℕ}
    (h : rationalSetComplexity U T ≤ rationalSetComplexity U S + KPPlain U (natBits r) + c) :
    ((2 : ℝ≥0∞)⁻¹)^c * complexityWeight (KPPlain U (natBits r)) *
      prefixComplexityOuterMeasure U S ≤ prefixComplexityOuterMeasure U T := by
  change _ * _ * rationalSetWeight U S ≤ rationalSetWeight U T
  rw [rationalSetWeight_eq_complexityWeight, rationalSetWeight_eq_complexityWeight]
  have hm := complexityWeight_le_of_le h
  rw [complexityWeight_add_nat, offset_complexityWeight_add] at hm
  exact (by convert hm using 1; ac_rfl)

/-- Quantitative ball-to-cube domination transport (Lutz–Lutz Lemma 4.8):
the ball multiplier is evaluated at r+1 and multiplied by the prefix weight
of the scale and a dimension-dependent constant. -/
theorem prefixComplexityOuterMeasure_cube_domination_of_ball
    {n : ℕ} (U : Map) (hU : IsOptimalPrefixConditional U)
    (μ : MeasureTheory.OuterMeasure (EuclideanSpace ℝ (Fin n))) (b : ℕ → ℝ≥0∞)
    (h : ∀ (r : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      b r * prefixComplexityOuterMeasure U (Metric.ball x (1 / (2 : ℝ)^r)) ≤
        μ (Metric.ball x (1 / (2 : ℝ)^r))) :
    ∃ c : ℕ, ∀ (r : ℕ) (m : Fin n → ℤ),
      b (r+1) * (((2 : ℝ≥0∞)⁻¹)^c * complexityWeight (KPPlain U (natBits r))) *
        prefixComplexityOuterMeasure U (dyadicCube r m) ≤ μ (dyadicCube r m) := by
  obtain ⟨c, hc⟩ := rationalSetComplexity_inscribedBall_le_dyadicCube_add_scale n U hU
  refine ⟨c, fun r m => ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul' le_rfl (offset_weight_le_of_complexity U (hc r m))).trans
    ((h (r+1) (dyadicCubeCenter r m)).trans (μ.mono (ball_dyadicCubeCenter_succ_subset r m)))

/-- Quantitative cube-to-ball domination transport (Lutz–Lutz Lemma 4.8):
choose a dimension-dependent finer cube at the center and pay the prefix
weight of the ball's precision once. -/
theorem prefixComplexityOuterMeasure_ball_domination_of_cube
    {n : ℕ} (U : Map) (hU : IsOptimalPrefixConditional U)
    (μ : MeasureTheory.OuterMeasure (EuclideanSpace ℝ (Fin n))) (b : ℕ → ℝ≥0∞)
    (h : ∀ (r : ℕ) (m : Fin n → ℤ),
      b r * prefixComplexityOuterMeasure U (dyadicCube r m) ≤ μ (dyadicCube r m)) :
    ∃ k c : ℕ, ∀ (r : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      b (r+k) * (((2 : ℝ≥0∞)⁻¹)^c * complexityWeight (KPPlain U (natBits r))) *
        prefixComplexityOuterMeasure U (Metric.ball x (1 / (2 : ℝ)^r)) ≤
          μ (Metric.ball x (1 / (2 : ℝ)^r)) := by
  obtain ⟨k, hk⟩ := exists_dyadicCube_address_subset_ball_offset n
  obtain ⟨c, hc⟩ := rationalSetComplexity_dyadicCube_le_ball_add_scale n k U hU
  refine ⟨k, c, fun r x => ?_⟩
  let m := dyadicCubeAddress (r+k) x
  have hx : x ∈ dyadicCube (r+k) m := mem_dyadicCube_address _ _
  have he : (dyadicCube (r+k) m ∩ Metric.ball x (1 / (2 : ℝ)^r)).Nonempty :=
    ⟨x, hx, hk r x hx⟩
  rw [mul_assoc]
  exact (mul_le_mul' le_rfl (offset_weight_le_of_complexity U (hc r m x he))).trans
    ((h (r+k) m).trans (μ.mono (hk r x)))

end Kolmogorov.PointToSet
