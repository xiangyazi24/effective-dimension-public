/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullProposition38
import EffectiveDimension.Projections.FiedlerStullBlockMaskSource
import EffectiveDimension.Projections.FiedlerStullBlockMaskDirection
import EffectiveDimension.Projections.FiedlerStullBlockMaskCoding

/-! # Fiedler–Stull Proposition 38: aligned source and slope digits -/

namespace Kolmogorov.PointToSet

open scoped ENNReal BigOperators RealInnerProductSpace

noncomputable section

/-- Fiedler–Stull Proposition 38 with the tolerance chosen only from
the lower dimension and the precision ratio. The sufficient-precision
threshold is uniform in the direction. -/
def FiedlerStullProposition38DirectionUniform : Prop :=
  ∀ (d : ℝ) (C : ℕ), 0 < d → 0 < C →
    ∃ γ : ℝ, 0 < γ ∧ ∀ (A : Set ℕ) (x : PlanePoint),
      (staticPointDimensions (euclideanPresentation 2) A x).1 = ENNReal.ofReal d →
      (staticPointDimensions (euclideanPresentation 2) A x).2 < ENNReal.ofReal (d+γ) →
      ∀ (σ ε : ℚ) (D : ℝ), 0 < σ → σ < 1 → (σ : ℝ) < d → 0 < ε → 0 ≤ D →
        ∃ R : ℕ, ∀ (r t : ℕ) (v : PlanePoint), R ≤ r → r ≤ C*t → ‖v‖ = 1 →
          FractionalDirectionProfile A x D (σ : ℝ) t v →
          stullProjectionConditionalInformation A x v r ≤
            pinnedDistancePrecisionProfile A x r - (σ : ℝ)*(r:ℝ) + (ε : ℝ)*(r:ℝ)

/-- The arithmetic cancellation for the aligned digits in Proposition 38. -/
theorem fs38_projection_digit_cancellation (a X Y z : ℝ) :
    projectionScalar (radialSlopeDirection a)
        (lineParameters (X+a*z) (Y-z)) =
      projectionScalar (radialSlopeDirection a) (lineParameters X Y) := by
  simp only [projectionScalar, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial, radialSlopeDirection_zero,
    radialSlopeDirection_one, lineParameters_zero, lineParameters_one]
  ring

private def fs38Active (mask : ℕ → Bool) (r : ℕ) : Finset ℕ :=
  ((List.range r).filter mask).toFinset

private theorem fs38Active_card (mask : ℕ → Bool) (r : ℕ) :
    (fs38Active mask r).card = maskOnCount mask r := by
  exact List.toFinset_card_of_nodup (List.nodup_range.filter mask)

private theorem fs38Active_mem (mask : ℕ → Bool) (r n : ℕ) :
    n ∈ fs38Active mask r ↔ n < r ∧ mask n = true := by
  simp [fs38Active]

private abbrev fs38Rest (mask : ℕ → Bool) (r : ℕ) (deleted : Finset ℕ) :=
  ↥(fs38Active mask r \ deleted) → Bool

private def fs38RestValue {mask : ℕ → Bool} {r : ℕ} {D : Finset ℕ}
    (b : fs38Rest mask r D) : ℝ :=
  ∑ n : ↥(fs38Active mask r \ D), (if b n then (1:ℝ) else 0)/2^(n.val+1)

private theorem fs38_truncated_split (mask b : ℕ → Bool) (r : ℕ) (D : Finset ℕ)
    (hD : D ⊆ fs38Active mask r) (hb : HasCanonicalBinaryExpansion b) :
    (realDyadicFloor (binaryReal (maskedBits mask b)) r : ℝ) =
      fs38RestValue (fun n : ↥(fs38Active mask r \ D) => b n.val) +
      ∑ n ∈ D, (if b n then (1:ℝ) else 0)/2^(n+1) := by
  rw [binaryReal_realDyadicFloor_sum (maskedBits mask b) (maskedBits_canonical mask b hb)]
  push_cast
  let f := fun n : ℕ => (if b n then (1:ℝ) else 0)/2^(n+1)
  have hsub : fs38Active mask r ⊆ Finset.range r := fun n hn =>
    Finset.mem_range.mpr ((fs38Active_mem mask r n).mp hn).1
  have hsum : (∑ n ∈ Finset.range r,
      (if maskedBits mask b n then (1:ℝ) else 0)/2^(n+1)) =
      ∑ n ∈ fs38Active mask r, f n := by
    rw [← Finset.sum_subset hsub (fun n hn hnot => ?_)]
    · apply Finset.sum_congr rfl
      intro n hn
      simp [f, maskedBits, (fs38Active_mem mask r n).mp hn |>.2]
    · have hmask : mask n = false := by
        cases h : mask n
        · rfl
        · exact False.elim (hnot ((fs38Active_mem mask r n).mpr
            ⟨Finset.mem_range.mp hn,h⟩))
      simp [maskedBits, hmask]
  simp only [apply_ite, Rat.cast_one, Rat.cast_zero]
  rw [hsum, ← Finset.sum_sdiff hD]
  congr 1
  unfold fs38RestValue
  exact (Finset.sum_attach _ f).symm

private abbrev fs38Payload (MX MY : ℕ → Bool) (r S m h w k : ℕ) :=
  (fs38Rest MX r (fs38BlockPositions S m h (w+k)) ×
    fs38Rest MY r (fs38BlockPositions S 1 h k)) ×
  ((Fin m → Fin (2^(w+k+1))) × (Fin m → Fin (2^w)))

private def fs38PayloadPoint {MX MY : ℕ → Bool} {r S m h w k : ℕ}
    (P : fs38Payload MX MY r S m h w k) : EuclideanSpace ℝ (Fin 3) :=
  let a := fiedlerStullAlignedBlockSlope m w (fun i => (P.2.2 i).val)
  let X := fs38RestValue P.1.1 +
    ∑ i : Fin m, ((P.2.1 i).val : ℝ)/2^(S+i.val*h+w+k)
  let Y := fs38RestValue P.1.2
  stullProjectionConditionPoint (lineParameters X Y) (radialSlopeDirection a)

private theorem fs38Payload_card (MX MY : ℕ → Bool) (r S m h w k : ℕ)
    (hX : fs38BlockPositions S m h (w+k) ⊆ fs38Active MX r)
    (hY : fs38BlockPositions S 1 h k ⊆ fs38Active MY r)
    (hw : w+k ≤ h) :
    Fintype.card (fs38Payload MX MY r S m h w k) ≤
      2^(maskOnCount MX r+maskOnCount MY r-k+m+m*w) := by
  have hcX := Finset.card_sdiff_add_card_eq_card hX
  have hcY := Finset.card_sdiff_add_card_eq_card hY
  rw [fs38BlockPositions_card _ _ _ _ hw, fs38Active_card] at hcX
  rw [fs38BlockPositions_card _ _ _ _ (show k ≤ h by omega), fs38Active_card,
    one_mul] at hcY
  dsimp only [fs38Payload,fs38Rest]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, Fintype.card_fin, ← Nat.pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have he : (w+k+1)*m = m*(w+k)+m := by ring
  rw [he, Nat.mul_comm w m]
  omega

private theorem fs38Payload_representation
    (MX MY bx bys : ℕ → Bool) (r S m h w k : ℕ)
    (hX : fs38BlockPositions S m h (w+k) ⊆ fs38Active MX r)
    (hY : fs38BlockPositions S 1 h k ⊆ fs38Active MY r)
    (hw : w+k ≤ h) (hh : h = 2*w)
    (hbx : HasCanonicalBinaryExpansion bx) (hby : HasCanonicalBinaryExpansion bys)
    (p : Fin m → ℕ) (hp : ∀ i, p i < 2^w) :
    ∃ P : fs38Payload MX MY r S m h w k,
      fs38PayloadPoint P =
        stullProjectionConditionPoint
          (lineParameters
            (realDyadicFloor (binaryReal (maskedBits MX bx)) r)
            (realDyadicFloor (binaryReal (maskedBits MY bys)) r))
          (radialSlopeDirection (fiedlerStullAlignedBlockSlope m w p)) := by
  let J := fs38DigitWord (fun j => bys (S+j)) k
  let H := fun i : Fin m => fs38DigitWord (fun j => bx (S+i.val*h+j)) (w+k)
  have hJ : J < 2^k := fs38DigitWord_lt _ _
  have hH (i : Fin m) : H i < 2^(w+k) := fs38DigitWord_lt _ _
  have hbound (i : Fin m) : H i + J*p i < 2^(w+k+1) := by
    have hprod : J*p i < 2^k * 2^w := by
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hJ.le)
        (Nat.mul_lt_mul_of_pos_left (hp i) (by positivity))
    rw [← pow_add, add_comm k w] at hprod
    rw [pow_succ]
    have hHi := hH i
    omega
  let P : fs38Payload MX MY r S m h w k :=
    ((fun n => bx n.val, fun n => bys n.val),
      (fun i => ⟨H i+J*p i,hbound i⟩, fun i => ⟨p i,hp i⟩))
  refine ⟨P,?_⟩
  have hXeq := fs38_truncated_split MX bx r _ hX hbx
  rw [fs38BlockPositions_sum bx S m h (w+k) hw] at hXeq
  have hYeq := fs38_truncated_split MY bys r _ hY hby
  rw [fs38BlockPositions_sum bys S 1 h k (show k≤h by omega)] at hYeq
  simp only [Fin.sum_univ_one, Fin.val_zero, zero_mul, add_zero] at hYeq
  change _ = _ + (J:ℝ)/2^(S+k) at hYeq
  change _ = _ + ∑ i : Fin m, (H i:ℝ)/2^(S+i.val*h+(w+k)) at hXeq
  let a := fiedlerStullAlignedBlockSlope m w p
  let z := (J:ℝ)/2^(S+k)
  let X := (realDyadicFloor (binaryReal (maskedBits MX bx)) r : ℝ)
  let Y := (realDyadicFloor (binaryReal (maskedBits MY bys)) r : ℝ)
  have hsum :
      (∑ i : Fin m, ((H i+J*p i : ℕ):ℝ)/2^(S+i.val*h+w+k)) =
      (∑ i : Fin m, (H i:ℝ)/2^(S+i.val*h+(w+k))) + a*z := by
    unfold a z fiedlerStullAlignedBlockSlope
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have he : S+i.val*h+w+k = (i.val*(2*w)+w)+(S+k) := by rw [hh]; omega
    rw [he,pow_add]
    push_cast
    have he' : S+i.val*h+(w+k) = (i.val*(2*w)+w)+(S+k) := by rw [hh]; omega
    rw [he',pow_add]
    ring
  have hX': fs38RestValue P.1.1 +
      ∑ i : Fin m, ((P.2.1 i).val:ℝ)/2^(S+i.val*h+w+k) = X+a*z := by
    change fs38RestValue (fun n : ↥(fs38Active MX r \ fs38BlockPositions S m h (w+k)) =>
      bx n.val) + _ = _
    change _ + (∑ i : Fin m, ((H i+J*p i : ℕ):ℝ)/2^(S+i.val*h+w+k)) = _
    rw [hsum]
    dsimp only [X]
    linarith only [hXeq]
  have hY' : fs38RestValue P.1.2 = Y-z := by
    change fs38RestValue (fun n : ↥(fs38Active MY r \ fs38BlockPositions S 1 h k) =>
      bys n.val) = _
    dsimp only [Y,z]
    linarith only [hYeq]
  change stullProjectionConditionPoint
    (lineParameters (fs38RestValue P.1.1 +
      ∑ i : Fin m, ((P.2.1 i).val:ℝ)/2^(S+i.val*h+w+k)) (fs38RestValue P.1.2))
    (radialSlopeDirection a) =
      stullProjectionConditionPoint (lineParameters X Y) (radialSlopeDirection a)
  rw [hX',hY']
  unfold stullProjectionConditionPoint
  rw [fs38_projection_digit_cancellation]

private abbrev fs38StagePayload (M L j : ℕ) :=
  fs38Payload (fs38SourceMaskX M L) (fs38SourceMaskY M L)
    (fs38StageStart M L (j+1)+3) (fs38StageStart M L j)
    (2^M) (fs38StageWidth L j) (fs38StageWidth L j/2)
    (fs38StageWidth L j/2^L)

private def fs38ProjectionTable (M L j i : ℕ) : BitString :=
  if hi : i < Fintype.card (fs38StagePayload M L j) then
    rationalEuclideanVectorCode 3 (realDyadicGrid
      (fs38PayloadPoint ((Fintype.equivFin (fs38StagePayload M L j)).symm ⟨i,hi⟩))
        (fs38StageStart M L (j+1)+3))
  else []

private theorem fs38_prefix_close (X Y : ℝ) (r : ℕ) :
    dist (lineParameters (realDyadicFloor X r) (realDyadicFloor Y r))
      (lineParameters X Y) ≤ 2*dyadicRadius r := by
  have hx := realDyadicFloor_error X r
  have hy := realDyadicFloor_error Y r
  have h := euclideanAppend_dist_sq (euclideanOne (realDyadicFloor X r))
    (euclideanOne X) (euclideanOne (realDyadicFloor Y r)) (euclideanOne Y)
  rw [euclideanOne_dist,euclideanOne_dist,Real.dist_eq,Real.dist_eq,
    abs_sub_comm (realDyadicFloor X r : ℝ) X, abs_sub_comm (realDyadicFloor Y r : ℝ) Y,
    abs_of_nonneg hx.1,abs_of_nonneg hy.1] at h
  change dist (lineParameters (realDyadicFloor X r) (realDyadicFloor Y r))
    (lineParameters X Y)^2 = _ at h
  have hr := dyadicRadius_pos r
  have hdx := dist_nonneg (x := lineParameters (realDyadicFloor X r) (realDyadicFloor Y r))
    (y := lineParameters X Y)
  nlinarith only [h,hx.1,hx.2,hy.1,hy.2,hr,hdx,
    mul_nonneg hx.1 (sub_nonneg.mpr hx.2.le),
    mul_nonneg hy.1 (sub_nonneg.mpr hy.2.le),
    mul_nonneg hr.le (sub_nonneg.mpr hx.2.le),
    mul_nonneg hr.le (sub_nonneg.mpr hy.2.le)]

private theorem fs38_projected_close (x z v : PlanePoint) (hv : ‖v‖ = 1) :
    dist (stullProjectionConditionPoint x v) (stullProjectionConditionPoint z v) ≤
      dist x z := by
  have h := euclideanAppend_dist_sq (euclideanOne (projectionScalar v x))
    (euclideanOne (projectionScalar v z)) v v
  rw [euclideanOne_dist, Real.dist_eq, dist_self] at h
  change dist (stullProjectionConditionPoint x v) (stullProjectionConditionPoint z v)^2 = _ at h
  have hh := projectionScalar_dist_le v x z hv
  rw [← dist_eq_norm] at hh
  have h0 := dist_nonneg (x := x) (y := z)
  have h1 := dist_nonneg (x := stullProjectionConditionPoint x v)
    (y := stullProjectionConditionPoint z v)
  nlinarith only [h,hh,h0,h1,abs_nonneg (projectionScalar v x-projectionScalar v z),
    mul_nonneg (abs_nonneg (projectionScalar v x-projectionScalar v z)) (sub_nonneg.mpr hh),
    mul_nonneg h0 (sub_nonneg.mpr hh)]

private theorem fs38_near_grid (x z : EuclideanSpace ℝ (Fin 3)) (r : ℕ)
    (h : dist z x ≤ 2*dyadicRadius (r+3)) :
    dist (rationalEuclideanPoint (realDyadicGrid z (r+3))) x < dyadicRadius r := by
  have hg := realDyadicGrid_dist_le z (r+3)
  have h3 : Real.sqrt (3:ℝ) ≤ 2 := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    nlinarith [Real.sqrt_nonneg (3:ℝ)]
  have hpos := dyadicRadius_pos r
  have hr : dyadicRadius (r+3) = dyadicRadius r/8 := by
    simp [dyadicRadius,pow_add]
    ring
  have hg' := hg.trans (mul_le_mul_of_nonneg_right h3 (dyadicRadius_pos (r+3)).le)
  have ht := dist_triangle (rationalEuclideanPoint (realDyadicGrid z (r+3))) z x
  rw [hr] at h hg'
  linarith only [h,hg',ht,hpos]

private theorem fs38_count_plus_three (M L r : ℕ) :
    fs38SourceCount M L (r+3) ≤ fs38SourceCount M L r+6 := by
  unfold fs38SourceCount
  simp only [maskOnCount_succ]
  split_ifs <;> omega

/-- There is a base oracle chosen before the source and direction providing
the compressed projected-point names in Proposition 38. -/
theorem fs38_projection_table_bound (M L : ℕ) (hL : 3≤L) :
    ∃ A : Set ℕ, ∃ D : ℝ, 0≤D ∧ ∀ (bx bys : ℕ→Bool),
      HasCanonicalBinaryExpansion bx → HasCanonicalBinaryExpansion bys →
      ∀ (j : ℕ) (p : Fin (2^M) → ℕ),
      let h := fs38StageWidth L j
      let w := h/2
      let k := h/2^L
      let r := fs38StageStart M L (j+1)
      (∀ i, p i < 2^w) →
      let x := kakeyaPlanePoint (binaryReal (maskedBits (fs38SourceMaskX M L) bx))
        (binaryReal (maskedBits (fs38SourceMaskY M L) bys))
      let v := radialSlopeDirection (fiedlerStullAlignedBlockSlope (2^M) w p)
      (precisionComplexityNat (euclideanPresentation 3) A
        (stullProjectionConditionPoint x v) (dyadicRadius r):ℝ) ≤
        (fs38SourceCount M L r:ℝ)-(k:ℝ)+((2^M:ℕ):ℝ)*w+
           D*Real.logb 2 ((r:ℝ)+2)+D := by
  let F := fs38ProjectionTable M L
  obtain ⟨A,hA⟩ := exists_fiedlerStullNatTableOracle F
  obtain ⟨D,hD,hTable⟩ := fiedlerStull_nat_table_bound A F hA
  refine ⟨A,D+((2^M:ℕ):ℝ)+20,by positivity,?_⟩
  intro bx bys hx hy j p
  dsimp only
  intro hp
  let h := fs38StageWidth L j
  let w := h/2
  let k := h/2^L
  let m := 2^M
  let S := fs38StageStart M L j
  let r := fs38StageStart M L (j+1)
  let MX := fs38SourceMaskX M L
  let MY := fs38SourceMaskY M L
  let x := kakeyaPlanePoint (binaryReal (maskedBits MX bx)) (binaryReal (maskedBits MY bys))
  let v := radialSlopeDirection (fiedlerStullAlignedBlockSlope m w p)
  have hS : S=2*m*h := fs38StageStart_eq M L j
  have hr : r=2*S := fs38StageStart_succ M L j
  have hpos : 0<h := by dsimp [h,fs38StageWidth]; positivity
  have hm : 0<m := by dsimp [m]; positivity
  obtain ⟨hh,_,hkw⟩ := fs38_width_facts L j hL
  change h=2*w at hh
  change 4*k≤w at hkw
  have hw : w+k≤h := by omega
  have hX : fs38BlockPositions S m h (w+k) ⊆ fs38Active MX (r+3) := by
    intro n hn
    obtain ⟨i,hi,b,hb,rfl⟩ := (fs38BlockPositions_mem S m h (w+k) n).mp hn
    apply (fs38Active_mem MX (r+3) _).mpr
    have hstep : (i+1)*h ≤ m*h := Nat.mul_le_mul_right h (by omega)
    rw [Nat.add_mul,one_mul] at hstep
    refine ⟨by nlinarith,?_⟩
    have H := (fs38SourceMask_block M L j i b (by change i<2*m; omega)
      (by change b<h;omega)).1
    change MX (S+i*h+b) = decide (b < (if i<m then w+k else w-2*k)) at H
    simpa [hi,hb] using H
  have hY : fs38BlockPositions S 1 h k ⊆ fs38Active MY (r+3) := by
    intro n hn
    obtain ⟨i,hi,b,hb,rfl⟩ := (fs38BlockPositions_mem S 1 h k n).mp hn
    have hi0 : i=0 := by omega
    subst i
    simp only [zero_mul,add_zero]
    apply (fs38Active_mem MY (r+3) _).mpr
    refine ⟨by nlinarith,?_⟩
    have H := (fs38SourceMask_block M L j 0 b (by change 0<2*m; omega)
      (by change b<h;omega)).2
    change MY (S+0*h+b) = decide (b < (if 0<m then k else 0)) at H
    simpa [hm,hb] using H
  have hc := fs38Payload_card MX MY (r+3) S m h w k hX hY hw
  obtain ⟨P,hP⟩ := fs38Payload_representation MX MY bx bys (r+3) S m h w k
    hX hY hw hh hx hy p hp
  let I := Fintype.equivFin (fs38StagePayload M L j) P
  let B := fs38SourceCount M L (r+3)-k+m+m*w
  have hI : I.val<2^B := I.isLt.trans_le hc
  have hcode := hTable j B I.val hI
  let z := fs38PayloadPoint P
  have hword : F j I.val =
      rationalEuclideanVectorCode 3 (realDyadicGrid z (r+3)) := by
    unfold F fs38ProjectionTable
    rw [dite_eq_left I.isLt]
    change rationalEuclideanVectorCode 3 (realDyadicGrid
      (fs38PayloadPoint ((Fintype.equivFin (fs38StagePayload M L j)).symm I)) (r+3)) = _
    rw [show (Fintype.equivFin (fs38StagePayload M L j)).symm I = P from
      Equiv.symm_apply_apply _ _]
  have hdist : dist z (stullProjectionConditionPoint x v) ≤ 2*dyadicRadius (r+3) := by
    dsimp only [z]
    rw [hP]
    exact (fs38_projected_close _ _ v (radialSlopeDirection_unit _)).trans
      (fs38_prefix_close _ _ (r+3))
  rw [hword] at hcode
  have hprec := euclideanPrecisionComplexity_le_rationalVectorCode A 3
    (stullProjectionConditionPoint x v) r (realDyadicGrid z (r+3))
    (fs38_near_grid _ _ r hdist)
  have hprecR : (precisionComplexityNat (euclideanPresentation 3) A
      (stullProjectionConditionPoint x v) (dyadicRadius r):ℝ) ≤
      (oracleComplexity A (rationalEuclideanVectorCode 3 (realDyadicGrid z (r+3))):ℝ) := by
    exact_mod_cast hprec
  have hcnt := fs38_count_plus_three M L r
  have hdel := Finset.card_sdiff_add_card_eq_card hY
  rw [fs38BlockPositions_card _ _ _ _ (show k≤h by omega),one_mul,fs38Active_card] at hdel
  have hBsub : k≤fs38SourceCount M L (r+3) := by
    unfold fs38SourceCount
    dsimp only [MY] at hdel
    omega
  have hBR : (B:ℝ) ≤ (fs38SourceCount M L r:ℝ)-(k:ℝ)+(m:ℝ)*w+m+6 := by
    dsimp only [B]
    push_cast [Nat.cast_sub hBsub]
    have hcntR : (fs38SourceCount M L (r+3):ℝ) ≤ (fs38SourceCount M L r:ℝ)+6 := by
      exact_mod_cast hcnt
    linarith only [hcntR]
  have hBupper : B+2≤8*(r+2) := by
    have hcnt' : fs38SourceCount M L (r+3)≤2*(r+3) := by
      unfold fs38SourceCount
      have h1 := maskOnCount_le MX (r+3)
      have h2 := maskOnCount_le MY (r+3)
      dsimp only [MX,MY] at h1 h2
      omega
    have hmw : m*w≤r := by nlinarith
    have hmR : m≤r := by nlinarith
    dsimp only [B]
    omega
  have hjr : j≤r := (Nat.le_succ j).trans (fs38StageStart_ge_index M L (j+1))
  have hlogj := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : (0:ℝ)<(j:ℝ)+2) (show (j:ℝ)+2≤(r:ℝ)+2 by exact_mod_cast (Nat.add_le_add_right hjr 2))
  have hLogB := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : (0:ℝ)<(B:ℝ)+2) (show (B:ℝ)+2≤8*((r:ℝ)+2) by exact_mod_cast hBupper)
  rw [Real.logb_mul (by norm_num : (8:ℝ)≠0) (by positivity : (r:ℝ)+2≠0),
    show Real.logb 2 (8:ℝ)=3 by rw [show (8:ℝ)=2^3 by norm_num,Real.logb_pow]; norm_num] at hLogB
  have hLog0 : 0≤Real.logb 2 ((r:ℝ)+2) := zero_le_one.trans (finiteConditionedLog_one_le r)
  have hExtra := mul_nonneg (show 0≤D+(m:ℝ)+16 by positivity) hLog0
  change (precisionComplexityNat (euclideanPresentation 3) A
    (stullProjectionConditionPoint x v) (dyadicRadius r):ℝ) ≤
    (fs38SourceCount M L r:ℝ)-(k:ℝ)+(m:ℝ)*w+
      (D+(m:ℝ)+20)*Real.logb 2 ((r:ℝ)+2)+(D+(m:ℝ)+20)
  linarith only [hprecR,hcode,hBR,hLogB,hlogj,hExtra,hD]

end
end Kolmogorov.PointToSet
