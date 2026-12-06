/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullLemma17Diagonal
import EffectiveDimension.Projections.FiedlerStullSparseExistence
import EffectiveDimension.Distance.PinnedPointToSet

/-! # Rational line candidates for Fiedler–Stull, Lemma 17 -/

namespace Kolmogorov.PointToSet

open Filter
open scoped Computability ENNReal Topology RealInnerProductSpace

noncomputable section

private def leftScale (l : ℕ) : ℕ := 3*l+40
private def rightScale (l : ℕ) : ℕ := leftScale l+l
private abbrev SlopeIndex (l : ℕ) := Fin (2^(l+12))
private abbrev RadialIndex (l : ℕ) := Fin (2^(l-6))
private def ratRadius (r : ℕ) : ℚ := (2 : ℚ)⁻¹ ^ r

private theorem ratRadius_cast (r : ℕ) : (ratRadius r : ℝ) = dyadicRadius r := by
  simp [ratRadius, dyadicRadius]

private theorem radius_add (r s : ℕ) : dyadicRadius (r+s) = dyadicRadius r * dyadicRadius s := by
  simp [dyadicRadius, pow_add]

private theorem radius_mul_pow (r : ℕ) : dyadicRadius r * (2 : ℝ)^r = 1 := by
  simp [dyadicRadius, inv_pow]

private def candidateNat (q : Fin 2 → ℚ) (l j k : ℕ) : Fin 2 → ℚ :=
  let d := ratRadius (l+4) + 8*ratRadius (rightScale l)*k
  ![q 0 + (j : ℚ)*ratRadius (l+10)*d, q 1-d]

private def candidate (q : Fin 2 → ℚ) (l : ℕ) (j : SlopeIndex l) (k : RadialIndex l) :
    Fin 2 → ℚ := candidateNat q l j.val k.val

private def centreNat (q : Fin 2 → ℚ) (l j k : ℕ) : PlanePoint :=
  rationalEuclideanPoint (candidateNat q l j k)

private def centre (q : Fin 2 → ℚ) (l : ℕ) (j : SlopeIndex l) (k : RadialIndex l) : PlanePoint :=
  rationalEuclideanPoint (candidate q l j k)

private def slope (l : ℕ) (j : SlopeIndex l) : ℝ := j.val * dyadicRadius (l+10)
private def increment (l : ℕ) (k : RadialIndex l) : ℝ := 8*dyadicRadius (rightScale l)*k.val
private def depth (l : ℕ) (k : RadialIndex l) : ℝ := dyadicRadius (l+4) + increment l k

private theorem centre_zero (q : Fin 2 → ℚ) (l : ℕ) (j : SlopeIndex l) (k : RadialIndex l) :
    centre q l j k 0 = q 0 + slope l j * depth l k := by
  simp [centre, candidate, candidateNat, slope, depth, increment, ratRadius_cast]

private theorem centre_one (q : Fin 2 → ℚ) (l : ℕ) (j : SlopeIndex l) (k : RadialIndex l) :
    centre q l j k 1 = q 1 - depth l k := by
  simp [centre, candidate, candidateNat, depth, increment, ratRadius_cast]

private theorem slope_bounds (l : ℕ) (j : SlopeIndex l) :
    0 ≤ slope l j ∧ slope l j < 4 := by
  have hj : (j.val : ℝ) < (2 : ℝ)^(l+12) := by exact_mod_cast j.isLt
  have heq : (2 : ℝ)^(l+12) * dyadicRadius (l+10) = 4 := by
    rw [show l+12 = (l+10)+2 by omega, pow_add]
    nlinarith only [radius_mul_pow (l+10)]
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (dyadicRadius_pos _).le,
    (mul_lt_mul_of_pos_right hj (dyadicRadius_pos _)).trans_eq heq⟩

private theorem increment_bounds (l : ℕ) (hl : 6 ≤ l) (k : RadialIndex l) :
    0 ≤ increment l k ∧ increment l k < dyadicRadius (leftScale l)/8 := by
  have hk : (k.val : ℝ) < (2 : ℝ)^(l-6) := by exact_mod_cast k.isLt
  have heq : dyadicRadius (rightScale l) * (2 : ℝ)^(l-6) =
      dyadicRadius (leftScale l)/64 := by
    rw [show rightScale l = (leftScale l+6)+(l-6) by unfold rightScale; omega,
      radius_add, radius_add (leftScale l) 6,
      mul_assoc, radius_mul_pow]
    norm_num [dyadicRadius]
    ring
  constructor
  · unfold increment; exact mul_nonneg (mul_nonneg (by norm_num) (dyadicRadius_pos _).le) (Nat.cast_nonneg _)
  · have h := mul_lt_mul_of_pos_left hk (show 0 < 8*dyadicRadius (rightScale l) by exact mul_pos (by norm_num) (dyadicRadius_pos _))
    unfold increment
    linarith only [h, heq]

private theorem coord_dist (x y : PlanePoint) (i : Fin 2) :
    |x i-y i| ≤ dist x y := by
  simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
    (PiLp.norm_apply_le (x-y) i)

private theorem dist_coords (x y : PlanePoint) :
    dist x y ≤ |x 0-y 0|+|x 1-y 1| := by
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply]
  nlinarith only [sq_abs (x 0-y 0), sq_abs (x 1-y 1),
    mul_nonneg (abs_nonneg (x 0-y 0)) (abs_nonneg (x 1-y 1))]

private theorem centre_near_anchor (q : Fin 2 → ℚ) (l : ℕ) (hl : 6 ≤ l)
    (j : SlopeIndex l) (k : RadialIndex l) :
    dist (centre q l j k) (rationalEuclideanPoint q) < dyadicRadius l/2 := by
  have hD : dyadicRadius (l+4) = dyadicRadius l/16 := by
    rw [radius_add]; norm_num [dyadicRadius]; ring
  have hA : dyadicRadius (leftScale l) ≤ dyadicRadius l/16 := by
    rw [← hD]
    apply dyadicRadius_antitone
    unfold leftScale; omega
  have hDepth : 0 ≤ depth l k ∧ depth l k < 9*dyadicRadius l/128 := by
    unfold depth
    have h := increment_bounds l hl k
    constructor <;> linarith [dyadicRadius_pos (l+4)]
  have hSlope := slope_bounds l j
  have h := dist_coords (centre q l j k) (rationalEuclideanPoint q)
  rw [centre_zero,centre_one,rationalEuclideanPoint_apply,rationalEuclideanPoint_apply,add_sub_cancel_left,
    sub_sub_cancel_left,abs_neg,abs_of_nonneg (mul_nonneg hSlope.1 hDepth.1),abs_of_nonneg hDepth.1] at h
  have hh := mul_le_mul_of_nonneg_right hSlope.2.le hDepth.1
  linarith only [h, hh, hDepth.2, dyadicRadius_pos l]

private theorem radial_separation (q : Fin 2 → ℚ) (l : ℕ) (j : SlopeIndex l)
    (k k' : RadialIndex l) (hne : k ≠ k') :
    8*dyadicRadius (rightScale l) ≤ dist (centre q l j k) (centre q l j k') := by
  have h := coord_dist (centre q l j k) (centre q l j k') 1
  rw [centre_one, centre_one] at h
  have hk : k.val ≠ k'.val := fun h => hne (Fin.ext h)
  have hdiff : 1 ≤ |(k.val : ℝ)-(k'.val : ℝ)| := by
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hh : (k.val : ℝ)+1 ≤ k'.val := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hh : (k'.val : ℝ)+1 ≤ k.val := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]; linarith
  have heq : (q 1 : ℝ)-depth l k - (q 1-depth l k') =
      8*dyadicRadius (rightScale l)*((k'.val : ℝ)-(k.val : ℝ)) := by
    unfold depth increment; ring
  rw [heq, abs_mul, abs_of_nonneg (by exact mul_nonneg (by norm_num) (dyadicRadius_pos _).le : 0 ≤ 8*dyadicRadius (rightScale l)),
    abs_sub_comm] at h
  nlinarith only [h, mul_le_mul_of_nonneg_left hdiff
    (show 0 ≤ 8*dyadicRadius (rightScale l) by exact mul_nonneg (by norm_num) (dyadicRadius_pos _).le)]

private theorem local_unique_slope (q : Fin 2 → ℚ) (l s : ℕ)
    (hs : leftScale l ≤ s) (v : PlanePoint)
    (j j' : SlopeIndex l) (k k' : RadialIndex l)
    (h1 : dist (centre q l j k) v < 2*dyadicRadius s)
    (h2 : dist (centre q l j' k') v < 2*dyadicRadius s) : j = j' := by
  by_contra hne
  have he : dist (centre q l j k) (centre q l j' k') < 4*dyadicRadius s := by
    have h := dist_triangle (centre q l j k) v (centre q l j' k')
    rw [dist_comm v] at h
    linarith only [h,h1,h2]
  have h0 := (coord_dist (centre q l j k) (centre q l j' k') 0).trans_lt he
  have h1' := (coord_dist (centre q l j k) (centre q l j' k') 1).trans_lt he
  simp only [centre_zero, centre_one] at h0 h1'
  have hd : |depth l k-depth l k'| < 4*dyadicRadius s := by
    convert h1' using 1
    rw [← abs_neg]
    congr 1
    ring
  have hm : |slope l j*depth l k-slope l j'*depth l k'| < 4*dyadicRadius s := by
    convert h0 using 1
    congr 1
    ring
  have hmul : |slope l j - slope l j'| * depth l k < 20*dyadicRadius s := by
    have hDepth : 0 ≤ depth l k := add_nonneg (dyadicRadius_pos _).le
      (mul_nonneg (mul_nonneg (by norm_num) (dyadicRadius_pos _).le) (Nat.cast_nonneg _))
    have hS := slope_bounds l j'
    have heq : (slope l j*depth l k-slope l j'*depth l k') -
        slope l j'*(depth l k-depth l k') = (slope l j-slope l j')*depth l k := by ring
    have ht' : |(slope l j-slope l j')*depth l k| ≤
        |slope l j*depth l k-slope l j'*depth l k'| +
          |slope l j'*(depth l k-depth l k')| := by
      rw [← heq]; exact abs_sub _ _
    rw [abs_mul, abs_of_nonneg hDepth, abs_mul, abs_of_nonneg hS.1] at ht'
    have hh := mul_le_mul_of_nonneg_right hS.2.le (abs_nonneg (depth l k-depth l k'))
    linarith only [ht', hh, hm, hd]
  have hval : j.val ≠ j'.val := fun h => hne (Fin.ext h)
  have hdiff : 1 ≤ |(j.val : ℝ)-(j'.val : ℝ)| := by
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have hh : (j.val : ℝ)+1 ≤ j'.val := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hh : (j'.val : ℝ)+1 ≤ j.val := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]; linarith
  have hsep : dyadicRadius (l+10) ≤ |slope l j-slope l j'| := by
    unfold slope
    rw [← sub_mul, abs_mul, abs_of_nonneg (dyadicRadius_pos _).le]
    nlinarith only [mul_le_mul_of_nonneg_right hdiff (dyadicRadius_pos (l+10)).le]
  have hD : dyadicRadius (l+4) ≤ depth l k := le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) (dyadicRadius_pos _).le) (Nat.cast_nonneg _))
  have hprod := mul_le_mul hsep hD (dyadicRadius_pos _).le (abs_nonneg _)
  have hsmall : 20*dyadicRadius s ≤ dyadicRadius (l+10)*dyadicRadius (l+4) := by
    rw [← radius_add]
    have h := dyadicRadius_antitone (show (l+10)+(l+4)+5 ≤ s by
      unfold leftScale at hs; omega)
    rw [radius_add _ 5] at h
    have h5 : dyadicRadius 5 = (1:ℝ)/32 := by norm_num [dyadicRadius]
    rw [h5] at h
    have hp := dyadicRadius_pos ((l+10)+(l+4))
    linarith
  linarith only [hmul,hprod,hsmall]

private theorem local_radial_index_bound (q : Fin 2 → ℚ) (l s : ℕ)
    (hs : s ≤ rightScale l) (v : PlanePoint)
    (j j' : SlopeIndex l) (k k' : RadialIndex l)
    (h1 : dist (centre q l j k) v < 2*dyadicRadius s)
    (h2 : dist (centre q l j' k') v < 2*dyadicRadius s) :
    k.val < k'.val+2^(rightScale l-s) ∧ k'.val < k.val+2^(rightScale l-s) := by
  have he : dist (centre q l j k) (centre q l j' k') < 4*dyadicRadius s := by
    have h := dist_triangle (centre q l j k) v (centre q l j' k')
    rw [dist_comm v] at h
    linarith only [h,h1,h2]
  have h := (coord_dist (centre q l j k) (centre q l j' k') 1).trans_lt he
  rw [centre_one, centre_one, show (q 1 : ℝ)-depth l k-(q 1-depth l k') =
      8*dyadicRadius (rightScale l)*((k'.val : ℝ)-(k.val : ℝ)) by
        unfold depth increment; ring, abs_mul, abs_of_nonneg (show 0 ≤ 8*dyadicRadius (rightScale l) by exact mul_nonneg (by norm_num) (dyadicRadius_pos _).le)] at h
  have hpow : dyadicRadius (rightScale l) * (2 : ℝ)^(rightScale l-s) = dyadicRadius s := by
    have hr : dyadicRadius (rightScale l) = dyadicRadius s * dyadicRadius (rightScale l-s) := by
      rw [← radius_add, Nat.add_sub_of_le hs]
    rw [hr,mul_assoc,radius_mul_pow,mul_one]
  have hh : |(k'.val : ℝ)-(k.val : ℝ)| < (2 : ℝ)^(rightScale l-s) := by
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_left hn (show 0 ≤ 8*dyadicRadius (rightScale l) by exact mul_nonneg (by norm_num) (dyadicRadius_pos _).le)
    nlinarith only [h,hh,hpow,dyadicRadius_pos s]
  have hh' := abs_lt.mp hh
  constructor
  · exact_mod_cast (show (k.val : ℝ) < k'.val + (2 : ℝ)^(rightScale l-s) by linarith only [hh'.1])
  · exact_mod_cast (show (k'.val : ℝ) < k.val + (2 : ℝ)^(rightScale l-s) by linarith only [hh'.2])

private def localCandidates (q : Fin 2 → ℚ) (l s : ℕ) (v : PlanePoint) :
    Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range (2^(l+12))).product (Finset.range (2^(l-6)))).filter
    fun jk => dist (centreNat q l jk.1 jk.2) v < 2*dyadicRadius s

private theorem localCandidates_mem (q : Fin 2 → ℚ) (l s : ℕ) (v : PlanePoint)
    (jk : ℕ × ℕ) : jk ∈ localCandidates q l s v ↔
    jk.1 < 2^(l+12) ∧ jk.2 < 2^(l-6) ∧ dist (centreNat q l jk.1 jk.2) v < 2*dyadicRadius s := by
  classical
  rw [localCandidates,Finset.mem_filter]
  constructor
  · rintro ⟨h,hd⟩
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp h
    exact ⟨Finset.mem_range.mp h1,Finset.mem_range.mp h2,hd⟩
  · rintro ⟨h1,h2,hd⟩
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1,Finset.mem_range.mpr h2⟩,hd⟩

attribute [irreducible] localCandidates

private theorem local_same (q : Fin 2 → ℚ) (l s : ℕ) (v : PlanePoint)
    (hlo : leftScale l ≤ s) (hhi : s ≤ rightScale l)
    (p p' : ℕ × ℕ) (hp : p ∈ localCandidates q l s v) (hp' : p' ∈ localCandidates q l s v) :
    p.1 = p'.1 ∧ p.2 < p'.2+2^(rightScale l-s) ∧ p'.2 < p.2+2^(rightScale l-s) := by
  obtain ⟨hj,hk,hd⟩ := (localCandidates_mem q l s v p).mp hp
  obtain ⟨hj',hk',hd'⟩ := (localCandidates_mem q l s v p').mp hp'
  let j : SlopeIndex l := ⟨p.1,hj⟩
  let j' : SlopeIndex l := ⟨p'.1,hj'⟩
  let k : RadialIndex l := ⟨p.2,hk⟩
  let k' : RadialIndex l := ⟨p'.2,hk'⟩
  have hd1 : dist (centre q l j k) v < 2*dyadicRadius s := hd
  have hd2 : dist (centre q l j' k') v < 2*dyadicRadius s := hd'
  have h := local_unique_slope q l s hlo v j j' k k' hd1 hd2
  exact ⟨congrArg (fun j : SlopeIndex l => j.val) h,
    local_radial_index_bound q l s hhi v j j' k k' hd1 hd2⟩

private theorem localCardBound (F : Finset (ℕ × ℕ)) (P : ℕ) (hP : 0 < P)
    (h : ∀ jk ∈ F, ∀ p ∈ F, jk.1 = p.1 ∧ jk.2 < p.2+P ∧ p.2 < jk.2+P) :
    F.card < P*4 := by
  classical
  by_cases he : F.Nonempty
  · obtain ⟨p,hp⟩ := he
    let f (jk : ℕ × ℕ) := jk.2+P-p.2
    have hcard : F.card ≤ (Finset.range (2*P)).card := by
      apply Finset.card_le_card_of_injOn f
      · intro jk hj
        have hk := (h jk hj p hp).2
        exact Finset.mem_range.mpr (by dsimp [f]; omega)
      · intro jk hj jk' hj' hh
        have hs := h jk hj p hp
        have hs' := h jk' hj' p hp
        have heq : jk.2 = jk'.2 := by dsimp [f] at hh; omega
        exact Prod.ext (hs.1.trans hs'.1.symm) heq
    rw [Finset.card_range] at hcard
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty]
    omega

private theorem localCandidates_card (q : Fin 2 → ℚ) (l s : ℕ)
    (hlo : leftScale l ≤ s) (hhi : s ≤ rightScale l) (v : PlanePoint) :
    (localCandidates q l s v).card < 2^(rightScale l-s+2) := by
  rw [pow_add,show (2:ℕ)^2 = 4 by norm_num]
  apply localCardBound _ _ (by positivity)
  intro p hp p' hp'
  exact local_same q l s v hlo hhi p p' hp hp'

private def header (q : Fin 2 → ℚ) (l s : ℕ) : BitString :=
  pairCode (natBits l) (pairCode (natBits s) (rationalEuclideanVectorCode 2 q))

private def candidateCode (q : Fin 2 → ℚ) (l : ℕ) (jk : ℕ × ℕ) : BitString :=
  rationalEuclideanVectorCode 2 (candidateNat q l jk.1 jk.2)

private theorem candidateCode_eq (q : Fin 2 → ℚ) (l : ℕ)
    (j : SlopeIndex l) (k : RadialIndex l) :
    candidateCode q l (j.val,k.val) = rationalEuclideanVectorCode 2 (candidate q l j k) := rfl

attribute [irreducible] candidateCode

private def candidateWords (q : Fin 2 → ℚ) (l s : ℕ) (v : PlanePoint) : Finset BitString :=
  (localCandidates q l s v).image (candidateCode q l)

private def wordList (w : BitString) : Finset BitString :=
  let h := decodeFirst w
  let v := rationalEuclideanPoint (rationalEuclideanVectorDecode 2 (decodeSecond w))
  let l := decodeBits (decodeFirst h)
  let s := decodeBits (decodeFirst (decodeSecond h))
  let q := rationalEuclideanVectorDecode 2 (decodeSecond (decodeSecond h))
  candidateWords q l s v

private theorem decode_nat (i : ℕ) : decodeBits (natBits i) = i := decodeBits_natBits i

private theorem wordList_header (q v : Fin 2 → ℚ) (l s : ℕ) :
    wordList (pairCode (header q l s) (rationalEuclideanVectorCode 2 v)) =
      (localCandidates q l s (rationalEuclideanPoint v)).image
        (candidateCode q l) := by
  simp only [wordList, header, decodeFirst_pairCode, decodeSecond_pairCode,
    decode_nat, rationalEuclideanVectorDecode_code]
  rfl

attribute [irreducible] wordList

private theorem wordList_contains (q v : Fin 2 → ℚ) (l s : ℕ)
    (j : SlopeIndex l) (k : RadialIndex l)
    (hnear : dist (centre q l j k) (rationalEuclideanPoint v) < 2*dyadicRadius s) :
    candidateCode q l (j.val,k.val) ∈
      wordList (pairCode (header q l s) (rationalEuclideanVectorCode 2 v)) := by
  rw [wordList_header]
  have hmem : (j.val,k.val) ∈ localCandidates q l s (rationalEuclideanPoint v) :=
    (localCandidates_mem q l s (rationalEuclideanPoint v) (j.val,k.val)).mpr ⟨j.isLt,k.isLt,hnear⟩
  exact Finset.mem_image_of_mem (candidateCode q l) hmem

private theorem wordList_card (q v : Fin 2 → ℚ) (l s : ℕ)
    (hlo : leftScale l ≤ s) (hhi : s ≤ rightScale l) :
    (wordList (pairCode (header q l s) (rationalEuclideanVectorCode 2 v))).card <
      2^(rightScale l-s+2) := by
  rw [wordList_header]
  exact Finset.card_image_le.trans_lt (localCandidates_card q l s hlo hhi (rationalEuclideanPoint v))

private def relation (w u : BitString) : Prop := u ∈ wordList w
private def configurationOracle : Set ℕ :=
  Encodable.encode '' {z : BitString × BitString | relation z.1 z.2}

private theorem relation_re : UniformlyREIn configurationOracle relation :=
  isREIn_encode_image _

private theorem log_nonneg (b : ℕ) (hb : 1 ≤ b) :
    0 ≤ Real.logb 2 (b : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hb)

private theorem log_one (b : ℕ) (hb : 2 ≤ b) :
    1 ≤ Real.logb 2 (b : ℝ) := by
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ b by exact_mod_cast hb)
  rwa [Real.logb_self_eq_one (by norm_num)] at h

private theorem header_bound (q : Fin 2 → ℚ) (l s b : ℕ)
    (hl : 1 ≤ l) (hs : 1 ≤ s) (hlb : l ≤ b) (hsb : s ≤ b)
    (hq : ((rationalEuclideanVectorCode 2 q).length : ℝ) ≤ Real.logb 2 (b : ℝ)) :
    ((header q l s).length : ℝ) ≤ 5*Real.logb 2 (b : ℝ)+6 := by
  have h1 : ((natBits l).length : ℝ) ≤ Real.logb 2 (l:ℝ)+1 := natBits_length_le_logb_add_one l
  have h2 : ((natBits s).length : ℝ) ≤ Real.logb 2 (s:ℝ)+1 := natBits_length_le_logb_add_one s
  have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (show (0 : ℝ) < l by exact_mod_cast (show 0<l by omega)) (show (l:ℝ) ≤ b by exact_mod_cast hlb)
  have h4 := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (show (0 : ℝ) < s by exact_mod_cast (show 0<s by omega)) (show (s:ℝ) ≤ b by exact_mod_cast hsb)
  unfold header
  rw [length_pairCode,length_pairCode]
  push_cast
  linarith

private theorem teal_cost (A : Set ℕ) (hRE : UniformlyREIn A relation) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : Fin 2 → ℚ) (l : ℕ) (j : SlopeIndex l) (k : RadialIndex l)
      (x : PlanePoint), 6 ≤ l →
      ((rationalEuclideanVectorCode 2 q).length : ℝ) ≤ Real.logb 2 (rightScale l : ℝ) →
      dist x (centre q l j k) < dyadicRadius (rightScale l)/8 →
      ∀ s : ℕ, leftScale l ≤ s → s ≤ rightScale l →
      finiteFibreConditionCost A x x (rightScale l) s ≤
        ((rightScale l-s : ℕ) : ℝ)+C*Real.logb 2 (rightScale l : ℝ) := by
  obtain ⟨D,hD,hRank⟩ := exists_oraclePrefixComplexityNat_le_conditional_short_rank
    A relation hRE
  refine ⟨D+50,by positivity,?_⟩
  intro q l j k x hl hq hx s hls hsb
  let b := rightScale l
  have hb : 2 ≤ b := by unfold b rightScale leftScale; omega
  have hL := log_one b hb
  let L := Real.logb 2 (b : ℝ)
  let H := header q l s
  have hH : (H.length : ℝ) ≤ 5*L+6 :=
    header_bound q l s b (by omega) (by unfold leftScale at hls; omega)
      (by unfold b rightScale; omega) hsb hq
  have hLle : L ≤ b := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (show (0:ℝ)<b by exact_mod_cast (show 0<b by omega))
      (show (b:ℝ) ≤ (2:ℝ)^b by exact_mod_cast (Nat.lt_two_pow_self (n := b)).le)
    rwa [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at h
  let E := ((b-s : ℕ) : ℝ)+(D+49)*L
  let B := ⌈E⌉₊
  have hEnn : 0 ≤ E := by dsimp [E]; positivity
  have hB : E ≤ (B : ℝ) := Nat.le_ceil E
  have hBn := Nat.ceil_lt_add_one hEnn
  have hcost : conditionalPrecisionComplexityNat 2 2 (by norm_num) (by norm_num)
      A x x b s ≤ B := by
    apply conditionalPrecisionComplexityNat_le_of_approximants
    intro i hi
    let v : Fin 2 → ℚ := (@Encodable.decode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _) i).getD 0
    have hv : rationalEuclideanPoint v = (euclideanPresentation 2).ι i := by
      exact (euclideanPresentation_center_rationalVector 2 i).symm
    let V := rationalEuclideanVectorCode 2 v
    have hV : V = natBits (euclideanCanonicalIndex 2 i) := by
      rfl
    let u := candidateCode q l (j.val,k.val)
    have huEq : u = rationalEuclideanVectorCode 2 (candidate q l j k) := candidateCode_eq q l j k
    have hnear : dist (centre q l j k) (rationalEuclideanPoint v) < 2*dyadicRadius s := by
      have hh := dist_triangle (centre q l j k) x (rationalEuclideanPoint v)
      rw [dist_comm (centre q l j k) x, hv, dist_comm x ((euclideanPresentation 2).ι i)] at hh
      rw [hv]
      have hrad := dyadicRadius_antitone hsb
      linarith only [hh,hi,hx,hrad,dyadicRadius_pos s]
    have hm : relation (pairCode H V) u := wordList_contains q v l s j k hnear
    have hcard : (wordList (pairCode H V)).card < 2^(b-s+2) :=
      wordList_card q v l s hls hsb
    have hcover : ∀ a' z, relation a' z → z ∈ wordList a' := fun _ _ h => h
    have hR := hRank H V u hm (b-s+2) wordList hcover hcard
    have hlog : Real.logb 2 (((b-s+2 : ℕ) : ℝ)+2*H.length+2) ≤ L+5 := by
      have he : (((b-s+2 : ℕ) : ℝ)+2*H.length+2) ≤ 32*(b : ℝ) := by
        have hsub : ((b-s : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.sub_le b s
        have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
        push_cast
        linarith only [hsub,hH,hLle,hb']
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) he
      rw [Real.logb_mul (by norm_num) (by positivity : (b:ℝ) ≠ 0),show (32:ℝ)=2^5 by norm_num,
        Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at h
      norm_num at h
      push_cast
      linarith only [h]
    have h' : (oraclePrefixComplexityNat A u V : ℝ) ≤ E := by
      dsimp only [E]
      push_cast at hR hlog
      have hh : D ≤ D*L := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hD
      linarith only [hR,hH,hlog,hL,hh]
    refine ⟨decodeBits u, ?_, ?_⟩
    · rw [huEq, euclideanPresentation_rationalVectorCode_center,dist_comm]
      change dist x (centre q l j k) < dyadicRadius b
      linarith only [hx,dyadicRadius_pos b]
    · change oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex 2 (decodeBits u)))
        (natBits (euclideanCanonicalIndex 2 i)) ≤ B
      have hu : natBits (euclideanCanonicalIndex 2 (decodeBits u)) = u := by
        rw [huEq,
          euclideanCanonicalIndex_rationalVectorCode]
        simp only [rationalEuclideanVectorCode,decode_nat]
      rw [hu,← hV]
      exact_mod_cast h'.trans hB
  change (conditionalPrecisionComplexityNat 2 2 (by norm_num) (by norm_num)
    A x x b s : ℝ) ≤ ((b-s : ℕ) : ℝ)+(D+50)*L
  have hcast : (conditionalPrecisionComplexityNat 2 2 (by norm_num) (by norm_num)
    A x x b s : ℝ) ≤ B := by exact_mod_cast hcost
  dsimp only [E,B] at hBn
  linarith only [hcast,hBn,hL]

private theorem slope_approximation (e : PlanePoint) (he0 : (1/2 : ℝ) ≤ e 0)
    (he0' : e 0 ≤ 1) (he1 : 0 ≤ e 1) (he1' : e 1 ≤ 1) (l : ℕ) :
    ∃ j : SlopeIndex l, |e 0*slope l j-e 1| ≤ dyadicRadius (l+10) := by
  let m := e 1/e 0
  have hm0 : 0 ≤ m := div_nonneg he1 (by linarith)
  have hm2 : m ≤ 2 := (div_le_iff₀ (by linarith : 0 < e 0)).mpr (by linarith)
  let T := (2:ℝ)^(l+10)
  have hT : 0 < T := by positivity
  let j := ⌊m*T⌋₊
  have hj := Nat.floor_le (show 0 ≤ m*T by positivity)
  have hj' := Nat.lt_floor_add_one (m*T)
  change (j:ℝ) ≤ m*T at hj
  change m*T < (j:ℝ)+1 at hj'
  have hJ : j < 2^(l+12) := by
    have h := mul_le_mul_of_nonneg_right hm2 hT.le
    have hpow : (2:ℝ)^(l+12) = 4*T := by
      rw [show l+12 = (l+10)+2 by omega,pow_add]
      norm_num [T]
      ring
    exact_mod_cast (show (j:ℝ) < (2:ℝ)^(l+12) by linarith only [hj,h,hT,hpow])
  let J : SlopeIndex l := ⟨j,hJ⟩
  have hrad := radius_mul_pow (l+10)
  change dyadicRadius (l+10)*T = 1 at hrad
  have hdiff : 0 ≤ m-slope l J ∧ m-slope l J ≤ dyadicRadius (l+10) := by
    have h1 := mul_le_mul_of_nonneg_right hj (dyadicRadius_pos (l+10)).le
    have h2 := mul_le_mul_of_nonneg_right hj'.le (dyadicRadius_pos (l+10)).le
    have heq : T*dyadicRadius (l+10) = 1 := by linarith only [hrad]
    have h1' : (j:ℝ)*dyadicRadius (l+10) ≤ m := by
      simpa only [mul_assoc,heq,mul_one] using h1
    have h2' : m ≤ ((j:ℝ)+1)*dyadicRadius (l+10) := by
      simpa only [mul_assoc,heq,mul_one] using h2
    change 0 ≤ m-(j:ℝ)*dyadicRadius (l+10) ∧
      m-(j:ℝ)*dyadicRadius (l+10) ≤ dyadicRadius (l+10)
    constructor <;> nlinarith only [h1',h2']
  have hm : e 0*m = e 1 := by
    dsimp [m]
    field_simp [show e 0 ≠ 0 by linarith]
  refine ⟨J,?_⟩
  have h1 := mul_le_mul_of_nonneg_left hdiff.2 (show 0 ≤ e 0 by linarith)
  have h2 := mul_nonneg (show 0 ≤ e 0 by linarith) hdiff.1
  have h3 := mul_le_mul_of_nonneg_right he0' (dyadicRadius_pos (l+10)).le
  apply abs_le.mpr
  constructor <;> nlinarith only [h1,h2,h3,hm]

private theorem candidate_ball_fibre (A : Set ℕ) (q : Fin 2 → ℚ) (e : PlanePoint)
    (he : ‖e‖ = 1) (l : ℕ) (hl : 7 ≤ l) (j : SlopeIndex l)
    (hj : |e 0*slope l j-e 1| ≤ dyadicRadius (l+10)) :
    ∃ k : RadialIndex l, ∀ x, dist x (centre q l j k) < dyadicRadius (rightScale l)/8 →
      l-7 < finiteFibreSeparateComplexityNat A x e (rightScale l) (leftScale l) := by
  let a := leftScale l
  let b := rightScale l
  let δ := dyadicRadius b/8
  let k0 : RadialIndex l := ⟨0,by positivity⟩
  let z0 := centre q l j k0
  let p := realDyadicGrid (euclideanOne (projectionScalar e z0)) (b+2+dyadicGridShift 1)
  let v := realDyadicGrid e (b+dyadicGridShift 2)
  have hv : dist (rationalEuclideanPoint v) e < dyadicRadius b :=
    Metric.mem_ball.mp (realDyadicGrid_mem_ball e b)
  have hp : dist (rationalEuclideanPoint p) (euclideanOne (projectionScalar e z0)) <
      dyadicRadius b/4 := by
    have h := Metric.mem_ball.mp (realDyadicGrid_mem_ball (euclideanOne (projectionScalar e z0)) (b+2))
    rw [radius_add] at h
    norm_num [dyadicRadius] at h ⊢
    linarith only [h]
  have hrad := dyadicRadius_antitone (show a ≤ b by unfold a b rightScale; omega)
  have hinc0 : increment l k0 = 0 := by simp [increment,k0]
  have hleg (k : RadialIndex l) (x : PlanePoint)
      (hx : dist x (centre q l j k) < δ) :
      dist (rationalEuclideanPoint p) (euclideanOne (projectionScalar e x)) < dyadicRadius b ∧
      dist (rationalEuclideanPoint (candidate q l j k0)) x < dyadicRadius a := by
    have hInc := increment_bounds l (by omega) k
    have hSlope := slope_bounds l j
    have hdist := dist_coords (centre q l j k) z0
    have hz0 : z0 = centre q l j k0 := rfl
    rw [hz0,centre_zero,centre_one,centre_zero,centre_one] at hdist
    have h0 : (q 0 : ℝ)+slope l j*depth l k -
        (q 0+slope l j*depth l k0) = slope l j*increment l k := by
      unfold depth
      rw [hinc0]
      ring
    have h1 : (q 1 : ℝ)-depth l k-(q 1-depth l k0) = -increment l k := by
      unfold depth
      rw [hinc0]
      ring
    rw [h0,h1,abs_neg,abs_of_nonneg (mul_nonneg hSlope.1 hInc.1),abs_of_nonneg hInc.1] at hdist
    have hc : dist (centre q l j k) z0 < 5*dyadicRadius a/8 := by
      have h := mul_le_mul_of_nonneg_right hSlope.2.le hInc.1
      linarith only [hdist,h,hInc.2]
    have hd := dist_triangle z0 (centre q l j k) x
    rw [dist_comm z0 (centre q l j k),dist_comm (centre q l j k) x] at hd
    have hproj : dist (euclideanOne (projectionScalar e (centre q l j k)))
        (euclideanOne (projectionScalar e z0)) ≤ dyadicRadius b/8 := by
      rw [euclideanOne_dist,Real.dist_eq]
      have heq : projectionScalar e (centre q l j k)-projectionScalar e z0 =
          (e 0*slope l j-e 1)*increment l k := by
        simp only [hz0,projectionScalar,PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply,
          conj_trivial,centre_zero,centre_one]
        unfold depth
        rw [hinc0]
        ring
      rw [heq,abs_mul,abs_of_nonneg hInc.1]
      have h := mul_le_mul hj hInc.2.le hInc.1 (dyadicRadius_pos _).le
      have hh : dyadicRadius (l+10)*dyadicRadius a ≤ dyadicRadius b := by
        rw [← radius_add]
        apply dyadicRadius_antitone
        unfold b rightScale a; omega
      linarith only [h,hh]
    have hLip : dist (euclideanOne (projectionScalar e (centre q l j k)))
        (euclideanOne (projectionScalar e x)) < δ := by
      rw [euclideanOne_dist,Real.dist_eq]
      have h := projectionScalar_dist_le e (centre q l j k) x he
      rw [← dist_eq_norm,dist_comm] at h
      exact h.trans_lt hx
    have ht := dist_triangle (rationalEuclideanPoint p)
      (euclideanOne (projectionScalar e z0)) (euclideanOne (projectionScalar e x))
    have ht' := dist_triangle (euclideanOne (projectionScalar e z0))
      (euclideanOne (projectionScalar e (centre q l j k))) (euclideanOne (projectionScalar e x))
    rw [dist_comm (euclideanOne (projectionScalar e z0)) (euclideanOne (projectionScalar e (centre q l j k)))] at ht'
    constructor
    · dsimp only [δ] at hLip
      linarith only [hp,hproj,hLip,ht,ht',dyadicRadius_pos b]
    · change dist z0 x < dyadicRadius a
      dsimp only [δ] at hx
      linarith only [hd,hc,hx,hrad,dyadicRadius_pos a]
  have hpow : l-7+1 = l-6 := by omega
  let f : Fin (2^(l-7+1)) → RadialIndex l := fun k => Fin.cast (by rw [hpow]) k
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun t : RadialIndex l => t.val) hij
  obtain ⟨k,hk⟩ := fiedlerStull_lemma17_common_condition A e a b (l-7)
    (fun k => centre q l j (f k)) δ (div_pos (dyadicRadius_pos b) (by norm_num)) p v (candidate q l j k0)
    (fun i i' hne => by
      have h := radial_separation q l j (f i) (f i') (fun h => hne (hf h))
      dsimp only [δ]
      linarith only [h,dyadicRadius_pos b]) hv (fun i => hleg (f i))
  exact ⟨f k,hk⟩

private theorem rational_near {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : Fin d → ℚ, dist (rationalEuclideanPoint q) x < ε := by
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp (euclideanPresentation d).dense x ε hε
  let q : Fin d → ℚ := (@Encodable.decode (Fin d → ℚ) (@Primcodable.toEncodable _ _) i).getD 0
  refine ⟨q,?_⟩
  rw [← euclideanPresentation_center_rationalVector d i,dist_comm]
  exact hi

private def violations (A : Set ℕ) (e : PlanePoint) (c n : ℕ) (x : PlanePoint) : Prop := ∃ a b : ℕ, a < b ∧ n ≤ b ∧
      (∀ s : ℕ, s ≤ b-a → (s : ℝ) - c * Real.logb 2 (b : ℝ) ≤
        finiteFibreConditionCost A e x s s) ∧
      (∀ s : ℕ, a ≤ s → s ≤ b → finiteFibreConditionCost A x x b s ≤
        ((b-s : ℕ) : ℝ) + c * Real.logb 2 (b : ℝ)) ∧
      4 * (c : ℝ) * Real.logb 2 (b : ℝ) + 3 * (Real.logb 2 (b : ℝ))^2 <
        (finiteFibreSeparateComplexityNat A x e b a : ℝ)

private theorem dense_violations (A : Set ℕ) (hRE : UniformlyREIn A relation)
    (e : PlanePoint) (he : ‖e‖ = 1)
    (he0 : (1/2:ℝ) ≤ e 0) (he0' : e 0 ≤ 1) (he1 : 0 ≤ e 1) (he1' : e 1 ≤ 1)
    (hRandom' : ∀ s : ℕ, (s : ℝ) ≤ finiteFibrePointCost A e s+5) :
    ∃ c : ℕ, ∀ n, Dense (interior {x | violations A e c n x}) := by
  obtain ⟨D,hD,hTeal⟩ := teal_cost A hRE
  obtain ⟨C,hC⟩ := fiedlerStull_lemma17_anchor_direction A
  obtain ⟨c,hc⟩ := exists_nat_gt (D+1)
  have hc2 : (1:ℝ) ≤ c := by linarith
  refine ⟨c,?_⟩
  intro n
  rw [Metric.dense_iff]
  intro z ε hε
  obtain ⟨q,hq⟩ := rational_near z (ε/2) (by positivity)
  obtain ⟨R,hR⟩ := eventually_atTop.1
    (logb_sq_error_eventually (4*(c:ℝ)+3) (1/16) (by norm_num))
  have hlim : Tendsto dyadicRadius atTop (𝓝 0) := by
    unfold dyadicRadius
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨S,hS⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 (ε/2) (by positivity))
  let M := oracleComplexity A (rationalEuclideanVectorCode 2 q)+C+5+
    (rationalEuclideanVectorCode 2 q).length
  obtain ⟨l,hl,hnl,hRl,hSl,hMl⟩ : ∃ l : ℕ, 40 ≤ l ∧ n ≤ l ∧ R ≤ l ∧ S ≤ l ∧ 2^M ≤ l := by
    refine ⟨max 40 (max n (max R (max S (2^M)))), ?_, ?_, ?_, ?_, ?_⟩
    all_goals omega
  let a := leftScale l
  let b := rightScale l
  have hbl : l ≤ b := by unfold b rightScale; exact Nat.le_add_left _ _
  have hL : 1 ≤ Real.logb 2 (b:ℝ) := log_one b ((show 2 ≤ l by omega).trans hbl)
  have hLM : (M:ℝ) ≤ Real.logb 2 (b:ℝ) := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity : 0 < (2:ℝ)^M)
      (show (2:ℝ)^M ≤ b by exact_mod_cast (show 2^M ≤ b from hMl.trans hbl))
    rwa [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at h
  have hword : ((rationalEuclideanVectorCode 2 q).length : ℝ) ≤ Real.logb 2 (b:ℝ) := by
    apply le_trans _ hLM
    exact_mod_cast (show (rationalEuclideanVectorCode 2 q).length ≤ M by unfold M; omega)
  have hanchor : (oracleComplexity A (rationalEuclideanVectorCode 2 q) : ℝ)+C+5 ≤
      Real.logb 2 (b:ℝ) := by
    apply le_trans _ hLM
    unfold M
    push_cast
    linarith [show (0:ℝ) ≤ ((rationalEuclideanVectorCode 2 q).length:ℝ) by positivity]
  obtain ⟨j,hj⟩ := slope_approximation e he0 he0' he1 he1' l
  obtain ⟨k,hBad⟩ := candidate_ball_fibre A q e he l (by omega) j hj
  let w := centre q l j k
  have hw : dist w (rationalEuclideanPoint q) < dyadicRadius l/2 := centre_near_anchor q l (by omega) j k
  have hsmall := hS l hSl
  have hdist := dist_triangle w (rationalEuclideanPoint q) z
  have hwz : dist w z < ε := by
    linarith only [hdist,hw,hsmall,hq,hε]
  refine ⟨w,hwz,?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  have hball : Metric.ball w (dyadicRadius b/8) ∈ 𝓝 w :=
    Metric.ball_mem_nhds w (div_pos (dyadicRadius_pos b) (by norm_num))
  apply Filter.mem_of_superset hball
  intro x hx
  have hx' : dist x w < dyadicRadius b/8 := Metric.mem_ball.mp hx
  have hrad := dyadicRadius_antitone hbl
  have hxq : dist (rationalEuclideanPoint q) x < dyadicRadius l := by
    have h := dist_triangle (rationalEuclideanPoint q) w x
    rw [dist_comm (rationalEuclideanPoint q) w,dist_comm w x] at h
    linarith only [h,hw,hx',hrad,dyadicRadius_pos l]
  have hab : a < b := by change a < a+l; omega
  have hlength : b-a=l := by change a+l-a=l; omega
  change violations A e c n x
  unfold violations
  refine ⟨a,b,hab,hnl.trans hbl,?_,?_,?_⟩
  · intro s hs
    rw [hlength] at hs
    have h := hC e x q s (hxq.trans_le (dyadicRadius_antitone hs))
    have hr := hRandom' s
    have hcl := mul_le_mul_of_nonneg_right hc2 (show 0 ≤ Real.logb 2 (b:ℝ) by linarith only [hL])
    linarith only [h,hr,hcl,hanchor]
  · intro s hs hsb
    have h := hTeal q l j k x (by omega) hword hx' s hs hsb
    have hh := mul_le_mul_of_nonneg_right (show D ≤ (c:ℝ) by linarith only [hc])
      (show 0 ≤ Real.logb 2 (b:ℝ) by linarith only [hL])
    linarith only [h,hh]
  · have hErr := hR b (hRl.trans hbl)
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (show (0:ℝ)<b by exact_mod_cast (show 0<b by omega))
      (show (b:ℝ) ≤ (b:ℝ)+2 by linarith)
    have hEl : 4*(c:ℝ)*Real.logb 2 (b:ℝ)+3*(Real.logb 2 (b:ℝ))^2 ≤
        (4*(c:ℝ)+3)*(Real.logb 2 ((b:ℝ)+2)+1)^2 := by
      have hS := mul_le_mul_of_nonneg_left
        (show Real.logb 2 (b:ℝ) ≤ (Real.logb 2 ((b:ℝ)+2)+1)^2 by nlinarith only [hL,hlog,sq_nonneg (Real.logb 2 ((b:ℝ)+2))])
        (show 0 ≤ 4*(c:ℝ) by positivity)
      have hT := mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (show 0 ≤ Real.logb 2 (b:ℝ) by linarith only [hL])
          (show 0 ≤ Real.logb 2 ((b:ℝ)+2)+1 by linarith only [hL,hlog])).2
          (by linarith only [hlog]))
        (by norm_num : (0:ℝ) ≤ 3)
      linarith only [hS,hT]
    have hB : (b:ℝ) ≤ 8*l := by
      exact_mod_cast (show b ≤ 8*l by change 3*l+40+l≤8*l; omega)
    have hHalf : (l:ℝ)/2 ≤ (l-7:ℕ) := by
      have hh : (40:ℝ) ≤ l := by exact_mod_cast hl
      rw [Nat.cast_sub (show 7 ≤ l by omega)]
      linarith
    have hbad : ((l-7:ℕ):ℝ) < finiteFibreSeparateComplexityNat A x e b a := by exact_mod_cast hBad x hx'
    linarith only [hErr,hEl,hB,hHalf,hbad]


/-- Fiedler–Stull, Lemma 17, is false with the printed diagonal direction condition,
even at slope one and with the oracle, point, direction and error constant fixed. -/
theorem not_fiedlerStullLemma17Printed : ¬ FiedlerStullLemma17Printed := by
  obtain ⟨A,hRE⟩ : ∃ A : Set ℕ, UniformlyREIn A relation := ⟨configurationOracle,relation_re⟩
  obtain ⟨θ,hθ,hRandom⟩ := exists_fiedlerStull_maskedDirection ∅ A
  let e := stullProjectionAngle θ
  have he := fsAngle_norm θ
  have hθ' := binaryImage_subset_Icc (∅ : Set ℕ)ᶜ hθ
  have hRandom' (s : ℕ) : (s : ℝ) ≤ finiteFibrePointCost A e s+5 := by
    have h := hRandom s
    simp [fiedlerStullRetainedCount,fiedlerStullErasedCount] at h
    exact_mod_cast h
  have he0 : (1/2:ℝ) ≤ e 0 := by
    have h := fsAngle_forward θ 0
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hθ'.1] at h
    have hsq : dist e (stullProjectionAngle 0)^2 ≤ 1 := by
      have h' : dist e (stullProjectionAngle 0) ≤ 1 := h.trans hθ'.2
      nlinarith only [h',dist_nonneg (x := e) (y := stullProjectionAngle 0)]
    rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two] at hsq
    simp [e,stullProjectionAngle,PiLp.sub_apply] at hsq
    change (1/2:ℝ) ≤ Real.cos θ
    nlinarith only [hsq,Real.sin_sq_add_cos_sq θ]
  have he0' : e 0 ≤ 1 := Real.cos_le_one θ
  have he1 : 0 ≤ e 1 := Real.sin_nonneg_of_nonneg_of_le_pi hθ'.1 (by linarith [hθ'.2,Real.pi_gt_three])
  have he1' : e 1 ≤ 1 := Real.sin_le_one θ

  obtain ⟨c,hc⟩ := dense_violations A hRE e he he0 he0' he1 he1' hRandom'
  let U (n : ℕ) : Set PlanePoint := interior {x | violations A e c n x}
  apply fiedlerStull_lemma17_false_of_dense A e he c U
    (fun _ => isOpen_interior) hc
  intro n x hx
  exact (show violations A e c n x from interior_subset (s := {x | violations A e c n x}) hx)

end

end Kolmogorov.PointToSet
