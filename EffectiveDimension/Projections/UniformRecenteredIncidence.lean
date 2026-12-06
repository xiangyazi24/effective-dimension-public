/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformLocalDecoder
import EffectiveDimension.Distance.PinnedLemma12Geometry

namespace Kolmogorov.PointToSet

open scoped Computability ENNReal RealInnerProductSpace

private def fibreCellCode (q : BitString) (a β : ℕ) : BitString :=
  stullDyadicOffsetCode q (a+6) 64 β

private def fibreApproxIncidenceWord (j : BitString) (r : ℕ) : BitString :=
  let s := rationalEuclideanSplitCode 1 2 j
  pairCode (decodeSecond s) (pairCode (decodeFirst s) (natBits r))

/-- Query using the actual joint condition and a bounded recentering
index relative to the actual coarse spatial condition. -/
def fibreRecenterQuery (j k : BitString) (a r β : ℕ) : BitString :=
  pairCode (fibreApproxIncidenceWord j r)
    (pairCode (fibreCellCode k a β) (natBits a))

abbrev FibreRecenterInput := (BitString × BitString) × ℕ × ℕ × ℕ

private theorem fibrePair_computable {X : Type} [Primcodable X]
    (f g : X → BitString) (hf : Computable f) (hg : Computable g) :
    Computable (fun a => pairCode (f a) (g a)) :=
  @Computable.comp X (BitString × BitString) BitString _ _ _
    (fun p => pairCode p.1 p.2) (fun a => (f a,g a)) pairCode_computable (hf.pair hg)

private theorem fibreIncWords_computable :
    Computable (fun jr : BitString × ℕ => fibreApproxIncidenceWord jr.1 jr.2) := by
  let X := BitString × ℕ
  let S (jr : X) := rationalEuclideanSplitCode 1 2 jr.1
  let L (jr : X) := decodeFirst (S jr)
  let R (jr : X) := decodeSecond (S jr)
  let P (jr : X) := natBits jr.2
  have hS : Computable S :=
    (rationalEuclideanSplitCode_computable 1 2).comp Computable.fst
  have hL : Computable L := decodeFirst_computable.comp hS
  have hR : Computable R := decodeSecond_computable.comp hS
  have hP : Computable P := natBits_computable.comp Computable.snd
  change Computable (fun jr => pairCode (R jr) (pairCode (L jr) (P jr)))
  exact fibrePair_computable R (fun jr => pairCode (L jr) (P jr)) hR
    (fibrePair_computable L P hL hP)

private theorem fibreCellCode_computable :
    Computable (fun u : (BitString × ℕ) × ℕ => fibreCellCode u.1.1 u.1.2 u.2) := by
  have hk : Computable (fun u : (BitString × ℕ) × ℕ => u.1.1) :=
    Computable.fst.comp Computable.fst
  have ha : Computable (fun u : (BitString × ℕ) × ℕ => u.1.2) :=
    Computable.snd.comp Computable.fst
  have ha6 := Primrec.nat_add.to_comp.comp ha (Computable.const 6)
  exact (stullDyadicOffsetCode_computable.comp
    (((hk.pair ha6).pair (Computable.const 64)).pair Computable.snd))
    |>.of_eq (fun _ => rfl)

theorem fibreRecenterQuery_computable :
    Computable (fun u : FibreRecenterInput =>
      fibreRecenterQuery u.1.1 u.1.2 u.2.1 u.2.2.1 u.2.2.2) := by
  have hj : Computable (fun u : FibreRecenterInput => u.1.1) :=
    Computable.fst.comp Computable.fst
  have hk : Computable (fun u : FibreRecenterInput => u.1.2) :=
    Computable.snd.comp Computable.fst
  have ha : Computable (fun u : FibreRecenterInput => u.2.1) :=
    Computable.fst.comp Computable.snd
  have hr : Computable (fun u : FibreRecenterInput => u.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hb : Computable (fun u : FibreRecenterInput => u.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  let I (u : FibreRecenterInput) := fibreApproxIncidenceWord u.1.1 u.2.2.1
  let L (u : FibreRecenterInput) := fibreCellCode u.1.2 u.2.1 u.2.2.2
  let P (u : FibreRecenterInput) := natBits u.2.1
  have hinc : Computable I :=
    @Computable.comp FibreRecenterInput (BitString × ℕ) BitString _ _ _
      (fun jr => fibreApproxIncidenceWord jr.1 jr.2) (fun u => (u.1.1,u.2.2.1))
      fibreIncWords_computable (hj.pair hr)
  have hloc : Computable L :=
    @Computable.comp FibreRecenterInput ((BitString × ℕ) × ℕ) BitString _ _ _
      (fun qr => fibreCellCode qr.1.1 qr.1.2 qr.2) (fun u => ((u.1.2,u.2.1),u.2.2.2))
      fibreCellCode_computable ((hk.pair ha).pair hb)
  have hP : Computable P := natBits_computable.comp ha
  change Computable (fun u => pairCode (I u) (pairCode (L u) (P u)))
  exact fibrePair_computable I (fun u => pairCode (L u) (P u)) hinc
    (fibrePair_computable L P hloc hP)

private def fibreLocalSq (u c : Fin 2 → ℚ) : ℚ :=
  (u 0 - c 0)^2 + (u 1 - c 1)^2

private def fibreLocalRadius (a : ℕ) : ℚ := ((2 : ℚ)^a)⁻¹ / 8

/-- Approximate rational incidence and membership in the recentered
local cell are separate Boolean tests. -/
def fibreRecenterTest (q₀ : Fin 2 → ℚ) (M : ℚ)
    (qry output : BitString) : Bool :=
  projectionIncidenceTest q₀ M qry output &&
    decide (fibreLocalSq (rationalEuclideanVectorDecode 2 output)
        (rationalEuclideanVectorDecode 2 (decodeFirst (decodeSecond qry))) ≤
      (fibreLocalRadius (decodeBits (decodeSecond (decodeSecond qry))))^2)

theorem fibreRecenterTest_computable (q₀ : Fin 2 → ℚ) (M : ℚ) :
    Computable (fun qo : BitString × BitString => fibreRecenterTest q₀ M qo.1 qo.2) := by
  let T := BitString × BitString
  have hq : Computable (fun qo : T => qo.1) := Computable.fst
  have ho : Computable (fun qo : T => qo.2) := Computable.snd
  have ht := decodeSecond_computable.comp hq
  have hc := (rationalEuclideanVectorDecode_computable 2).comp
    (decodeFirst_computable.comp ht)
  have hp := (rationalEuclideanVectorDecode_computable 2).comp ho
  have hcoord (i : Fin 2) := computable₂_ratSub.comp
    (Computable.fin_app.comp hp (Computable.const i))
    (Computable.fin_app.comp hc (Computable.const i))
  have hd (i : Fin 2) := computable₂_ratMul.comp (hcoord i) (hcoord i)
  have hs : Computable (fun qo : T =>
      fibreLocalSq (rationalEuclideanVectorDecode 2 qo.2)
        (rationalEuclideanVectorDecode 2 (decodeFirst (decodeSecond qo.1)))) := by
    exact (computable₂_ratAdd.comp (hd 0) (hd 1)).of_eq
      (fun _ => by simp only [fibreLocalSq,pow_two,id_eq])
  have ha := decodeBits_computable.comp (decodeSecond_computable.comp ht)
  have hr := computable₂_ratMul.comp (computable_rational_dyadic_unit.comp ha)
    (Computable.const (1/8 : ℚ))
  have hsize : Computable (fun qo : T =>
      (fibreLocalRadius (decodeBits (decodeSecond (decodeSecond qo.1))))^2) :=
    (computable₂_ratMul.comp hr hr).of_eq
      (fun _ => by simp only [fibreLocalRadius,pow_two,div_eq_mul_inv,one_mul])
  have hle : Computable (fun p : ℚ × ℚ => decide (p.1 ≤ p.2)) :=
    Kolmogorov.ComputableReals.primrec_ratLe.decide.to_comp
  have hand : Computable₂ (fun a b : Bool => a && b) :=
    Primrec.and.to_comp.to₂
  exact (hand.comp (projectionIncidenceTest_computable q₀ M)
    (hle.comp (hs.pair hsize))).of_eq (fun _ => rfl)

private theorem fibreLocalSq_cast (u c : Fin 2 → ℚ) :
    (fibreLocalSq u c : ℝ) =
      dist (rationalEuclideanPoint u) (rationalEuclideanPoint c)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [fibreLocalSq,rationalEuclideanPoint_apply,Real.dist_eq,sq_abs]

private theorem fibreLocalRadius_cast (a : ℕ) :
    (fibreLocalRadius a : ℝ) = dyadicRadius a / 8 := by
  simp [fibreLocalRadius,dyadicRadius,inv_pow]

private theorem fibreRecenterTest_iff
    (q₀ : Fin 2 → ℚ) (M : ℚ) (j k : BitString) (a r β : ℕ) (w : BitString) :
    fibreRecenterTest q₀ M (fibreRecenterQuery j k a r β) w = true ↔
      projectionIncidenceCoreTest q₀ M (fibreApproxIncidenceWord j r) w = true ∧
      dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 w))
        (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 (fibreCellCode k a β))) ≤
          dyadicRadius a / 8 := by
  simp only [fibreRecenterTest,fibreRecenterQuery,projectionIncidenceTest,
    decodeFirst_pairCode,decodeSecond_pairCode,Bool.and_eq_true,
    decide_eq_true_eq,natBits,decodeBits_natBits]
  constructor
  · rintro ⟨hI,h⟩
    refine ⟨hI,?_⟩
    have hr : 0 ≤ dyadicRadius a / 8 := div_nonneg (dyadicRadius_pos a).le (by norm_num)
    have hd : 0 ≤ dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 w))
        (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 (fibreCellCode k a β))) :=
      dist_nonneg
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    rw [fibreLocalSq_cast,Rat.cast_pow,fibreLocalRadius_cast] at h'
    nlinarith
  · rintro ⟨hI,h⟩
    refine ⟨hI,?_⟩
    apply (Rat.cast_le (K := ℝ)).mp
    rw [fibreLocalSq_cast,Rat.cast_pow,fibreLocalRadius_cast]
    have hr : 0 ≤ dyadicRadius a / 8 := div_nonneg (dyadicRadius_pos a).le (by norm_num)
    have hd : 0 ≤ dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 w))
        (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 (fibreCellCode k a β))) :=
      dist_nonneg
    nlinarith

private abbrev jointLeft (u : Fin 3 → ℚ) : Fin 1 → ℚ :=
  fun i => u (Fin.castAdd 2 i)

private abbrev jointRight (u : Fin 3 → ℚ) : Fin 2 → ℚ :=
  fun i => u (Fin.natAdd 1 i)

private abbrev canonicalVec (d : ℕ) (j : ℕ) : Fin d → ℚ :=
  (@Encodable.decode (Fin d → ℚ) (@Primcodable.toEncodable _ _) j).getD 0

private theorem canonicalCode_eq (d j : ℕ) :
    natBits (euclideanCanonicalIndex d j) =
      rationalEuclideanVectorCode d (canonicalVec d j) := rfl

private theorem fibreJoint_center
    (z e : PlanePoint) (j r : ℕ)
    (hj : dist ((euclideanPresentation 3).ι j)
      (euclideanAppend (euclideanOne (projectionScalar e z)) e) < dyadicRadius r) :
    dist (rationalEuclideanPoint (jointRight (canonicalVec 3 j))) e < dyadicRadius r ∧
    |(jointLeft (canonicalVec 3 j) 0 : ℝ) - projectionScalar e z| < dyadicRadius r := by
  let u := canonicalVec 3 j
  let a := rationalEuclideanPoint (jointRight u)
  let t := (jointLeft u 0 : ℝ)
  have hjoint : (euclideanPresentation 3).ι j = euclideanAppend (euclideanOne t) a := by
    rw [euclideanPresentation_center_rationalVector]
    apply WithLp.ofLp_injective
    funext i
    fin_cases i <;> rfl
  rw [hjoint] at hj
  have hr := euclideanAppend_dist_right_le (euclideanOne t)
    (euclideanOne (projectionScalar e z)) a e
  have hl := euclideanAppend_dist_left_le (euclideanOne t)
    (euclideanOne (projectionScalar e z)) a e
  have hs :
      dist (euclideanOne t) (euclideanOne (projectionScalar e z)) =
        |t - projectionScalar e z| := by
    rw [EuclideanSpace.dist_eq]
    simpa [euclideanOne,Real.dist_eq,sq_abs] using Real.sqrt_sq_eq_abs (t-projectionScalar e z)
  rw [hs] at hl
  exact ⟨hr.trans_lt hj,hl.trans_lt hj⟩

private def fibreRawIncidenceWord (a : Fin 2 → ℚ) (t : ℚ) (r : ℕ) : BitString :=
  pairCode (rationalEuclideanVectorCode 2 a)
    (pairCode (rationalEuclideanVectorCode 1 (fun _ => t)) (natBits r))

private theorem fibreApproxIncidenceWord_eq
    (j r : ℕ) :
    fibreApproxIncidenceWord (natBits (euclideanCanonicalIndex 3 j)) r =
      fibreRawIncidenceWord (jointRight (canonicalVec 3 j))
        (jointLeft (canonicalVec 3 j) 0) r := by
  have hconst : jointLeft (canonicalVec 3 j) =
      fun _ => jointLeft (canonicalVec 3 j) 0 :=
    funext (fun i => by have hi : i = 0 := Subsingleton.elim _ _; rw [hi])
  simp only [canonicalCode_eq,fibreApproxIncidenceWord,rationalEuclideanSplitCode,
     rationalEuclideanVectorDecode_code,decodeFirst_pairCode,decodeSecond_pairCode]
  exact congrArg (fun l =>
    pairCode (rationalEuclideanVectorCode 2 (jointRight (canonicalVec 3 j)))
      (pairCode (rationalEuclideanVectorCode 1 l) (natBits r))) hconst

private theorem fibreIncidence_recentered_complete
    (q₀ a u : Fin 2 → ℚ) (M t : ℚ)
    (e z : PlanePoint) (r : ℕ)
    (he : ‖e‖ = 1) (hr : 4 ≤ r)
    (hcoarse : dist (rationalEuclideanPoint q₀) z < (1 / 16 : ℝ))
    (hM : ‖rationalEuclideanPoint q₀‖ + 5 ≤ (M : ℝ))
    (hdir : dist (rationalEuclideanPoint a) e < dyadicRadius r)
    (ht : |(t : ℝ) - projectionScalar e z| < dyadicRadius r)
    (hu : dist (rationalEuclideanPoint u) z < dyadicRadius r) :
    projectionIncidenceCoreTest q₀ M
      (fibreRawIncidenceWord a t r)
      (rationalEuclideanVectorCode 2 u) = true := by
  have hrad : dyadicRadius r ≤ 1/16 := by
    refine (dyadicRadius_antitone hr).trans ?_
    norm_num [dyadicRadius]
  let U := rationalEuclideanPoint u
  let Q := rationalEuclideanPoint q₀
  let E := rationalEuclideanPoint a
  have hbox : dist U Q ≤ 1/4 := by
    have hT := dist_triangle U z Q
    have hc : dist z Q < 1/16 := by simpa only [dist_comm,Q] using hcoarse
    change dist U z < dyadicRadius r at hu
    linarith only [hT,hc,hu,hrad]
  have hnorm : ‖U‖ ≤ ‖Q‖ + 1/4 := by
    rw [dist_eq_norm] at hbox
    calc
      ‖U‖ = ‖(U-Q)+Q‖ := by rw [sub_add_cancel]
      _ ≤ ‖U-Q‖ + ‖Q‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [hbox]
  have hdir' : ‖E-e‖ ≤ dyadicRadius r := by
    simpa only [E,dist_eq_norm] using hdir.le
  have hdiff : |projectionScalar E U - projectionScalar e U| ≤ dyadicRadius r * ‖U‖ := by
    change |inner ℝ E U - inner ℝ e U| ≤ _
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdir' (norm_nonneg _))
  have hproj : |projectionScalar e U - projectionScalar e z| ≤ dyadicRadius r := by
    have h := projectionScalar_dist_le e U z he
    rw [← dist_eq_norm] at h
    exact h.trans hu.le
  have ht' : |projectionScalar e z - (t : ℝ)| ≤ dyadicRadius r := by
    simpa only [abs_sub_comm] using ht.le
  have hscalar :
      |projectionScalar E U - (t : ℝ)| ≤ (M : ℝ) * dyadicRadius r := by
    have hn : ‖U‖ + 2 ≤ (M : ℝ) := by dsimp [Q] at hnorm; linarith only [hnorm,hM]
    have hh : |projectionScalar E U - (t : ℝ)| ≤
        |projectionScalar E U - projectionScalar e U| +
          (|projectionScalar e U - projectionScalar e z| +
            |projectionScalar e z - (t : ℝ)|) := by
      refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
      exact abs_sub_le _ _ _
    have hscale := mul_le_mul_of_nonneg_right hn (dyadicRadius_pos r).le
    nlinarith only [hh,hscale,hdiff,hproj,ht']
  have hQ : fibreLocalSq u q₀ ≤ (1/16 : ℚ) := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [fibreLocalSq_cast]
    norm_num
    have hd : 0 ≤ dist U Q := dist_nonneg
    nlinarith only [hbox,hd]
  have hInner :
      (↑(a 0 * u 0 + a 1 * u 1) : ℝ) = projectionScalar E U := by
    simp [E,U,projectionScalar,PiLp.inner_apply,Fin.sum_univ_two,
      rationalEuclideanPoint_apply]
    ring
  have hS : |a 0 * u 0 + a 1 * u 1 - t| ≤ M * ((2 : ℚ)^r)⁻¹ := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_abs,Rat.cast_sub,hInner,Rat.cast_mul,Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat]
    simpa [dyadicRadius,inv_pow] using hscalar
  have htest := abs_le.mp hS
  let d := rationalEuclideanVectorCode 2 a
  let v := rationalEuclideanVectorCode 1 (fun _ => t)
  let w := pairCode d (pairCode v (natBits r))
  change projectionIncidenceCoreTest q₀ M w (rationalEuclideanVectorCode 2 u) = true
  let U' := rationalEuclideanVectorDecode 2 (rationalEuclideanVectorCode 2 u)
  let A' := rationalEuclideanVectorDecode 2 (decodeFirst w)
  let t' := rationalEuclideanVectorDecode 1 (decodeFirst (decodeSecond w)) 0
  let E' := A' 0 * U' 0 + A' 1 * U' 1 - t'
  let ρ := M * ((2 : ℚ) ^ decodeBits (decodeSecond (decodeSecond w)))⁻¹
  change (decide (fibreLocalSq U' q₀ ≤ (1/16 : ℚ)) &&
    decide (-ρ ≤ E') && decide (E' ≤ ρ)) = true
  simpa only [d,v,w,U',A',t',E',ρ,decodeFirst_pairCode,decodeSecond_pairCode,
    rationalEuclideanVectorDecode_code,natBits,decodeBits_natBits,
    Bool.and_eq_true,decide_eq_true_eq,and_assoc] using And.intro hQ htest

/-- A bounded menu index selected from an arbitrary coarse condition
makes the search complete for every fine source centre and keeps every
accepted exact-fibre correction in the original open ball. -/
theorem fibreRecenter_geometry
    (q₀ : Fin 2 → ℚ) (M : ℚ)
    (z e : PlanePoint) (j k a r : ℕ)
    (he : ‖e‖ = 1) (hr : 4 ≤ r)
    (hcoarse : dist (rationalEuclideanPoint q₀) z < (1 / 16 : ℝ))
    (hM : ‖rationalEuclideanPoint q₀‖ + 5 ≤ (M : ℝ))
    (hgap : (3 * (M : ℝ)) * dyadicRadius r ≤ dyadicRadius a / 2)
    (hj : dist ((euclideanPresentation 3).ι j)
      (euclideanAppend (euclideanOne (projectionScalar e z)) e) < dyadicRadius r)
    (hk : dist ((euclideanPresentation 2).ι k) z < dyadicRadius a) :
    ∃ β < 129^2,
      let qry := fibreRecenterQuery (natBits (euclideanCanonicalIndex 3 j))
        (natBits (euclideanCanonicalIndex 2 k)) a r β
      (∀ i : ℕ, dist ((euclideanPresentation 2).ι i) z < dyadicRadius r →
        fibreRecenterTest q₀ M qry (natBits (euclideanCanonicalIndex 2 i)) = true) ∧
      (∀ y : BitString, fibreRecenterTest q₀ M qry y = true →
        ∃ w : PlanePoint, projectionScalar e w = projectionScalar e z ∧
          dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 y)) w ≤
            (3 * (M : ℝ)) * dyadicRadius r ∧
          dist z w < dyadicRadius a) := by
  let q := canonicalVec 2 k
  let ja := natBits (euclideanCanonicalIndex 3 j)
  let ka := natBits (euclideanCanonicalIndex 2 k)
  have hRad (i : ℕ) : stullRadius i = dyadicRadius i := by
    simp [stullRadius,dyadicRadius,inv_pow]
  have hCoarse : dist (EffectiveDimension.StullLemma12.rationalPoint q) z < stullRadius a := by
    rw [hRad]
    rw [euclideanPresentation_center_rationalVector] at hk
    exact hk
  obtain ⟨β,hβ,c,hc,hcDist⟩ := stullSpatialCode_witness q z a hCoarse
  rw [hRad] at hcDist
  have hCell : rationalEuclideanVectorDecode 2 (fibreCellCode ka a β) = c := by
    change rationalEuclideanVectorDecode 2
      (stullDyadicOffsetCode (stullVectorCode 2 q) (a+6) 64 β) = c
    rw [hc]
    exact rationalEuclideanVectorDecode_code 2 c
  have hC : dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 (fibreCellCode ka a β))) z
      < dyadicRadius a / 64 := by
    rw [hCell]
    exact hcDist
  have hM5 : 5 ≤ (M : ℝ) := by linarith only [hM,norm_nonneg (rationalEuclideanPoint q₀)]
  have hR := dyadicRadius_pos a
  have hsmall : dyadicRadius r ≤ dyadicRadius a / 16 := by
    have h := mul_le_mul_of_nonneg_right (show (15 : ℝ) ≤ 3*(M : ℝ) by linarith only [hM5])
      (dyadicRadius_pos r).le
    linarith only [h,hgap,hR]
  obtain ⟨hdir,ht⟩ := fibreJoint_center z e j r hj
  refine ⟨β,hβ,?_,?_⟩
  · intro i hi
    apply (fibreRecenterTest_iff q₀ M ja ka a r β _).mpr
    have hu : dist (rationalEuclideanPoint (canonicalVec 2 i)) z < dyadicRadius r := by
      rwa [euclideanPresentation_center_rationalVector] at hi
    refine ⟨?_,?_⟩
    · rw [fibreApproxIncidenceWord_eq j r,canonicalCode_eq 2 i]
      exact fibreIncidence_recentered_complete q₀ (jointRight (canonicalVec 3 j)) (canonicalVec 2 i)
        M (jointLeft (canonicalVec 3 j) 0) e z r he hr hcoarse hM hdir ht hu
    · rw [canonicalCode_eq 2 i,rationalEuclideanVectorDecode_code]
      have hD := dist_triangle (rationalEuclideanPoint (canonicalVec 2 i)) z
        (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 (fibreCellCode ka a β)))
      rw [dist_comm z] at hD
      linarith only [hD,hC,hu,hsmall,hR]
  · intro y hy
    obtain ⟨hi,hloc⟩ := (fibreRecenterTest_iff q₀ M ja ka a r β _).mp hy
    rw [fibreApproxIncidenceWord_eq j r] at hi
    obtain ⟨w,hw,hwDist⟩ := projectionIncidence_exact_fibre q₀ (jointRight (canonicalVec 3 j))
      M (jointLeft (canonicalVec 3 j) 0) e z r he hM hdir ht y hi
    have hw' : dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 y)) w ≤
        (3*(M : ℝ))*dyadicRadius r := by
      simpa only [dist_comm,dist_eq_norm] using hwDist
    refine ⟨w,hw,hw',?_⟩
    have hzw := dist_triangle z (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 y)) w
    have hzu := dist_triangle (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 y))
      (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 (fibreCellCode ka a β))) z
    rw [dist_comm _ z] at hzu
    linarith only [hzw,hzu,hC,hloc,hw',hgap,hR]

end Kolmogorov.PointToSet
