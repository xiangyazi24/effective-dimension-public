/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.ReciprocalCostAbscissa

/-!
# Rational-grid transfer between reciprocal continuations

Stull, *The Dimension Spectrum Conjecture for Planar Lines*,
arXiv:2102.00134v3, Lemma 20(2). The reciprocal grid and the ordinate
translation give a finite-advice decoder in both directions.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators
open ReciprocalCost

/-- The ordinate change is a dyadic translation up to two
H-grid truncation errors; the zero-slope case is included.
Stull (2022), Lemma 20(2), ordinate estimate. -/
theorem reciprocalCost_ordinate_translation
    (a β lam : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (hlam : a * β = lam)
    (w : BitString) (H n n' : ℕ) :
    |a * (reciprocalContinuationAbscissa β w H n' -
        reciprocalContinuationAbscissa β w H n) -
      lam * ((2 : ℝ) ^ n' - (2 : ℝ) ^ n) *
        dyadicRadius H| ≤ 2 * |a| * dyadicRadius H := by
  by_cases ha : a = 0
  · have hlam0 : lam = 0 := by simpa [ha] using hlam.symm
    simp [ha, hlam0]
  · exact reciprocalContinuation_ordinate_variation
      a β lam ha hβ hlam w H n n'

/-- The ordinate update adds a rational multiple of the difference
of two dyadic units. Stull (2022), Lemma 20(2), ordinate shift. -/
private def reciprocalCostOrdinate (lamQ : ℚ) (z : ℚ × ℕ × ℕ) : ℚ :=
  z.1 + lamQ * (((2 : ℚ) ^ z.2.1)⁻¹ - ((2 : ℚ) ^ z.2.2)⁻¹)

private theorem reciprocalCostOrdinate_computable (lamQ : ℚ) :
    Computable (reciprocalCostOrdinate lamQ) := by
  have hy : Computable (@Prod.fst ℚ (ℕ × ℕ)) := Computable.fst
  have hs : Computable (@Prod.snd ℚ (ℕ × ℕ)) := Computable.snd
  have hu : Computable (fun z : ℚ × ℕ × ℕ => z.2.1) :=
    (Computable.fst : Computable (@Prod.fst ℕ ℕ)).comp hs
  have hv : Computable (fun z : ℚ × ℕ × ℕ => z.2.2) :=
    (Computable.snd : Computable (@Prod.snd ℕ ℕ)).comp hs
  have hiu : Computable (fun z : ℚ × ℕ × ℕ => ((2 : ℚ) ^ z.2.1)⁻¹) :=
    computable_rational_dyadic_unit.comp hu
  have hiv : Computable (fun z : ℚ × ℕ × ℕ => ((2 : ℚ) ^ z.2.2)⁻¹) :=
    computable_rational_dyadic_unit.comp hv
  have hsub : Computable (fun z : ℚ × ℕ × ℕ =>
      ((2 : ℚ) ^ z.2.1)⁻¹ - ((2 : ℚ) ^ z.2.2)⁻¹) := by
    have h := computable₂_ratSub.comp hiu hiv
    exact h
  have hmul : Computable (fun z : ℚ × ℕ × ℕ =>
      lamQ * (((2 : ℚ) ^ z.2.1)⁻¹ - ((2 : ℚ) ^ z.2.2)⁻¹)) := by
    have h := computable₂_ratMul.comp (Computable.const lamQ) hsub
    exact h
  have h := computable₂_ratAdd.comp hy hmul
  exact h.of_eq (fun _ => rfl)

/-- Five precision scales packed into one natural number.
Stull (2022), Lemma 20(2), scale metadata. -/
private def reciprocalCostPack (r d t u v : ℕ) : ℕ :=
  Nat.pair r (Nat.pair d (Nat.pair t (Nat.pair u v)))

private def reciprocalCostScales (k : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  ((Nat.unpair k).1,
    (Nat.unpair (Nat.unpair k).2).1,
    (Nat.unpair (Nat.unpair (Nat.unpair k).2).2).1,
    (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair k).2).2).2).1,
    (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair k).2).2).2).2)

private theorem reciprocalCostScales_pack (r d t u v : ℕ) :
    reciprocalCostScales (reciprocalCostPack r d t u v) =
      (r, d, t, u, v) := by
  simp only [reciprocalCostScales, reciprocalCostPack, Nat.unpair_pair]

private theorem reciprocalCostScales_computable :
    Computable reciprocalCostScales := by
  have hpair : Computable (fun m : ℕ => Nat.unpair m) :=
    Primrec.unpair.to_comp
  have hfirst : Computable (fun m : ℕ => (Nat.unpair m).1) :=
    (Computable.fst : Computable (@Prod.fst ℕ ℕ)).comp hpair
  have hrest : Computable (fun m : ℕ => (Nat.unpair m).2) :=
    (Computable.snd : Computable (@Prod.snd ℕ ℕ)).comp hpair
  have hpairR : Computable (fun m : ℕ =>
      Nat.unpair (Nat.unpair m).2) :=
    hpair.comp hrest
  have hd : Computable (fun m : ℕ =>
      (Nat.unpair (Nat.unpair m).2).1) :=
    (Computable.fst : Computable (@Prod.fst ℕ ℕ)).comp hpairR
  have hrestR : Computable (fun m : ℕ =>
      (Nat.unpair (Nat.unpair m).2).2) :=
    (Computable.snd : Computable (@Prod.snd ℕ ℕ)).comp hpairR
  have hpairT : Computable (fun m : ℕ =>
      Nat.unpair (Nat.unpair (Nat.unpair m).2).2) :=
    hpair.comp hrestR
  have ht : Computable (fun m : ℕ =>
      (Nat.unpair (Nat.unpair (Nat.unpair m).2).2).1) :=
    (Computable.fst : Computable (@Prod.fst ℕ ℕ)).comp hpairT
  have hrestT : Computable (fun m : ℕ =>
      (Nat.unpair (Nat.unpair (Nat.unpair m).2).2).2) :=
    (Computable.snd : Computable (@Prod.snd ℕ ℕ)).comp hpairT
  have hpairU : Computable (fun m : ℕ =>
      Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair m).2).2).2) :=
    hpair.comp hrestT
  have hu : Computable (fun m : ℕ =>
      (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair m).2).2).2).1) :=
    (Computable.fst : Computable (@Prod.fst ℕ ℕ)).comp hpairU
  have hv : Computable (fun m : ℕ =>
      (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair m).2).2).2).2) :=
    (Computable.snd : Computable (@Prod.snd ℕ ℕ)).comp hpairU
  have h := hfirst.pair (hd.pair (ht.pair (hu.pair hv)))
  exact h.of_eq (fun _ => rfl)

private theorem reciprocalCost_pair_lt
    (x y N : ℕ) (hx : x < N) (hy : y < N) :
    Nat.pair x y < N ^ 2 := by
  have h := Nat.pair_lt_max_add_one_sq x y
  have hmax : max x y + 1 ≤ N := by omega
  exact lt_of_lt_of_le h (Nat.pow_le_pow_left hmax 2)

private theorem reciprocalCost_pack_lt
    (r d t u v : ℕ) (hd : d ≤ r) (ht : t ≤ r)
    (hu : u ≤ r) (hv : v ≤ r) :
    reciprocalCostPack r d t u v < (r + 1) ^ 16 := by
  have hsq : ∀ N : ℕ, 1 ≤ N → N ≤ N ^ 2 := fun N hN => by
    nlinarith only [hN]
  have hM : 1 ≤ r + 1 := by omega
  have hM2 : r + 1 ≤ (r + 1) ^ 2 := hsq _ hM
  have hM4 : (r + 1) ^ 2 ≤ ((r + 1) ^ 2) ^ 2 := hsq _ (hM.trans hM2)
  have hM8 : ((r + 1) ^ 2) ^ 2 ≤ (((r + 1) ^ 2) ^ 2) ^ 2 :=
    hsq _ ((hM.trans hM2).trans hM4)
  have s1 : Nat.pair u v < (r + 1) ^ 2 :=
    reciprocalCost_pair_lt u v (r + 1) (by omega) (by omega)
  have s2 : Nat.pair t (Nat.pair u v) < ((r + 1) ^ 2) ^ 2 :=
    reciprocalCost_pair_lt _ _ _
      ((show t < r + 1 by omega).trans_le hM2) s1
  have s3 : Nat.pair d (Nat.pair t (Nat.pair u v)) <
      (((r + 1) ^ 2) ^ 2) ^ 2 :=
    reciprocalCost_pair_lt _ _ _
      (((show d < r + 1 by omega).trans_le hM2).trans_le hM4) s2
  have s4 : Nat.pair r (Nat.pair d (Nat.pair t (Nat.pair u v))) <
      ((((r + 1) ^ 2) ^ 2) ^ 2) ^ 2 :=
    reciprocalCost_pair_lt _ _ _
      ((((show r < r + 1 by omega).trans_le hM2).trans_le hM4).trans_le
        hM8) s3
  have hpow : ((((r + 1) ^ 2) ^ 2) ^ 2) ^ 2 = (r + 1) ^ 16 := by ring
  rw [hpow] at s4
  exact s4

/-- Packed scales bounded by the precision cost O(log r) bits.
Stull (2022), Lemma 20(2), scale metadata. -/
private theorem reciprocalCost_pack_log_bound
    (r d t u v : ℕ) (hd : d ≤ r) (ht : t ≤ r)
    (hu : u ≤ r) (hv : v ≤ r) :
    Real.logb 2 ((reciprocalCostPack r d t u v : ℝ) + 2) ≤
      16 * Real.logb 2 ((r : ℝ) + 2) := by
  have hlt := reciprocalCost_pack_lt r d t u v hd ht hu hv
  have hstrict : (r + 1) ^ 16 < (r + 2) ^ 16 :=
    Nat.pow_lt_pow_left (by omega) (by norm_num)
  have hbound : reciprocalCostPack r d t u v + 2 ≤ (r + 2) ^ 16 := by
    omega
  have hcast :
      (reciprocalCostPack r d t u v : ℝ) + 2 ≤ ((r : ℝ) + 2) ^ 16 := by
    exact_mod_cast hbound
  calc
    Real.logb 2 ((reciprocalCostPack r d t u v : ℝ) + 2) ≤
        Real.logb 2 (((r : ℝ) + 2) ^ 16) :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity) hcast
    _ = 16 * Real.logb 2 ((r : ℝ) + 2) := by
      rw [Real.logb_pow]
      ring

/-- The r-grid of a point recovered from any rational center within
one r-cell, after canonicalizing the center code.
Lutz–Lutz (2018), Theorem 3, G2; Stull (2022), Lemma 20(2). -/
private noncomputable def reciprocalCostGrid
    (code : BitString) (r e : ℕ) : Fin 2 → ℚ :=
  rationalEuclideanVectorDecode 2
    (rationalConditionalNearbyCode 2
      (rationalEuclideanVectorCode 2
        (rationalEuclideanVectorDecode 2 code)) r e)

private theorem reciprocalCostGrid_computable :
    Computable (fun z : (BitString × ℕ) × ℕ =>
      reciprocalCostGrid z.1.1 z.1.2 z.2) := by
  have hfirst : Computable (@Prod.fst (BitString × ℕ) ℕ) :=
    Computable.fst
  have hcode : Computable (fun z : (BitString × ℕ) × ℕ => z.1.1) :=
    (Computable.fst : Computable (@Prod.fst BitString ℕ)).comp hfirst
  have hr : Computable (fun z : (BitString × ℕ) × ℕ => z.1.2) :=
    (Computable.snd : Computable (@Prod.snd BitString ℕ)).comp hfirst
  have he : Computable (fun z : (BitString × ℕ) × ℕ => z.2) :=
    Computable.snd
  have hcanon : Computable (fun z : (BitString × ℕ) × ℕ =>
      rationalEuclideanVectorCode 2
        (rationalEuclideanVectorDecode 2 z.1.1)) := by
    have h := (rationalEuclideanVectorCode_computable 2).comp
      ((rationalEuclideanVectorDecode_computable 2).comp hcode)
    exact h
  have hnear : Computable (fun z : (BitString × ℕ) × ℕ =>
      rationalConditionalNearbyCode 2
        (rationalEuclideanVectorCode 2
          (rationalEuclideanVectorDecode 2 z.1.1)) z.1.2 z.2) := by
    have h := (rationalConditionalNearbyCode_computable 2).comp
      ((hcanon.pair hr).pair he)
    exact h
  have h := (rationalEuclideanVectorDecode_computable 2).comp hnear
  exact h.of_eq (fun _ => rfl)

/-- Bounded advice recovers the exact r-grid of a point from the
canonical code of any center within one r-cell.
Lutz–Lutz (2018), Theorem 3, G2; Stull (2022), Lemma 20(2). -/
private theorem reciprocalCostGrid_canonical
    (src : PlanePoint) (r i : ℕ)
    (hi : dist ((euclideanPresentation 2).ι i) src < dyadicRadius r) :
    ∃ e : ℕ, e < nearbyAdviceBound 2 ∧
      reciprocalCostGrid (natBits (euclideanCanonicalIndex 2 i)) r e =
        realDyadicGrid src r := by
  let q0 : Fin 2 → ℚ :=
    rationalEuclideanVectorDecode 2
      (natBits (euclideanCanonicalIndex 2 i))
  have hcenter :
      rationalEuclideanPoint q0 = (euclideanPresentation 2).ι i := by
    calc
      rationalEuclideanPoint q0 =
          (euclideanPresentation 2).ι (euclideanCanonicalIndex 2 i) := by
            rw [euclideanPresentation_center_rationalVector]
            have hm :
                decodeBits (natBits (euclideanCanonicalIndex 2 i)) =
                  euclideanCanonicalIndex 2 i :=
              decodeBits_natBits _
            simp only [q0, rationalEuclideanVectorDecode, hm]
            rfl
      _ = (euclideanPresentation 2).ι i :=
        euclideanCanonicalIndex_center 2 i
  have hball :
      rationalEuclideanPoint q0 ∈ Metric.ball src (dyadicRadius r) := by
    apply Metric.mem_ball.mpr
    rw [hcenter]
    exact hi
  obtain ⟨e, he, hnear⟩ :=
    rationalConditionalNearbyCode_exists src q0 r hball
  refine ⟨e, he, ?_⟩
  change rationalEuclideanVectorDecode 2
      (rationalConditionalNearbyCode 2
        (rationalEuclideanVectorCode 2 q0) r e) = _
  rw [hnear]
  exact rationalEuclideanVectorDecode_code 2 _

private theorem reciprocalCost_vector_computable
    {α : Type*} [Primcodable α] {f g : α → ℚ}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun z => reciprocalRecoveryParameterVector (f z, g z)) := by
  apply computable_rational_coordinates
  intro j
  fin_cases j
  · simpa [reciprocalRecoveryParameterVector] using hf
  · simpa [reciprocalRecoveryParameterVector] using hg

/-- The transfer program: recover the r-grid of the source point,
apply the abscissa map and the ordinate shift, and correct both
coordinates by bounded dyadic offsets.
Stull (2022), Lemma 20(2), rational reconstruction. -/
private noncomputable def reciprocalCostProgram
    (absc : (ℚ × BitString) × (ℕ × ℕ × ℕ) → ℚ) (lamQ : ℚ) (K : ℕ)
    (z : ((BitString × BitString) × ℕ) × ℕ) : BitString :=
  rationalEuclideanVectorCode 2
    (reciprocalRecoveryParameterVector
      (reciprocalDyadicCorrection
          (absc ((reciprocalCostGrid z.1.1.1 (reciprocalCostScales z.1.2).1
                (Nat.unpair z.2).1 0, z.1.1.2),
              ((reciprocalCostScales z.1.2).1,
                (reciprocalCostScales z.1.2).2.1,
                (reciprocalCostScales z.1.2).2.2.1)))
          (reciprocalCostScales z.1.2).1 2 K
          (Nat.unpair (Nat.unpair z.2).2).1,
        reciprocalDyadicCorrection
          (reciprocalCostOrdinate lamQ
            (reciprocalCostGrid z.1.1.1 (reciprocalCostScales z.1.2).1
                (Nat.unpair z.2).1 1,
              ((reciprocalCostScales z.1.2).2.2.2.1,
                (reciprocalCostScales z.1.2).2.2.2.2)))
          (reciprocalCostScales z.1.2).1 2 K
          (Nat.unpair (Nat.unpair z.2).2).2))

private theorem reciprocalCostProgram_computable
    (absc : (ℚ × BitString) × (ℕ × ℕ × ℕ) → ℚ)
    (hAbsc : Computable absc) (lamQ : ℚ) (K : ℕ) :
    Computable (reciprocalCostProgram absc lamQ K) := by
  let T := ((BitString × BitString) × ℕ) × ℕ
  have htop : Computable (@Prod.fst ((BitString × BitString) × ℕ) ℕ) :=
    Computable.fst
  have hwords : Computable (fun z : T => z.1.1) :=
    (Computable.fst :
      Computable (@Prod.fst (BitString × BitString) ℕ)).comp htop
  have hcode : Computable (fun z : T => z.1.1.1) :=
    (Computable.fst : Computable (@Prod.fst BitString BitString)).comp hwords
  have hlit : Computable (fun z : T => z.1.1.2) :=
    (Computable.snd : Computable (@Prod.snd BitString BitString)).comp hwords
  have hmeta : Computable (fun z : T => z.1.2) :=
    (Computable.snd :
      Computable (@Prod.snd (BitString × BitString) ℕ)).comp htop
  have hadv : Computable (fun z : T => z.2) := Computable.snd
  have hS : Computable (fun z : T => reciprocalCostScales z.1.2) :=
    reciprocalCostScales_computable.comp hmeta
  have hr : Computable (fun z : T => (reciprocalCostScales z.1.2).1) :=
    (Computable.fst :
      Computable (@Prod.fst ℕ (ℕ × ℕ × ℕ × ℕ))).comp hS
  have hS1 : Computable (fun z : T => (reciprocalCostScales z.1.2).2) :=
    (Computable.snd :
      Computable (@Prod.snd ℕ (ℕ × ℕ × ℕ × ℕ))).comp hS
  have hd : Computable (fun z : T => (reciprocalCostScales z.1.2).2.1) :=
    (Computable.fst : Computable (@Prod.fst ℕ (ℕ × ℕ × ℕ))).comp hS1
  have hS2 : Computable (fun z : T => (reciprocalCostScales z.1.2).2.2) :=
    (Computable.snd : Computable (@Prod.snd ℕ (ℕ × ℕ × ℕ))).comp hS1
  have ht : Computable (fun z : T =>
      (reciprocalCostScales z.1.2).2.2.1) :=
    (Computable.fst : Computable (@Prod.fst ℕ (ℕ × ℕ))).comp hS2
  have hS3 : Computable (fun z : T =>
      (reciprocalCostScales z.1.2).2.2.2) :=
    (Computable.snd : Computable (@Prod.snd ℕ (ℕ × ℕ))).comp hS2
  have hu : Computable (fun z : T =>
      (reciprocalCostScales z.1.2).2.2.2.1) :=
    (Computable.fst : Computable (@Prod.fst ℕ ℕ)).comp hS3
  have hv : Computable (fun z : T =>
      (reciprocalCostScales z.1.2).2.2.2.2) :=
    (Computable.snd : Computable (@Prod.snd ℕ ℕ)).comp hS3
  have hA : Computable (fun z : T => Nat.unpair z.2) :=
    Primrec.unpair.to_comp.comp hadv
  have ha0 : Computable (fun z : T => (Nat.unpair z.2).1) :=
    (Computable.fst : Computable (@Prod.fst ℕ ℕ)).comp hA
  have hArest : Computable (fun z : T => (Nat.unpair z.2).2) :=
    (Computable.snd : Computable (@Prod.snd ℕ ℕ)).comp hA
  have hA2 : Computable (fun z : T => Nat.unpair (Nat.unpair z.2).2) :=
    Primrec.unpair.to_comp.comp hArest
  have hf : Computable (fun z : T => (Nat.unpair (Nat.unpair z.2).2).1) :=
    (Computable.fst : Computable (@Prod.fst ℕ ℕ)).comp hA2
  have hg : Computable (fun z : T => (Nat.unpair (Nat.unpair z.2).2).2) :=
    (Computable.snd : Computable (@Prod.snd ℕ ℕ)).comp hA2
  have hgrid : Computable (fun z : T =>
      reciprocalCostGrid z.1.1.1 (reciprocalCostScales z.1.2).1
        (Nat.unpair z.2).1) := by
    have h := reciprocalCostGrid_computable.comp ((hcode.pair hr).pair ha0)
    exact h
  have hgx : Computable (fun z : T =>
      reciprocalCostGrid z.1.1.1 (reciprocalCostScales z.1.2).1
        (Nat.unpair z.2).1 0) :=
    Computable.fin_app.comp hgrid (Computable.const (0 : Fin 2))
  have hgy : Computable (fun z : T =>
      reciprocalCostGrid z.1.1.1 (reciprocalCostScales z.1.2).1
        (Nat.unpair z.2).1 1) :=
    Computable.fin_app.comp hgrid (Computable.const (1 : Fin 2))
  have hX : Computable (fun z : T =>
      absc ((reciprocalCostGrid z.1.1.1 (reciprocalCostScales z.1.2).1
            (Nat.unpair z.2).1 0, z.1.1.2),
          ((reciprocalCostScales z.1.2).1,
            (reciprocalCostScales z.1.2).2.1,
            (reciprocalCostScales z.1.2).2.2.1))) := by
    have h := hAbsc.comp ((hgx.pair hlit).pair (hr.pair (hd.pair ht)))
    exact h
  have hY : Computable (fun z : T =>
      reciprocalCostOrdinate lamQ
        (reciprocalCostGrid z.1.1.1 (reciprocalCostScales z.1.2).1
            (Nat.unpair z.2).1 1,
          ((reciprocalCostScales z.1.2).2.2.2.1,
            (reciprocalCostScales z.1.2).2.2.2.2))) := by
    have h := (reciprocalCostOrdinate_computable lamQ).comp
      (hgy.pair (hu.pair hv))
    exact h
  have hCX : Computable (fun z : T =>
      reciprocalDyadicCorrection
        (absc ((reciprocalCostGrid z.1.1.1 (reciprocalCostScales z.1.2).1
              (Nat.unpair z.2).1 0, z.1.1.2),
            ((reciprocalCostScales z.1.2).1,
              (reciprocalCostScales z.1.2).2.1,
              (reciprocalCostScales z.1.2).2.2.1)))
        (reciprocalCostScales z.1.2).1 2 K
        (Nat.unpair (Nat.unpair z.2).2).1) := by
    have h := (reciprocalDyadicCorrection_computable 2 K).comp
      ((hX.pair hr).pair hf)
    exact h
  have hCY : Computable (fun z : T =>
      reciprocalDyadicCorrection
        (reciprocalCostOrdinate lamQ
          (reciprocalCostGrid z.1.1.1 (reciprocalCostScales z.1.2).1
              (Nat.unpair z.2).1 1,
            ((reciprocalCostScales z.1.2).2.2.2.1,
              (reciprocalCostScales z.1.2).2.2.2.2)))
        (reciprocalCostScales z.1.2).1 2 K
        (Nat.unpair (Nat.unpair z.2).2).2) := by
    have h := (reciprocalDyadicCorrection_computable 2 K).comp
      ((hY.pair hr).pair hg)
    exact h
  have hvec := reciprocalCost_vector_computable hCX hCY
  have h := (rationalEuclideanVectorCode_computable 2).comp hvec
  exact h.of_eq (fun _ => rfl)

/-- Advice bound for one grid index and two dyadic corrections.
Stull (2022), Lemma 20(2). -/
private noncomputable def reciprocalCostAdviceBound (K : ℕ) : ℕ :=
  (max (nearbyAdviceBound 2) (2 * K + 1)) ^ 4

private theorem reciprocalCost_advice_lt
    (M e f g : ℕ) (he : e < M) (hf : f < M) (hg : g < M) :
    Nat.pair e (Nat.pair f g) < M ^ 4 := by
  have hfg : Nat.pair f g < M ^ 2 := reciprocalCost_pair_lt f g M hf hg
  have hM : M ≤ M ^ 2 := by nlinarith only [he]
  have h := reciprocalCost_pair_lt e (Nat.pair f g) (M ^ 2)
    (he.trans_le hM) hfg
  have hpow : (M ^ 2) ^ 2 = M ^ 4 := by ring
  rw [hpow] at h
  exact h

/-- If the abscissa and ordinate updates of the source grid are
within B cells of the target point, bounded advice makes the
program output a rational point within one r-cell of the target.
Stull (2022), Lemma 20(2), finite-advice correction. -/
private theorem reciprocalCostProgram_correct
    (absc : (ℚ × BitString) × (ℕ × ℕ × ℕ) → ℚ) (lamQ : ℚ) (K : ℕ)
    (B : ℝ) (hB : 0 ≤ B) (hK : B * 4 + 2 ≤ (K : ℝ))
    (src tgt : PlanePoint) (lit : BitString) (r d t u v : ℕ)
    (hX : |(absc ((realDyadicGrid src r 0, lit), (r, d, t)) : ℝ) -
        tgt 0| ≤ B * dyadicRadius r)
    (hY : |(reciprocalCostOrdinate lamQ
          (realDyadicGrid src r 1, (u, v)) : ℝ) -
        tgt 1| ≤ B * dyadicRadius r)
    (i : ℕ)
    (hi : dist ((euclideanPresentation 2).ι i) src < dyadicRadius r) :
    ∃ e < reciprocalCostAdviceBound K, ∃ q : Fin 2 → ℚ,
      reciprocalCostProgram absc lamQ K
          (((natBits (euclideanCanonicalIndex 2 i), lit),
            reciprocalCostPack r d t u v), e) =
        rationalEuclideanVectorCode 2 q ∧
      dist (rationalEuclideanPoint q) tgt < dyadicRadius r := by
  obtain ⟨a₀, ha₀, hgrid⟩ := reciprocalCostGrid_canonical src r i hi
  obtain ⟨f, g, hf, hg, hnear⟩ :=
    reciprocalRecovery_plane_correction (tgt 0) (tgt 1) _ _ r K B
      hB hK hX hY
  refine ⟨Nat.pair a₀ (Nat.pair f g), ?_,
    reciprocalRecoveryParameterVector
      (reciprocalDyadicCorrection
          (absc ((realDyadicGrid src r 0, lit), (r, d, t))) r 2 K f,
        reciprocalDyadicCorrection
          (reciprocalCostOrdinate lamQ
            (realDyadicGrid src r 1, (u, v))) r 2 K g), ?_, ?_⟩
  · apply reciprocalCost_advice_lt
    · exact lt_of_lt_of_le ha₀ (le_max_left _ _)
    · exact lt_of_lt_of_le hf (le_max_right _ _)
    · exact lt_of_lt_of_le hg (le_max_right _ _)
  · simp only [reciprocalCostProgram, reciprocalCostScales_pack,
      Nat.unpair_pair]
    rw [hgrid]
  · have htgt : lineParameters (tgt 0) (tgt 1) = tgt := by
      apply PiLp.ext
      intro j
      fin_cases j
      · change tgt 0 = tgt 0
        rfl
      · change tgt 1 = tgt 1
        rfl
    rw [← htgt]
    exact hnear

/-- A literal word of length k for every numerator below 2^k.
Stull (2022), Lemma 20(2), literal suffix. -/
private theorem reciprocalCost_word_exists :
    ∀ k e : ℕ, e < 2 ^ k →
      ∃ v : BitString, v.length = k ∧ Kolmogorov.bitsNum v = e
  | 0, e, he => by
      have he0 : e = 0 := by simpa using he
      subst he0
      exact ⟨[], rfl, rfl⟩
  | k + 1, e, he => by
      have he2 : e / 2 < 2 ^ k := by
        rw [pow_succ] at he
        omega
      obtain ⟨v, hv, hnum⟩ := reciprocalCost_word_exists k (e / 2) he2
      refine ⟨v ++ [decide (e % 2 = 1)], ?_, ?_⟩
      · simp [hv]
      · rw [Kolmogorov.bitsNum_append_singleton, hnum]
        split_ifs with hbit
        · simp only [decide_eq_true_eq] at hbit
          omega
        · simp only [decide_eq_true_eq] at hbit
          omega

/-- The r-grid abscissa of a line point from its exact numerator.
Stull (2022), Lemma 20(2). -/
private theorem reciprocalCost_grid_abscissa
    (a b x : ℝ) (r N : ℕ) (h : ⌊(2 : ℝ) ^ r * x⌋ = (N : ℤ)) :
    realDyadicGrid (linePoint a b x) r 0 =
      (N : ℚ) * ((2 : ℚ) ^ r)⁻¹ := by
  change realDyadicFloor (linePoint a b x 0) r = _
  rw [linePoint_zero, realDyadicFloor, mul_comm x, h]
  push_cast
  rw [div_eq_mul_inv]

private theorem reciprocalCost_grid_close
    (z : PlanePoint) (r : ℕ) (j : Fin 2) :
    |(realDyadicGrid z r j : ℝ) - z j| ≤ dyadicRadius r := by
  obtain ⟨hlo, hhi⟩ := realDyadicFloor_error (z j) r
  change |(realDyadicFloor (z j) r : ℝ) - z j| ≤ dyadicRadius r
  rw [abs_sub_comm, abs_of_nonneg hlo]
  exact hhi.le

private theorem reciprocalCost_radius_scale
    (k H : ℕ) (hk : k ≤ H) :
    (2 : ℝ) ^ k * dyadicRadius H = dyadicRadius (H - k) := by
  obtain ⟨j, rfl⟩ : ∃ j, H = k + j := ⟨H - k, by omega⟩
  rw [Nat.add_sub_cancel_left]
  unfold dyadicRadius
  rw [pow_add, ← mul_assoc, ← mul_pow]
  norm_num

private theorem reciprocalCost_radius_cap (u r : ℕ) :
    |dyadicRadius (min u r) - dyadicRadius u| ≤ dyadicRadius r := by
  have hr := dyadicRadius_pos r
  by_cases h : u ≤ r
  · rw [min_eq_left h, sub_self, abs_zero]
    exact hr.le
  · have hru : r ≤ u := by omega
    rw [min_eq_right hru]
    have hmono : dyadicRadius u ≤ dyadicRadius r := dyadicRadius_antitone hru
    have hpos := dyadicRadius_pos u
    rw [abs_of_nonneg (by linarith only [hmono])]
    linarith only [hpos]

/-- The ordinate of the longer continuation differs from that of the
shorter one by a dyadic translation, up to 2|a| r-cells.
Stull (2022), Lemma 20(2), ordinate estimate. -/
private theorem reciprocalCost_ordinate_move
    (a b β lam : ℝ) (hβ : 0 < β ∧ β < 1 / 8) (hlam : a * β = lam)
    (w : BitString) (H n n' r : ℕ)
    (hn'H : n' ≤ H) (hnH : n ≤ H) (hrH : r ≤ H) :
    |(linePoint a b (reciprocalContinuationAbscissa β w H n') 1 -
        linePoint a b (reciprocalContinuationAbscissa β w H n) 1) -
      lam * (dyadicRadius (H - n') - dyadicRadius (H - n))| ≤
      2 * |a| * dyadicRadius r := by
  rw [linePoint_one, linePoint_one,
    ← reciprocalCost_radius_scale n' H hn'H,
    ← reciprocalCost_radius_scale n H hnH]
  have heq :
      a * reciprocalContinuationAbscissa β w H n' + b -
          (a * reciprocalContinuationAbscissa β w H n + b) -
        lam * ((2 : ℝ) ^ n' * dyadicRadius H -
          (2 : ℝ) ^ n * dyadicRadius H) =
      a * (reciprocalContinuationAbscissa β w H n' -
          reciprocalContinuationAbscissa β w H n) -
        lam * ((2 : ℝ) ^ n' - (2 : ℝ) ^ n) * dyadicRadius H := by
    ring
  rw [heq]
  have htr := reciprocalCost_ordinate_translation a β lam hβ hlam w H n n'
  have hrad : dyadicRadius H ≤ dyadicRadius r := dyadicRadius_antitone hrH
  have hscaled := mul_le_mul_of_nonneg_left hrad
    (by positivity : (0 : ℝ) ≤ 2 * |a|)
  exact htr.trans hscaled

private theorem reciprocalCost_move_symm
    (y y' lam s c : ℝ) (h : |(y' - y) - lam * s| ≤ c) :
    |(y - y') - (-lam) * s| ≤ c := by
  have heq : (y - y') - (-lam) * s = -((y' - y) - lam * s) := by ring
  rw [heq, abs_neg]
  exact h

/-- The shifted grid ordinate is within (1+2|λ|+2|a|) r-cells of the
target ordinate. Stull (2022), Lemma 20(2), ordinate estimate. -/
private theorem reciprocalCost_ordinate_bound
    (a lam : ℝ) (lamQ q : ℚ) (hlamQ : (lamQ : ℝ) = lam)
    (y y' s1 s2 R : ℝ) (u1 u2 : ℕ)
    (hq : |(q : ℝ) - y| ≤ R)
    (hmove : |(y' - y) - lam * (s1 - s2)| ≤ 2 * |a| * R)
    (h1 : |dyadicRadius u1 - s1| ≤ R)
    (h2 : |dyadicRadius u2 - s2| ≤ R) :
    |(reciprocalCostOrdinate lamQ (q, (u1, u2)) : ℝ) - y'| ≤
      (1 + 2 * |lam| + 2 * |a|) * R := by
  have hcast :
      (reciprocalCostOrdinate lamQ (q, (u1, u2)) : ℝ) =
        (q : ℝ) + lam * (dyadicRadius u1 - dyadicRadius u2) := by
    simp only [reciprocalCostOrdinate]
    push_cast
    rw [hlamQ]
    simp only [dyadicRadius, inv_pow]
  have hl1 : |lam * (dyadicRadius u1 - s1)| ≤ |lam| * R := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg lam)
  have hl2 : |lam * (dyadicRadius u2 - s2)| ≤ |lam| * R := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg lam)
  rw [hcast]
  obtain ⟨hq1, hq2⟩ := abs_le.mp hq
  obtain ⟨hm1, hm2⟩ := abs_le.mp hmove
  obtain ⟨ha1, ha2⟩ := abs_le.mp hl1
  obtain ⟨hb1, hb2⟩ := abs_le.mp hl2
  apply abs_le.mpr
  constructor
  · linarith only [hq1, hm2, ha1, hb2]
  · linarith only [hq2, hm1, ha2, hb1]

/-- Stull (2022), Lemma 20(2): for a dyadic λ = a·β, the precision-r
complexity of the line point of a reciprocal continuation changes by
at most n'-n plus O(log r) when the copy length grows from n to n',
uniformly for every visible precision H-m ≤ r ≤ H and every intercept. -/
theorem reciprocalContinuation_cost_variation_uniform
    (a β lam : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (hlam : a * β = lam)
    (hDyadic : ∃ e : ℤ, ∃ k : ℕ,
      lam = (e : ℝ) * ((2 : ℝ)^k)⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (b : ℝ) (w : BitString) (H m n n' r : ℕ),
        0 < H → n ≤ n' → n' ≤ m → m ≤ H →
        w.length = H - m → H - m ≤ r → r ≤ H →
        |(precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b
              (reciprocalContinuationAbscissa β w H n'))
            (dyadicRadius r) : ℝ) -
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b
              (reciprocalContinuationAbscissa β w H n))
            (dyadicRadius r) : ℝ)| ≤
          (n' - n : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨lamQ, hlamQ⟩ : ∃ q : ℚ, (q : ℝ) = lam := by
    obtain ⟨e, k, hek⟩ := hDyadic
    refine ⟨(e : ℚ) * ((2 : ℚ) ^ k)⁻¹, ?_⟩
    rw [hek]
    simp
  have hlamNeg : ((-lamQ : ℚ) : ℝ) = -lam := by
    rw [Rat.cast_neg, hlamQ]
  have hB : (0 : ℝ) ≤ 1 + 2 * |lam| + 2 * |a| := by positivity
  obtain ⟨K, hK⟩ := exists_nat_ge ((1 + 2 * |lam| + 2 * |a|) * 4 + 2)
  have hFc := reciprocalCostProgram_computable
    reciprocalCostForwardAbscissa reciprocalCostForwardAbscissa_computable
    lamQ K
  have hGc := reciprocalCostProgram_computable
    reciprocalCostBackwardAbscissa reciprocalCostBackwardAbscissa_computable
    (-lamQ) K
  obtain ⟨C, hC, hVar⟩ :=
    reciprocalPrecisionCost_variation_of_reconstruction _ _ hFc hGc
      (reciprocalCostAdviceBound K) 16 (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro b w H m n n' r _hH hnn' hn'm hmH hw hvr hrH
  have hnm : n ≤ m := hnn'.trans hn'm
  have hn'H : n' ≤ H := hn'm.trans hmH
  have hnH : n ≤ H := hnm.trans hmH
  obtain ⟨e, he, hshift⟩ :=
    reciprocalCost_visible_numerator_shift β hβ H m n n' r
      hnn' hn'm hmH hvr hrH
  obtain ⟨lit, hlitLen, hlitNum⟩ :=
    reciprocalCost_word_exists (min (n' - n) r) e he
  obtain ⟨hGn, hQn, -⟩ :=
    reciprocalCost_grid_identity β hβ w H m n r hnm hmH hw hvr hrH
  obtain ⟨hGn', hQn', -⟩ :=
    reciprocalCost_grid_identity β hβ w H m n' r hn'm hmH hw hvr hrH
  have hR := dyadicRadius_pos r
  have hRB : dyadicRadius r ≤
      (1 + 2 * |lam| + 2 * |a|) * dyadicRadius r :=
    le_mul_of_one_le_left hR.le
      (by linarith only [abs_nonneg lam, abs_nonneg a])
  have hFwdX :
      reciprocalCostForwardAbscissa
          ((realDyadicGrid
              (linePoint a b (reciprocalContinuationAbscissa β w H n)) r 0,
            lit), (r, r - (H - m), min (n' - n) r)) =
        realDyadicGrid
          (linePoint a b (reciprocalContinuationAbscissa β w H n')) r 0 := by
    rw [reciprocalCost_grid_abscissa a b _ r _ hGn,
      reciprocalCost_grid_abscissa a b _ r _ hGn', hshift]
    exact reciprocalCostForwardAbscissa_eq _ _ _ r _ e lit hQn hlitNum
  have hBwdX :
      reciprocalCostBackwardAbscissa
          ((realDyadicGrid
              (linePoint a b (reciprocalContinuationAbscissa β w H n')) r 0,
            ([] : BitString)), (r, r - (H - m), min (n' - n) r)) =
        realDyadicGrid
          (linePoint a b (reciprocalContinuationAbscissa β w H n)) r 0 := by
    rw [reciprocalCost_grid_abscissa a b _ r _ hGn',
      reciprocalCost_grid_abscissa a b _ r _ hGn, hshift]
    rw [hshift] at hQn'
    exact reciprocalCostBackwardAbscissa_eq _ _ _ r _ e [] hQn' he
  have hmove := reciprocalCost_ordinate_move a b β lam hβ hlam w H n n' r
    hn'H hnH hrH
  have hForward : ∀ i : ℕ,
      dist ((euclideanPresentation 2).ι i)
          (linePoint a b (reciprocalContinuationAbscissa β w H n)) <
        dyadicRadius r →
      ∃ k < reciprocalCostAdviceBound K, ∃ v : Fin 2 → ℚ,
        reciprocalCostProgram reciprocalCostForwardAbscissa lamQ K
            (((natBits (euclideanCanonicalIndex 2 i), lit),
              reciprocalCostPack r (r - (H - m)) (min (n' - n) r)
                (min (H - n') r) (min (H - n) r)), k) =
          rationalEuclideanVectorCode 2 v ∧
        dist (rationalEuclideanPoint v)
            (linePoint a b (reciprocalContinuationAbscissa β w H n')) <
          dyadicRadius r := by
    intro i hi
    refine reciprocalCostProgram_correct _ lamQ K _ hB hK _ _ lit r _ _ _ _
      ?_ ?_ i hi
    · rw [hFwdX]
      exact (reciprocalCost_grid_close _ r 0).trans hRB
    · exact reciprocalCost_ordinate_bound a lam lamQ _ hlamQ _ _ _ _ _ _ _
        (reciprocalCost_grid_close _ r 1) hmove
        (reciprocalCost_radius_cap (H - n') r)
        (reciprocalCost_radius_cap (H - n) r)
  have hBackward : ∀ i : ℕ,
      dist ((euclideanPresentation 2).ι i)
          (linePoint a b (reciprocalContinuationAbscissa β w H n')) <
        dyadicRadius r →
      ∃ k < reciprocalCostAdviceBound K, ∃ v : Fin 2 → ℚ,
        reciprocalCostProgram reciprocalCostBackwardAbscissa (-lamQ) K
            (((natBits (euclideanCanonicalIndex 2 i), ([] : BitString)),
              reciprocalCostPack r (r - (H - m)) (min (n' - n) r)
                (min (H - n') r) (min (H - n) r)), k) =
          rationalEuclideanVectorCode 2 v ∧
        dist (rationalEuclideanPoint v)
            (linePoint a b (reciprocalContinuationAbscissa β w H n)) <
          dyadicRadius r := by
    intro i hi
    refine reciprocalCostProgram_correct _ (-lamQ) K _ hB hK _ _ [] r _ _ _ _
      ?_ ?_ i hi
    · rw [hBwdX]
      exact (reciprocalCost_grid_close _ r 0).trans hRB
    · have h := reciprocalCost_ordinate_bound a (-lam) (-lamQ) _ hlamNeg
        _ _ _ _ _ _ _
        (reciprocalCost_grid_close _ r 1)
        (reciprocalCost_move_symm _ _ _ _ _ hmove)
        (reciprocalCost_radius_cap (H - n') r)
        (reciprocalCost_radius_cap (H - n) r)
      rwa [abs_neg] at h
  have hmeta := reciprocalCost_pack_log_bound r (r - (H - m))
    (min (n' - n) r) (min (H - n') r) (min (H - n) r)
    (Nat.sub_le _ _) (min_le_right _ _) (min_le_right _ _)
    (min_le_right _ _)
  have hMain := hVar
    (linePoint a b (reciprocalContinuationAbscissa β w H n))
    (linePoint a b (reciprocalContinuationAbscissa β w H n'))
    lit [] _ _ r (min (n' - n) r)
    (le_of_eq hlitLen) (Nat.zero_le _) (min_le_right _ _)
    hmeta hmeta hForward hBackward
  have hcast : ((min (n' - n) r : ℕ) : ℝ) ≤ (n' : ℝ) - (n : ℝ) := by
    rw [← Nat.cast_sub hnn']
    exact_mod_cast min_le_left _ _
  linarith only [hMain, hcast]

/-- At fixed intercept, the cost variation between two reciprocal continuations
is bounded by the newly copied length plus logarithmic metadata.
Stull (2022), Lemma 20(2). -/
theorem reciprocalContinuation_cost_variation
    (a b β lam : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (hlam : a * β = lam)
    (hDyadic : ∃ e : ℤ, ∃ k : ℕ,
      lam = (e : ℝ) * ((2 : ℝ) ^ k)⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (w : BitString) (H m n n' r : ℕ),
        0 < H → n ≤ n' → n' ≤ m → m ≤ H →
        w.length = H - m → H - m ≤ r → r ≤ H →
        |(precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b (reciprocalContinuationAbscissa β w H n'))
            (dyadicRadius r) : ℝ) -
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b (reciprocalContinuationAbscissa β w H n))
            (dyadicRadius r) : ℝ)| ≤
          (n' - n : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C, hC, hBound⟩ :=
    reciprocalContinuation_cost_variation_uniform a β lam hβ hlam hDyadic
  exact ⟨C, hC, hBound b⟩

end Kolmogorov.PointToSet
