/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.StullPinnedSquareFibres
import EffectiveDimension.Distance.StullPinnedSquareWords
import EffectiveDimension.Spectrum.MaskedReal
import EffectiveDimension.Oracle.LiteralLength
import EffectiveDimension.Dimension.MayordomoLower
import EffectiveDimension.SelfSimilar.VariableRatioPointDimension
import EffectiveDimension.Projections.LineIncidenceComplexity

/-!
# Description bounds for points in square-digit fibres

Stull, arXiv:2207.12501v2, Lemma 30. At depth `r` a point is
described by the square-root many parameter bits, the (r) first
coordinate bits, and the free second-coordinate bits.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter
open scoped Computability ENNReal Topology

noncomputable section

private def squarePackedRead (p w : BitString) (i : ℕ) : Bool :=
  w.getD (pinnedSquareFreeCount (squareWordTarget p) i) false

private theorem squarePackedRead_computable :
    Computable (fun z : (BitString × BitString) × ℕ =>
      squarePackedRead z.1.1 z.1.2 z.2) := by
  have hp : Computable (fun z : (BitString × BitString) × ℕ => z.1.1) :=
    Computable.fst.comp Computable.fst
  have hw : Computable (fun z : (BitString × BitString) × ℕ => z.1.2) :=
    Computable.snd.comp Computable.fst
  have hc := squareFreeCount_computable.comp (hp.pair Computable.snd)
  exact (Primrec.list_getD false).to_comp.comp hw hc

private def squareUnpackedWord (p w : BitString) (d : ℕ) : BitString :=
  (List.range d).map (squarePackedRead p w)

private theorem squareUnpackedWord_computable :
    Computable (fun z : (BitString × BitString) × ℕ => squareUnpackedWord z.1.1 z.1.2 z.2) := by
  have hl := Primrec.list_range.to_comp.comp (Computable.snd :
    Computable (fun z : (BitString × BitString) × ℕ => z.2))
  let τ := ((BitString × BitString) × ℕ) × ℕ
  have hwords : Computable (fun z : τ => z.1.1) :=
    Computable.fst.comp Computable.fst
  have hind : Computable (fun z : τ => z.2) := Computable.snd
  have hw := squarePackedRead_computable.comp (hwords.pair hind)
  exact Computable.list_map hl hw.to₂

private def squareFibreLiteralVector (p x w : BitString) : Fin 2 → ℚ :=
  fun i => if i = 0 then dyLeft x else
    dyLeft (squareOutputWord p (squareUnpackedWord p w x.length) x.length)

private def squareFibreLiteralCode (fs : List BitString) : BitString :=
  rationalEuclideanVectorCode 2
    (squareFibreLiteralVector (fs.getD 0 []) (fs.getD 1 []) (fs.getD 2 []))

private theorem squareFibreLiteralCode_computable : Computable squareFibreLiteralCode := by
  apply (rationalEuclideanVectorCode_computable 2).comp
  apply computable_rational_coordinates
  intro i
  have hp : Computable (fun fs : List BitString => fs.getD 0 []) :=
    (Primrec.list_getD []).to_comp.comp Computable.id (Computable.const 0)
  have hx : Computable (fun fs : List BitString => fs.getD 1 []) :=
    (Primrec.list_getD []).to_comp.comp Computable.id (Computable.const 1)
  have hw : Computable (fun fs : List BitString => fs.getD 2 []) :=
    (Primrec.list_getD []).to_comp.comp Computable.id (Computable.const 2)
  by_cases hi : i = 0
  · simpa only [squareFibreLiteralVector, ite_eq_left hi] using computable_dyLeft.comp hx
  · have hd := Primrec.list_length.to_comp.comp hx
    have hu := squareUnpackedWord_computable.comp ((hp.pair hw).pair hd)
    simpa only [squareFibreLiteralVector, ite_eq_right hi] using
      computable_dyLeft.comp (squareOutputWord_computable.comp ((hp.pair hu).pair hd))

private def squareFreeMask (target : ℕ → ℕ) (i : ℕ) : Bool :=
  decide (¬ pinnedSquareDigit (i+1) ∧ pinnedSquareFreeCount target i < target (i+1))

private theorem squareFreeMask_count (target : ℕ → ℕ) (d : ℕ) :
    ((List.range d).filter (squareFreeMask target)).length =
      pinnedSquareFreeCount target d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases hs : pinnedSquareDigit (d+1)
    · simp [squareFreeMask, hs, pinnedSquareFreeCount]
    · by_cases hinc : pinnedSquareFreeCount target d < target (d+1)
      · simp [squareFreeMask, hs, hinc, pinnedSquareFreeCount]
      · simp [squareFreeMask, hs, hinc, pinnedSquareFreeCount]

private def squareFibrePayload (p : BitString) (y : CantorSeq) (d : ℕ) : BitString :=
  ((List.range d).filter (squareFreeMask (squareWordTarget p))).map y

private theorem squareFibrePayload_length (p : BitString) (y : CantorSeq) (d : ℕ) :
    (squareFibrePayload p y d).length = pinnedSquareFreeCount (squareWordTarget p) d := by
  rw [squareFibrePayload, List.length_map, squareFreeMask_count]

private theorem squareFibrePayload_output (p : BitString) (y : CantorSeq) (d : ℕ) :
    squareOutputWord p (squareUnpackedWord p (squareFibrePayload p y d) d) d =
      cantorPrefix (pinnedSquareFibreDigits (squarePad p) y) d := by
  rw [squareOutputWord_eq]
  apply squarePrefix_eq
  intro i hi
  have ht : squareWordTarget p = pinnedSquareTarget (squarePad p) :=
    funext (squareWordTarget_eq p)
  by_cases hs : pinnedSquareDigit (i+1)
  · simp only [pinnedSquareFibreDigits, ite_eq_left hs]
  · by_cases hinc : pinnedSquareFreeCount (squareWordTarget p) i < squareWordTarget p (i+1)
    · have hmask : squareFreeMask (squareWordTarget p) i = true := by simp [squareFreeMask, hs, hinc]
      have hread := (filterMap_getD (squareFreeMask (squareWordTarget p)) y d i hi hmask).2
      rw [squareFreeMask_count] at hread
      have hword : squarePad (squareUnpackedWord p (squareFibrePayload p y d) d) i =
          squarePackedRead p (squareFibrePayload p y d) i := by
        rw [show squareUnpackedWord p (squareFibrePayload p y d) d =
          cantorPrefix (squarePackedRead p (squareFibrePayload p y d)) d from
            binaryPrefix_eq_cantorPrefix _ _]
        exact squarePad_prefix _ _ i hi
      have hinc' : pinnedSquareFreeCount (pinnedSquareTarget (squarePad p)) i <
          pinnedSquareTarget (squarePad p) (i+1) := by rwa [ht] at hinc
      simp only [pinnedSquareFibreDigits, ite_eq_right hs, ite_eq_left hinc', hword]
      exact hread
    · have hinc' : ¬ pinnedSquareFreeCount (pinnedSquareTarget (squarePad p)) i <
          pinnedSquareTarget (squarePad p) (i+1) := by rwa [ht] at hinc
      simp only [pinnedSquareFibreDigits, ite_eq_right hs, ite_eq_right hinc']

private theorem squarePrefix_dist_left (w : CantorSeq) (d : ℕ) :
    dist (dyLeft (cantorPrefix w d) : ℝ) (cantorReal w) ≤ dyadicRadius d := by
  have h := squarePrefix_bounds w d
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h.1)]
  linarith [h.2]

private theorem squarePackedApprox (p x y : CantorSeq) (r : ℕ) :
    let d := r + 2
    let P := cantorPrefix p (Nat.sqrt d)
    let X := cantorPrefix x d
    let W := squareFibrePayload P y d
    dist (rationalEuclideanPoint (squareFibreLiteralVector P X W))
      (pinnedSquareFibrePoint p x y) < dyadicRadius r := by
  let d := r + 2
  let P := cantorPrefix p (Nat.sqrt d)
  let X := cantorPrefix x d
  let W := squareFibrePayload P y d
  let z := rationalEuclideanPoint (squareFibreLiteralVector P X W)
  let a := pinnedSquareFibrePoint p x y
  have hp : ∀ i < Nat.sqrt d, squarePad P i = p i := squarePad_prefix _ _
  have hy := squarePrefix_eq d (pinnedSquareFibreDigits_eq_of_prefix (r := d) hp
    (fun _ _ => rfl : ∀ i < d, y i = y i))
  have h₁ : dist (z 0) (a 0) ≤ dyadicRadius d := squarePrefix_dist_left x d
  have h₂ : dist (z 1) (a 1) ≤ dyadicRadius d := by
    rw [show z 1 =
      (dyLeft (squareOutputWord P (squareUnpackedWord P W d) d) : ℝ) by
        simp [z, squareFibreLiteralVector, X, cantorPrefix_length, rationalEuclideanPoint_apply],
      squareFibrePayload_output P y d, hy]
    exact squarePrefix_dist_left (pinnedSquareFibreDigits p y) d
  have hdist : dist z a ≤ 2 * dyadicRadius d := by
    have h₁' := pow_le_pow_left₀ dist_nonneg h₁ 2
    have h₂' := pow_le_pow_left₀ dist_nonneg h₂ 2
    have h := PiLp.dist_sq_eq_of_L2 z a
    rw [Fin.sum_univ_two] at h
    nlinarith only [h₁',h₂',h,dyadicRadius_pos d,dist_nonneg (x := z) (y := a)]
  have hρ : 4 * dyadicRadius d = dyadicRadius r := by
    simp only [d, dyadicRadius, pow_add]
    norm_num
    ring
  change dist z a < dyadicRadius r
  linarith [dyadicRadius_pos d]

private theorem squareDensity_nonneg_le_half (p : CantorSeq) :
    0 ≤ pinnedSquareDensity p ∧ pinnedSquareDensity p ≤ 1/2 := by
  have h := cantorReal_mem_Icc p
  unfold pinnedSquareDensity
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Encoding the shared parameter prefix and just the independent bits
gives the point's precision description at the fibre density. -/
theorem pinnedSquareFibrePoint_precision_upper (p x y : CantorSeq) :
    ∃ c : ℝ, ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (pinnedSquareFibrePoint p x y) (dyadicRadius r) : ℝ) ≤
      (1 + pinnedSquareDensity p) * (r : ℝ) + Nat.sqrt (r + 2) +
        6 * Real.logb 2 ((r : ℝ) + 2) + c := by
  obtain ⟨c, hc⟩ := oracleComplexity_framed_le_length_add_log ∅ 3
    squareFibreLiteralCode squareFibreLiteralCode_computable
  refine ⟨c + 15, fun r => ?_⟩
  let d := r+2
  have hd : (d : ℝ) = r + 2 := by simp [d]
  let P := cantorPrefix p (Nat.sqrt d)
  let X := cantorPrefix x d
  let W := squareFibrePayload P y d
  let δ := pinnedSquareDensity p
  have hδ : 0 ≤ δ ∧ δ ≤ 1/2 := squareDensity_nonneg_le_half p
  have hp : ∀ i < Nat.sqrt d, squarePad P i = p i := squarePad_prefix _ _
  have htarget : squareWordTarget P = pinnedSquareTarget (squarePad P) :=
    funext (squareWordTarget_eq P)
  have hW : W.length = pinnedSquareFreeCount (pinnedSquareTarget p) d := by
    change (squareFibrePayload P y d).length = _
    rw [squareFibrePayload_length, htarget, pinnedSquareFreeCount_eq_of_prefix d hp]
  have hlen : (([P,X,W] : List BitString).map List.length).sum =
      Nat.sqrt d + d + pinnedSquareFreeCount (pinnedSquareTarget p) d := by
    simp [P, X, hW, Nat.add_assoc]
  have hfree : (pinnedSquareFreeCount (pinnedSquareTarget p) d : ℝ) ≤ δ * d :=
    sub_nonneg.mp (pinnedSquareTarget_discrepancy p d).1
  have hlen' : ((([P,X,W] : List BitString).map List.length).sum : ℝ) ≤
      (Nat.sqrt d : ℝ) + (1 + δ) * d := by
    rw [hlen]
    push_cast
    linarith
  have hlen'' : ((([P,X,W] : List BitString).map List.length).sum : ℝ) ≤ 3 * (d : ℝ) := by
    have h₁ : (Nat.sqrt d : ℝ) ≤ d := by exact_mod_cast Nat.sqrt_le_self d
    have h₂ := mul_le_mul_of_nonneg_right hδ.2 (Nat.cast_nonneg d)
    linarith
  have hlog : Real.logb 2 (((( [P,X,W] : List BitString).map List.length).sum : ℝ) + 2) ≤
      Real.logb 2 ((r : ℝ) + 2) + 2 := by
    calc
      _ ≤ Real.logb 2 (4 * ((r : ℝ) + 2)) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
        rw [hd] at hlen''
        linarith [Nat.cast_nonneg (α := ℝ) r]
      _ = _ := by
        rw [Real.logb_mul (by norm_num) (by positivity),
          show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        ring
  have hcost := hc [P,X,W] (by simp)
  norm_num only [Nat.cast_ofNat] at hcost
  change (oracleComplexity ∅
    (rationalEuclideanVectorCode 2 (squareFibreLiteralVector P X W)) : ℝ) ≤ _ at hcost
  have hK := euclideanPrecisionComplexity_le_rationalVectorCode ∅ 2
    (pinnedSquareFibrePoint p x y) r (squareFibreLiteralVector P X W) (squarePackedApprox p x y r)
  have hKR : (precisionComplexityNat (euclideanPresentation 2) ∅
      (pinnedSquareFibrePoint p x y) (dyadicRadius r) : ℝ) ≤
      (oracleComplexity ∅ (rationalEuclideanVectorCode 2 (squareFibreLiteralVector P X W)) : ℝ) :=
    by exact_mod_cast hK
  rw [hd, mul_add] at hlen'
  change _ ≤ (1 + δ) * (r : ℝ) + (Nat.sqrt d : ℝ) + 6 * Real.logb 2 ((r : ℝ) + 2) + (c + 15)
  linarith

private theorem square_sqrt_eventually_le {g : ℝ} (hg : 0 < g) :
    ∀ᶠ r : ℕ in atTop, (Nat.sqrt (r + 2) : ℝ) ≤ g * r := by
  let C : ℝ := (g / 2)⁻¹
  have hC : 0 < C := inv_pos.mpr (by positivity)
  have hrT : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hrT.eventually_ge_atTop (C^2), eventually_ge_atTop (2 : ℕ)] with r hr hr₂
  have hr₂' : (2 : ℝ) ≤ r := by exact_mod_cast hr₂
  have hrs : (0 : ℝ) ≤ (r : ℝ) + 2 := by positivity
  have hsq : C ≤ Real.sqrt ((r : ℝ) + 2) := (Real.le_sqrt hC.le hrs).mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg ((r : ℝ) + 2))
  rw [Real.mul_self_sqrt hrs] at hmul
  have hg' : (g / 2) * C = 1 := mul_inv_cancel₀ (by positivity : 0 < g / 2).ne'
  have hsqrt_le : Real.sqrt ((r : ℝ) + 2) ≤ (g / 2) * ((r : ℝ) + 2) := by
    simpa only [← mul_assoc, hg', one_mul] using mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ g / 2)
  have hcast : (Nat.sqrt (r + 2) : ℝ) ≤ Real.sqrt ((r : ℝ) + 2) := by
    apply (Real.le_sqrt (Nat.cast_nonneg _) hrs).mpr
    exact_mod_cast Nat.sqrt_le' (r + 2)
  calc
    _ ≤ Real.sqrt ((r : ℝ) + 2) := hcast
    _ ≤ (g / 2) * ((r : ℝ) + 2) := hsqrt_le
    _ ≤ (g / 2) * (2 * (r : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- The upper effective dimension of each fibre point is bounded
by one plus its parameter's free-digit density. -/
theorem pinnedSquareFibrePoint_upperDimension_le (p x y : CantorSeq) :
    (staticPointDimensions (euclideanPresentation 2) ∅ (pinnedSquareFibrePoint p x y)).2 ≤
      ENNReal.ofReal (1 + pinnedSquareDensity p) := by
  let z := pinnedSquareFibrePoint p x y
  let K : ℕ → ℕ := fun r => precisionComplexityNat (euclideanPresentation 2) ∅ z (dyadicRadius r)
  let t := 1 + pinnedSquareDensity p
  obtain ⟨c, hc⟩ := pinnedSquareFibrePoint_precision_upper p x y
  have hrate : ∀ u : ℝ, t < u → ∀ᶠ r in atTop, (K r : ℝ) ≤ u * (r : ℝ) := by
    intro u hu
    let g := (u - t) / 2
    have hg : 0 < g := by dsimp [g]; linarith
    obtain ⟨N, hN⟩ := eventually_log_add_le 6 c g (by norm_num) hg
    filter_upwards [eventually_ge_atTop N, square_sqrt_eventually_le hg] with r hr hs
    have hk := hc r
    change (K r : ℝ) ≤ t * (r : ℝ) + Nat.sqrt (r+2) +
      6 * Real.logb 2 ((r : ℝ)+2) + c at hk
    have he : t * (r : ℝ) + g * r + g * r = u * r := by dsimp [g]; ring
    linarith [hN r hr]
  have he : (fun r => normalizedPrecisionComplexity (euclideanPresentation 2) ∅ z (dyadicRadius r))
      =ᶠ[atTop] (fun r : ℕ => (K r : ℝ≥0∞) / (r : ℝ≥0∞)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div (euclideanPresentation 2) ∅ z r hr]
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast (show 0 < r by omega) : 0 < (r : ℝ))]
    simp [K]
  rw [(staticPointDimensions_dyadic (euclideanPresentation 2) ∅ z).2, Filter.limsup_congr he]
  exact Kolmogorov.Gale.limsup_nat_ratio_le_of_eventually_linear K t hrate

/-- The same information bound holds for lower effective dimension. -/
theorem pinnedSquareFibrePoint_lowerDimension_le (p x y : CantorSeq) :
    (staticPointDimensions (euclideanPresentation 2) ∅ (pinnedSquareFibrePoint p x y)).1 ≤
      ENNReal.ofReal (1 + pinnedSquareDensity p) := by
  refine le_trans ?_ (pinnedSquareFibrePoint_upperDimension_le p x y)
  exact liminf_le_limsup

end

end Kolmogorov.PointToSet
