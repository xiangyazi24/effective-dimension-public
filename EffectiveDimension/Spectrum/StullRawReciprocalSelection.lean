/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.StullReciprocalWordShift
import EffectiveDimension.Spectrum.StullFixedCutFirstHitting

/-!
# Raw reciprocal words on the first-hitting schedule

Stull, arXiv:2102.00134v3, Section 5.2, Lemma 15,
Proposition 18 and Lemma 19.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal

/-- Stull, arXiv:2102.00134v3, Lemma 15, Proposition 18 and
Lemma 19: on a separated tail of the first-hitting schedule for
a slope greater than one, the selected finite words have the actual
raw reciprocal form. No normalization of the word family is required.
Every prescribed finite initial history is retained. -/
theorem stull2102_firstHitting_raw_reciprocal_tail_of_one_lt
    (a b d s : ℝ) (ha : 1 < a) (hd : 1 < d ∧ d ≤ 2) (hs : 0 < s ∧ s < 1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (y : RealPoint) (hRandom : IsRelativePrefixRandom (lineParameterOracle ∅ a b) y)
    (h : ℕ → ℕ) (hh : IsStullHighFirstHittingSchedule a b d h) :
    ∃ K : ℕ, ∀ v : ℕ → Bool,
      ∃ (rate : ℕ → ℚ) (n : ℕ → ℕ) (w : ℕ → Bool) (z : RealPoint),
      let H := fun j => h (K+j)
      let S := fun j => Nat.floor (s*(H j : ℝ))
      (∀ j, highDimensionIndexedCut rate H j = S j) ∧
      IsIndexedReciprocalBlockStream (1/a) rate H n (signedBinaryBit (z 0)) w ∧
      (∀ i < H 0, w i = v i) ∧
      (∀ i ≥ H 0, signedBinaryBit (z 0) i = signedBinaryBit (y 0) i) ∧
      HasCanonicalBinaryExpansion w ∧
      (∃ J : ℕ, (∀ j < J, n j = 0) ∧ ∀ j ≥ J, ∃ r₀, S j < r₀ ∧ r₀ ≤ H j ∧
        ∀ x : ℝ, 0 ≤ x ∧ x < 1 →
          binaryPrefix (signedBinaryBit x) (H j) = binaryPrefix w (H j) →
          (∀ r, S j < r → r ≤ H j →
            (1+s-1/((K+j : ℕ) : ℝ))*(r : ℝ) ≤
              (precisionComplexityNat (euclideanPresentation 2) ∅
                (linePoint a b x) (dyadicRadius r) : ℝ)) ∧
          |(precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b x) (dyadicRadius r₀) : ℝ)-(1+s)*(r₀ : ℝ)| <
              (r₀ : ℝ)/((K+j : ℕ) : ℝ)) ∧
      ∀ γ : ℝ, 0 < γ → ∃ J : ℕ, ∀ j ≥ J, ∀ r,
        H (j-1) < r → r ≤ H j →
        (1+s-γ)*(r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b (binaryReal w)) (dyadicRadius r) : ℝ) := by
  have ha0 : 0 < a := by linarith
  obtain ⟨k,e,he,hpos,hsmall⟩ := exists_reciprocal_dyadic_normalization a ha0.ne'
  have he1 : e = 1 := by
    rcases he with he | he
    · exact he
    · have hneg : ((e : ℝ)*((2 : ℝ)^k)⁻¹)/a < 0 := by
        rw [he]
        exact div_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos (by norm_num) (by positivity)) ha0
      linarith
  let β : ℝ := ((2 : ℝ)^k)⁻¹*(1/a)
  let lam : ℝ := ((2 : ℝ)^k)⁻¹
  have hβ : 0 < β ∧ β < 1/8 := by
    rw [he1] at hpos hsmall
    simpa only [Int.cast_one,one_mul,div_eq_mul_inv,β] using And.intro hpos hsmall
  have hlam : a*β = lam := by
    dsimp only [β,lam]
    calc
      _ = ((2 : ℝ)^k)⁻¹*(a*(1/a)) := by ring
      _ = _ := by rw [one_div,mul_inv_cancel₀ ha0.ne',mul_one]
  have hDyadic : ∃ e : ℤ, ∃ k : ℕ, lam = (e : ℝ)*((2 : ℝ)^k)⁻¹ :=
    ⟨1,k,by simp [lam]⟩
  obtain ⟨K,hK⟩ :=
    stull2102_firstHitting_fixed_cut_tail a b d β lam s hd hs hDim
      ha0.ne' hβ hlam hDyadic y hRandom h hh
  refine ⟨K,?_⟩
  intro v
  obtain ⟨rate,n,w,z,hFixed,hw,hprefix,htail,hcan,hSel,hLower⟩ := hK v
  have hraw : 0 ≤ (1/a : ℝ) ∧ 1/a < 1 := by
    refine ⟨by positivity,?_⟩
    exact (div_lt_iff₀ ha0).mpr (by linarith)
  refine ⟨rate,fun j => n j-k,w,z,hFixed,?_,hprefix,htail,hcan,?_,hLower⟩
  · exact stull2102_reciprocal_word_downshift_stream (1/a) hraw k rate
      (fun j => h (K+j)) n (signedBinaryBit (z 0)) w hw
  · obtain ⟨J,hEarly,hSel⟩ := hSel
    refine ⟨J,?_,hSel⟩
    intro j hj
    simp [hEarly j hj]


end Kolmogorov.PointToSet
