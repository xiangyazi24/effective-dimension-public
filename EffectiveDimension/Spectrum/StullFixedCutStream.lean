/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.StullFixedCutSelection

/-!
# Real cuts and causal selection at fixed rates

Stull, arXiv:2102.00134v3, Section 5.2, Lemma 15 and
Proposition 18. Rational numbers here encode the exact fixed real
cuts, not a perturbation of the bit locations.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability BigOperators

/-- Stull, arXiv:2102.00134v3, Section 5.2: any fixed real
rate strictly between zero and one admits decreasing rational
encodings with exactly the same integer cuts at every positive stage. -/
theorem stull2102_fixed_cut_rate_encoding
    (s : ℝ) (hs : 0 < s ∧ s < 1) (h : ℕ → ℕ)
    (hpos : ∀ j, 0 < h j) (hmono : StrictMono h) :
    ∃ rate : ℕ → ℚ,
      (∀ j, 0 < rate j ∧ rate j < 1) ∧
      (∀ j, rate (j+1) ≤ rate j) ∧
      (∀ j, s ≤ (rate j : ℝ)) ∧
      Tendsto (fun j => (rate j : ℝ)) atTop (nhds s) ∧
      ∀ j, highDimensionIndexedCut rate h j = Nat.floor (s*(h j : ℝ)) := by
  classical
  let B : ℕ → ℝ := fun j => ((Nat.floor (s*(h j : ℝ)) : ℝ)+1)/(h j : ℝ)
  have hB (j : ℕ) : s < B j :=
    (lt_div_iff₀ (Nat.cast_pos.mpr (hpos j))).mpr (Nat.lt_floor_add_one _)
  let Q := {q : ℚ // s < (q : ℝ)}
  have hex (j : ℕ) (p : Q) : ∃ q : Q, q.val < p.val ∧
      q.val < 1 ∧ (q.val : ℝ) < B j := by
    obtain ⟨q,hlo,hhi⟩ := exists_rat_btwn
      (lt_min p.property (lt_min hs.2 (hB j)))
    refine ⟨⟨q,hlo⟩, ?_, ?_, (hhi.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)⟩
    · exact_mod_cast hhi.trans_le (min_le_left _ _)
    · exact_mod_cast (hhi.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  let next (j : ℕ) (p : Q) := Classical.choose (hex j p)
  let seq : ℕ → Q := Nat.rec ⟨1, by simpa using hs.2⟩ next
  let rate : ℕ → ℚ := fun j => (seq (j+1)).val
  have hnext (j : ℕ) : rate j < (seq j).val ∧ rate j < 1 ∧ (rate j : ℝ) < B j := by
    change (Classical.choose (hex j (seq j))).val < (seq j).val ∧
      (Classical.choose (hex j (seq j))).val < 1 ∧
      ((Classical.choose (hex j (seq j))).val : ℝ) < B j
    exact Classical.choose_spec (hex j (seq j))
  have hAbove (j : ℕ) : s < (rate j : ℝ) := (seq (j+1)).property
  have hAnti (j : ℕ) : rate (j+1) ≤ rate j := (hnext (j+1)).1.le
  have hRate (j : ℕ) : 0 < rate j ∧ rate j < 1 := by
    refine ⟨?_, (hnext j).2.1⟩
    exact_mod_cast hs.1.trans (hAbove j)
  have hUpper (j : ℕ) : (rate j : ℝ) ≤ s+(h j : ℝ)⁻¹ := by
    have hh := (lt_div_iff₀ (Nat.cast_pos.mpr (hpos j))).mp (hnext j).2.2
    have hf := Nat.floor_le (mul_nonneg hs.1.le (Nat.cast_nonneg (α := ℝ) (h j)))
    have heq : (s+(h j : ℝ)⁻¹)*(h j : ℝ) = s*(h j : ℝ)+1 := by
      rw [add_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hpos j).ne')]
    apply (mul_le_mul_iff_of_pos_right (Nat.cast_pos.mpr (hpos j))).mp
    linarith only [hh,hf,heq]
  have hLimit : Tendsto (fun j => (rate j : ℝ)) atTop (nhds s) := by
    have hnat : Tendsto (fun j => (h j : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop
    have hu : Tendsto (fun j => s+(h j : ℝ)⁻¹) atTop (nhds s) := by
      simpa only [Function.comp_def, add_zero] using (tendsto_inv_atTop_zero.comp hnat).const_add s
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun j => (hAbove j).le) hUpper
  refine ⟨rate,hRate,hAnti,fun j => (hAbove j).le,hLimit,?_⟩
  intro j
  unfold highDimensionIndexedCut
  apply (Nat.floor_eq_iff (mul_nonneg (by exact_mod_cast (hRate j).1.le)
    (Nat.cast_nonneg (α := ℝ) (h j)))).mpr
  constructor
  · exact (Nat.floor_le (mul_nonneg hs.1.le (Nat.cast_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (hAbove j).le (Nat.cast_nonneg _))
  · exact (lt_div_iff₀ (Nat.cast_pos.mpr (hpos j))).mp (hnext j).2.2

/-- Stull, arXiv:2102.00134v3, Lemma 15 and Proposition 18:
causal selection on a separated fixed-cut normalized stream has
the common crossing witness and simultaneous all-copy lower guard.
The stages need only have exponential growth, without additional
copy or lookahead thresholds. -/
theorem stull2102_fixed_cut_selected_stream
    (a b β lam d s : ℝ) (hd : 1 < d) (hs : 0 < s ∧ s < 1)
    (hDim : ENNReal.ofReal d ≤ (staticPointDimensions
      (euclideanPresentation 2) ∅ (lineParameters a b)).1)
    (hβ : 0 < β ∧ β < 1/8) (hlam : a*β = lam)
    (hDyadic : ∃ e : ℤ, ∃ k : ℕ, lam = (e : ℝ)*((2 : ℝ)^k)⁻¹)
    (y : RealPoint) (hRandom : IsRelativePrefixRandom (lineParameterOracle ∅ a b) y)
    (rate : ℕ → ℚ) (h : ℕ → ℕ)
    (hsep : ∀ j, 0 < highDimensionIndexedCut rate h j ∧
      highDimensionIndexedCut rate h j < h j ∧ h j < highDimensionIndexedCut rate h (j+1))
    (hgrowth : ∀ j, 2^h j ≤ h (j+1))
    (hsq : ∀ j, h j ≤ (highDimensionIndexedCut rate h j)^2)
    (hFixed : ∀ j, highDimensionIndexedCut rate h j = Nat.floor (s*(h j : ℝ)))
    (Jmin : ℕ) :
    ∃ (J : ℕ) (n : ℕ → ℕ) (w : ℕ → Bool), 1 ≤ J ∧ Jmin ≤ J ∧
      IsIndexedReciprocalBlockStream β rate h n (signedBinaryBit (y 0)) w ∧
      HasCanonicalBinaryExpansion w ∧
      (∀ j < J, n j = 0) ∧
      ∀ j ≥ J, ∃ r₀, highDimensionIndexedCut rate h j < r₀ ∧ r₀ ≤ h j ∧
        ∀ x : ℝ, 0 ≤ x ∧ x < 1 →
          binaryPrefix (signedBinaryBit x) (h j) = binaryPrefix w (h j) →
          (∀ r, highDimensionIndexedCut rate h j < r → r ≤ h j →
            (1+s-1/(2*(j : ℝ)))*(r : ℝ) ≤
              (precisionComplexityNat (euclideanPresentation 2) ∅
                (linePoint a b x) (dyadicRadius r) : ℝ)) ∧
          |(precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b x) (dyadicRadius r₀) : ℝ)-(1+s)*(r₀ : ℝ)| < (r₀ : ℝ)/(2*(j : ℝ)) := by
  classical
  obtain ⟨J₀,hJ₀,hSelect⟩ := stull2102_fixed_cut_selection
    a b β lam d s hd hs hDim hβ hlam hDyadic y hRandom rate h hsep hgrowth hsq
  let J := max J₀ Jmin
  have hJ : 1 ≤ J := hJ₀.trans (le_max_left _ _)
  let S := highDimensionIndexedCut rate h
  let m := fun j => h j-S j
  let u := signedBinaryBit (y 0)
  let Good (j : ℕ) (pref : BitString) (k : ℕ) : Prop :=
    k ≤ m j ∧ ∃ r₀, S j < r₀ ∧ r₀ ≤ h j ∧
      ∀ x : ℝ, 0 ≤ x ∧ x < 1 →
        binaryPrefix (signedBinaryBit x) (h j) = pref ++ reciprocalContinuationWord β (m j) k →
        (∀ r, S j < r → r ≤ h j →
          (1+s-1/(2*(j : ℝ)))*(r : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation 2) ∅
              (linePoint a b x) (dyadicRadius r) : ℝ)) ∧
        |(precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b x) (dyadicRadius r₀) : ℝ)-(1+s)*(r₀ : ℝ)| < (r₀ : ℝ)/(2*(j : ℝ))
  have hmono : StrictMono h := strictMono_nat_of_lt_succ
    (fun j => ((hsep j).2.2).trans ((hsep (j+1)).2.1))
  have hinter : ∀ j, 0 < j → h (j-1) < S j ∧ S j < h j := by
    intro j hj
    exact ⟨by simpa only [S,Nat.sub_add_cancel hj] using (hsep (j-1)).2.2,
      (hsep j).2.1⟩
  let clip (f : ℕ → ℕ) (j : ℕ) := min (f j) (m j)
  have hStreams (f : ℕ → ℕ) : ∃ w, IsIndexedReciprocalBlockStream β rate h (clip f) u w :=
    (exists_indexedReciprocalBlockStream β rate h (clip f) u hmono hinter
      (fun j _ => min_le_right _ _)).exists
  let W (f : ℕ → ℕ) := Classical.choose (hStreams f)
  have hW (f : ℕ → ℕ) : IsIndexedReciprocalBlockStream β rate h (clip f) u (W f) :=
    Classical.choose_spec (hStreams f)
  let chooseLength (j : ℕ) (pref : BitString) :=
    if j < J then 0 else if hex : ∃ k, Good j pref k then Classical.choose hex else 0
  let choice (j : ℕ) (f : ℕ → ℕ) := chooseLength j (binaryPrefix (W f) (S j))
  have hBound (j : ℕ) (f : ℕ → ℕ) : choice j f ≤ m j := by
    dsimp only [choice,chooseLength]
    split_ifs with h₁ h₂
    · exact Nat.zero_le _
    · exact (Classical.choose_spec h₂).1
    · exact Nat.zero_le _
  have hCausal : ∀ j f f', (∀ k, k < j → f k = f' k) → choice j f = choice j f' := by
    intro j f f' hag
    have hp := indexedReciprocal_cut_prefix_independent β rate h (clip f) (clip f') u
      (W f) (W f') (hW f) (hW f') hsep j (by
        intro k hk
        simp only [clip,hag k hk])
    exact congrArg (chooseLength j) hp
  obtain ⟨n,hn,hfixed⟩ := indexedReciprocal_causal_length_selection m choice hCausal hBound
  have hclip : clip n = n := by funext j; exact min_eq_left (hn j)
  let w := W n
  have hw : IsIndexedReciprocalBlockStream β rate h n u w := by
    simpa only [hclip,w] using hW n
  have hcan := indexedReciprocalBlockStream_canonical β rate h n u w hβ hmono
    (fun j _ => ⟨(hsep j).1,(hsep j).2.1⟩) hw
  refine ⟨J,n,w,hJ,le_max_right _ _,hw,hcan,?_ ,?_⟩
  · intro j hj
    rw [hfixed j]
    simp only [choice,chooseLength,ite_eq_left hj]
  · intro j hj
    have hjPos : 0 < j := by omega
    have hExist : ∃ k, Good j (binaryPrefix w (S j)) k := by
      obtain ⟨k,r₀,hk,hrS,hrH,hword⟩ := hSelect n w hw j ((le_max_left J₀ Jmin).trans hj) (hFixed j)
      exact ⟨k,hk,r₀,hrS,hrH,hword⟩
    have hGood : Good j (binaryPrefix w (S j)) (n j) := by
      rw [hfixed j]
      change Good j (binaryPrefix w (S j)) (chooseLength j (binaryPrefix w (S j)))
      simpa only [chooseLength,ite_eq_right (Nat.not_lt.mpr hj),dite_eq_left hExist]
        using Classical.choose_spec hExist
    obtain ⟨hk,r₀,hrS,hrH,hWord⟩ := hGood
    refine ⟨r₀,hrS,hrH,?_⟩
    intro x hx hprefix
    apply hWord x hx
    rw [hprefix]
    exact indexedReciprocalBlockStream_stage_prefix β rate h n u w hw j hjPos
      (hsep j).2.1 hk


end Kolmogorov.PointToSet
