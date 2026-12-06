/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.StullFixedCutStream
import EffectiveDimension.Spectrum.StullFixedCutFresh
import EffectiveDimension.Optimal.DaviesLower

/-!
# First-hitting schedules for fixed reciprocal cuts

Stull, arXiv:2102.00134v3, Section 5.2, Lemma 15,
Proposition 18 and Lemma 19.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability BigOperators

private theorem fixedCut_precision_cofinal
    (A : Set ℕ) (p : PlanePoint) (d : ℝ)
    (hd : 0 ≤ d)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A p).1 =
      ENNReal.ofReal d)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧
      (precisionComplexityNat (euclideanPresentation 2) A p
        (dyadicRadius n) : ℝ) ≤
          (d + ε) * (n : ℝ) := by
  let f : ℕ → ℝ≥0∞ := fun k =>
    (precisionComplexityNat (euclideanPresentation 2) A p
      (dyadicRadius (k + 1)) : ℝ≥0∞) /
      ((k + 1 : ℕ) : ℝ≥0∞)
  have hlim : liminf f atTop = ENNReal.ofReal d := by
    simpa only [f] using
      (staticPointDimension_dyadic_succ_liminf 2 A p).symm.trans hDim
  have hmargin : d < d + ε := by linarith only [hε]
  have hmarginENN :
      ENNReal.ofReal d < ENNReal.ofReal (d + ε) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd).2 hmargin
  have hfreq : ∃ᶠ k : ℕ in atTop,
      f k < ENNReal.ofReal (d + ε) := by
    apply frequently_lt_of_liminf_lt (by isBoundedDefault)
    rw [hlim]
    exact hmarginENN
  obtain ⟨k, hk, hkN⟩ :=
    (hfreq.and_eventually (eventually_ge_atTop N)).exists
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have heq :
      f k = ENNReal.ofReal
        ((precisionComplexityNat (euclideanPresentation 2) A p
          (dyadicRadius (k + 1)) : ℝ) /
          ((k + 1 : ℕ) : ℝ)) := by
    dsimp only [f]
    rw [ENNReal.ofReal_div_of_pos hpos]
    simp only [ENNReal.ofReal_natCast]
  rw [heq] at hk
  have hquotNonneg :
      0 ≤ (precisionComplexityNat (euclideanPresentation 2) A p
        (dyadicRadius (k + 1)) : ℝ) /
        ((k + 1 : ℕ) : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hpos.le
  have hcostRatio :
      (precisionComplexityNat (euclideanPresentation 2) A p
        (dyadicRadius (k + 1)) : ℝ) /
        ((k + 1 : ℕ) : ℝ) < d + ε :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hquotNonneg).1 hk
  have hcost :
      (precisionComplexityNat (euclideanPresentation 2) A p
        (dyadicRadius (k + 1)) : ℝ) ≤
          (d + ε) * ((k + 1 : ℕ) : ℝ) :=
    (div_le_iff₀ hpos).1 hcostRatio.le
  exact ⟨k + 1, by omega, hcost⟩

/-- Stull, arXiv:2102.00134v3, Section 5.2: the exact first-hitting
schedule starting at two, for the library reference complexity. -/
def IsStullHighFirstHittingSchedule (a b d : ℝ) (h : ℕ → ℕ) : Prop :=
  h 0 = 2 ∧ ∀ j,
    IsLeast {r : ℕ | 2^h j ≤ r ∧
      (precisionComplexityNat (euclideanPresentation 2) ∅
        (lineParameters a b) (dyadicRadius r) : ℝ) ≤
      (d+((2 : ℝ)^(j+1))⁻¹)*(r : ℝ)} (h (j+1))

/-- Stull, arXiv:2102.00134v3, Section 5.2: first-hitting
scales with the specified tolerances exist at the actual lower dimension. -/
theorem exists_stull2102_high_firstHittingSchedule
    (a b d : ℝ) (hd : 1 < d)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d) :
    ∃ h, IsStullHighFirstHittingSchedule a b d h := by
  classical
  let hex (j p : ℕ) := fixedCut_precision_cofinal ∅ (lineParameters a b) d
    (by linarith) hDim ((2 : ℝ)^(j+1))⁻¹ (by positivity) (2^p)
  let h : ℕ → ℕ := Nat.rec 2 (fun j p => Nat.find (hex j p))
  refine ⟨h,rfl,?_⟩
  intro j
  exact ⟨Nat.find_spec (hex j (h j)), fun _ hr => Nat.find_min' (hex j (h j)) hr⟩

/-- Stull, arXiv:2102.00134v3, Section 5.2: the first-hitting
scales have exponential growth. -/
theorem IsStullHighFirstHittingSchedule.growth
    {a b d : ℝ} {h : ℕ → ℕ} (hh : IsStullHighFirstHittingSchedule a b d h) :
    ∀ j, 2^h j ≤ h (j+1) := fun j => (hh.2 j).1.1

private theorem fixedCut_nat_lt_pow (n : ℕ) : n < 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      omega

private theorem fixedCut_square_le_pow (n : ℕ) (hn : 4 ≤ n) :
    n*n ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hh := Nat.mul_le_mul_right n hn
      rw [pow_succ]
      nlinarith only [hh,ih,hn]

/-- Stull, arXiv:2102.00134v3, Section 5.2: on a sufficiently
late tail of the genuine first-hitting schedule the fixed real cuts
satisfy all the separated-block geometry, without changing any endpoint. -/
theorem stull2102_firstHitting_fixed_cut_geometry
    (a b d s : ℝ) (hs : 0 < s ∧ s < 1)
    (h : ℕ → ℕ) (hh : IsStullHighFirstHittingSchedule a b d h) :
    ∃ K : ℕ, ∀ j ≥ K,
      0 < Nat.floor (s*(h j : ℝ)) ∧
      Nat.floor (s*(h j : ℝ)) < h j ∧
      h j < Nat.floor (s*(h (j+1) : ℝ)) ∧
      h j ≤ (Nat.floor (s*(h j : ℝ)))^2 := by
  have hgrowth := hh.growth
  have hmono : StrictMono h := strictMono_nat_of_lt_succ
    (fun j => (fixedCut_nat_lt_pow (h j)).trans_le (hgrowth j))
  have hindex : ∀ j, j+2 ≤ h j := by
    intro j
    induction j with
    | zero => simpa using hh.1.ge
    | succ j ih =>
        have hh : h j < h (j+1) := hmono (Nat.lt_succ_self j)
        omega
  obtain ⟨N,hN⟩ := exists_nat_gt (4/s^2+4)
  refine ⟨N,?_⟩
  intro j hj
  let H := h j
  let S := Nat.floor (s*(H : ℝ))
  have hNH : (N : ℝ) ≤ H := by exact_mod_cast hj.trans (by have := hindex j; omega)
  have hH4 : 4 ≤ H := by
    have hh : 0 ≤ 4/s^2 := by positivity
    have : (4 : ℝ) ≤ H := by linarith
    exact_mod_cast this
  have hSquare : 4 ≤ s^2*(H : ℝ) := by
    have hh : 4/s^2 ≤ (H : ℝ) := by linarith
    simpa only [mul_comm] using (div_le_iff₀ (pow_pos hs.1 2)).mp hh
  have hsH : 2 ≤ s*(H : ℝ) := by
    have hineq := mul_nonneg (sub_nonneg.mpr hs.2.le) (mul_nonneg hs.1.le (Nat.cast_nonneg (α := ℝ) H))
    nlinarith only [hSquare,hineq]
  have hf₁ : (S : ℝ) ≤ s*(H : ℝ) :=
    Nat.floor_le (mul_nonneg hs.1.le (Nat.cast_nonneg H))
  have hf₂ : s*(H : ℝ) ≤ (S : ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hSpos : 0 < S := by
    have : (0 : ℝ) < S := by linarith
    exact_mod_cast this
  have hSH : S < H := by
    have hu := mul_lt_mul_of_pos_right hs.2 (show 0 < (H : ℝ) by exact_mod_cast (show 0 < H by omega))
    exact_mod_cast (show (S : ℝ) < H by linarith only [hf₁,hu])
  have hNext : H < Nat.floor (s*(h (j+1) : ℝ)) := by
    have hpow : H*H ≤ h (j+1) := (fixedCut_square_le_pow H hH4).trans (hgrowth j)
    have hpowR : (H : ℝ)*(H : ℝ) ≤ h (j+1) := by exact_mod_cast hpow
    have hbound := mul_le_mul_of_nonneg_left hpowR hs.1.le
    have hsbound := mul_le_mul_of_nonneg_right hsH (Nat.cast_nonneg (α := ℝ) H)
    have hsucc : ((H+1 : ℕ) : ℝ) ≤ s*(h (j+1) : ℝ) := by
      push_cast
      have hHreal : (4 : ℝ) ≤ H := by exact_mod_cast hH4
      nlinarith only [hbound,hsbound,hHreal]
    exact Nat.lt_of_succ_le (Nat.le_floor hsucc)
  have hSq : H ≤ S^2 := by
    have hh : s*(H : ℝ)/2 ≤ S := by linarith only [hf₂,hsH]
    have hhs : 0 ≤ s*(H : ℝ)/2 :=
      div_nonneg (mul_nonneg hs.1.le (Nat.cast_nonneg H)) (by norm_num)
    have hmul := mul_le_mul hh hh hhs (Nat.cast_nonneg (α := ℝ) S)
    have hmul2 := mul_le_mul_of_nonneg_right hSquare (Nat.cast_nonneg (α := ℝ) H)
    have hreal : (H : ℝ) ≤ (S : ℝ)^2 := by nlinarith only [hmul,hmul2]
    exact_mod_cast hreal
  exact ⟨hSpos,hSH,hNext,hSq⟩

private theorem fixedCut_binary_summable (u : ℕ → Bool) :
    Summable (fun i : ℕ => (if u i then (1 : ℝ) else 0)/2^(i+1)) := by
  have hg : Summable (fun i : ℕ => ((1 : ℝ)/2)^(i+1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)
  refine Summable.of_nonneg_of_le (fun i => by split <;> positivity)
    (fun i => ?_) hg
  rw [div_pow,one_pow]
  split
  · exact le_rfl
  · exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Stull, arXiv:2102.00134v3, Lemma 15: replacing finitely
many source digits preserves the relative randomness estimate,
so a separated tail can begin with any prescribed finite history. -/
theorem stull2102_relative_random_replace_prefix
    (B : Set ℕ) (y : RealPoint) (hy : IsRelativePrefixRandom B y)
    (N : ℕ) (v : ℕ → Bool) :
    ∃ z : RealPoint, IsRelativePrefixRandom B z ∧
      (∀ i < N, signedBinaryBit (z 0) i = v i) ∧
      (∀ i ≥ N, signedBinaryBit (z 0) i = signedBinaryBit (y 0) i) := by
  let u := signedBinaryBit (y 0)
  let w : ℕ → Bool := fun i => if i < N then v i else u i
  have hcan : HasCanonicalBinaryExpansion w := by
    intro M
    obtain ⟨i,hi,hzero⟩ := signedBinaryBit_canonical (y 0) (max M N)
    refine ⟨i,(le_max_left _ _).trans hi,?_⟩
    simpa only [w,ite_eq_right (not_lt.mpr ((le_max_right _ _).trans hi)),u]
      using hzero
  let z := euclideanOne (binaryReal w)
  let q : ℚ := ∑ i ∈ Finset.range N,
    ((if w i then 1 else 0) - (if u i then 1 else 0))/(2 : ℚ)^(i+1)
  let Q : Fin 1 → ℚ := fun _ => q
  have hsplit (f : ℕ → Bool) :
      (∑ i ∈ Finset.range N, (if f i then (1 : ℝ) else 0)/2^(i+1)) +
        (∑' i : ℕ, (if f (i+N) then (1 : ℝ) else 0)/2^(i+N+1)) =
        binaryReal f := (fixedCut_binary_summable f).sum_add_tsum_nat_add N
  have htail :
      (∑' i : ℕ, (if w (i+N) then (1 : ℝ) else 0)/2^(i+N+1)) =
        (∑' i : ℕ, (if u (i+N) then (1 : ℝ) else 0)/2^(i+N+1)) := by
    apply tsum_congr
    intro i
    simp only [w,ite_eq_right (show ¬ i+N < N by omega)]
  have hq : (q : ℝ) =
      (∑ i ∈ Finset.range N, (if w i then (1 : ℝ) else 0)/2^(i+1)) -
      (∑ i ∈ Finset.range N, (if u i then (1 : ℝ) else 0)/2^(i+1)) := by
    dsimp only [q]
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> split <;> simp [div_eq_mul_inv]
  have hreal : binaryReal w = y 0+(q : ℝ) := by
    have hU := hsplit u
    have hW := hsplit w
    rw [htail] at hW
    have hyU := binaryReal_signedBinaryBit (y 0) hy.1 hy.2.1
    change binaryReal u = y 0 at hyU
    linarith only [hU,hW,hq,hyU]
  have hz : z = y + rationalTranslationVector Q := by
    apply PiLp.ext
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    change binaryReal w = y 0+(q : ℝ)
    exact hreal
  have hzRange : 0 ≤ z 0 ∧ z 0 < 1 := by
    refine ⟨(indexedReciprocal_fresh_abscissa_bounds w).1,?_⟩
    change binaryReal w < 1
    simpa [binaryPrefix,Kolmogorov.bitsValue,Kolmogorov.bitsNum]
      using binaryReal_prefix_strict_upper w hcan 0
  obtain ⟨c,hc⟩ := precisionComplexity_rationalTranslation_reverse 1 B Q
  obtain ⟨_,_,C,hC,hRandom⟩ := hy
  have hBound (r : ℕ) :
      (precisionComplexityNat (euclideanPresentation 1) B y (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1) B z (dyadicRadius r) : ℝ)+c := by
    have h := hc y (dyadicRadius r)
    rw [← hz] at h
    obtain ⟨i,hi,heq⟩ := staticPointDimensions_attained
      (euclideanPresentation 1) B z (dyadicRadius r) (dyadicRadius_pos r)
    have hfinite : precisionComplexity (euclideanPresentation 1) B z (dyadicRadius r) ≠ ⊤ := by
      rw [heq]
      exact ENat.natCast_ne_top _
    have hf := WithTop.add_ne_top.mpr ⟨hfinite,ENat.natCast_ne_top c⟩
    have hh := ENat.toNat_le_toNat h hf
    rw [ENat.toNat_add hfinite (ENat.natCast_ne_top c),ENat.toNat_natCast] at hh
    change precisionComplexityNat (euclideanPresentation 1) B y (dyadicRadius r) ≤
      precisionComplexityNat (euclideanPresentation 1) B z (dyadicRadius r)+c at hh
    exact_mod_cast hh
  refine ⟨z,⟨hzRange.1,hzRange.2,C+c,by positivity,?_⟩,?_,?_⟩
  · intro r
    have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (indexedReciprocal_fresh_log_nonneg r)
    linarith only [hRandom r,hBound r,hh]
  · intro i hi
    change signedBinaryBit (binaryReal w) i = v i
    rw [signedBinaryBit_binaryReal w hcan]
    simp [w,hi]
  · intro i hi
    change signedBinaryBit (binaryReal w) i = u i
    rw [signedBinaryBit_binaryReal w hcan]
    simp [w,not_lt.mpr hi]

/-- Stull, arXiv:2102.00134v3, Lemma 15, Proposition 18 and Lemma 19:
the normalized reciprocal construction on a separated tail of the
actual first-hitting schedule works at the exact fixed real cuts.
Every prescribed earlier prefix is retained, with the original
filler used for subsequent fresh intervals. The crossing tolerance
is measured using the original stage index. -/
theorem stull2102_firstHitting_fixed_cut_tail
    (a b d β lam s : ℝ) (hd : 1 < d ∧ d ≤ 2) (hs : 0 < s ∧ s < 1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (ha : a ≠ 0) (hβ : 0 < β ∧ β < 1/8) (hlam : a*β = lam)
    (hDyadic : ∃ e : ℤ, ∃ k : ℕ, lam = (e : ℝ)*((2 : ℝ)^k)⁻¹)
    (y : RealPoint) (hRandom : IsRelativePrefixRandom (lineParameterOracle ∅ a b) y)
    (h : ℕ → ℕ) (hh : IsStullHighFirstHittingSchedule a b d h) :
    ∃ K : ℕ, ∀ v : ℕ → Bool,
      ∃ (rate : ℕ → ℚ) (n : ℕ → ℕ) (w : ℕ → Bool) (z : RealPoint),
      let H := fun j => h (K+j)
      let S := fun j => Nat.floor (s*(H j : ℝ))
      (∀ j, highDimensionIndexedCut rate H j = S j) ∧
      IsIndexedReciprocalBlockStream β rate H n (signedBinaryBit (z 0)) w ∧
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
  obtain ⟨K,hK⟩ := stull2102_firstHitting_fixed_cut_geometry a b d s hs h hh
  let H : ℕ → ℕ := fun j => h (K+j)
  have hHg : ∀ j, 2^H j ≤ H (j+1) := by
    intro j
    simpa only [H,Nat.add_assoc] using hh.growth (K+j)
  have hMono : StrictMono H := strictMono_nat_of_lt_succ
    (fun j => (fixedCut_nat_lt_pow (H j)).trans_le (hHg j))
  have hPos (j : ℕ) : 0 < H j := by
    have h := (hK (K+j) (by omega)).1
    have hlt := (hK (K+j) (by omega)).2.1
    exact h.trans hlt
  obtain ⟨rate,hRate,hAnti,hAbove,hLimit,hFixed⟩ :=
    stull2102_fixed_cut_rate_encoding s hs H hPos hMono
  have hSep (j : ℕ) : 0 < highDimensionIndexedCut rate H j ∧
      highDimensionIndexedCut rate H j < H j ∧ H j < highDimensionIndexedCut rate H (j+1) := by
    rw [hFixed j,hFixed (j+1)]
    obtain ⟨h₁,h₂,h₃,_⟩ := hK (K+j) (by omega)
    exact ⟨h₁,h₂,by simpa only [H,Nat.add_assoc] using h₃⟩
  have hSq (j : ℕ) : H j ≤ (highDimensionIndexedCut rate H j)^2 := by
    rw [hFixed j]
    exact (hK (K+j) (by omega)).2.2.2
  refine ⟨K,?_⟩
  intro v
  obtain ⟨z,hzRand,hprefixZ,htailZ⟩ :=
    stull2102_relative_random_replace_prefix (lineParameterOracle ∅ a b) y hRandom (H 0) v
  obtain ⟨J,n,w,hJ,hKJ,hw,hcan,hEarly,hSel⟩ := stull2102_fixed_cut_selected_stream
    a b β lam d s hd.1 hs hDim.ge hβ hlam hDyadic z hzRand rate H hSep hHg hSq hFixed K
  have hx : 0 ≤ binaryReal w ∧ binaryReal w < 1 := by
    refine ⟨(indexedReciprocal_fresh_abscissa_bounds w).1,?_⟩
    simpa [binaryPrefix,Kolmogorov.bitsValue,Kolmogorov.bitsNum]
      using binaryReal_prefix_strict_upper w hcan 0
  have hBits : signedBinaryBit (binaryReal w) = w :=
    funext (signedBinaryBit_binaryReal w hcan)
  refine ⟨rate,n,w,z,hFixed,hw,(fun i hi => (hw.1 i hi).trans (hprefixZ i hi)),htailZ,hcan,?_,?_⟩
  · refine ⟨J,hEarly,?_⟩
    intro j hj
    obtain ⟨r₀,hr₀S,hr₀H,hword⟩ := hSel j hj
    refine ⟨r₀,by simpa only [hFixed] using hr₀S,hr₀H,?_⟩
    intro x hx' hprefix
    obtain ⟨hlo,hnear⟩ := hword x hx' hprefix
    have hjpos : 0 < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum : 0 < ((K+j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hSum : ((K+j : ℕ) : ℝ) ≤ 2*(j : ℝ) := by
      have hKj : K ≤ j := hKJ.trans hj
      exact_mod_cast (show K+j ≤ 2*j by omega)
    have hInv := one_div_le_one_div_of_le hsum hSum
    constructor
    · intro r hrS hrH
      have hh := hlo r (by simpa only [hFixed] using hrS) hrH
      exact (mul_le_mul_of_nonneg_right (show 1+s-1/((K+j : ℕ) : ℝ) ≤
          1+s-1/(2*(j : ℝ)) by linarith)
        (Nat.cast_nonneg r)).trans hh
    · exact hnear.trans_le (div_le_div_of_nonneg_left (Nat.cast_nonneg r₀) hsum hSum)
  · intro γ hγ
    have hgmin : (0 : ℝ) < min (s/16) (γ/6) :=
      lt_min (div_pos hs.1 (by norm_num)) (div_pos hγ (by norm_num))
    obtain ⟨g,hg0,hglt⟩ := exists_rat_btwn hgmin
    have hg : 0 < (g : ℝ) ∧ (g : ℝ) ≤ s/16 :=
      ⟨hg0,(hglt.trans_le (min_le_left _ _)).le⟩
    have hγg : 6*(g : ℝ) ≤ γ := by
      have hh := hglt.trans_le (min_le_right _ _)
      linarith
    have hGood : ∀ᶠ j : ℕ in atTop,
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (lineParameters a b) (dyadicRadius (H j)) : ℝ) ≤ (d+(g : ℝ))*(H j : ℝ) := by
      have hLim : Tendsto (fun j : ℕ => ((2 : ℝ)^j)⁻¹) atTop (nhds 0) := by
        simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
      obtain ⟨N,hN⟩ := eventually_atTop.mp (hLim.eventually_lt_const hg0)
      refine eventually_atTop.mpr ⟨max 1 N,?_⟩
      intro j hj
      have hPos : 0 < K+j := by omega
      have hpar := (hh.2 (K+j-1)).1.2
      rw [Nat.sub_add_cancel hPos] at hpar
      have hcoeff := hN (K+j) (by omega)
      exact hpar.trans (mul_le_mul_of_nonneg_right (by linarith)
        (Nat.cast_nonneg (H j)))
    obtain ⟨N,hN⟩ := exists_nat_gt (1/(g : ℝ))
    have hGuard (j : ℕ) (hj : max J N ≤ j) :
        ∀ r, highDimensionIndexedCut rate H j < r → r ≤ H j →
          (1+s-(g : ℝ))*(r : ℝ) ≤
            (precisionComplexityNat (euclideanPresentation 2) ∅
              (linePoint a b (binaryReal w)) (dyadicRadius r) : ℝ) := by
      obtain ⟨r₀,hr₀S,hr₀H,hword⟩ := hSel j ((le_max_left J N).trans hj)
      have hjp : 0 < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have hNg : 1/(g : ℝ) < (j : ℝ) := hN.trans_le (by exact_mod_cast (show N ≤ j by omega))
      have hprod := (div_lt_iff₀ hg0).mp hNg
      have hsmall : 1/(2*(j : ℝ)) ≤ (g : ℝ) := by
        apply (div_le_iff₀ (by positivity : 0 < 2*(j : ℝ))).mpr
        nlinarith only [hprod]
      have hguard := (hword (binaryReal w) hx (by rw [hBits])).1
      intro r hrS hrH
      exact (mul_le_mul_of_nonneg_right (show 1+s-(g : ℝ) ≤ 1+s-1/(2*(j : ℝ)) by linarith)
        (Nat.cast_nonneg r)).trans (hguard r hrS hrH)
    have hCopy : ∀ᶠ j : ℕ in atTop,
        (1+s-(g : ℝ))*(H j : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b (binaryReal w)) (dyadicRadius (H j)) : ℝ) :=
      eventually_atTop.mpr ⟨max J N,fun j hj => hGuard j hj (H j) (hSep j).2.1 le_rfl⟩
    obtain ⟨Jfresh,hFresh⟩ := stull2102_fixed_cut_fresh_lower a b d β lam s hd hs
      hDim.ge ha hβ hlam hDyadic rate hAnti hRate hAbove hLimit z hzRand
      H n w hSep hHg hSq hw hFixed g hg hGood hCopy
    refine ⟨max Jfresh (max J N),?_⟩
    intro j hj r hprev hrH
    by_cases hrcut : r ≤ highDimensionIndexedCut rate H j
    · exact (mul_le_mul_of_nonneg_right (show 1+s-γ ≤ 1+s-6*(g : ℝ) by linarith)
        (Nat.cast_nonneg r)).trans
          (hFresh j ((le_max_left _ _).trans hj) r hprev hrcut)
    · exact (mul_le_mul_of_nonneg_right (show 1+s-γ ≤ 1+s-(g : ℝ) by linarith)
        (Nat.cast_nonneg r)).trans
          (hGuard j ((le_max_right _ _).trans hj) r (lt_of_not_ge hrcut) hrH)


end Kolmogorov.PointToSet
