/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.StullGappedStage
import EffectiveDimension.Spectrum.StullSelectedUpperDimension

/-!
# Proposition 18 and Lemma 19 fail for an admissible choice of words

Stull, arXiv:2102.00134v3, Section 5.2. The construction chooses at each
sufficiently large stage `j` any word `z` of length `h_j - s h_j` with the
near-target property of Lemma 15; the printed proofs of Proposition 18 and
Lemma 19 conclude a rate lower bound at every precision of the stage from that
single near-target value. Here is a line (with slope in `(0, 1)` or in `(1, 2)`), a
source with bounded precision deficiency (printed (12)) and an admissible choice
(the all-zero word `x_0` of the printed family `(*)`, at every stage) for which both
conclusions fail at every large stage. The same line has the repaired bounds for the
normalized construction (`stull2102_gapped_line_normalized_repair`).
-/

namespace Kolmogorov.PointToSet

/-- The conclusion of Lemma 15 for the word of stage `j` of the point with bit
stream `w`, in its strongest reading: one precision `r` in the stage, working
for every abscissa that extends the first `h_j` bits, with the printed tolerance
`r / j`. The cut `s h_j` is rounded down. -/
def StullLemma15Conclusion (a b s : ℝ) (h : ℕ → ℕ) (w : ℕ → Bool) (j : ℕ) : Prop :=
  ∃ r : ℕ, Nat.floor (s * (h j : ℝ)) < r ∧ r ≤ h j ∧
    ∀ x : ℝ, 0 ≤ x → x < 1 →
      binaryPrefix (signedBinaryBit x) (h j) = binaryPrefix w (h j) →
      |(precisionComplexityNat (euclideanPresentation 2) ∅ (linePoint a b x)
        (dyadicRadius r) : ℝ) - (1 + s) * r| < r / j

/-- The bit stream `w` is that of a point built by Stull's Section 5.2
construction for the pair `(a, b)`, rate `s` and scales `h`, from the source `y`:
the printed scales, a source `y` with the bounded deficiency (12) relative to the
line parameters (`y` on the initial block and on every fresh interval), the zero
word at the stages below `J` (those "not sufficiently large"), and at every stage
from `J` on any word with the conclusion of Lemma 15. -/
structure IsStullConstruction (a b d s : ℝ) (h : ℕ → ℕ) (y : EuclideanSpace ℝ (Fin 1))
    (J : ℕ) (w : ℕ → Bool) : Prop where
  schedule : IsStullPrintedSchedule a b d h
  random : StullRandomBlockFiller (lineParameterOracle ∅ a b) y
  initial : ∀ i < h 0, w i = signedBinaryBit (y 0) i
  fresh : ∀ j, 0 < j → ∀ i, h (j - 1) ≤ i → i < Nat.floor (s * (h j : ℝ)) →
    w i = signedBinaryBit (y 0) i
  early : ∀ j, 0 < j → j < J → ∀ i, h (j - 1) ≤ i → Nat.floor (s * (h j : ℝ)) ≤ i →
    i < h j → w i = false
  late : ∀ j ≥ J, StullLemma15Conclusion a b s h w j
  canonical : HasCanonicalBinaryExpansion w

/-- Printed Proposition 18, for the point with bit stream `w`: for every
sufficiently large `j` the rate bound holds at every precision of the stage. -/
def StullProposition18 (a b s : ℝ) (h : ℕ → ℕ) (w : ℕ → Bool) (γ : ℝ) : Prop :=
  ∃ J : ℕ, ∀ j ≥ J, ∀ r : ℕ, Nat.floor (s * (h j : ℝ)) < r → r ≤ h j →
    (1 + s - γ) * (r : ℝ) ≤ (precisionComplexityNat (euclideanPresentation 2) ∅
      (linePoint a b (binaryReal w)) (dyadicRadius r) : ℝ)

/-- Printed Lemma 19, for the point with bit stream `w`: for every
sufficiently large `j` the rate bound holds at every precision between the
previous scale and the cut. -/
def StullLemma19 (a b s : ℝ) (h : ℕ → ℕ) (w : ℕ → Bool) (γ : ℝ) : Prop :=
  ∃ J : ℕ, ∀ j ≥ J, ∀ r : ℕ, h (j - 1) < r → r ≤ Nat.floor (s * (h j : ℝ)) →
    (1 + s - γ) * (r : ℝ) ≤ (precisionComplexityNat (euclideanPresentation 2) ∅
      (linePoint a b (binaryReal w)) (dyadicRadius r) : ℝ)

/-- Stull (2022), Proposition 18 and Lemma 19 are false as printed. For `c = 0`
and for `c = 1` there are a line `(a, b)` with slope in `(c, c+1)` and dimension
above one, a source with bounded deficiency, and a point built by the construction
whose copy words are all zero (each an admissible choice at every stage `j ≥ J`:
the string `x_0` of the printed family `(*)`), such that, with `s = 1/1024` and
`γ = s`, neither Proposition 18 nor Lemma 19 holds, however large `j` is taken. -/
theorem stull2102_proposition18_lemma19_false (c : ℕ) (hc : c ≤ 1) :
    ∃ (a b d s : ℝ) (h : ℕ → ℕ) (y : EuclideanSpace ℝ (Fin 1)) (J : ℕ) (w : ℕ → Bool),
      ((c : ℝ) < a ∧ a < c + 1) ∧ 1 < d ∧
      (staticPointDimensions (euclideanPresentation 2) ∅ (lineParameters a b)).1 =
        ENNReal.ofReal d ∧ (0 < s ∧ s < 1) ∧
      IsStullConstruction a b d s h y J w ∧
      (∀ j, 0 < j → ∀ i, h (j - 1) ≤ i → Nat.floor (s * (h j : ℝ)) ≤ i → i < h j →
        w i = false) ∧
      ¬ StullProposition18 a b s h w s ∧ ¬ StullLemma19 a b s h w s := by
  obtain ⟨a, b, d, h, y, J, ha, hb, hd, hDim, hh, hy, hcan, hgeo, hnear, hcheap⟩ :=
    stull2102_gapped_zero_stages c hc
  have hs : (0 : ℝ) < 1 / 1024 ∧ (1 / 1024 : ℝ) < 1 := by norm_num
  have hmono : StrictMono h := strictMono_nat_of_lt_succ (fun j => by
    have := (hh.2 j).1.1
    have := (Nat.lt_two_pow_self (n := j + 1)).trans_le (hh.pow_le j)
    omega)
  have hcopy : ∀ j, 0 < j → ∀ i, h (j - 1) ≤ i →
      Nat.floor ((1 / 1024 : ℝ) * (h j : ℝ)) ≤ i → i < h j →
      gapZeroBits (1 / 1024) h (signedBinaryBit (y 0)) i = false :=
    fun j hj i h₀ h₁ h₂ => gapZeroBits_copy _ h _ j i hj h₀ h₁ h₂
  have hmonoK : ∀ m n : ℕ, m ≤ n → (precisionComplexityNat (euclideanPresentation 2) ∅
      (linePoint a b (binaryReal (gapZeroBits (1 / 1024) h (signedBinaryBit (y 0)))))
      (dyadicRadius m) : ℝ) ≤ (precisionComplexityNat (euclideanPresentation 2) ∅
      (linePoint a b (binaryReal (gapZeroBits (1 / 1024) h (signedBinaryBit (y 0)))))
      (dyadicRadius n) : ℝ) := fun m n hmn => by
    exact_mod_cast euclideanPrecisionComplexityNat_scale_monotone 2 ∅ _ m n hmn
  refine ⟨a, b, d, 1 / 1024, h, y, J + 1, gapZeroBits (1 / 1024) h (signedBinaryBit (y 0)),
    ha, hd, hDim, hs, ⟨hh, hy, ?_, ?_, ?_, ?_, hcan⟩, hcopy, ?_, ?_⟩
  · intro i hi
    exact gapZeroBits_initial _ h hmono _ i hi
  · intro j hj i h₁ h₂
    exact (gapZeroBits_fresh (1 / 1024) hs.1.le h hmono _ j i hj h₁ h₂)
  · intro j hj _ i h₀ h₁ h₂
    exact hcopy j hj i h₀ h₁ h₂
  · intro j hj
    obtain ⟨r, hr₁, hr₂, hr₃⟩ := hnear j (by omega)
    exact ⟨r, by rw [gapped_floor_cut]; exact hr₁, hr₂, hr₃⟩
  · rintro ⟨J₁, hJ₁⟩
    obtain ⟨g1, g2, g3⟩ := hgeo (J₁ + J + 1) (by omega)
    have h18 := hJ₁ (J₁ + J + 1) (by omega) (h (J₁ + J + 1))
      (by rw [gapped_floor_cut]; exact g2) le_rfl
    have hc := hcheap (J₁ + J + 1) (by omega)
    have hm := hmonoK (h (J₁ + J + 1)) (h (J₁ + J + 1) + 1) (by omega)
    linarith only [h18, hc, hm]
  · rintro ⟨J₁, hJ₁⟩
    obtain ⟨g1, g2, g3⟩ := hgeo (J₁ + J) (by omega)
    have h19 := hJ₁ (J₁ + J + 1) (by omega) (h (J₁ + J) + 1)
      (by rw [Nat.add_sub_cancel]; omega) (by rw [gapped_floor_cut]; omega)
    have hc := hcheap (J₁ + J) (by omega)
    push_cast at h19
    linarith only [h19, hc]


/-- Stull (2022), Proposition 17 holds for every point built by the
construction, whatever admissible words are chosen: its lower dimension is at
most `1 + s`. -/
theorem stull2102_proposition17_of_construction (a b d s : ℝ) (hs : 0 < s ∧ s < 1)
    (h : ℕ → ℕ) (y : EuclideanSpace ℝ (Fin 1)) (J : ℕ) (w : ℕ → Bool)
    (hC : IsStullConstruction a b d s h y J w) :
    (staticPointDimensions (euclideanPresentation 2) ∅
      (linePoint a b (binaryReal w))).1 ≤ ENNReal.ofReal (1 + s) := by
  have hmono : StrictMono h := strictMono_nat_of_lt_succ (fun j => by
    have := (hC.schedule.2 j).1.1
    have := (Nat.lt_two_pow_self (n := j + 1)).trans_le (hC.schedule.pow_le j)
    omega)
  have hx : 0 ≤ binaryReal w ∧ binaryReal w < 1 := by
    refine ⟨(indexedReciprocal_fresh_abscissa_bounds w).1, ?_⟩
    simpa [binaryPrefix, Kolmogorov.bitsValue, Kolmogorov.bitsNum]
      using binaryReal_prefix_strict_upper w hC.canonical 0
  have hBits : signedBinaryBit (binaryReal w) = w :=
    funext (signedBinaryBit_binaryReal w hC.canonical)
  refine stull2102_proposition17_of_selected_precisions a b (binaryReal w) s hs h hmono
    ⟨J, fun j hj _ => ?_⟩
  obtain ⟨r, hr₁, hr₂, hr₃⟩ := hC.late j hj
  exact ⟨r, hr₁, hr₂, hr₃ _ hx.1 hx.2 (by rw [hBits])⟩


/-- The repair on the same line. For the counterexample parameters (slope in
`(c, c+1)`, rate `s = 1/1024`) the normalized construction on the first-hitting
scales of the library has, for every fixed `γ > 0`, the rate bound at every
precision from `h_{j-1}` to `h_j`, so Proposition 18 and Lemma 19 hold for it:
`stull2102_firstHitting_fixed_cut_tail` selects the word by the crossing rate,
not by the near-target condition alone. -/
theorem stull2102_gapped_line_normalized_repair (c : ℕ) :
    ∃ (a b d s : ℝ) (K : ℕ) (h : ℕ → ℕ) (w : ℕ → Bool),
      ((c : ℝ) < a ∧ a < c + 1) ∧ 1 < d ∧
      (staticPointDimensions (euclideanPresentation 2) ∅ (lineParameters a b)).1 =
        ENNReal.ofReal d ∧ (0 < s ∧ s < 1) ∧ IsStullHighFirstHittingSchedule a b d h ∧
      ∀ γ : ℝ, 0 < γ → ∃ J : ℕ, ∀ j ≥ J, ∀ r : ℕ, h (K + (j - 1)) < r → r ≤ h (K + j) →
        (1 + s - γ) * (r : ℝ) ≤ (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b (binaryReal w)) (dyadicRadius r) : ℝ) := by
  obtain ⟨a, b, d, C, hC, ha, hb, hd1, hd2, hDim, hgap, hlow⟩ :=
    stull2102_exists_gapped_parameters_shift c
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have ha0 : 0 < a := lt_of_le_of_lt hc0 ha.1
  have hs : (0 : ℝ) < 1 / 1024 ∧ (1 / 1024 : ℝ) < 1 := by norm_num
  obtain ⟨h, hh⟩ := exists_stull2102_high_firstHittingSchedule a b d hd1 hDim
  obtain ⟨m, hm⟩ := exists_nat_gt (8 / a)
  have h2m : (m : ℝ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have h8 : 8 < (2 : ℝ) ^ m * a := by
    have h1 := (div_lt_iff₀ ha0).mp hm
    nlinarith only [h1, h2m, ha0]
  obtain ⟨lam, hlam_def⟩ : ∃ lam : ℝ, lam = ((2 : ℝ) ^ m)⁻¹ := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = lam / a := ⟨_, rfl⟩
  have hβeq : β = 1 / ((2 : ℝ) ^ m * a) := by
    rw [hβdef, hlam_def]
    field_simp
  have hβ : 0 < β ∧ β < 1 / 8 := by
    rw [hβeq]
    exact ⟨by positivity, one_div_lt_one_div_of_lt (by norm_num) h8⟩
  have hlam : a * β = lam := by
    rw [hβdef]
    have : a ≠ 0 := ha0.ne'
    field_simp
  have hDyadic : ∃ e : ℤ, ∃ k : ℕ, lam = (e : ℝ) * ((2 : ℝ) ^ k)⁻¹ :=
    ⟨1, m, by rw [hlam_def]; simp⟩
  obtain ⟨y0, hy0⟩ := exists_isRelativePrefixRandom (lineParameterOracle ∅ a b)
  obtain ⟨K, hK⟩ := stull2102_firstHitting_fixed_cut_tail a b d β lam (1 / 1024)
    ⟨hd1, by linarith only [hd2]⟩ hs hDim ha0.ne' hβ hlam hDyadic y0 hy0 h hh
  obtain ⟨rate, n, w, z, -, -, -, -, -, -, hfinal⟩ := hK (fun _ => false)
  refine ⟨a, b, d, 1 / 1024, K, h, w, ha, hd1, hDim, hs, hh, ?_⟩
  intro γ hγ
  obtain ⟨J, hJ⟩ := hfinal γ hγ
  exact ⟨J, fun j hj r h₁ h₂ => hJ j hj r h₁ h₂⟩

end Kolmogorov.PointToSet
