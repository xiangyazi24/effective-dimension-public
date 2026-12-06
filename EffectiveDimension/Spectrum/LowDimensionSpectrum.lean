/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.LowDimensionRandomRegion
import EffectiveDimension.Spectrum.LowDimensionUpper
import EffectiveDimension.Spectrum.LineSpectrumEndpoints
import EffectiveDimension.Spectrum.DilutedReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Lower-dimension spectrum of points on lines

The copy and random regions cover every sufficiently large precision.
Their lower complexity rates give the interior lower-dimension
bound. An upper bound along sparse scales gives equality.
For rates at or above the parameter dimension the construction
uses a diluted real with matching relative and unrelativized rates.

Reference: D. M. Stull, "The dimension spectrum conjecture for
planar lines," ICALP (2022), Theorem 9.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability
open Kolmogorov.Gale
  (natRate frequently_real_lt_of_liminf_natRate_lt)

/-- For a positive copying proportion and a strictly increasing
sparse schedule, the copy-region starting cuts tend to infinity.
See Stull (2022), Theorem 9, covering of sparse stages. -/
private theorem slopeCopyCut_eventually_ge
    (s : ℝ) (hs : 0 < s)
    (h : ℕ → ℕ) (hmono : StrictMono h)
    (r : ℕ) :
    ∃ K : ℕ, ∀ j : ℕ, K ≤ j →
      r ≤ slopeCopyCut s h j := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((r : ℝ) / s)
  have htend : Tendsto h atTop atTop :=
    sparse_dimension_scales_tendsto h hmono
  have hev : ∀ᶠ j : ℕ in atTop, M ≤ h j :=
    htend.eventually_ge_atTop M
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  refine ⟨K, ?_⟩
  intro j hj
  have hMj : (M : ℝ) ≤ (h j : ℝ) := by
    exact_mod_cast hK j hj
  have hrM : (r : ℝ) < s * (M : ℝ) := by
    have h' := (div_lt_iff₀ hs).mp hM
    linarith only [h']
  have hMhj : s * (M : ℝ) ≤ s * (h j : ℝ) :=
    mul_le_mul_of_nonneg_left hMj hs.le
  change r ≤ ⌊s * (h j : ℝ)⌋₊
  apply Nat.le_floor
  exact (hrM.trans_le hMhj).le

/-- From a precision beyond the first copy cut, select a stage
whose copy or random region contains that precision.
See Stull (2022), Theorem 9, sparse-stage coverage. -/
private theorem slopeCopyCut_regions_cover
    (s : ℝ) (hs : 0 < s)
    (h : ℕ → ℕ) (hmono : StrictMono h)
    (J r : ℕ)
    (hr : slopeCopyCut s h J < r) :
    ∃ j : ℕ, J ≤ j ∧
      slopeCopyCut s h j < r ∧
      r ≤ slopeCopyCut s h (j + 1) := by
  have hex :
      ∃ k : ℕ, r ≤ slopeCopyCut s h (J + k + 1) := by
    obtain ⟨K, hK⟩ :=
      slopeCopyCut_eventually_ge s hs h hmono r
    let j : ℕ := max K (J + 1)
    have hj : J + 1 ≤ j := le_max_right _ _
    have heq : J + (j - (J + 1)) + 1 = j := by
      omega
    refine ⟨j - (J + 1), ?_⟩
    rw [heq]
    exact hK j (le_max_left _ _)
  let j : ℕ := J + Nat.find hex
  have hj : J ≤ j := by
    dsimp only [j]
    omega
  have hlast : r ≤ slopeCopyCut s h (j + 1) := by
    dsimp only [j]
    simpa only [Nat.add_assoc] using (Nat.find_spec hex)
  have hfirst : slopeCopyCut s h j < r := by
    dsimp only [j]
    cases hfind : Nat.find hex with
    | zero =>
        simpa only [hfind, Nat.add_zero] using hr
    | succ k =>
        have hnot : ¬ r ≤ slopeCopyCut s h (J + k + 1) := by
          intro hbad
          have hminimal : Nat.find hex ≤ k :=
            Nat.find_min' hex hbad
          omega
        have hlt : slopeCopyCut s h (J + k + 1) < r :=
          Nat.lt_of_not_ge hnot
        simpa only [hfind, Nat.add_succ] using hlt
  exact ⟨j, hj, hfirst, hlast⟩

/-- Every sufficiently large precision lies in a copy region or
a random region, and both have the same lower complexity rate.
Stull (2022), Theorem 9, interior case. -/
theorem slopeInsertion_linePoint_lower_all_scales
    (a b d s : ℝ) (hd : 0 < d ∧ d ≤ 1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (hs : 0 < s ∧ s < d)
    (h : ℕ → ℕ) (y : EuclideanSpace ℝ (Fin 1)) (J₀ : ℕ)
    (hStage : IsSparseDimensionScales ∅ (lineParameters a b) d h)
    (hRandom : IsRelativePrefixRandom (lineParameterOracle ∅ a b) y)
    (hCopy : IsSeparatedSlopeBlockSchedule s h J₀) :
    ∀ γ : ℝ, 0 < γ → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (d + s - γ) * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅
          (linePoint a b
            (slopeInsertedAbscissa a (y 0) s h J₀))
          (dyadicRadius r) : ℝ) := by
  intro γ hγ
  obtain ⟨Jcopy, hCopyBound⟩ :=
    slopeInsertion_copyRegion_lower
      a b d s γ hd hDim hs hγ h y J₀ hStage hRandom hCopy
  obtain ⟨Jrandom, hRandomBound⟩ :=
    slopeInsertion_randomRegion_lower
      a b d s γ hd hDim hs hγ h y J₀ hStage hRandom hCopy
  let J : ℕ := max J₀ (max Jcopy Jrandom)
  have hJcopy : Jcopy ≤ J := by dsimp [J]; omega
  have hJrandom : Jrandom ≤ J := by dsimp [J]; omega
  refine ⟨slopeCopyCut s h J + 1, ?_⟩
  intro r hr
  have hstart : slopeCopyCut s h J < r := by omega
  obtain ⟨j, hj, hfirst, hlast⟩ :=
    slopeCopyCut_regions_cover s hs.1 h hStage.2.1 J r hstart
  have hjcopy : Jcopy ≤ j := hJcopy.trans hj
  have hjrandom : Jrandom ≤ j := hJrandom.trans hj
  by_cases hinside : r ≤ h j
  · exact hCopyBound j hjcopy r hfirst hinside
  · exact hRandomBound j hjrandom r
      (Nat.lt_of_not_ge hinside) hlast

/-- The lower static dimension of a planar point equals the
liminf of its unshifted dyadic natural complexity rates.
See Lutz–Stull (2020), Section 3, and Stull (2022), Theorem 9. -/
private theorem lowSpectrum_plane_dimension_eq_natRate
    (z : PlanePoint) :
    (staticPointDimensions (euclideanPresentation 2) ∅ z).1 =
      liminf (natRate (fun r : ℕ =>
        precisionComplexityNat (euclideanPresentation 2) ∅ z
          (dyadicRadius r))) atTop := by
  rw [staticPointDimension_dyadic_succ_liminf]
  calc
    liminf (fun r : ℕ =>
      (precisionComplexityNat (euclideanPresentation 2) ∅ z
        (dyadicRadius (r + 1)) : ℝ≥0∞) /
          ((r + 1 : ℕ) : ℝ≥0∞)) atTop =
      liminf (fun r : ℕ =>
        natRate (fun k : ℕ =>
          precisionComplexityNat (euclideanPresentation 2) ∅ z
            (dyadicRadius k)) (r + 1)) atTop := rfl
    _ = liminf (natRate (fun k : ℕ =>
        precisionComplexityNat (euclideanPresentation 2) ∅ z
          (dyadicRadius k))) atTop :=
      liminf_nat_add _ 1

/-- Eventual precision lower bounds with every positive linear
slack imply the corresponding lower static point dimension.
See Stull (2022), Theorem 9, liminf argument. -/
private theorem lowSpectrum_plane_dimension_ge_of_rate
    (z : PlanePoint) (t : ℝ)
    (hlow : ∀ γ : ℝ, 0 < γ → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (t - γ) * (r : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) ∅ z
          (dyadicRadius r) : ℝ)) :
    ENNReal.ofReal t ≤
      (staticPointDimensions (euclideanPresentation 2) ∅ z).1 := by
  by_contra hnot
  have hlt :
      (staticPointDimensions (euclideanPresentation 2) ∅ z).1 <
        ENNReal.ofReal t := lt_of_not_ge hnot
  obtain ⟨u, hu0, hbelow, habove⟩ :=
    ENNReal.lt_iff_exists_real_btwn.mp hlt
  have hut : u < t :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu0).mp habove
  let γ : ℝ := (t - u) / 2
  have hγ : 0 < γ := by dsimp [γ]; linarith only [hut]
  have hutγ : u < t - γ := by dsimp [γ]; linarith only [hut]
  let f : ℕ → ℕ := fun r =>
    precisionComplexityNat (euclideanPresentation 2) ∅ z
      (dyadicRadius r)
  have hlim :
      liminf (natRate f) atTop < ENNReal.ofReal u := by
    rw [← lowSpectrum_plane_dimension_eq_natRate z]
    exact hbelow
  have hf :
      ∃ᶠ r : ℕ in atTop, (f r : ℝ) < u * (r : ℝ) :=
    frequently_real_lt_of_liminf_natRate_lt f u hlim
  obtain ⟨R, hR⟩ := hlow γ hγ
  have hevent :
      ∀ᶠ r : ℕ in atTop,
        (t - γ) * (r : ℝ) ≤ (f r : ℝ) := by
    filter_upwards [eventually_ge_atTop R] with r hr
    exact hR r hr
  obtain ⟨r, ⟨hrlow, hrhigh, hrpos⟩⟩ :=
    (hf.and_eventually
      (hevent.and (eventually_ge_atTop (1 : ℕ)))).exists
  have hr : 0 < (r : ℝ) := by
    have hnat : 0 < r := by omega
    exact_mod_cast hnat
  have hmul : u * (r : ℝ) < (t - γ) * (r : ℝ) :=
    mul_lt_mul_of_pos_right hutγ hr
  linarith only [hrlow, hrhigh, hmul]

/-- For every interior rate 0 < s < d, a point of lower
dimension d+s exists on the line.
Stull (2022), Theorem 9, interior case. -/
theorem lowDimension_lineSpectrum_interior (a b d s : ℝ)
    (hd : 0 < d ∧ d ≤ 1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (hs : 0 < s ∧ s < d) :
    ∃ x : ℝ,
      (staticPointDimensions (euclideanPresentation 2) ∅
        (linePoint a b x)).1 = ENNReal.ofReal (d + s) := by
  obtain ⟨h, hStage⟩ :=
    exists_isSparseDimensionScales ∅ (lineParameters a b)
      d hd.1.le hDim
  have hs1 : s < 1 := hs.2.trans_le hd.2
  obtain ⟨J₀, hCopy⟩ :=
    exists_separatedSlopeBlockSchedule hStage ⟨hs.1, hs1⟩
  obtain ⟨y, hRandom⟩ :=
    exists_isRelativePrefixRandom (lineParameterOracle ∅ a b)
  let x : ℝ := slopeInsertedAbscissa a (y 0) s h J₀
  have hRates :
      ∀ γ : ℝ, 0 < γ → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
        (d + s - γ) * (r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅
            (linePoint a b x) (dyadicRadius r) : ℝ) := by
    simpa only [x] using
      (slopeInsertion_linePoint_lower_all_scales
        a b d s hd hDim hs h y J₀ hStage hRandom hCopy)
  have hLower :
      ENNReal.ofReal (d + s) ≤
        (staticPointDimensions (euclideanPresentation 2) ∅
          (linePoint a b x)).1 :=
    lowSpectrum_plane_dimension_ge_of_rate (linePoint a b x)
      (d + s) hRates
  have hUpper :
      (staticPointDimensions (euclideanPresentation 2) ∅
        (linePoint a b x)).1 ≤ ENNReal.ofReal (d + s) := by
    simpa only [x] using
      (slopeInsertion_linePoint_dimension_upper
        a b d s ⟨hs.1, hs1⟩ h (y 0) J₀ hStage hCopy)
  exact ⟨x, le_antisymm hUpper hLower⟩

/-- A logarithmic self-delimiting overhead divided by an
unbounded precision tends to zero.
Stull (2022), Theorem 9, above-parameter case. -/
private theorem lowSpectrum_log_over_precision_zero (C : ℝ) :
    Tendsto (fun r : ℕ =>
      (C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ))
      atTop (𝓝 0) := by
  have hmono : StrictMono (fun r : ℕ => r) :=
    fun _ _ h => h
  have hh :
      Tendsto (fun r : ℕ =>
        C * Real.logb 2 ((r : ℝ) + 2) / (r : ℝ) +
          C / (r : ℝ)) atTop (𝓝 ((0 : ℝ) + 0)) :=
    (sparse_dimension_scales_log_ratio
      (fun r : ℕ => r) hmono C).add
      (tendsto_const_div_atTop_nhds_zero_nat C)
  simpa only [zero_add, add_div] using hh

/-- Any fixed logarithmic precision overhead is dominated by
an arbitrarily small positive multiple of precision.
Stull (2022), Theorem 9, rate conversion. -/
private theorem lowSpectrum_logarithmic_eventually_le
    (C ζ : ℝ) (hζ : 0 < ζ) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      C * Real.logb 2 ((r : ℝ) + 2) + C ≤ ζ * (r : ℝ) := by
  have hev :
      ∀ᶠ r : ℕ in atTop,
        (C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ) < ζ :=
    (lowSpectrum_log_over_precision_zero C).eventually
      (gt_mem_nhds hζ)
  obtain ⟨R, hR⟩ :=
    eventually_atTop.mp (hev.and (eventually_ge_atTop (1 : ℕ)))
  refine ⟨R, ?_⟩
  intro r hr
  obtain ⟨hsmall, hrposNat⟩ := hR r hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    have hnat : 0 < r := by omega
    exact_mod_cast hnat
  exact (div_le_iff₀ hrpos).mp hsmall.le

/-- If d ≤ s < 1, a diluted real with matching relative and
plain complexity rates produces a line point of dimension d+s.
Stull (2022), Theorem 9, above-parameter case. -/
theorem lowDimension_lineSpectrum_above_parameters
    (a b d s : ℝ) (hd : 0 ≤ d ∧ d ≤ 1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (hs : d ≤ s ∧ s < 1) :
    ∃ x : ℝ,
      (staticPointDimensions (euclideanPresentation 2) ∅
        (linePoint a b x)).1 = ENNReal.ofReal (d + s) := by
  obtain ⟨x, _, _, C, _, hbounds⟩ :=
    exists_diluted_real (lineParameterOracle ∅ a b) s
      ⟨hd.1.trans hs.1, hs.2.le⟩
  have hlow :
      ∀ ζ : ℝ, 0 < ζ → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
        (s - ζ) * (r : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 1)
            (lineParameterOracle ∅ a b) (euclideanOne x)
            (dyadicRadius r) : ℝ) := by
    intro ζ hζ
    obtain ⟨R, hR⟩ :=
      lowSpectrum_logarithmic_eventually_le C ζ hζ
    refine ⟨R, ?_⟩
    intro r hr
    have hcost := (hbounds r).1
    have hslack := hR r hr
    linarith only [hcost, hslack]
  have hup :
      ∀ ζ : ℝ, 0 < ζ → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
        (precisionComplexityNat (euclideanPresentation 1) ∅
          (euclideanOne x) (dyadicRadius r) : ℝ) ≤
            (s + ζ) * (r : ℝ) := by
    intro ζ hζ
    obtain ⟨R, hR⟩ :=
      lowSpectrum_logarithmic_eventually_le C ζ hζ
    refine ⟨R, ?_⟩
    intro r hr
    have hcost := (hbounds r).2
    have hslack := hR r hr
    linarith only [hcost, hslack]
  refine ⟨x, ?_⟩
  exact lowDimension_lineSpectrum_above_parameters_of_rates
    a b d s x hd hDim ⟨hs.1, hs.2.le⟩ hlow hup

/-- Stull (2022), Theorem 9: for a line whose parameter lower
dimension d is at most one, every value between d and d+1
is attained as the lower dimension of a point on the line. -/
theorem lowDimension_lineSpectrum
    (a b d s : ℝ) (hd : 0 ≤ d ∧ d ≤ 1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) ∅
      (lineParameters a b)).1 = ENNReal.ofReal d)
    (hs : 0 ≤ s ∧ s ≤ 1) :
    ∃ x : ℝ,
      (staticPointDimensions (euclideanPresentation 2) ∅
        (linePoint a b x)).1 = ENNReal.ofReal (d + s) := by
  rcases lt_or_eq_of_le hs.1 with hspos | hs0
  · rcases lt_or_eq_of_le hs.2 with hs1 | hsone
    · by_cases hsd : s < d
      · have hdpos : 0 < d := hspos.trans hsd
        exact lowDimension_lineSpectrum_interior
          a b d s ⟨hdpos, hd.2⟩ hDim ⟨hspos, hsd⟩
      · exact lowDimension_lineSpectrum_above_parameters
          a b d s hd hDim ⟨le_of_not_gt hsd, hs1⟩
    · subst s
      simpa only [] using
        (lowDimension_lineSpectrum_fullRandom a b d hd hDim)
  · subst s
    refine ⟨a, ?_⟩
    simpa only [add_zero] using
      (lowDimension_lineSpectrum_zero a b d hDim)

end Kolmogorov.PointToSet
