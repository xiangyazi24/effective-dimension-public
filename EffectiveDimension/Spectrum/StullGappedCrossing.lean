/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.StullGappedParameters
import EffectiveDimension.Line.FurstenbergGeometry

/-!
# A crossing precision for a zero continuation

Stull (2022), Lemma 15, Proposition 18 and Lemma 19. A point whose cost is
at least `(1+s)S` at a cut `S` and well below the endpoint rate at a later
`H` crosses the line `(1+s) r` somewhere in between. The crossing is
within a logarithmic term of the line for every point of the same `H`-cell.
-/

namespace Kolmogorov.PointToSet

private theorem gapRadius_add (n k : ℕ) : dyadicRadius (n + k) = dyadicRadius n / 2 ^ k := by
  unfold dyadicRadius
  simp only [pow_add, div_eq_mul_inv, inv_pow]

private theorem gapLog_le {r H : ℕ} (hr : r ≤ H) :
    Real.logb 2 ((r : ℝ) + 2) ≤ Real.logb 2 ((H : ℝ) + 2) :=
  Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast Nat.add_le_add_right hr 2)

private theorem planeCost_le_of_dist (p q : PlanePoint) (r r' : ℕ)
    (h : dist p q + dyadicRadius r ≤ dyadicRadius r') :
    precisionComplexityNat (euclideanPresentation 2) ∅ q (dyadicRadius r') ≤
      precisionComplexityNat (euclideanPresentation 2) ∅ p (dyadicRadius r) := by
  obtain ⟨i, hi, hmin⟩ := staticPointDimensions_attained
    (euclideanPresentation 2) ∅ p (dyadicRadius r) (dyadicRadius_pos r)
  have hle : precisionComplexity (euclideanPresentation 2) ∅ q (dyadicRadius r') ≤
      precisionComplexity (euclideanPresentation 2) ∅ p (dyadicRadius r) := by
    rw [hmin]
    refine iInf₂_le_of_le i ?_ le_rfl
    calc dist ((euclideanPresentation 2).ι i) q
        ≤ dist ((euclideanPresentation 2).ι i) p + dist p q := dist_triangle _ _ _
      _ < dyadicRadius r + dist p q := by linarith only [hi]
      _ ≤ dyadicRadius r' := by linarith only [h]
  unfold precisionComplexityNat
  refine ENat.toNat_le_toNat hle ?_
  rw [hmin]
  exact ENat.natCast_ne_top _

private theorem linePoint_dist_le (a b x x' : ℝ) (ha : |a| ≤ 2) :
    dist (linePoint a b x) (linePoint a b x') ≤ 3 * |x - x'| := by
  have h := linePoint_graph_dist a b (euclideanOne x) (euclideanOne x')
  rw [euclideanOne_dist, Real.dist_eq] at h
  have h0 : (euclideanOne x) 0 = x := rfl
  have h1 : (euclideanOne x') 0 = x' := rfl
  rw [h0, h1] at h
  rw [h]
  have hsq : Real.sqrt (1 + a ^ 2) ≤ 3 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have h4 : |a| ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg a) ha 2
    rw [sq_abs] at h4
    nlinarith only [h4]
  exact mul_le_mul_of_nonneg_right hsq (abs_nonneg _)

/-- Stull (2022), Lemma 15 for a zero continuation. If the plane point of an
abscissa `xf` in the `S`-cell of `x₀` costs at least `(1+s) S - Λ` at the cut,
and the point of `x₀` costs at most `H - 20` at `H + 1`, then some precision
`r₀` in `(S, H - 3]` has cost within `Λ + F (log H + 1) + 4` of `(1+s) r₀`,
uniformly over all abscissae in the `H`-cell of `x₀`. -/
theorem stull2102_gapped_stage_crossing (a b s : ℝ) (ha : |a| ≤ 2) (hs : 0 ≤ s ∧ s ≤ 1) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ (S H : ℕ) (Λ : ℝ) (x₀ xf : ℝ), 0 ≤ Λ → 2 ≤ S → S + 22 ≤ H →
      |xf - x₀| < dyadicRadius S →
      (1 + s) * (S : ℝ) - Λ ≤ (precisionComplexityNat (euclideanPresentation 2) ∅
        (linePoint a b xf) (dyadicRadius S) : ℝ) →
      (precisionComplexityNat (euclideanPresentation 2) ∅ (linePoint a b x₀)
        (dyadicRadius (H + 1)) : ℝ) + 20 ≤ H →
      ∃ r₀ : ℕ, S < r₀ ∧ r₀ + 3 ≤ H ∧ ∀ x' : ℝ, |x' - x₀| < dyadicRadius H →
        |(precisionComplexityNat (euclideanPresentation 2) ∅ (linePoint a b x')
          (dyadicRadius r₀) : ℝ) - (1 + s) * r₀| ≤
          Λ + F * (Real.logb 2 ((H : ℝ) + 2) + 1) + 4 := by
  obtain ⟨F₁, hF₁, hr1⟩ := precisionComplexityNat_refine_const ∅ 2 1
  obtain ⟨F₂, hF₂, hr2⟩ := precisionComplexityNat_refine_const ∅ 2 2
  refine ⟨F₁ + F₂, by positivity, ?_⟩
  intro S H Λ x₀ xf hΛ hS hSH hcell hlow hcheap
  classical
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℝ, ∀ r, K r = (precisionComplexityNat (euclideanPresentation 2) ∅
      (linePoint a b x₀) (dyadicRadius r) : ℝ) := ⟨_, fun _ => rfl⟩
  have hKmono : ∀ m n : ℕ, m ≤ n → K m ≤ K n := by
    intro m n hmn
    rw [hK m, hK n]
    exact_mod_cast euclideanPrecisionComplexityNat_scale_monotone 2 ∅ (linePoint a b x₀) m n hmn
  have hcheap' : K (H + 1) + 20 ≤ H := by rw [hK]; exact hcheap
  have hKH : K H ≤ H - 20 := by
    have := hKmono H (H + 1) (by omega)
    linarith only [this, hcheap']
  have hLH := stullRandomBlock_log_nonneg H
  have hLS := gapLog_le (show S ≤ H by omega)
  have hLS0 := stullRandomBlock_log_nonneg S
  -- the value at S + 2
  have hS2 : (1 + s) * (S : ℝ) - Λ - F₂ * (Real.logb 2 ((H : ℝ) + 2) + 1) ≤ K (S + 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, S = m + 2 := ⟨S - 2, by omega⟩
    have hd : dist (linePoint a b x₀) (linePoint a b xf) ≤ 3 * |x₀ - xf| :=
      linePoint_dist_le a b x₀ xf ha
    have hcell' : |x₀ - xf| < dyadicRadius (m + 2) := by rwa [abs_sub_comm]
    have hD := gapRadius_add m 2
    have hD4 := gapRadius_add m 4
    have hD0 := dyadicRadius_pos m
    have hgrid : dist (linePoint a b x₀) (linePoint a b xf) + dyadicRadius (m + 2 + 2) ≤
        dyadicRadius m := by
      have : dyadicRadius (m + 2 + 2) = dyadicRadius (m + 4) := rfl
      rw [this, hD4]
      rw [hD] at hcell'
      simp only [show (2 : ℝ) ^ 2 = 4 by norm_num, show (2 : ℝ) ^ 4 = 16 by norm_num] at hcell' ⊢
      linarith only [hd, hcell', hD0]
    have h₁ := planeCost_le_of_dist (linePoint a b x₀) (linePoint a b xf) (m + 2 + 2) m hgrid
    have h₂ := hr2 (linePoint a b xf) m
    have h₁' : (precisionComplexityNat (euclideanPresentation 2) ∅ (linePoint a b xf)
        (dyadicRadius m) : ℝ) ≤ K (m + 2 + 2) := by rw [hK]; exact_mod_cast h₁
    have hLm : Real.logb 2 ((m : ℝ) + 2) ≤ Real.logb 2 ((H : ℝ) + 2) := gapLog_le (by omega)
    push_cast at hlow ⊢
    nlinarith only [h₁', h₂, hlow, hLm, hF₂, mul_le_mul_of_nonneg_left hLm hF₂]
  -- the crossing precision
  have hHle : K H ≤ (1 + s) * H := by
    nlinarith only [hKH, hs.1, (Nat.cast_nonneg H : (0 : ℝ) ≤ H)]
  have hex : ∃ r, S + 2 ≤ r ∧ r ≤ H ∧ K r ≤ (1 + s) * r := ⟨H, by omega, le_rfl, hHle⟩
  obtain ⟨r₀, hr₁, hr₂, hr₃, hmin⟩ : ∃ r₀, S + 2 ≤ r₀ ∧ r₀ ≤ H ∧ K r₀ ≤ (1 + s) * r₀ ∧
      ∀ r : ℕ, r < r₀ → S + 2 ≤ r → r ≤ H → (1 + s) * (r : ℝ) < K r :=
    ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2.1, (Nat.find_spec hex).2.2,
      fun r hr h1 h2 => by
        have := Nat.find_min hex hr
        exact lt_of_not_ge (fun hle => this ⟨h1, h2, hle⟩)⟩
  have hval : -(Λ + F₂ * (Real.logb 2 ((H : ℝ) + 2) + 1) + 4) ≤ K r₀ - (1 + s) * r₀ ∧
      r₀ + 3 ≤ H := by
    rcases Nat.eq_or_lt_of_le hr₁ with h | h
    · rw [← h]
      refine ⟨?_, by omega⟩
      push_cast
      nlinarith only [hS2, hs.2]
    · obtain ⟨m, hm⟩ : ∃ m, r₀ = m + 1 := ⟨r₀ - 1, by omega⟩
      subst hm
      have h' := hmin m (by omega) (by omega) (by omega)
      have h₁ := hKmono m (m + 1) (by omega)
      have h₂ := hKmono m (H + 1) (by omega)
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hmH : (m : ℝ) + 20 < H := by nlinarith only [h', h₂, hcheap', hs.1, hm0]
      have hmH' : m + 20 < H := by exact_mod_cast hmH
      refine ⟨?_, by omega⟩
      push_cast
      nlinarith only [h', h₁, hs.2, hF₂, hΛ, hLH, mul_nonneg hF₂ (by linarith only [hLH] :
        (0 : ℝ) ≤ Real.logb 2 ((H : ℝ) + 2) + 1)]
  refine ⟨r₀, by omega, hval.2, ?_⟩
  intro x' hx'
  obtain ⟨m, hm⟩ : ∃ m, r₀ = m + 1 := ⟨r₀ - 1, by omega⟩
  have hd' : dist (linePoint a b x₀) (linePoint a b x') < 3 * dyadicRadius H := by
    have := linePoint_dist_le a b x₀ x' ha
    rw [abs_sub_comm] at hx'
    linarith only [this, hx']
  have hDH : dyadicRadius H ≤ dyadicRadius (r₀ + 3) := dyadicRadius_antitone hval.2
  have hD3 := gapRadius_add r₀ 3
  have hD1 := gapRadius_add r₀ 1
  have hD0 := dyadicRadius_pos r₀
  have hgridUp : dist (linePoint a b x₀) (linePoint a b x') + dyadicRadius (r₀ + 1) ≤
      dyadicRadius r₀ := by
    simp only [show (2 : ℝ) ^ 3 = 8 by norm_num, show (2 : ℝ) ^ 1 = 2 by norm_num] at hD3 hD1
    linarith only [hd', hDH, hD3, hD1, hD0]
  have hup := planeCost_le_of_dist (linePoint a b x₀) (linePoint a b x') (r₀ + 1) r₀ hgridUp
  have hDm := gapRadius_add m 1
  have hDm4 := gapRadius_add m 4
  have hDH' : dyadicRadius H ≤ dyadicRadius (m + 4) := dyadicRadius_antitone (by omega)
  have hDm0 := dyadicRadius_pos m
  have hgridLo : dist (linePoint a b x') (linePoint a b x₀) + dyadicRadius r₀ ≤
      dyadicRadius m := by
    rw [hm]
    simp only [show (2 : ℝ) ^ 4 = 16 by norm_num, show (2 : ℝ) ^ 1 = 2 by norm_num] at hDm hDm4
    rw [dist_comm]
    linarith only [hd', hDH', hDm4, hDm, hDm0]
  have hlo := planeCost_le_of_dist (linePoint a b x') (linePoint a b x₀) r₀ m hgridLo
  have hup' : (precisionComplexityNat (euclideanPresentation 2) ∅ (linePoint a b x')
      (dyadicRadius r₀) : ℝ) ≤ K (r₀ + 1) := by rw [hK]; exact_mod_cast hup
  have hlo' : K m ≤ (precisionComplexityNat (euclideanPresentation 2) ∅ (linePoint a b x')
      (dyadicRadius r₀) : ℝ) := by rw [hK]; exact_mod_cast hlo
  have hR₁ := hr1 (linePoint a b x₀) r₀
  have hR₂ := hr1 (linePoint a b x₀) m
  have hL₁ : F₁ * Real.logb 2 ((r₀ : ℝ) + 2) ≤ F₁ * Real.logb 2 ((H : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left (gapLog_le (by omega)) hF₁
  have hL₂ : F₁ * Real.logb 2 ((m : ℝ) + 2) ≤ F₁ * Real.logb 2 ((H : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left (gapLog_le (by omega)) hF₁
  have hKm1 : K (m + 1) = K r₀ := by rw [hm]
  have hmK : K (m + 1) ≤ K m + F₁ * Real.logb 2 ((m : ℝ) + 2) + F₁ := by
    rw [hK, hK]; exact hR₂
  have hmK' : K r₀ ≤ K m + F₁ * Real.logb 2 ((m : ℝ) + 2) + F₁ := by
    rw [← hKm1]; exact hmK
  have hupK : K (r₀ + 1) ≤ K r₀ + F₁ * Real.logb 2 ((r₀ : ℝ) + 2) + F₁ := by
    rw [hK, hK]; exact hR₁
  rw [abs_le]
  have hF2L : 0 ≤ F₂ * (Real.logb 2 ((H : ℝ) + 2) + 1) :=
    mul_nonneg hF₂ (by linarith only [hLH])
  have hupp : K r₀ - (1 + s) * r₀ ≤ 0 := by linarith only [hr₃]
  constructor
  · nlinarith only [hval.1, hlo', hmK', hL₂, hF₂, hF₁, hL₁]
  · nlinarith only [hup', hupK, hL₁, hupp, hF₂, hF₁, hΛ, hF2L, hLH]

end Kolmogorov.PointToSet
