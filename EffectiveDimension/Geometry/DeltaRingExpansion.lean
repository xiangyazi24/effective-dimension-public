/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RingExpansionQuant
import Mathlib.MeasureTheory.Measure.Support

/-!
# O'Regan–Shmerkin–Wang, Theorem 1.2 (repaired, `δ`-form)

Source: W. O'Regan, P. Shmerkin, H. Wang, *Simple proofs of discretised projection theorems*,
arXiv:2511.21656, Theorem 1.2. A `(δ,κ,C)`-set is a finite union of `δ`-balls `A ⊆ ℝ` with
`|A ∩ B(x,r)| ≤ C r^κ |A|` for `x ∈ A`, `r ≥ δ`; a `(κ,C)`-measure is a probability measure with
`μ(B(x,r)) ≤ C r^κ` for `x ∈ spt μ`, `r > 0`.

**Theorem.** Let `0 < κ ≤ 1` and `σ < 1`. There are `c, ε, δ₀ ∈ (0,1]` such that for `0 < δ < δ₀`,
every nonempty `(δ,κ,δ^{-ε})`-set `A` with `|A| ≤ δ^{1-σ}` and every `(κ,δ^{-ε})`-measure `μ`
supported on `[0,1]`, some `x ∈ spt μ` has `|A + xA| > δ^{-c}|A|`.

The source assumes `κ ≤ σ`, which is not needed. It does not require `A` nonempty; for `A = ∅`
the conclusion fails (`0 > 0`), so nonemptiness is added. The proof is the
quantitative `ring_expansion_quant` with `E = γ = δ^{-ε}`.
-/

open MeasureTheory Set Metric
open scoped Pointwise ENNReal

namespace Kolmogorov.PointToSet

/-- A `(δ,κ,C)`-set: a finite union of closed `δ`-balls with `|A ∩ B(x,r)| ≤ C r^κ |A|` for
`x ∈ A` and `r ≥ δ`. -/
def IsDeltaKappaSet (δ κ C : ℝ) (A : Set ℝ) : Prop :=
  (∃ s : Finset ℝ, A = ⋃ c ∈ s, closedBall c δ) ∧
    ∀ x ∈ A, ∀ r : ℝ, δ ≤ r → volume (A ∩ ball x r) ≤ ENNReal.ofReal (C * r ^ κ) * volume A

/-- A `(κ,C)`-measure: a probability measure with `μ(B(x,r)) ≤ C r^κ` for `x ∈ spt μ`, `r > 0`. -/
def IsKappaMeasure (κ C : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C * r ^ κ)

variable {δ κ C : ℝ} {A : Set ℝ}

theorem IsDeltaKappaSet.isCompact (h : IsDeltaKappaSet δ κ C A) : IsCompact A := by
  obtain ⟨s, rfl⟩ := h.1
  exact s.isCompact_biUnion fun c _ => isCompact_closedBall c δ

theorem IsDeltaKappaSet.isThick (h : IsDeltaKappaSet δ κ C A) : IsThick (2 * δ) A := by
  obtain ⟨s, hs⟩ := h.1
  intro u hu
  rw [hs] at hu
  obtain ⟨c, hc, hu⟩ := mem_iUnion₂.1 hu
  rw [Real.closedBall_eq_Icc] at hu
  refine ⟨c - δ, ⟨hu.1, by linarith [hu.2]⟩, ?_⟩
  intro z hz
  rw [hs]
  exact mem_iUnion₂.2 ⟨c, hc, by rw [Real.closedBall_eq_Icc]; exact ⟨hz.1, by linarith [hz.2]⟩⟩

/-- Below scale `δ` the non-concentration bound holds with the same constant (`κ ≤ 1`). -/
theorem IsDeltaKappaSet.volume_le (h : IsDeltaKappaSet δ κ C A) (hδ : 0 < δ) (hκ1 : κ ≤ 1)
    (hC : 0 ≤ C) (hne : A.Nonempty) :
    ∀ x ∈ A, ∀ r : ℝ, 0 < r → volume (A ∩ ball x r) ≤ ENNReal.ofReal (C * r ^ κ) * volume A := by
  intro x hx r hr
  rcases le_or_gt δ r with hδr | hrδ
  · exact h.2 x hx r hδr
  obtain ⟨s, hs⟩ := h.1
  obtain ⟨u, hu⟩ := hne
  rw [hs] at hu
  obtain ⟨c, hc, -⟩ := mem_iUnion₂.1 hu
  have hcA : c ∈ A := by rw [hs]; exact mem_iUnion₂.2 ⟨c, hc, mem_closedBall_self hδ.le⟩
  have hball : ball c δ ⊆ A ∩ ball c δ := fun z hz =>
    ⟨by rw [hs]; exact mem_iUnion₂.2 ⟨c, hc, ball_subset_closedBall hz⟩, hz⟩
  have h2δ : ENNReal.ofReal (2 * δ) ≤ ENNReal.ofReal (C * δ ^ κ) * volume A := by
    rw [← Real.volume_ball c δ]; exact (measure_mono hball).trans (h.2 c hcA δ le_rfl)
  have hq : 0 < r / δ := div_pos hr hδ
  have hq1 : r / δ ≤ 1 := (div_le_one hδ).2 hrδ.le
  have hqκ : r / δ ≤ (r / δ) ^ κ := by
    calc r / δ = (r / δ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (r / δ) ^ κ := Real.rpow_le_rpow_of_exponent_ge hq hq1 hκ1
  have hδκ : δ ^ κ ≠ 0 := (Real.rpow_pos_of_pos hδ κ).ne'
  calc volume (A ∩ ball x r) ≤ volume (ball x r) := measure_mono inter_subset_right
    _ = ENNReal.ofReal (2 * δ * (r / δ)) := by
        rw [Real.volume_ball]; congr 1; field_simp
    _ ≤ ENNReal.ofReal (2 * δ * (r / δ) ^ κ) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hqκ (by positivity))
    _ = ENNReal.ofReal (2 * δ) * ENNReal.ofReal ((r / δ) ^ κ) := ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (C * δ ^ κ) * volume A * ENNReal.ofReal ((r / δ) ^ κ) :=
        mul_le_mul_of_nonneg_right h2δ (by positivity)
    _ = ENNReal.ofReal (C * r ^ κ) * volume A := by
        rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [Real.div_rpow hr.le hδ.le]; field_simp

/-- **O'Regan–Shmerkin–Wang, Theorem 1.2** (repaired: `κ ≤ σ` dropped, `A ≠ ∅` added). -/
theorem ring_expansion_delta {κ σ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hσ : σ < 1) :
    ∃ c ε δ₀ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (A : Set ℝ) (μ : Measure ℝ), A.Nonempty →
        IsDeltaKappaSet δ κ (δ ^ (-ε)) A → volume A ≤ ENNReal.ofReal (δ ^ (1 - σ)) →
        IsKappaMeasure κ (δ ^ (-ε)) μ → μ (Icc 0 1)ᶜ = 0 →
        ∃ x ∈ μ.support, δ ^ (-c) * vol A < vol (A + x • A) := by
  obtain ⟨c₀, Cst, N, hc₀, hCst, hQ⟩ := ring_expansion_quant hκ hκ1
  obtain ⟨β, hβdef⟩ : ∃ β, β = κ / 2 := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβdef]; positivity
  obtain ⟨s, hsdef⟩ : ∃ s, s = (1 - σ) / 2 := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsdef]; linarith
  set e := min 1 (s * β / (36 * ((N : ℝ) + 1)))
  have he : 0 < e := lt_min one_pos (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : e ≤ s * β / (36 * ((N : ℝ) + 1)) := min_le_right _ _
  set a := 18 * e + 7 * e / β
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have haN : a * N ≤ s := by
    have h1 : 18 * e ≤ 18 * e / β := by
      rw [le_div_iff₀ hβ]; have : β ≤ 1 := by rw [hβdef]; linarith
      nlinarith
    have h2 : a ≤ 25 * e / β := by
      rw [show 25 * e / β = 18 * e / β + 7 * e / β by ring]; simp only [a]; linarith
    have h3 : 25 * e / β ≤ 25 * s / (36 * ((N : ℝ) + 1)) := by
      rw [div_le_iff₀ hβ]
      calc 25 * e ≤ 25 * (s * β / (36 * ((N : ℝ) + 1))) := by linarith
        _ = 25 * s / (36 * ((N : ℝ) + 1)) * β := by ring
    have h4 : (N : ℝ) * (25 * s / (36 * ((N : ℝ) + 1))) ≤ s := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    calc a * N = N * a := mul_comm _ _
      _ ≤ N * (25 * s / (36 * ((N : ℝ) + 1))) := mul_le_mul_of_nonneg_left (h2.trans h3) hN
      _ ≤ s := h4
  set K4 := ((4 : ℝ) ^ (1 / β)) ^ 7
  set Cst' := Cst * K4 ^ N
  have hK4 : 0 ≤ K4 := by positivity
  have hCst' : 0 ≤ Cst' := by positivity
  set δ₀ := min 1 ((c₀ / (Cst' + 1)) ^ (1 / s))
  have hδ₀ : 0 < δ₀ := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨e, e, δ₀, he, he1, he, he1, hδ₀, min_le_left _ _, ?_⟩
  intro δ hδ hδδ₀ A μ hne hA hAvol hμ hμ01
  have := hμ.1
  have hδ1 : δ < 1 := hδδ₀.trans_le (min_le_left _ _)
  have hE : 1 ≤ δ ^ (-e) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1.le (by linarith)
  by_contra hcon
  push Not at hcon
  have hK01 : μ.support ⊆ Icc 0 1 :=
    Measure.support_subset_of_isClosed isClosed_Icc (by rw [mem_ae_iff]; exact hμ01)
  have hKc : IsCompact μ.support :=
    isCompact_Icc.of_isClosed_subset Measure.isClosed_support hK01
  have hq := hQ μ μ.support (δ ^ (-e)) (δ ^ (-e)) (2 * δ) A hE hE (by positivity) hKc hK01
    Measure.measure_compl_support hμ.2 hA.isCompact hA.isThick hne
    (hA.volume_le hδ hκ1 (by positivity) hne) hcon
  rw [← hβdef] at hq
  -- the size parameter
  have hδe : 0 ≤ δ ^ (-e) := by positivity
  have e1 := Real.rpow_mul_natCast hδ.le (-e) 18
  have e3 := Real.rpow_mul_natCast hδ.le (-e * (1 / β)) 7
  push_cast at e1 e3
  have e2 : (4 * δ ^ (-e)) ^ (1 / β) = 4 ^ (1 / β) * δ ^ (-e * (1 / β)) := by
    rw [Real.mul_rpow (by norm_num) hδe, ← Real.rpow_mul hδ.le]
  have hZeq : quantZ β (δ ^ (-e)) (δ ^ (-e)) = K4 * δ ^ (-a) := by
    unfold quantZ
    rw [e2, mul_pow, ← e1, ← e3, mul_left_comm, ← Real.rpow_add hδ]
    congr 2; simp only [a]; ring
  have hZN : quantZ β (δ ^ (-e)) (δ ^ (-e)) ^ N ≤ K4 ^ N * δ ^ (-s) := by
    rw [hZeq, mul_pow, ← Real.rpow_mul_natCast hδ.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)) (by positivity)
  have hvol : vol A ≤ δ ^ (1 - σ) := ENNReal.toReal_le_of_le_ofReal (by positivity) hAvol
  have hvol0 := vol_nonneg A
  have hfin : c₀ ≤ Cst' * δ ^ s := by
    calc c₀ ≤ Cst * quantZ β (δ ^ (-e)) (δ ^ (-e)) ^ N * vol A := hq
      _ ≤ Cst * (K4 ^ N * δ ^ (-s)) * δ ^ (1 - σ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hZN hCst) hvol hvol0 (by positivity)
      _ = Cst' * (δ ^ (-s) * δ ^ (1 - σ)) := by simp only [Cst']; ring
      _ = Cst' * δ ^ s := by
          rw [← Real.rpow_add hδ]; congr 2; rw [hsdef]; ring
  have hx : 0 < c₀ / (Cst' + 1) := by positivity
  have hδs : δ ^ s < c₀ / (Cst' + 1) := by
    calc δ ^ s < δ₀ ^ s := Real.rpow_lt_rpow hδ.le hδδ₀ hs
      _ ≤ ((c₀ / (Cst' + 1)) ^ (1 / s)) ^ s :=
          Real.rpow_le_rpow hδ₀.le (min_le_right _ _) hs.le
      _ = c₀ / (Cst' + 1) := by rw [one_div, Real.rpow_inv_rpow hx.le hs.ne']
  have : Cst' * δ ^ s < c₀ := by
    calc Cst' * δ ^ s ≤ Cst' * (c₀ / (Cst' + 1)) := mul_le_mul_of_nonneg_left hδs.le hCst'
      _ < (Cst' + 1) * (c₀ / (Cst' + 1)) := by nlinarith
      _ = c₀ := by field_simp
  linarith

end Kolmogorov.PointToSet
