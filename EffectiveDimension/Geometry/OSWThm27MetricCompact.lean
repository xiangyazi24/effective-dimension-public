/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSWThm27Metric

/-!
# Orponen–Shmerkin–Wang, Theorem 2.7, uniformly on compact sets of exponents

Orponen–Shmerkin–Wang, arXiv:2209.00348, Theorem 2.7: "`ε` can be taken uniform in any compact subset
of `{(s, t) : s ∈ (0,1), t ∈ (s,2)}`". The hypotheses move in both directions with the exponents: a
`(δ, σ, C)`-set is a `(δ, σ', C)`-set for `σ' ≤ σ` and a `(δ, σ', C δ^{σ - σ'})`-set for `σ' ≥ σ`. So
a fixed fraction of the gain at an admissible pair works in a rectangle around it, and a finite
subcover of a compact set gives one gain.

* `OSWDyadicEstimate.mono_gain`: a smaller gain;
* `OSWDyadicEstimate.of_nearby`: the dyadic estimate at nearby exponents with an eighth of the gain;
* `osw_thm_27_dyadic_unif`, `osw_thm_27_metric_nonempty_unif`: one gain for a compact set;
* `osw_thm_27_nonempty`: both clauses of `OSWTheorem27Nonempty`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

theorem OSWDyadicEstimate.mono_gain {s t e ε : ℝ} {N₀ : ℕ} (h : OSWDyadicEstimate s t e N₀)
    (hε : ε ≤ e) : OSWDyadicEstimate s t ε N₀ := by
  intro N hN P Tf hu hpt hinc hch
  have hc : FrostmanDyadic.side N ^ (-ε) ≤ FrostmanDyadic.side N ^ (-e) :=
    side_rpow_neg_le N (by linarith)
  exact (side_rpow_neg_le N (by linarith)).trans
    (h N hN P Tf hu (hpt.mono_const hc) hinc fun p hp => (hch p hp).mono_const hc)

/-- The dyadic estimate with gain `ε₀` at `(s₀, t₀)` gives the estimate with gain `ε₀ / 8` at every
pair of exponents within `ε₀ / 16`. -/
theorem OSWDyadicEstimate.of_nearby {s₀ t₀ ε₀ : ℝ} {N₀ : ℕ} (hs0 : 0 ≤ s₀) (ht0 : 0 ≤ t₀)
    (hε : 0 < ε₀) (hD : OSWDyadicEstimate s₀ t₀ ε₀ N₀) {s t : ℝ} (hs : |s - s₀| < ε₀ / 16)
    (ht : |t - t₀| < ε₀ / 16) : OSWDyadicEstimate s t (ε₀ / 8) N₀ := by
  intro N hN P Tf hu hpt hinc hch
  have hδ0 := FrostmanDyadic.side_pos N
  have hs' := abs_lt.mp hs
  have ht' := abs_lt.mp ht
  have hPt : IsDyadicNonconcentrated N t₀ (FrostmanDyadic.side N ^ (-ε₀)) P := by
    rcases le_total t₀ t with h | h
    · exact (hpt.of_le_exp ht0 h).mono_const (side_rpow_neg_le N (by linarith))
    · refine (hpt.of_ge_exp h).mono_const ?_
      rw [← Real.rpow_add hδ0]
      have := side_rpow_neg_le N (a := ε₀ / 8 + (t₀ - t)) (b := ε₀) (by linarith)
      convert this using 2
      ring
  have hTf : ∀ p ∈ P, OSChartNonconc N s₀ (FrostmanDyadic.side N ^ (-ε₀)) (Tf p) := by
    intro p hp
    rcases le_total s₀ s with h | h
    · exact ((hch p hp).of_le_exp hs0 h).mono_const (side_rpow_neg_le N (by linarith))
    · refine ((hch p hp).of_ge_exp h).mono_const ?_
      rw [← Real.rpow_add hδ0]
      have := side_rpow_neg_le N (a := ε₀ / 8 + (s₀ - s)) (b := ε₀) (by linarith)
      convert this using 2
      ring
  exact (side_rpow_neg_le N (by linarith)).trans (hD N hN P Tf hu hPt hinc hTf)

/-- The dyadic estimate with one gain for all exponents of a compact subset of the admissible
region. -/
theorem osw_thm_27_dyadic_unif {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKΩ : K ⊆ {q | 0 < q.1 ∧ q.1 < 1 ∧ q.1 < q.2 ∧ q.2 < 2}) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ K, ∃ N₀ : ℕ, OSWDyadicEstimate q.1 q.2 ε N₀ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  have h : ∀ q ∈ K, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ N₀ : ℕ, OSWDyadicEstimate q.1 q.2 ε₀ N₀ := by
    intro q hq
    obtain ⟨h1, h2, h3, h4⟩ := hKΩ hq
    exact osw_thm_27_dyadic_estimate h1 h2 h3 h4.le
  choose! εf hεf Nf hNf using h
  have hcover : K ⊆ ⋃ i : K,
      Set.Ioo ((i : ℝ × ℝ).1 - εf i / 16) ((i : ℝ × ℝ).1 + εf i / 16) ×ˢ
        Set.Ioo ((i : ℝ × ℝ).2 - εf i / 16) ((i : ℝ × ℝ).2 + εf i / 16) := by
    intro q hq
    refine Set.mem_iUnion.mpr ⟨⟨q, hq⟩, ?_⟩
    have := hεf q hq
    exact ⟨⟨by simp only; linarith, by simp only; linarith⟩,
      ⟨by simp only; linarith, by simp only; linarith⟩⟩
  obtain ⟨u, hu⟩ := hK.elim_finite_subcover
    (fun i : K => Set.Ioo ((i : ℝ × ℝ).1 - εf i / 16) ((i : ℝ × ℝ).1 + εf i / 16) ×ˢ
      Set.Ioo ((i : ℝ × ℝ).2 - εf i / 16) ((i : ℝ × ℝ).2 + εf i / 16))
    (fun i => isOpen_Ioo.prod isOpen_Ioo) hcover
  have hune : u.Nonempty := by
    obtain ⟨q, hq⟩ := hne
    obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.mp (hu hq)
    exact ⟨i, hi⟩
  refine ⟨u.inf' hune (fun i => εf i / 8), ?_, fun q hq => ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro i _
    have := hεf i i.2
    linarith
  · obtain ⟨i, hi, hqi⟩ := Set.mem_iUnion₂.mp (hu hq)
    have hle : u.inf' hune (fun i => εf i / 8) ≤ εf i / 8 := Finset.inf'_le _ hi
    have hεi := hεf i i.2
    obtain ⟨h1, -, -, -⟩ := hKΩ i.2
    obtain ⟨-, -, h3, h4⟩ := hKΩ i.2
    obtain ⟨⟨hq1, hq2⟩, ⟨hq3, hq4⟩⟩ := hqi
    refine ⟨Nf i, ?_⟩
    exact (OSWDyadicEstimate.of_nearby h1.le (by linarith) hεi (hNf i i.2)
      (abs_lt.mpr ⟨by linarith, by linarith⟩)
      (abs_lt.mpr ⟨by linarith, by linarith⟩)).mono_gain hle

/-- **Orponen–Shmerkin–Wang, Theorem 2.7**, nonempty configurations, with one gain `ε` for all
exponent pairs of a compact subset of `{0 < s < 1, s < t < 2}` and a cutoff `δ₀` depending on the
pair. -/
theorem osw_thm_27_metric_nonempty_unif (T : ℝ → Set OSWAffineLine) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKΩ : K ⊆ {q | 0 < q.1 ∧ q.1 < 1 ∧ q.1 < q.2 ∧ q.2 < 2}) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ K, ∃ δ₀ : ℝ, 0 < δ₀ ∧ OSWThm27NonemptyEstimate T q.1 q.2 ε δ₀ := by
  obtain ⟨ε₀, hε, h⟩ := osw_thm_27_dyadic_unif hK hKΩ
  refine ⟨ε₀ / 2, by positivity, fun q hq => ?_⟩
  obtain ⟨N₀, hD⟩ := h q hq
  obtain ⟨h1, h2, h3, h4⟩ := hKΩ hq
  obtain ⟨δ₀, hδ₀, hE⟩ := osw_thm_27_metric_of_dyadic T h1.le (by linarith) h4.le hε hD
  exact ⟨δ₀, hδ₀, hE⟩

/-- Orponen–Shmerkin–Wang, Theorem 2.7, for nonempty configurations: both clauses of the printed
statement, for every ambient family of tubes. -/
theorem osw_thm_27_nonempty (T : ℝ → Set OSWAffineLine) : OSWTheorem27Nonempty T :=
  ⟨fun _ _ h1 h2 h3 h4 => osw_thm_27_metric_nonempty T h1 h2 h3 h4,
    fun _ hK hKΩ => osw_thm_27_metric_nonempty_unif T hK hKΩ⟩

end

end Kolmogorov.PointToSet
