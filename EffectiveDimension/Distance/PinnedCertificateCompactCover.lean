/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedMargin
import EffectiveDimension.Distance.PinnedCertificate
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Compact rational certificates for pinned-distance preimages

A compact set contained in the inverse image of a finite rational
distance cover admits a uniform pin-precision threshold and finite
passing rational certificates. This is the compactness and
finite-cover step in Stull, *Pinned Distance Sets Using Effective
Dimension*, Proposition 7.

The construction uses a uniform distance margin, rational square-root
brackets, and a finite rational source cover. Every certificate passes
the actual eight-inequality Boolean checker; no real square root is
tested by that checker.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology Computability

noncomputable section

/-- A rational source ball sufficiently close to a point enjoying
a strict uniform distance margin has a passing rational certificate.
This is the local certificate argument in Stull, Proposition 7. -/
private theorem pinnedCertificate_of_uniform_margin
    (x : PlanePoint)
    (I : List (CompactRationalBall 1))
    (q c : Fin 2 → ℚ) (p : ℕ)
    (ρ : ℚ) (ε : ℝ)
    (hρ : 0 < ρ) (hε : 0 < ε)
    (hbudget :
      2 * (ρ : ℝ) + ε / 8 +
        2 * (pinnedDyadicRational p : ℝ) < ε)
    (hpin :
      dist (rationalTranslationVector q) x ≤
        (pinnedDyadicRational p : ℝ))
    (y : PlanePoint)
    (hcy :
      dist (rationalTranslationVector c) y < (ρ : ℝ))
    (b : CompactRationalBall 1)
    (hb : b ∈ I)
    (hleft :
      (b.1 0 : ℝ) - (b.2 : ℝ) < dist x y - ε)
    (hright :
      dist x y + ε < (b.1 0 : ℝ) + (b.2 : ℝ)) :
    ∃ cert : PinnedBallCertificate,
      cert.1.1 = (c, ρ) ∧
        pinnedCertificateCheck I q p cert = true := by
  obtain ⟨j, hj⟩ := (List.mem_iff_getElem?).mp hb
  have hSq :
      (pinnedSquaredDistance c q : ℝ) =
        dist (rationalTranslationVector c)
          (rationalTranslationVector q) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [pinnedSquaredDistance, rationalTranslationVector,
      Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have hγ : (0 : ℝ) < ε / 8 := by positivity
  obtain ⟨l, u, hl0, hlu, hsqlo, hsqhi, hwidth⟩ :=
    rational_sqrt_bracket
      (s := dist (rationalTranslationVector c)
        (rationalTranslationVector q))
      (S := pinnedSquaredDistance c q)
      (γ := ε / 8)
      dist_nonneg hγ hSq
  have hl0Real : (0 : ℝ) ≤ (l : ℝ) := by
    exact_mod_cast hl0
  have hu0Real : (0 : ℝ) ≤ (u : ℝ) := by
    exact_mod_cast (hl0.trans hlu)
  have hsqloReal :
      (l : ℝ) ^ 2 ≤
        dist (rationalTranslationVector c)
          (rationalTranslationVector q) ^ 2 := by
    calc
      (l : ℝ) ^ 2 ≤ (pinnedSquaredDistance c q : ℝ) := by
        exact_mod_cast hsqlo
      _ = _ := hSq
  have hsqhiReal :
      dist (rationalTranslationVector c)
        (rationalTranslationVector q) ^ 2 ≤ (u : ℝ) ^ 2 := by
    calc
      dist (rationalTranslationVector c)
          (rationalTranslationVector q) ^ 2 =
          (pinnedSquaredDistance c q : ℝ) := hSq.symm
      _ ≤ (u : ℝ) ^ 2 := by exact_mod_cast hsqhi
  have hdistLower :
      (l : ℝ) ≤
        dist (rationalTranslationVector c)
          (rationalTranslationVector q) :=
    (sq_le_sq₀ hl0Real dist_nonneg).mp hsqloReal
  have hdistUpper :
      dist (rationalTranslationVector c)
        (rationalTranslationVector q) ≤ (u : ℝ) :=
    (sq_le_sq₀ dist_nonneg hu0Real).mp hsqhiReal
  have htriLower :=
    dist_triangle4 x (rationalTranslationVector q)
      (rationalTranslationVector c) y
  rw [dist_comm x (rationalTranslationVector q),
    dist_comm (rationalTranslationVector q)
      (rationalTranslationVector c)] at htriLower
  have htriUpper :=
    dist_triangle4 (rationalTranslationVector c)
      y x (rationalTranslationVector q)
  rw [dist_comm y x,
    dist_comm x (rationalTranslationVector q)] at htriUpper
  have hpositiveReal : (0 : ℝ) < (b.2 : ℝ) := by
    linarith only [hleft, hright, hε]
  have hpositive : (0 : ℚ) < b.2 := by
    exact_mod_cast hpositiveReal
  have hmarginLowerReal :
      (b.1 0 : ℝ) - (b.2 : ℝ) <
        (l : ℝ) - (ρ : ℝ) -
          (pinnedDyadicRational p : ℝ) := by
    linarith only [hleft, htriLower, hdistUpper, hwidth,
      hcy, hpin, hbudget]
  have hmarginUpperReal :
      (u : ℝ) + (ρ : ℝ) +
          (pinnedDyadicRational p : ℝ) <
        (b.1 0 : ℝ) + (b.2 : ℝ) := by
    linarith only [hright, htriUpper, hdistLower, hwidth,
      hcy, hpin, hbudget]
  have hmarginLower :
      b.1 0 - b.2 <
        l - ρ - pinnedDyadicRational p := by
    exact_mod_cast hmarginLowerReal
  have hmarginUpper :
      u + ρ + pinnedDyadicRational p <
        b.1 0 + b.2 := by
    exact_mod_cast hmarginUpperReal
  refine ⟨(((c, ρ), (l, u)), j), rfl, ?_⟩
  apply (pinnedCertificateCheck_eq_true_iff_of_get
    I q p (((c, ρ), (l, u)), j) b hj).2
  exact ⟨hρ, hl0, hlu, hsqlo, hsqhi, hpositive,
    hmarginLower, hmarginUpper⟩

/-- Every compact planar set whose pinned distance image lies in
a finite rational open cover admits passing finite source-ball
certificates uniformly for every sufficiently precise rational
name of the pin. Stull, Proposition 7. -/
theorem pinnedCertificateCompactCoverProperty_of_compact
    (x : PlanePoint)
    (I : List (CompactRationalBall 1))
    {E : Set PlanePoint}
    (hE : IsCompact E)
    (hcover :
      E ⊆
        (fun y : PlanePoint => euclideanOne (dist x y)) ⁻¹'
          pinnedUnion 1 I) :
    PinnedCertificateCompactCoverProperty x I E := by
  classical
  obtain ⟨ε, hε, hmargin⟩ :=
    pinned_uniform_margin x I hE hcover
  obtain ⟨ρ, hρposReal, hρsmall⟩ :=
    exists_rat_btwn (show (0 : ℝ) < ε / 8 by positivity)
  have hρpos : (0 : ℚ) < ρ := by
    exact_mod_cast hρposReal
  obtain ⟨S, hcentres, hsourceCover⟩ :=
    pinned_finite_rational_cover (E := E) hE hρposReal
  have hcast (p : ℕ) :
      (pinnedDyadicRational p : ℝ) = ((2 : ℝ)⁻¹) ^ p := by
    simp [pinnedDyadicRational]
  have hdyadic :
      Tendsto (fun p : ℕ => (pinnedDyadicRational p : ℝ))
        atTop (𝓝 (0 : ℝ)) := by
    have hpow :
        Tendsto (fun p : ℕ => ((2 : ℝ)⁻¹) ^ p)
          atTop (𝓝 (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num)
    simpa only [hcast] using hpow
  obtain ⟨p₀, hp₀⟩ :
      ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p →
        (pinnedDyadicRational p : ℝ) < ε / 8 :=
    Filter.eventually_atTop.1
      (hdyadic.eventually_lt_const
        (show (0 : ℝ) < ε / 8 by positivity))
  refine ⟨p₀, ?_⟩
  intro p hp q hpin
  have hbudget :
      2 * (ρ : ℝ) + ε / 8 +
        2 * (pinnedDyadicRational p : ℝ) < ε := by
    have hpSmall := hp₀ p hp
    linarith only [hρsmall, hpSmall, hε]
  have hcert :
      ∀ c : Fin 2 → ℚ, c ∈ S →
        ∃ cert : PinnedBallCertificate,
          cert.1.1 = (c, ρ) ∧
            pinnedCertificateCheck I q p cert = true := by
    intro c hc
    obtain ⟨y, hy, hcy⟩ := hcentres c hc
    obtain ⟨b, hb, hleft, hright⟩ := hmargin y hy
    exact pinnedCertificate_of_uniform_margin
      x I q c p ρ ε hρpos hε hbudget hpin
      y hcy b hb hleft hright
  let certOf : (Fin 2 → ℚ) → PinnedBallCertificate :=
    fun c =>
      if hc : c ∈ S then Classical.choose (hcert c hc)
      else (((c, ρ), (0, 0)), 0)
  have hcertOf (c : Fin 2 → ℚ) (hc : c ∈ S) :
      (certOf c).1.1 = (c, ρ) ∧
        pinnedCertificateCheck I q p (certOf c) = true := by
    dsimp [certOf]
    simp only [dite_eq_left hc]
    exact Classical.choose_spec (hcert c hc)
  refine ⟨S.toList.map certOf, ?_, ?_⟩
  · change (S.toList.map certOf).all
      (pinnedCertificateCheck I q p) = true
    apply List.all_eq_true.mpr
    intro cert hcertMem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcertMem
    exact (hcertOf c (by simpa using hc)).2
  · intro y hy
    have hcovered := hsourceCover hy
    simp only [Set.mem_iUnion] at hcovered
    obtain ⟨c, hc, hball⟩ := hcovered
    change ∃ b ∈ (S.toList.map certOf).map
        (fun cert : PinnedBallCertificate => cert.1.1),
        y ∈ pinnedBall 2 b
    refine ⟨(c, ρ), ?_, ?_⟩
    · apply List.mem_map.mpr
      refine ⟨certOf c, ?_, (hcertOf c hc).1⟩
      apply List.mem_map.mpr
      refine ⟨c, ?_, rfl⟩
      simpa using hc
    · change dist y (rationalTranslationVector c) < (ρ : ℝ)
      exact hball

end

end Kolmogorov.PointToSet
