/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RobustProjectionParams
import EffectiveDimension.Geometry.RobustProjectionClaim

/-!
# O'Regan–Shmerkin–Wang, Proposition 5.2

Source: W. O'Regan, P. Shmerkin, H. Wang, arXiv:2511.21656, Proposition 5.2.

Let `0 < κ ≤ 1`, `0 < β ≤ 2` and `0 < a ≤ 2`. There are `ε, η > 0` such that for small `δ`: if `P` is a
`(δ, β, δ^{-ε})`-set of `δ`-cells in `[-1,1]²` with `|P| ≤ δ^{a-2}` and `ν` is a `(κ, δ^{-ε})`-Frostman
probability measure on `[-1,1]`, then some `F ⊆ P` with `|F| ≥ δ^{10η} |P|` has

  `ν {t : some G ⊆ F with |G| > δ^ε |F| has |π_t(G)| ≤ δ^{-η} (δ² |P|)^{1/2}} ≤ δ^ε`

(`robust_projection_step`). The proof is by contradiction: Kaufman's estimate and Markov's inequality remove
the directions of large projected energy, the claim of the proof gives three separated bad directions
(`exists_three_directions`), Lemma 2.7 and the Balog–Szemerédi–Gowers step give the additive configuration
(`exists_additive_configuration`), and the discretised ring-expansion theorem (Theorem 1.2) turns it into the
inequality of `configuration_contra`, which the parameters below violate.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace Kolmogorov.PointToSet

/-- **Check (iii)**: the Frostman constant of the bad directions in the regions of the endgame. -/
theorem check_C {δ η ε εR κ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hη : 0 < η)
    (hεdef : ε = κ * η / 100) (hηR : η ≤ εR / 30) (h65 : 65 ≤ δ ^ (-(εR / 2))) :
    (δ ^ ε / 4)⁻¹ * δ ^ (-ε) * (16 / (δ ^ (3 * η / 100)) ^ 2) ^ κ + 1 ≤ (δ / 2) ^ (-εR) := by
  have hε : 0 ≤ ε := by rw [hεdef]; positivity
  have e1 : (δ ^ ε / 4)⁻¹ = 4 * δ ^ (-ε) := by rw [inv_div, Real.rpow_neg hδ.le]; ring
  have e2 : (16 / (δ ^ (3 * η / 100)) ^ 2) ^ κ = 16 ^ κ * δ ^ (-(6 * ε)) := by
    rw [rpow_pow_eq hδ, div_eq_mul_inv, ← Real.rpow_neg hδ.le,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le,
      show -(3 * η / 100 * ((2 : ℕ) : ℝ)) * κ = -(6 * ε) by rw [hεdef]; push_cast; ring]
  have h16 : (16 : ℝ) ^ κ ≤ 16 := by
    calc (16 : ℝ) ^ κ ≤ 16 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hκ1
      _ = 16 := Real.rpow_one _
  have hd8 : 1 ≤ δ ^ (-(8 * ε)) := one_le_rpow_neg hδ hδ1 (by positivity)
  have hprod : 4 * δ ^ (-ε) * δ ^ (-ε) * (16 ^ κ * δ ^ (-(6 * ε))) =
      4 * 16 ^ κ * δ ^ (-(8 * ε)) := by
    have : δ ^ (-ε) * δ ^ (-ε) * δ ^ (-(6 * ε)) = δ ^ (-(8 * ε)) := by
      rw [← Real.rpow_add hδ, ← Real.rpow_add hδ, show -ε + -ε + -(6 * ε) = -(8 * ε) by ring]
    rw [← this]; ring
  have hκη : κ * η ≤ η := by nlinarith
  rw [e1, e2, hprod]
  calc 4 * 16 ^ κ * δ ^ (-(8 * ε)) + 1 ≤ 65 * δ ^ (-(8 * ε)) := by nlinarith
    _ ≤ δ ^ (-(εR / 2)) * δ ^ (-(8 * ε)) := by gcongr
    _ = δ ^ (-(εR / 2) + -(8 * ε)) := (Real.rpow_add hδ _ _).symm
    _ ≤ δ ^ (-εR) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by rw [hεdef]; linarith)
    _ ≤ (δ / 2) ^ (-εR) := le_half_rpow_neg hδ (by linarith)

/-- **The Markov step**: `K δ^{3ε} + 2 δ^{2ε} ≤ δ^ε` once `2K + 16 ≤ δ^{-ε}`. -/
theorem check_b {δ ε K : ℝ} (hδ : 0 < δ) (hK0 : 0 ≤ K) (hK : 2 * K + 16 ≤ δ ^ (-ε)) :
    K * δ ^ (3 * ε) + 2 * (δ ^ (-ε) * δ ^ (3 * ε)) ≤ δ ^ ε := by
  have hu0 : 0 < δ ^ ε := Real.rpow_pos_of_pos hδ _
  have e3 : δ ^ (3 * ε) = δ ^ ε * δ ^ ε * δ ^ ε := by
    rw [← Real.rpow_add hδ, ← Real.rpow_add hδ, show ε + ε + ε = 3 * ε by ring]
  have en : δ ^ (-ε) = (δ ^ ε)⁻¹ := Real.rpow_neg hδ.le ε
  rw [en] at hK
  rw [e3, en]
  set u := δ ^ ε
  have h : (2 * K + 16) * u ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hK hu0.le
    rwa [inv_mul_cancel₀ hu0.ne'] at this
  have e : u⁻¹ * (u * u * u) = u * u := by field_simp
  rw [e]
  have h16 : 16 * u * u ≤ u := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h (mul_nonneg hu0.le hu0.le)]

/-- **The final contradiction**: `(δ/2)^{-c} δ^ε` beats the losses `Ξ^{60} ρ^{-9}`. -/
theorem robustProjection_expansionContradiction {δ η ε c Ξ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 < η)
    (hεη : ε ≤ η / 100) (hηc : η ≤ c / 500) (hΞ0 : 0 ≤ Ξ) (hΞ : Ξ ≤ δ ^ (-(3 * η)))
    (hK : 96 * 23 ^ 4 + 1 ≤ δ ^ (-(c / 2))) :
    ¬ ((δ / 2) ^ (-c) * δ ^ ε ≤ 96 * 23 ^ 4 * Ξ ^ 60 / (δ ^ (3 * η / 100)) ^ 9) := by
  intro h
  have hc : 0 < c := by linarith
  set K : ℝ := 96 * 23 ^ 4
  have h1 : δ ^ (-c) ≤ (δ / 2) ^ (-c) := le_half_rpow_neg hδ hc.le
  have hρ9 : (δ ^ (3 * η / 100)) ^ 9 = δ ^ (27 * η / 100) := by
    rw [rpow_pow_eq hδ, show 3 * η / 100 * ((9 : ℕ) : ℝ) = 27 * η / 100 by push_cast; ring]
  have hΞ60 : Ξ ^ 60 ≤ δ ^ (-(180 * η)) := by
    calc Ξ ^ 60 ≤ (δ ^ (-(3 * η))) ^ 60 := by gcongr
      _ = δ ^ (-(180 * η)) := by
          rw [rpow_pow_eq hδ, show -(3 * η) * ((60 : ℕ) : ℝ) = -(180 * η) by push_cast; ring]
  have h2 : K * Ξ ^ 60 / (δ ^ (3 * η / 100)) ^ 9 ≤ K * δ ^ (-(180 * η + 27 * η / 100)) := by
    rw [hρ9, div_eq_mul_inv, ← Real.rpow_neg hδ.le, mul_assoc,
      show -(180 * η + 27 * η / 100) = -(180 * η) + -(27 * η / 100) by ring, Real.rpow_add hδ]
    gcongr
  set g := 180 * η + 27 * η / 100 + ε with hg
  have h3 : δ ^ (-c) ≤ K * δ ^ (-g) := by
    have e : δ ^ (-c) = (δ ^ (-c) * δ ^ ε) * δ ^ (-ε) := by
      rw [mul_assoc, ← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero, mul_one]
    have e2 : K * δ ^ (-g) = K * δ ^ (-(180 * η + 27 * η / 100)) * δ ^ (-ε) := by
      rw [hg, show -(180 * η + 27 * η / 100 + ε) = -(180 * η + 27 * η / 100) + -ε by ring,
        Real.rpow_add hδ]
      ring
    rw [e, e2]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hδ.le _)).trans (h.trans h2))
      (Real.rpow_nonneg hδ.le _)
  have h4 : (K + 1) * δ ^ (-g) ≤ δ ^ (-c) := by
    calc (K + 1) * δ ^ (-g) ≤ δ ^ (-(c / 2)) * δ ^ (-g) := by gcongr
      _ = δ ^ (-(c / 2) + -g) := (Real.rpow_add hδ _ _).symm
      _ ≤ δ ^ (-c) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by rw [hg]; linarith)
  have hg0 : 0 < δ ^ (-g) := Real.rpow_pos_of_pos hδ _
  nlinarith

/-- Passing to a large subset multiplies the projected energy by at most `(|P|/|Q|)²`. -/
theorem energy_sub_le {δ ε s : ℝ} (hδ : 0 < δ) {P Q : Finset (ℤ × ℤ)} (hQP : Q ⊆ P)
    (hQ : Q.Nonempty) (hc : (P.card : ℝ) ≤ δ ^ (-(3 * ε)) * Q.card) {t : ℝ}
    (ht : metricEnergy ((cellMeasure δ P).map (bourgainProj t)) s ≤ ENNReal.ofReal (δ ^ (-(5 * ε)))) :
    metricEnergy ((cellMeasure δ Q).map (bourgainProj t)) s ≤ ENNReal.ofReal (δ ^ (-(11 * ε))) := by
  refine (metricEnergy_map_cellMeasure_le hδ hQP hQ t s).trans ?_
  have hQpos : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  have h1 : ENNReal.ofReal (P.card / Q.card) ≤ ENNReal.ofReal (δ ^ (-(3 * ε))) :=
    ENNReal.ofReal_le_ofReal (by rw [div_le_iff₀ hQpos]; exact hc)
  calc ENNReal.ofReal (P.card / Q.card) ^ 2 * metricEnergy ((cellMeasure δ P).map (bourgainProj t)) s
      ≤ ENNReal.ofReal (δ ^ (-(3 * ε))) ^ 2 * ENNReal.ofReal (δ ^ (-(5 * ε))) := by gcongr
    _ = ENNReal.ofReal (δ ^ (-(11 * ε))) := by
        rw [pow_two, ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hδ.le _)),
          ← Real.rpow_add hδ, ← Real.rpow_add hδ,
          show -(3 * ε) + -(3 * ε) + -(5 * ε) = -(11 * ε) by ring]

theorem sq_threshold {δ η : ℝ} (hδ : 0 < δ) (N : ℝ) (hN : 0 ≤ N) :
    (δ ^ (-η) * Real.sqrt (δ ^ 2 * N) / δ) ^ 2 = δ ^ (-(2 * η)) * N := by
  have e : (δ ^ (-η)) ^ 2 = δ ^ (-(2 * η)) := by
    rw [rpow_pow_eq hδ, show -η * ((2 : ℕ) : ℝ) = -(2 * η) by push_cast; ring]
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), e]
  field_simp

theorem threshold_le {δ η a N : ℝ} (hδ : 0 < δ) (hN : δ ^ 2 * N ≤ δ ^ a) :
    δ ^ (-η) * Real.sqrt (δ ^ 2 * N) ≤ δ ^ (-η) * δ ^ (a / 2) := by
  rw [← sqrt_rpow hδ]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hN) (Real.rpow_nonneg hδ.le _)

theorem cnc_bound {Cnc Ξ C Sc Ac : ℝ} (hCnc : 0 ≤ Cnc) (hS : Sc ≤ Ξ ^ 4 * Ac)
    (hC : Cnc * Ξ ^ 4 ≤ C) (hA : 0 ≤ Ac) : Cnc * Sc ≤ C * Ac :=
  calc Cnc * Sc ≤ Cnc * (Ξ ^ 4 * Ac) := mul_le_mul_of_nonneg_left hS hCnc
    _ = Cnc * Ξ ^ 4 * Ac := by ring
    _ ≤ C * Ac := mul_le_mul_of_nonneg_right hC hA

/-- **O'Regan–Shmerkin–Wang, Proposition 5.2.** -/
theorem robust_projection_step {κ β a : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hβ : 0 < β) (hβ2 : β ≤ 2)
    (ha : 0 < a) (ha2 : a ≤ 2) :
    ∃ ε η δ₀ : ℝ, 0 < ε ∧ ε ≤ η ∧ η ≤ 1 ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (P : Finset (ℤ × ℤ)) (ν : Measure ℝ) [IsProbabilityMeasure ν],
        P.Nonempty → (∀ z ∈ cellUnion2 δ P, |z.1| ≤ 1 ∧ |z.2| ≤ 1) → δ ^ 2 * P.card ≤ δ ^ a →
        (∀ x ∈ cellUnion2 δ P, ∀ r : ℝ, δ ≤ r → volume (cellUnion2 δ P ∩ ball x r) ≤
          ENNReal.ofReal (δ ^ (-ε) * r ^ β) * volume (cellUnion2 δ P)) →
        ν (Icc (-1) 1)ᶜ = 0 →
        (∀ x r : ℝ, 0 < r → ν (ball x r) ≤ ENNReal.ofReal (δ ^ (-ε) * r ^ κ)) →
        ∃ F ⊆ P, δ ^ (10 * η) * P.card ≤ F.card ∧
          ν (robustBad δ F (δ ^ ε) (δ ^ (-η) * Real.sqrt (δ ^ 2 * P.card))) ≤
            ENNReal.ofReal (δ ^ ε) := by
  classical
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = min κ β / 2 := ⟨_, rfl⟩
  have hmin : 0 < min κ β := lt_min hκ hβ
  have hs : 0 < s := by rw [hsdef]; positivity
  have hsκ : s < κ := by rw [hsdef]; have := min_le_left κ β; linarith
  have hsβ : s < β := by rw [hsdef]; have := min_le_right κ β; linarith
  have hs1 : s ≤ 1 := by rw [hsdef]; have := min_le_left κ β; linarith
  obtain ⟨c, εR, δR, hc, hc1, hεR, -, hδR, hδR1, hring⟩ :=
    ring_expansion_delta (κ := s / 2) (σ := 1 - a / 4) (by positivity) (by linarith) (by linarith)
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min (min (c / 500) (εR / 30)) (a / 40) := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]; exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hηc : η ≤ c / 500 := by rw [hηdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hηR : η ≤ εR / 30 := by rw [hηdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hηa : η ≤ a / 40 := by rw [hηdef]; exact min_le_right _ _
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = κ * η / 100 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hεη : ε ≤ η / 100 := by
    rw [hεdef]; have := mul_le_mul_of_nonneg_right hκ1 hη.le; linarith
  obtain ⟨δ₁, hδ₁, -, hE1⟩ := eventually_le_rpow_neg (2 * energyBadConst s κ β + 16) hε
  obtain ⟨δ₂, hδ₂, -, hE2⟩ := eventually_le_rpow_neg ((10 : ℝ) ^ 10) (show 0 < η / 5 by positivity)
  obtain ⟨δ₃, hδ₃, -, hE3⟩ := eventually_bandCount_le (g := η / 10) (by positivity) (by linarith)
  obtain ⟨δ₄, hδ₄, -, hE4⟩ :=
    eventually_le_rpow_neg (2560 * gbConst s) (show 0 < εR / 2 by positivity)
  obtain ⟨δ₆, hδ₆, -, hE6⟩ := eventually_le_rpow_neg 2 (show 0 < a / 8 by positivity)
  obtain ⟨δ₇, hδ₇, -, hE7⟩ :=
    eventually_le_rpow_neg (96 * 23 ^ 4 + 1) (show 0 < c / 2 by positivity)
  refine ⟨ε, η, min δR (min δ₁ (min δ₂ (min δ₃ (min δ₄ (min δ₆ δ₇))))), hε, by linarith,
    by linarith, lt_min hδR (lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ (lt_min hδ₄ (lt_min hδ₆ hδ₇))))),
    (min_le_left _ _).trans hδR1, ?_⟩
  intro δ hδ hδ₀ P ν _ hP hbd hPa hE hνI hν
  simp only [lt_min_iff] at hδ₀
  obtain ⟨hδR', hδ₁', hδ₂', hδ₃', hδ₄', hδ₆', hδ₇'⟩ := hδ₀
  have hδ1 : δ ≤ 1 := (hδR'.trans_le hδR1).le
  by_contra hcon
  push Not at hcon
  set T := δ ^ (-η) * Real.sqrt (δ ^ 2 * P.card) with hTdef
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = δ ^ (3 * η / 100) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρdef]; exact Real.rpow_pos_of_pos hδ _
  have hρ1 : ρ ≤ 1 := by rw [hρdef]; exact Real.rpow_le_one hδ.le hδ1 (by positivity)
  have hδρ : δ ≤ ρ := by
    rw [hρdef]
    calc δ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
      _ ≤ δ ^ (3 * η / 100) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hPpos : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  have hT0 : 0 < T := by
    rw [hTdef]; exact mul_pos (Real.rpow_pos_of_pos hδ _) (Real.sqrt_pos.2 (by positivity))
  -- the directions of large projected energy (Kaufman and Markov)
  have hΘ := measure_energyBad_cell_le hδ hδ1 hs hsκ hsβ hβ2 hε.le hP hE hνI hν
  have hρκ : ρ ^ κ = δ ^ (3 * ε) := by
    rw [hρdef, ← Real.rpow_mul hδ.le, show 3 * η / 100 * κ = 3 * ε by rw [hεdef]; ring]
  have hKb := energyBadConst_nonneg s κ β
  have hb : ν {t | ENNReal.ofReal (δ ^ (-(5 * ε))) ≤
        metricEnergy ((cellMeasure δ P).map (bourgainProj t)) s} +
      2 * ENNReal.ofReal (δ ^ (-ε) * ρ ^ κ) ≤ ENNReal.ofReal (δ ^ ε) := by
    rw [hρκ]
    have e : 2 * ENNReal.ofReal (δ ^ (-ε) * δ ^ (3 * ε)) =
        ENNReal.ofReal (2 * (δ ^ (-ε) * δ ^ (3 * ε))) := by
      rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat]
    rw [e]
    refine (add_le_add hΘ le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (check_b hδ hKb (hE1 δ hδ hδ₁'))
  have hθ₀ : δ ^ (10 * η) ≤ (δ ^ ε) ^ 2 := by
    rw [rpow_pow_eq hδ]; exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by push_cast; linarith)
  have hθ₀' : δ ^ (10 * η) ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by positivity)
  have hθ0 : (0 : ℝ) ≤ δ ^ ε := Real.rpow_nonneg hδ.le ε
  -- three separated bad directions
  obtain ⟨t₁, t₂, t₃, P₁, P₂, P₃, hP₁, hP₂, hP₃, hP₁c, hP₂c, hP₃c, ht₁, ht₂, ht₃, ht₁b, ht₂b, ht₃b,
      h12, h13, h23, hP₁v, hP₂v, hP₃v⟩ :=
    exists_three_directions hνI (fun x => hν x ρ hρ0) hb hθ0 hθ₀ hθ₀' hcon
  have hP₃P : P₃ ⊆ P := hP₃.trans (hP₂.trans hP₁)
  have hP₃pos : (0 : ℝ) < P₃.card :=
    lt_of_le_of_lt (mul_nonneg hθ0 (Nat.cast_nonneg _)) hP₃c
  have hP₃ne : P₃.Nonempty := Finset.card_pos.1 (by exact_mod_cast hP₃pos)
  have hcard3 : (P.card : ℝ) ≤ δ ^ (-(3 * ε)) * P₃.card := by
    have h3 : δ ^ ε * (δ ^ ε * (δ ^ ε * P.card)) ≤ P₃.card := by
      have a1 := mul_le_mul_of_nonneg_left hP₁c.le hθ0
      have a2 := mul_le_mul_of_nonneg_left (a1.trans hP₂c.le) hθ0
      exact a2.trans hP₃c.le
    have e : δ ^ (-(3 * ε)) * (δ ^ ε * (δ ^ ε * (δ ^ ε * P.card))) = P.card := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hδ, ← Real.rpow_add hδ,
        ← Real.rpow_add hδ, show -(3 * ε) + ε + ε + ε = 0 by ring, Real.rpow_zero, one_mul]
    calc (P.card : ℝ) = _ := e.symm
      _ ≤ δ ^ (-(3 * ε)) * P₃.card := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hδ.le _)
  have hEn : ∀ t, t ∉ {t | ENNReal.ofReal (δ ^ (-(5 * ε))) ≤
        metricEnergy ((cellMeasure δ P).map (bourgainProj t)) s} →
      metricEnergy ((cellMeasure δ P₃).map (bourgainProj t)) s ≤
        ENNReal.ofReal (δ ^ (-(11 * ε))) := by
    intro t ht
    simp only [Set.mem_ofPred_eq, not_le] at ht
    exact energy_sub_le hδ hP₃P hP₃ne hcard3 ht.le
  have hT₁ : projVol δ P₃ t₁ ≤ T := (projVol_mono (hP₃.trans hP₂) t₁).trans hP₁v
  have hT₂ : projVol δ P₃ t₂ ≤ T := (projVol_mono hP₃ t₂).trans hP₂v
  have hsq : (T / δ) ^ 2 = δ ^ (-(2 * η)) * P.card := by
    rw [hTdef]; exact sq_threshold hδ _ (Nat.cast_nonneg _)
  have hΓ : (T / δ) ^ 2 ≤ δ ^ (-(2 * η + 3 * ε)) * P₃.card := by
    rw [hsq]
    calc δ ^ (-(2 * η)) * P.card ≤ δ ^ (-(2 * η)) * (δ ^ (-(3 * ε)) * P₃.card) := by gcongr
      _ = δ ^ (-(2 * η + 3 * ε)) * P₃.card := by
          rw [← mul_assoc, ← Real.rpow_add hδ,
            show -(2 * η) + -(3 * ε) = -(2 * η + 3 * ε) by ring]
  have hΓ1 : 1 ≤ δ ^ (-(2 * η + 3 * ε)) := one_le_rpow_neg hδ hδ1 (by positivity)
  have hE0 : 0 < δ ^ (-(11 * ε)) := Real.rpow_pos_of_pos hδ _
  have hRb : ∀ z ∈ cellUnion2 δ P₃, |z.1| ≤ 1 ∧ |z.2| ≤ 1 :=
    fun z hz => hbd z (cellUnion2_mono hP₃P hz)
  -- the additive configuration
  obtain ⟨S₁, S₂, A', B', Q, F, hFU, hFV, hAB, hA'S, hB'S, hnc₁, hnc₂, hS₁T, hS₂T, hS₁A, hS₂B,
      hFc, ho⟩ :=
    exists_additive_configuration hδ hρ0 hρ1 ht₁ ht₂ ht₃ h12 h13 h23 hs hs1 hP₃ne hRb hE0 hE0
      (hEn t₁ ht₁b) (hEn t₂ ht₂b) hT0 hT₁ hT₂ hP₃v hΓ1 hΓ
  set J : ℝ := ((bandCount δ (4 * 1 / ρ) : ℕ) : ℝ) with hJdef
  have hJ1 : 1 ≤ J := Nat.one_le_cast.2 (Nat.succ_le_succ (Nat.zero_le _))
  have hJ : J ≤ δ ^ (-(η / 10)) :=
    hE3 δ hδ hδ₃' _ (by positivity)
      (by rw [mul_one]; exact div_le_div_of_nonneg_left (by norm_num) hδ hδρ)
  have hΞ : robustProjectionAdditiveLoss δ 1 ρ (δ ^ (-(2 * η + 3 * ε))) ≤ δ ^ (-(3 * η)) := by
    rw [hρdef]
    exact robustProjectionAdditiveLoss_le hδ hδ1 hη hεη (by rw [← hρdef]; exact hJ) (hE2 δ hδ hδ₂')
  set Ξ := robustProjectionAdditiveLoss δ 1 ρ (δ ^ (-(2 * η + 3 * ε))) with hΞdef
  have hΞ0 : 0 ≤ Ξ := by rw [hΞdef]; unfold robustProjectionAdditiveLoss; positivity
  have hFP : F ⊆ P := hFU.trans ((meetCells_subset _ _ _ _).trans hP₃P)
  have hFcard : δ ^ (10 * η) * P.card ≤ F.card := by
    have h1 : δ ^ (-(2 * η)) * P.card ≤ δ ^ (-(12 * η)) * F.card := by
      rw [← hsq]
      calc (T / δ) ^ 2 ≤ Ξ ^ 4 * F.card := hFc
        _ ≤ (δ ^ (-(3 * η))) ^ 4 * F.card := by gcongr
        _ = δ ^ (-(12 * η)) * F.card := by
            rw [rpow_pow_eq hδ, show -(3 * η) * ((4 : ℕ) : ℝ) = -(12 * η) by push_cast; ring]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hδ.le (12 * η))
    have e1 : δ ^ (12 * η) * (δ ^ (-(2 * η)) * P.card) = δ ^ (10 * η) * P.card := by
      rw [← mul_assoc, ← Real.rpow_add hδ, show 12 * η + -(2 * η) = 10 * η by ring]
    have e2 : δ ^ (12 * η) * (δ ^ (-(12 * η)) * F.card) = F.card := by
      rw [← mul_assoc, ← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero, one_mul]
    linarith
  have hbadF := hcon F hFP hFcard
  have hFne : F.Nonempty := by
    have : (0 : ℝ) < F.card := lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hδ _) hPpos) hFcard
    exact Finset.card_pos.1 (by exact_mod_cast this)
  obtain ⟨f, hf⟩ := hFne
  have hA'ne : A'.Nonempty := ⟨_, (hAB f hf).1⟩
  have hB'ne : B'.Nonempty := ⟨_, (hAB f hf).2⟩
  -- the hypotheses of Theorem 1.2 for `A'` and `B'`
  obtain ⟨hC₁, hC₂⟩ :=
    check_set hδ hδ1 hη hε.le hεη hηR hs hs1 hJ1 hJ hρdef hΞ0 hΞ (hE4 δ hδ hδ₄')
  have hJ0 : 0 ≤ J := by linarith
  have h5 : (0 : ℝ) ≤ 5 ^ (s / 2) := by positivity
  have hCR : (0 : ℝ) ≤ (δ / 2) ^ (-εR) := Real.rpow_nonneg (by positivity) _
  have hset₁ : IsDeltaKappaSet (δ / 2) (s / 2) ((δ / 2) ^ (-εR)) (cellUnion δ A') :=
    isDeltaKappaSet_cellUnion hδ hA'S hCR hnc₁
      (cnc_bound (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hJ0)
        (goodBallConst_nonneg hs (by positivity))) h5) hS₁A hC₁ (Nat.cast_nonneg _))
  have hset₂ : IsDeltaKappaSet (δ / 2) (s / 2) ((δ / 2) ^ (-εR)) (cellUnion δ B') :=
    isDeltaKappaSet_cellUnion hδ hB'S hCR hnc₂
      (cnc_bound (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hJ0)
        (goodBallConst_nonneg hs (by positivity))) h5) hS₂B hC₂ (Nat.cast_nonneg _))
  have hTa := threshold_le (η := η) hδ hPa
  have hvol₁ : δ * A'.card ≤ (δ / 2) ^ (1 - (1 - a / 4)) :=
    check_vol hδ hδ1 hη ha2 hηa hΞ hT0.le hTa (hE6 δ hδ hδ₆') (Nat.cast_nonneg _)
      ((Nat.cast_le.2 (Finset.card_le_card hA'S)).trans hS₁T)
  have hvol₂ : δ * B'.card ≤ (δ / 2) ^ (1 - (1 - a / 4)) :=
    check_vol hδ hδ1 hη ha2 hηa hΞ hT0.le hTa (hE6 δ hδ hδ₆') (Nat.cast_nonneg _)
      ((Nat.cast_le.2 (Finset.card_le_card hB'S)).trans hS₂T)
  have h65 : (65 : ℝ) ≤ δ ^ (-(εR / 2)) := by
    have := one_le_gbConst s hs
    linarith [hE4 δ hδ hδ₄']
  have hC : (δ ^ ε / 4)⁻¹ * δ ^ (-ε) * (16 / ρ ^ 2) ^ κ + 1 ≤ (δ / 2) ^ (-εR) := by
    rw [hρdef]; exact check_C hδ hδ1 hκ hκ1 hη hεdef hηR h65
  have hbad : ENNReal.ofReal (4 * (δ ^ ε / 4)) ≤ ν (robustBad δ F (δ ^ ε) T) := by
    rw [show 4 * (δ ^ ε / 4) = δ ^ ε by ring]; exact hbadF.le
  have hfin := configuration_contra hring hδ (by linarith) hρ0 hρ1 ht₁ ht₂ ht₃ h12 h13 h23 hFU hFV
    hAB hA'ne hB'ne ⟨f, hf⟩ hset₁ hvol₁ hset₂ hvol₂ hνI (Real.rpow_nonneg hδ.le (-ε))
    (by positivity : (0 : ℝ) < s / 2) (by linarith : s / 2 ≤ κ) hν hθ0 hT0.le
    (show (0 : ℝ) < δ ^ ε / 4 by positivity) hbad hC ho
  rw [hρdef] at hfin
  exact robustProjection_expansionContradiction hδ hδ1 hη hεη hηc hΞ0 hΞ (hE7 δ hδ hδ₇') hfin

end Kolmogorov.PointToSet
