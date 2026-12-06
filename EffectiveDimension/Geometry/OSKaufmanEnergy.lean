/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSPropA7Combin

/-!
# Orponen–Shmerkin, Lemma A.6: a measure of small energy charges a nonconcentrated set

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, proof of Lemma A.6 (text l. 2443–2496). There a measure
with bounded `s`-energy is shown to give positive `s`-dimensional Hausdorff content to its support, and
Proposition 2.4 then extracts a `(Δ, s)`-set. This is the discrete version at level `k` (unit `Δ = 2⁻ᵏ`, points
`u ∈ ℤ`): a probability vector `μ` on a set `U` of at most `2^{k+2}` integers with discrete energy
`Σ μ(u) μ(u') (|u − u'| + 1)^{-s} ≤ K Δ^s` has a support subset `S` that is a `(Δ, s, 22 K (k + 5))`-set.

Proof: Chebyshev gives the good points (potential `≤ 2KΔ^s`), of mass `≥ 1/2`; at a good point the mass of
an `r`-interval is `≤ 2KΔ^s (r + 1)^s`. Pigeonholing the good atoms by dyadic mass `(2^{-j-1}, 2^{-j}]`
(`j < k + 5`) gives a class `S` carrying mass `≥ 3/(8(k + 5))`, and counting `S` in a cell by mass gives the
nonconcentration.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- Dyadic mass classes: `0 < x ≤ 1` with `x > 2^{-J}` lies in some `(2^{-(j+1)}, 2^{-j}]`, `j < J`. -/
theorem exists_mass_class {x : ℝ} (hx1 : x ≤ 1) {J : ℕ} (hJ : (1 / 2 : ℝ) ^ J < x) :
    ∃ j < J, (1 / 2 : ℝ) ^ (j + 1) < x ∧ x ≤ (1 / 2 : ℝ) ^ j := by
  classical
  have hex : ∃ j, (1 / 2 : ℝ) ^ (j + 1) < x := ⟨J, lt_of_le_of_lt
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ J)) hJ⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · by_contra h
    push Not at h
    rcases Nat.lt_or_ge 0 J with hJ0 | hJ0
    · have := Nat.find_min hex (show J - 1 < Nat.find hex by omega)
      rw [show J - 1 + 1 = J by omega] at this
      exact this hJ
    · have hJ0' : J = 0 := by omega
      subst hJ0'; simp at hJ; linarith
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0]; simpa using hx1
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
      exact not_lt.mp this

theorem side_rpow_window {k m : ℕ} (hm : m ≤ k) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ((2 : ℝ) ^ (k - m) + 1) ^ s * FrostmanDyadic.side k ^ s ≤ 2 * FrostmanDyadic.side m ^ s := by
  have hk : FrostmanDyadic.side k * 2 ^ k = 1 := osSide_mul_two_pow k
  have hmk : FrostmanDyadic.side m * 2 ^ m = 1 := osSide_mul_two_pow m
  have hpos := FrostmanDyadic.side_pos k
  have hposm := FrostmanDyadic.side_pos m
  rw [← Real.mul_rpow (by positivity) hpos.le]
  have e : ((2 : ℝ) ^ (k - m) + 1) * FrostmanDyadic.side k ≤ 2 * FrostmanDyadic.side m := by
    have h2 : (2 : ℝ) ^ k = 2 ^ (k - m) * 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hm]
    have h1 : (1 : ℝ) ≤ 2 ^ (k - m) := one_le_pow₀ (by norm_num)
    have : (2 : ℝ) ^ (k - m) * FrostmanDyadic.side k = FrostmanDyadic.side m := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      unfold FrostmanDyadic.side
      rw [show m + d - m = d by omega, pow_add, mul_comm ((1 / 2 : ℝ) ^ m), ← mul_assoc, ← mul_pow]
      norm_num
    nlinarith
  calc (((2 : ℝ) ^ (k - m) + 1) * FrostmanDyadic.side k) ^ s ≤ (2 * FrostmanDyadic.side m) ^ s :=
        Real.rpow_le_rpow (by positivity) e hs0
    _ = 2 ^ s * FrostmanDyadic.side m ^ s := Real.mul_rpow (by norm_num) hposm.le
    _ ≤ 2 * FrostmanDyadic.side m ^ s := by
        gcongr
        calc (2 : ℝ) ^ s ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
          _ = 2 := Real.rpow_one 2

/-- **Energy ⇒ nonconcentrated support** (discrete form of the last step of Lemma A.6). -/
theorem exists_nonconc_of_energy {k : ℕ} {s K : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (U : Finset ℤ)
    (hUcard : U.card ≤ 2 ^ (k + 2)) (μ : ℤ → ℝ) (hμ0 : ∀ u ∈ U, 0 ≤ μ u) (hμ1 : ∑ u ∈ U, μ u = 1)
    (hE : ∑ u ∈ U, ∑ u' ∈ U, μ u * μ u' * ((|u - u'| : ℝ) + 1) ^ (-s) ≤ K * FrostmanDyadic.side k ^ s) :
    ∃ S ⊆ U, (∀ u ∈ S, 0 < μ u) ∧
      IsDyadicNonconcentrated k s (22 * K * (k + 5)) (S.image fun u => (u, (0 : ℤ))) := by
  classical
  set w : ℤ → ℤ → ℝ := fun u u' => ((|u - u'| : ℝ) + 1) ^ (-s) with hw
  have hw0 : ∀ u u', 0 ≤ w u u' := fun u u' => by simp only [hw]; positivity
  have hwdiag : ∀ u, w u u = 1 := fun u => by simp [hw]
  set σ := FrostmanDyadic.side k ^ s with hσ
  have hσ0 : 0 < σ := Real.rpow_pos_of_pos (FrostmanDyadic.side_pos k) s
  -- the energy is positive, so `K > 0`
  have hUne : U.Nonempty := by
    rcases U.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty] at hμ1; norm_num at hμ1
    · exact h
  have hdiag : ∑ u ∈ U, μ u * μ u ≤ ∑ u ∈ U, ∑ u' ∈ U, μ u * μ u' * w u u' := by
    refine sum_le_sum fun u hu => ?_
    have := single_le_sum (f := fun u' => μ u * μ u' * w u u')
      (fun u' hu' => mul_nonneg (mul_nonneg (hμ0 u hu) (hμ0 u' hu')) (hw0 u u')) hu
    simpa [hwdiag] using this
  have hsq : 0 < ∑ u ∈ U, μ u * μ u := by
    obtain ⟨u, hu, hpos⟩ : ∃ u ∈ U, 0 < μ u := by
      by_contra h; push Not at h
      have : ∑ u ∈ U, μ u ≤ 0 := sum_nonpos h
      linarith
    exact lt_of_lt_of_le (mul_pos hpos hpos)
      (single_le_sum (f := fun u => μ u * μ u) (fun u hu => mul_nonneg (hμ0 u hu) (hμ0 u hu)) hu)
  have hK : 0 < K := by
    by_contra h; push Not at h
    have : K * σ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hσ0.le
    linarith
  -- potentials and good points
  set Φ : ℤ → ℝ := fun u => ∑ u' ∈ U, μ u' * w u u' with hΦ
  set G := U.filter fun u => Φ u ≤ 2 * K * σ with hG
  have hGmass : (1 : ℝ) / 2 ≤ ∑ u ∈ G, μ u := by
    have hsplit := sum_filter_add_sum_filter_not U (fun u => Φ u ≤ 2 * K * σ) μ
    rw [hμ1] at hsplit
    set B := U.filter fun u => ¬ Φ u ≤ 2 * K * σ
    have hB : (∑ u ∈ B, μ u) * (2 * K * σ) ≤ K * σ := by
      calc (∑ u ∈ B, μ u) * (2 * K * σ) = ∑ u ∈ B, μ u * (2 * K * σ) := sum_mul _ _ _
        _ ≤ ∑ u ∈ B, μ u * Φ u := by
            refine sum_le_sum fun u hu => ?_
            have hu' := mem_filter.mp hu
            exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp hu'.2)) (hμ0 u hu'.1)
        _ ≤ ∑ u ∈ U, μ u * Φ u := by
            refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u hu _ => ?_
            exact mul_nonneg (hμ0 u hu) (sum_nonneg fun u' hu' => mul_nonneg (hμ0 u' hu') (hw0 _ _))
        _ = ∑ u ∈ U, ∑ u' ∈ U, μ u * μ u' * w u u' := by
            refine sum_congr rfl fun u _ => ?_
            simp only [hΦ, mul_sum]; refine sum_congr rfl fun u' _ => by ring
        _ ≤ K * σ := hE
    have hKσ : 0 < K * σ := mul_pos hK hσ0
    have : ∑ u ∈ B, μ u ≤ 1 / 2 := by
      by_contra h; push Not at h
      have := mul_lt_mul_of_pos_right h (show 0 < 2 * K * σ by positivity)
      nlinarith
    linarith
  -- Frostman at good points
  have hfrost : ∀ u ∈ G, ∀ R : ℕ, ∑ u' ∈ U.filter (fun u' => |u - u'| ≤ R), μ u' ≤
      ((R : ℝ) + 1) ^ s * (2 * K * σ) := by
    intro u hu R
    have hu' := mem_filter.mp hu
    have hR1 : (0 : ℝ) < (R : ℝ) + 1 := by positivity
    calc ∑ u' ∈ U.filter (fun u' => |u - u'| ≤ R), μ u'
        ≤ ∑ u' ∈ U.filter (fun u' => |u - u'| ≤ R), ((R : ℝ) + 1) ^ s * (μ u' * w u u') := by
          refine sum_le_sum fun u' hu'' => ?_
          have h := mem_filter.mp hu''
          have hd : (|u - u'| : ℝ) + 1 ≤ (R : ℝ) + 1 := by
            have : ((|u - u'| : ℤ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast h.2
            push_cast at this; linarith
          have hd0 : (0 : ℝ) < (|u - u'| : ℝ) + 1 := by positivity
          have hwge : ((R : ℝ) + 1) ^ (-s) ≤ w u u' := by
            simp only [hw]
            exact Real.rpow_le_rpow_of_nonpos hd0 hd (by linarith)
          have hone : ((R : ℝ) + 1) ^ s * ((R : ℝ) + 1) ^ (-s) = 1 := by
            rw [← Real.rpow_add hR1]; simp
          have hμ := hμ0 u' h.1
          calc μ u' = μ u' * (((R : ℝ) + 1) ^ s * ((R : ℝ) + 1) ^ (-s)) := by rw [hone, mul_one]
            _ = ((R : ℝ) + 1) ^ s * (μ u' * ((R : ℝ) + 1) ^ (-s)) := by ring
            _ ≤ ((R : ℝ) + 1) ^ s * (μ u' * w u u') := by gcongr
      _ = ((R : ℝ) + 1) ^ s * ∑ u' ∈ U.filter (fun u' => |u - u'| ≤ R), μ u' * w u u' := by
          rw [mul_sum]
      _ ≤ ((R : ℝ) + 1) ^ s * Φ u := by
          gcongr
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u' hu'' _ => ?_
          exact mul_nonneg (hμ0 u' hu'') (hw0 _ _)
      _ ≤ ((R : ℝ) + 1) ^ s * (2 * K * σ) := by gcongr; exact hu'.2
  -- the mass classes
  set J := k + 5 with hJ
  have hJpos : (0 : ℝ) < J := by positivity
  set A : ℕ → Finset ℤ := fun j => G.filter fun u => (1 / 2 : ℝ) ^ (j + 1) < μ u ∧ μ u ≤ (1 / 2 : ℝ) ^ j
    with hA
  have htail : ∑ u ∈ G.filter (fun u => μ u ≤ (1 / 2 : ℝ) ^ J), μ u ≤ 1 / 8 := by
    calc ∑ u ∈ G.filter (fun u => μ u ≤ (1 / 2 : ℝ) ^ J), μ u
        ≤ ∑ _u ∈ G.filter (fun u => μ u ≤ (1 / 2 : ℝ) ^ J), (1 / 2 : ℝ) ^ J :=
          sum_le_sum fun u hu => (mem_filter.mp hu).2
      _ = (G.filter (fun u => μ u ≤ (1 / 2 : ℝ) ^ J)).card * (1 / 2 : ℝ) ^ J := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (k + 2) * (1 / 2 : ℝ) ^ J := by
          gcongr
          have : (G.filter (fun u => μ u ≤ (1 / 2 : ℝ) ^ J)).card ≤ 2 ^ (k + 2) :=
            (card_le_card ((filter_subset _ _).trans (filter_subset _ _))).trans hUcard
          exact_mod_cast this
      _ = 1 / 8 := by
          rw [hJ, show k + 5 = (k + 2) + 3 by ring, pow_add (1 / 2 : ℝ) (k + 2) 3, ← mul_assoc, ← mul_pow]
          norm_num
  have hcover : G.filter (fun u => ¬ μ u ≤ (1 / 2 : ℝ) ^ J) ⊆ (range J).biUnion A := by
    intro u hu
    have hu' := mem_filter.mp hu
    have hμ1u : μ u ≤ 1 := by
      rw [← hμ1]
      exact single_le_sum (f := μ) hμ0 (mem_filter.mp hu'.1).1
    obtain ⟨j, hjJ, h1, h2⟩ := exists_mass_class hμ1u (not_le.mp hu'.2)
    exact mem_biUnion.mpr ⟨j, mem_range.mpr hjJ, mem_filter.mpr ⟨hu'.1, h1, h2⟩⟩
  have hclasses : (3 : ℝ) / 8 ≤ ∑ j ∈ range J, ∑ u ∈ A j, μ u := by
    have hsplit := sum_filter_add_sum_filter_not G (fun u => μ u ≤ (1 / 2 : ℝ) ^ J) μ
    have hdisj : (range J : Set ℕ).PairwiseDisjoint A := by
      intro i _ j _ hij
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hi hj
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · have : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ (i + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith [hi'.1, hj'.2]
      · have : (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ (j + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith [hi'.2, hj'.1]
    rw [← sum_biUnion hdisj]
    have hGsub : ∀ u ∈ G, 0 ≤ μ u := fun u hu => hμ0 u (mem_filter.mp hu).1
    have : ∑ u ∈ G.filter (fun u => ¬ μ u ≤ (1 / 2 : ℝ) ^ J), μ u ≤ ∑ u ∈ (range J).biUnion A, μ u :=
      sum_le_sum_of_subset_of_nonneg hcover fun u hu _ => by
        obtain ⟨j, -, hj⟩ := mem_biUnion.mp hu
        exact hGsub u (mem_filter.mp hj).1
    linarith
  obtain ⟨j, hjJ, hjmass⟩ : ∃ j ∈ range J, (3 : ℝ) / (8 * J) ≤ ∑ u ∈ A j, μ u := by
    by_contra h; push Not at h
    have := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) h
    rw [sum_const, card_range, nsmul_eq_mul] at this
    have e : (J : ℝ) * (3 / (8 * J)) = 3 / 8 := by field_simp
    linarith
  set S := A j with hS
  have hSU : S ⊆ U := (filter_subset _ _).trans (filter_subset _ _)
  have hSpos : ∀ u ∈ S, 0 < μ u := fun u hu =>
    lt_trans (by positivity) (mem_filter.mp hu).2.1
  have hSmass_le : ∑ u ∈ S, μ u ≤ S.card * (1 / 2 : ℝ) ^ j := by
    calc ∑ u ∈ S, μ u ≤ ∑ _u ∈ S, (1 / 2 : ℝ) ^ j := sum_le_sum fun u hu => (mem_filter.mp hu).2.2
      _ = S.card * (1 / 2 : ℝ) ^ j := by rw [sum_const, nsmul_eq_mul]
  have hSne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty] at hjmass
      have : (0 : ℝ) < 3 / (8 * J) := by positivity
      linarith
    · exact h
  have hScard : (2 : ℝ) ^ (j + 1) ≤ (16 * J / 3) * S.card := by
    have h2j : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
    have : 3 / (8 * J) ≤ S.card * (1 / 2 : ℝ) ^ j := hjmass.trans hSmass_le
    have h2 : (0 : ℝ) < 2 ^ j := by positivity
    have e1 : ((3 : ℝ) / (8 * J)) * 2 ^ j ≤ (S.card : ℝ) := by
      calc (3 / (8 * J)) * 2 ^ j ≤ S.card * (1 / 2 : ℝ) ^ j * 2 ^ j := mul_le_mul_of_nonneg_right this h2.le
        _ = S.card := by rw [mul_assoc, mul_comm ((1 / 2 : ℝ) ^ j), h2j, mul_one]
    rw [pow_succ]
    have e2 : (3 / (8 * (J : ℝ))) * 2 ^ j * (16 * J / 3) = 2 ^ j * 2 := by field_simp; ring
    nlinarith
  have hC0 : 0 ≤ 22 * K * ((k : ℝ) + 5) :=
    mul_nonneg (mul_nonneg (by norm_num) hK.le) (by positivity)
  refine ⟨S, hSU, hSpos, hSne.image _, hs0, by exact_mod_cast hC0, fun m hm Q => ?_⟩
  have hinj : Function.Injective fun u : ℤ => (u, (0 : ℤ)) := fun a b h => (Prod.ext_iff.mp h).1
  set D := dyadicDescendants m k (S.image fun u => (u, (0 : ℤ))) Q with hD
  rw [card_image_of_injective _ hinj]
  rcases D.eq_empty_or_nonempty with hDe | ⟨p0, hp0⟩
  · rw [hDe, card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (by exact_mod_cast hC0)
      (Real.rpow_nonneg (FrostmanDyadic.side_pos m).le s)) (by positivity)
  -- the cell as a subset of `S`
  set Sc := S.filter fun u => osAnc m k (u, 0) = Q with hSc
  have hDcard : D.card = Sc.card := by
    rw [hD, dyadicDescendants, filter_image, card_image_of_injective _ hinj]
  have hp0' : p0 ∈ D := hp0
  rw [hD, dyadicDescendants, mem_filter] at hp0'
  obtain ⟨u0, hu0S, rfl⟩ := mem_image.mp hp0'.1
  have hu0G : u0 ∈ G := (mem_filter.mp hu0S).1
  -- every element of the cell is within `2^{k-m}` of `u0`
  have hD0 : (0 : ℤ) < 2 ^ (k - m) := by positivity
  have hclose : ∀ u ∈ Sc, |u0 - u| ≤ ((2 ^ (k - m) : ℕ) : ℤ) := by
    intro u hu
    have hu' := (mem_filter.mp hu).2
    have e1 := hp0'.2
    simp only [osAnc, os_dyadicAncestor_eq] at hu' e1
    have h1 := (Prod.ext_iff.mp hu').1
    have h2 := (Prod.ext_iff.mp e1).1
    simp only at h1 h2
    obtain ⟨a1, a2⟩ := int_ediv_bounds hD0 u
    obtain ⟨b1, b2⟩ := int_ediv_bounds hD0 u0
    rw [h1] at a1 a2; rw [h2] at b1 b2
    push_cast
    rw [abs_le]; constructor <;> nlinarith
  have hmassc : ∑ u ∈ Sc, μ u ≤ ((2 ^ (k - m) : ℕ) + 1 : ℝ) ^ s * (2 * K * σ) := by
    refine le_trans ?_ (by exact_mod_cast hfrost u0 hu0G (2 ^ (k - m)))
    refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u hu _ => hμ0 u (mem_filter.mp hu).1
    exact mem_filter.mpr ⟨hSU (mem_filter.mp hu).1, hclose u hu⟩
  have hcount : (Sc.card : ℝ) * (1 / 2 : ℝ) ^ (j + 1) ≤ ∑ u ∈ Sc, μ u := by
    calc (Sc.card : ℝ) * (1 / 2 : ℝ) ^ (j + 1) = ∑ _u ∈ Sc, (1 / 2 : ℝ) ^ (j + 1) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ Sc, μ u := sum_le_sum fun u hu => (mem_filter.mp (mem_filter.mp hu).1).2.1.le
  have hwin := side_rpow_window hm hs0 hs1
  push_cast at hmassc
  rw [hDcard]
  have h2j : (2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (j + 1) = 1 := by rw [← mul_pow]; norm_num
  have hSc : (Sc.card : ℝ) ≤ 2 ^ (j + 1) * (((2 : ℝ) ^ (k - m) + 1) ^ s * (2 * K * σ)) := by
    have := hcount.trans hmassc
    calc (Sc.card : ℝ) = (Sc.card : ℝ) * (1 / 2 : ℝ) ^ (j + 1) * 2 ^ (j + 1) := by
          rw [mul_assoc, mul_comm ((1 / 2 : ℝ) ^ (j + 1)), h2j, mul_one]
      _ ≤ (((2 : ℝ) ^ (k - m) + 1) ^ s * (2 * K * σ)) * 2 ^ (j + 1) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  have hwin' : ((2 : ℝ) ^ (k - m) + 1) ^ s * σ ≤ 2 * FrostmanDyadic.side m ^ s := hwin
  have hsm : 0 ≤ FrostmanDyadic.side m ^ s := Real.rpow_nonneg (FrostmanDyadic.side_pos m).le s
  calc (Sc.card : ℝ) ≤ 2 ^ (j + 1) * (((2 : ℝ) ^ (k - m) + 1) ^ s * (2 * K * σ)) := hSc
    _ = 2 ^ (j + 1) * (2 * K) * (((2 : ℝ) ^ (k - m) + 1) ^ s * σ) := by ring
    _ ≤ (16 * J / 3 * S.card) * (2 * K) * (2 * FrostmanDyadic.side m ^ s) := by
        gcongr
    _ = (64 / 3) * K * J * FrostmanDyadic.side m ^ s * S.card := by ring
    _ ≤ 22 * K * (k + 5) * FrostmanDyadic.side m ^ s * S.card := by
        rw [hJ]; push_cast
        have : 0 ≤ K * ((k : ℝ) + 5) * FrostmanDyadic.side m ^ s * S.card :=
          mul_nonneg (mul_nonneg (mul_nonneg hK.le (by positivity)) hsm) (by positivity)
        nlinarith

end

end Kolmogorov.PointToSet
