/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSBranchIntervals
import EffectiveDimension.Geometry.OSProp81Counterexample
import EffectiveDimension.Geometry.OSThm91BlockEstimates

/-!
# Orponen–Shmerkin, Proposition 8.1 with decoupled tolerances

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Proposition 8.1 (text l. 1840).

The printed proposition uses the same `ε` in the hypothesis (`P` is a `(δ, t, δ^{-ε})`-set) and in
the conclusion (the block conditions (i)–(iii)); this is false (`os_prop81_as_printed_false`). Here
the output tolerance `η` is given first and the hypothesis tolerance `ε ≤ η / 4` is chosen
afterwards: for a `Δ^m`-uniform set `P` that is a `(δ, t, δ^{-ε})`-set, `δ = 2^{-ℓ m}`, the
conclusions (i)–(iv) hold with `η` in place of `ε`.

The proof follows the paper: the branching function `f` of `P` satisfies `f i ≥ t i - ε m`; the real
Lemma 8.5 applied to its piecewise linear interpolation gives non-overlapping intervals
(`os_branch_intervals`), which are completed to a block decomposition (`os_blocks_of_intervals`);
Lemma 8.3 (`os_between_of_logf`, `os_regBetween_of_logf`) turns the branching conditions into the
set conditions `OSBetween`, `OSRegBetween`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

theorem OSBetween.mono_const {a b N : ℕ} {s C C' : ℝ} {P : Finset (ℤ × ℤ)}
    (h : OSBetween a b N s C P) (hCC : C ≤ C') : OSBetween a b N s C' P := by
  intro Q hQ l hl1 hl2 R
  refine (h Q hQ l hl1 hl2 R).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg (FrostmanDyadic.side_pos _).le _))
    (Nat.cast_nonneg _)

theorem OSRegBetween.mono_const {a b N : ℕ} {t C C' : ℝ} {P : Finset (ℤ × ℤ)}
    (h : OSRegBetween a b N t C P) (hCC : C ≤ C') : OSRegBetween a b N t C' P :=
  ⟨h.1.mono_const hCC, fun Q hQ => (h.2 Q hQ).trans
    (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg (FrostmanDyadic.side_pos _).le _))⟩

/-- **Orponen–Shmerkin, Proposition 8.1, decoupled tolerances.** Given the output tolerance `η`,
there are `ε ≤ η / 4`, `τ ≤ η` and `m₀` such that for every block length `ℓ` and `m ≥ m₀` every
`Δ^m`-uniform `(δ, t, δ^{-ε})`-set has a decomposition `0 = e 0 < … < e n = m` with structured
blocks `S` (length `≥ τ m`, `σ_j`-set between the scales, regular if `σ_j > s`), bad blocks of total
length `≤ η m`, weighted length `≥ (t - η) m`, and no two consecutive bad blocks. -/
theorem os_prop81_decoupled {s t : ℝ} (hs : 0 < s) (hs1 : s < 1) (hst : s < t) (ht : t ≤ 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ η / 4 ∧ ∃ τ : ℝ, 0 < τ ∧ τ ≤ η ∧ ∃ m₀ : ℕ, ∀ ℓ : ℕ, 0 < ℓ →
      ∀ m ≥ m₀, ∀ (P : Finset (ℤ × ℤ)) (Nf : ℕ → ℕ),
        (∀ p ∈ P, OSUnitCell (ℓ * m) p) →
        OSUniformOn (ℓ * ·) Nf 0 m (ℓ * m) P →
        IsDyadicNonconcentrated (ℓ * m) t (2 ^ ((ℓ : ℝ) * ε * m)) P →
        OSProp81Partition ℓ m s t η τ P := by
  obtain ⟨εi, hεi, τi, hτi, mi, hint⟩ :=
    os_branch_intervals hs hs1 hst ht (θ := η / 2) (β := η / 8) (by positivity) (by positivity)
  refine ⟨min εi (η / 4), lt_min hεi (by positivity), min_le_right _ _, min τi η,
    lt_min hτi hη, min_le_right _ _, max mi ⌈4 / (η * τi)⌉₊, ?_⟩
  intro ℓ hℓ m hm P Nf hcell hU hnc
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hmi : mi ≤ m := le_of_max_le_left hm
  have hmc : ⌈4 / (η * τi)⌉₊ ≤ m := le_of_max_le_right hm
  have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hτm : 4 / η ≤ τi * m := by
    have h1 : 4 / (η * τi) ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hmc)
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ hη]
    linarith
  have hne : P.Nonempty := hnc.1
  have hinc : ∀ i < m, 0 ≤ osLogf ℓ Nf (i + 1) - osLogf ℓ Nf i ∧
      osLogf ℓ Nf (i + 1) - osLogf ℓ Nf i ≤ 2 := fun i hi => osLogf_inc hℓ hne hU hi
  have hlow : ∀ i ≤ m, t * i - min εi (η / 4) * m ≤ osLogf ℓ Nf i := by
    intro i hi
    have h := os_logf_lower hℓ hne hcell hU hnc hi
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at h
    have hℓne : (ℓ : ℝ) ≠ 0 := hℓR.ne'
    have e : (ℓ : ℝ) * min εi (η / 4) * m / ℓ = min εi (η / 4) * m := by
      field_simp
    linarith
  have hlowi : ∀ i ≤ m, t * i - εi * m ≤ osLogf ℓ Nf i := by
    intro i hi
    have := hlow i hi
    have h2 : min εi (η / 4) * m ≤ εi * m :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hmR
    linarith
  obtain ⟨W, σf, hW, hdisj, hcover⟩ :=
    hint m hmi (osLogf ℓ Nf) (osLogf_zero ℓ Nf) hinc hlowi
  obtain ⟨n, e, S, σ, he0, hen, hstep, hSsub, hσ, hSgood, hnotS, hgain, hcons⟩ :=
    os_blocks_of_intervals (f := osLogf ℓ Nf) (m := m) (s := s) (θ := η / 2) (L := τi * m)
      (B := η / 8 * m) (by linarith) (fun i hi => (hinc i hi).2) W σf hW hdisj hcover
  have hem : ∀ j, j ≤ n → e j ≤ m := fun j hj => hen ▸ os_seq_mono hstep j n hj le_rfl
  have hsumAll : ∑ j ∈ range n, ((e (j + 1) : ℝ) - e j) = m := by
    rw [sum_range_sub (fun i => (e i : ℝ)) n, hen, he0]
    push_cast
    ring
  have hlenS : ∑ j ∈ S, ((e (j + 1) : ℝ) - e j) ≤ m := by
    rw [← hsumAll]
    refine sum_le_sum_of_subset_of_nonneg hSsub fun j hj _ => ?_
    have := hstep j (mem_range.mp hj)
    have h' : (e j : ℝ) ≤ e (j + 1) := by exact_mod_cast this.le
    linarith
  refine ⟨n, e, S, σ, he0, hen, hstep, hSsub, hσ, ?_, ?_, ?_, ?_, hcons⟩
  · intro j hj
    have := (hSgood j hj).1
    have h2 : min τi η * m ≤ τi * m := mul_le_mul_of_nonneg_right (min_le_left _ _) hmR
    linarith
  · have : 0 ≤ η * m := by positivity
    linarith
  · intro j hj
    obtain ⟨hL, hG⟩ := hSgood j hj
    have hjn := mem_range.mp (hSsub hj)
    have hle := (hstep j hjn).le
    have hjm := hem (j + 1) (by omega)
    obtain ⟨hsσ, hσ2, hlowj, -, hreg⟩ := hG
    have h4 : 4 ≤ η * ((e (j + 1) : ℝ) - e j) := by
      have := (div_le_iff₀ hη).1 (hτm.trans hL)
      linarith
    have hσ0 : 0 ≤ σ j := by linarith
    have hσle : σ j ≤ η / 2 * ((e (j + 1) : ℝ) - e j) := by linarith
    have hexp : (ℓ : ℝ) * (σ j + η / 2 * ((e (j + 1) : ℝ) - e j)) ≤
        (ℓ : ℝ) * η * ((e (j + 1) : ℝ) - e j) := by
      calc (ℓ : ℝ) * (σ j + η / 2 * ((e (j + 1) : ℝ) - e j))
          ≤ (ℓ : ℝ) * (η / 2 * ((e (j + 1) : ℝ) - e j) + η / 2 * ((e (j + 1) : ℝ) - e j)) :=
            mul_le_mul_of_nonneg_left (by linarith) hℓR.le
        _ = (ℓ : ℝ) * η * ((e (j + 1) : ℝ) - e j) := by ring
    have hconst : (2 : ℝ) ^ ((ℓ : ℝ) * (σ j + η / 2 * ((e (j + 1) : ℝ) - e j))) ≤
        (2 : ℝ) ^ ((ℓ : ℝ) * η * ((e (j + 1) : ℝ) - e j)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hexp
    refine ⟨?_, fun hsj => ?_⟩
    · exact (os_between_of_logf hℓ hne hU hle hjm hσ0 hlowj).mono_const hconst
    · have hlin := hreg hsj
      exact (os_regBetween_of_logf hℓ hne hU hle hjm hσ0 hlin).mono_const hconst
  · have hf0 : osLogf ℓ Nf 0 = 0 := osLogf_zero ℓ Nf
    have hfm := hlow m le_rfl
    have hsum1 : ∑ j ∈ S, (σ j + η / 2) * ((e (j + 1) : ℝ) - e j) =
        ∑ j ∈ S, σ j * ((e (j + 1) : ℝ) - e j) +
          η / 2 * ∑ j ∈ S, ((e (j + 1) : ℝ) - e j) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    have h2 : η / 2 * ∑ j ∈ S, ((e (j + 1) : ℝ) - e j) ≤ η / 2 * m :=
      mul_le_mul_of_nonneg_left hlenS (by positivity)
    have h3 : min εi (η / 4) * m ≤ η / 4 * m :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hmR
    linarith [hfm, hgain, hsum1, h2, h3, hf0]

/-- The statement of Proposition 8.1 with the output tolerance `η` chosen first and the
hypothesis tolerance `ε ≤ η` afterwards; compare `OSProp81Statement`, where one `ε` serves both. -/
def OSProp81DecoupledStatement : Prop :=
  ∀ s t : ℝ, 0 < s → s < 1 → s < t → t ≤ 2 → ∀ η : ℝ, 0 < η →
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧ ∃ τ : ℝ, 0 < τ ∧ τ ≤ η ∧ ∀ ℓ : ℕ, 0 < ℓ →
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (P : Finset (ℤ × ℤ)) (Nf : ℕ → ℕ),
        (∀ p ∈ P, OSUnitCell (ℓ * m) p) →
        OSUniformOn (ℓ * ·) Nf 0 m (ℓ * m) P →
        IsDyadicNonconcentrated (ℓ * m) t (2 ^ ((ℓ : ℝ) * ε * m)) P →
        OSProp81Partition ℓ m s t η τ P

/-- Orponen–Shmerkin, Proposition 8.1 with decoupled tolerances, in the shape of
`OSProp81Statement`. -/
theorem os_prop81_decoupled_statement : OSProp81DecoupledStatement := by
  intro s t hs hs1 hst ht η hη
  obtain ⟨ε, hε, hεη, τ, hτ, hτη, m₀, h⟩ := os_prop81_decoupled hs hs1 hst ht hη
  exact ⟨ε, hε, by linarith, τ, hτ, hτη, fun ℓ hℓ => ⟨m₀, h ℓ hℓ⟩⟩

/-- The grids of the counterexample to the printed Proposition 8.1 (`η = 2/25`, `t = 8/25`,
`m = 100 k`) are not `(8/25, 2^{ε m})`-nonconcentrated for any `ε ≤ 1/50`, in particular for the
hypothesis tolerance `ε ≤ η / 4` of `os_prop81_decoupled`: they satisfy the printed hypothesis only
at tolerance `2/25`. -/
theorem os_prop81_grid_not_nonconcentrated {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : ε ≤ 1 / 50) :
    ¬ IsDyadicNonconcentrated (1 * (100 * k)) (8 / 25)
      (2 ^ (((1 : ℕ) : ℝ) * ε * ((100 * k : ℕ) : ℝ)))
      (osBranchGrid (13 * k) (100 * k - (24 * k + 13 * k))) := by
  intro hnc
  have hAD : 24 * k + 13 * k ≤ 100 * k := by omega
  have hne := hnc.1
  have hu := osBranchGrid_uniform (A := 24 * k) (D := 13 * k) (M := 100 * k) hAD
  have hu' : OSUniformOn (1 * ·) (fun i => if 24 * k ≤ i ∧ i < 24 * k + 13 * k then 4 else 1)
      0 (100 * k) (1 * (100 * k)) (osBranchGrid (13 * k) (100 * k - (24 * k + 13 * k))) := by
    have hfun : (fun x : ℕ => 1 * x) = id := by
      funext x
      simp
    rw [hfun, one_mul]
    exact hu
  have hc : ∀ p ∈ osBranchGrid (13 * k) (100 * k - (24 * k + 13 * k)),
      OSUnitCell (1 * (100 * k)) p := by
    simpa only [one_mul] using osBranchGrid_unit hAD
  have h := os_logf_lower (ℓ := 1) (n := 100 * k) one_pos hne hc hu' hnc (i := 24 * k)
    (by omega)
  rw [Real.logb_rpow (by norm_num) (by norm_num), osBranchGrid_logf] at h
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [Nat.sub_self, zero_min, Nat.cast_zero, mul_zero, Nat.cast_one, div_one, one_mul,
    Nat.cast_mul, Nat.cast_ofNat] at h
  nlinarith [mul_le_mul_of_nonneg_right hε hkR.le]

end

end Kolmogorov.PointToSet
