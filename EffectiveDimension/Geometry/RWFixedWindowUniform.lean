/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSBranchDict
import EffectiveDimension.Geometry.OSIncidenceCount

namespace Kolmogorov.PointToSet
noncomputable section
open Finset
open scoped BigOperators

/-- The unnormalized sampled ancestor-count analogue of the branching
function in Orponen–Shmerkin, arXiv:2106.03338v3, §8, equation (8.1),
and Ren–Wang, arXiv:2308.08819, Definition 6.3. On a nonempty family
`U` of level-`N` dyadic cells and a sampled level `k i ≤ N`, it is the
base-two logarithm of the number of occupied level-`k i` ancestors.
Unlike the papers' equal-gap profiles, this definition allows varying
gaps and does not divide by the common gap (the base-two form of
`log (1/Δ)` in Orponen–Shmerkin). The formula is total even outside
the geometric domain: Lean's `Real.logb 2 0` is zero, and the ancestor
depth `N - k i` uses truncated natural subtraction. -/
def fwBranchLog (N : ℕ) (U : Finset DyadicCellAddress)
    (k : ℕ → ℕ) (i : ℕ) : ℝ :=
  Real.logb 2 (((U.image (osAnc (k i) N)).card : ℕ) : ℝ)

private theorem exists_uniformization_gap (gamma : ℝ) (hg : 0 < gamma) :
    ∃ T : ℕ, 0 < T ∧
      4 * (T : ℝ) + 2 ≤ (2 : ℝ) ^ (gamma / 2 * (T : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨L, hL⟩ :=
    exists_nat_gt (max (1 : ℝ) (12 / (gamma * Real.log 2)))
  have hL1 : (1 : ℝ) ≤ L :=
    (le_max_left _ _).trans hL.le
  have hLp : (0 : ℝ) < L := by linarith only [hL1]
  have hLn : 0 < L := by exact_mod_cast hLp
  have hLlarge : 12 / (gamma * Real.log 2) ≤ (L : ℝ) :=
    (le_max_right _ _).trans hL.le
  have hLmul : 12 ≤ (L : ℝ) * (gamma * Real.log 2) :=
    (div_le_iff₀ (mul_pos hg hlog2)).mp hLlarge
  have hLcoef : 6 * (L : ℝ) ≤
      gamma / 2 * (L : ℝ)^2 * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right hLmul hLp.le
    nlinarith only [h]
  have hLsq : 1 ≤ (L : ℝ)^2 := by
    nlinarith only [hL1, sq_nonneg ((L : ℝ) - 1)]
  have hlog : Real.logb 2 (4 * (L : ℝ)^2 + 2) ≤
      gamma / 2 * (L : ℝ)^2 := by
    calc
      Real.logb 2 (4 * (L : ℝ)^2 + 2) ≤
          Real.logb 2 ((3 * (L : ℝ))^2) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity)
          (by nlinarith only [hLsq])
      _ = 2 * Real.logb 2 (3 * (L : ℝ)) := by
        norm_num [Real.logb_pow]
      _ ≤ gamma / 2 * (L : ℝ)^2 := by
        rw [Real.logb, ← mul_div_assoc]
        apply (div_le_iff₀ hlog2).2
        have h := Real.log_le_sub_one_of_pos
          (show 0 < 3 * (L : ℝ) by positivity)
        nlinarith only [h, hLcoef]
  have hpow : 4 * (L : ℝ)^2 + 2 ≤
      (2 : ℝ) ^ (gamma / 2 * (L : ℝ)^2) := by
    calc
      4 * (L : ℝ)^2 + 2 =
          (2 : ℝ) ^ Real.logb 2 (4 * (L : ℝ)^2 + 2) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (gamma / 2 * (L : ℝ)^2) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hlog
  exact ⟨L^2, pow_pos hLn _, by simpa only [Nat.cast_pow] using hpow⟩

private theorem truncated_level_mesh {T N : ℕ} (hT : 0 < T)
    (hTN : T ≤ N) :
    ∃ m : ℕ, ∃ k : ℕ → ℕ,
      0 < m ∧ Monotone k ∧ k 0 = 0 ∧ k m = N ∧
      (∀ i < m, k i < k (i+1) ∧ k (i+1) - k i ≤ T) ∧
      m * T ≤ 2 * N := by
  have hN : 0 < N := hT.trans_le hTN
  let m : ℕ := (N - 1) / T + 1
  let k : ℕ → ℕ := fun i => min (i * T) N
  have hmp : 0 < m := Nat.zero_lt_succ ((N - 1) / T)
  have hmprod : m * T = ((N - 1) / T) * T + T := by
    simp only [m, Nat.add_mul, one_mul]
  have hd : ((N - 1) / T) * T ≤ N - 1 :=
    Nat.div_mul_le_self _ _
  have hd' : N - 1 < ((N - 1) / T) * T + T :=
    Nat.lt_div_mul_add (a := N - 1) hT
  have hcover : N ≤ m * T := by rw [hmprod]; omega
  have hbudget : m * T ≤ 2 * N := by rw [hmprod]; omega
  have hk : Monotone k := fun _ _ h =>
    min_le_min (Nat.mul_le_mul_right T h) le_rfl
  have hk0 : k 0 = 0 := by simp [k]
  have hkm : k m = N := min_eq_right hcover
  refine ⟨m, k, hmp, hk, hk0, hkm, ?_, hbudget⟩
  intro i hi
  have hiq : i ≤ (N - 1) / T := by dsimp [m] at hi; omega
  have hiMul : i * T ≤ ((N - 1) / T) * T :=
    Nat.mul_le_mul_right T hiq
  have hiN : i * T < N := by omega
  have hki : k i = i * T := min_eq_left hiN.le
  have hnext : (i + 1) * T = i * T + T := by
    rw [Nat.add_mul, one_mul]
  have hnextLe : k (i+1) ≤ (i+1)*T := min_le_left _ _
  constructor
  · rw [hki]
    change i * T < min ((i+1)*T) N
    exact lt_min (by rw [hnext]; omega) hiN
  · rw [hki]
    omega

private theorem uniformization_product_le {gamma : ℝ} (hg : 0 < gamma)
    {T N m : ℕ} (hT : 4 * (T : ℝ) + 2 ≤
      (2 : ℝ) ^ (gamma / 2 * (T : ℝ)))
    {k : ℕ → ℕ} (hgap : ∀ i < m, k (i+1) - k i ≤ T)
    (hm : m * T ≤ 2 * N) :
    (∏ i ∈ range m, (4 * ((k (i+1) - k i : ℕ) : ℝ) + 2)) ≤
      (2 : ℝ) ^ (gamma * (N : ℝ)) := by
  have hmR : (m : ℝ) * T ≤ 2 * (N : ℝ) := by exact_mod_cast hm
  have hExp : gamma / 2 * (T : ℝ) * (m : ℝ) ≤ gamma * (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hmR (show 0 ≤ gamma / 2 by positivity)
    nlinarith only [h]
  calc
    (∏ i ∈ range m, (4 * ((k (i+1) - k i : ℕ) : ℝ) + 2))
        ≤ ∏ _i ∈ range m, (4 * (T : ℝ) + 2) := by
          apply prod_le_prod₀ (fun i _ => by positivity)
          intro i hi
          have h : ((k (i+1) - k i : ℕ) : ℝ) ≤ T := by
            exact_mod_cast hgap i (mem_range.mp hi)
          linarith only [h]
    _ = (4 * (T : ℝ) + 2)^m := by rw [prod_const, card_range]
    _ ≤ ((2 : ℝ) ^ (gamma / 2 * (T : ℝ)))^m :=
      pow_le_pow_left₀ (by positivity) hT _
    _ = (2 : ℝ) ^ (gamma / 2 * (T : ℝ) * (m : ℝ)) :=
      (Real.rpow_mul_natCast (by norm_num) _ _).symm
    _ ≤ (2 : ℝ) ^ (gamma * (N : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hExp

private theorem occupied_ancestors_uniform {k Nf : ℕ → ℕ} {m N : ℕ}
    (hk : Monotone k) (hk0 : k 0 = 0) (hkm : k m = N)
    {U : Finset DyadicCellAddress}
    (hcell : ∀ p ∈ U, OSUnitCell N p) (hne : U.Nonempty)
    (hU : OSUniformOn k Nf 0 m N U) {i : ℕ} (hi : i ≤ m) :
    (U.image (osAnc (k i) N)).card = ∏ j ∈ range i, Nf j := by
  have hroot : ((0, 0) : DyadicCellAddress) ∈
      U.image (osAnc (k 0) N) := by
    obtain ⟨p, hp⟩ := hne
    rw [hk0]
    exact mem_image.mpr ⟨p, hp, osAnc_zero_of_unitCell (hcell p hp)⟩
  have hfilter :
      (U.filter fun p => osAnc (k 0) N p = ((0, 0) : DyadicCellAddress)) = U := by
    rw [hk0]
    exact filter_true_of_mem fun p hp => osAnc_zero_of_unitCell (hcell p hp)
  have h := card_osChildren_of_uniform hk hkm hU
    (Nat.zero_le i) hi hroot
  unfold osChildren at h
  rw [hfilter, ← range_eq_Ico] at h
  exact h

private theorem branching_log_increments {k Nf : ℕ → ℕ} {m N : ℕ}
    (hk : Monotone k) (hk0 : k 0 = 0) (hkm : k m = N)
    {U : Finset DyadicCellAddress}
    (hcell : ∀ p ∈ U, OSUnitCell N p) (hne : U.Nonempty)
    (hU : OSUniformOn k Nf 0 m N U) {i : ℕ} (hi : i < m) :
    0 ≤ fwBranchLog N U k (i+1) - fwBranchLog N U k i ∧
    fwBranchLog N U k (i+1) - fwBranchLog N U k i ≤
      2 * ((k (i+1) : ℝ) - k i) := by
  have hcard (j : ℕ) (hj : j ≤ m) :
      (U.image (osAnc (k j) N)).card = ∏ r ∈ range j, Nf r :=
    occupied_ancestors_uniform hk hk0 hkm hcell hne hU hj
  have hsucc : (U.image (osAnc (k (i+1)) N)).card =
      (U.image (osAnc (k i) N)).card * Nf i := by
    rw [hcard (i+1) (by omega), hcard i hi.le, prod_range_succ]
  have hApos : (0 : ℝ) < (U.image (osAnc (k i) N)).card := by
    exact_mod_cast (hne.image (osAnc (k i) N)).card_pos
  have hNf1 : (1 : ℝ) ≤ Nf i := by
    exact_mod_cast one_le_Nf_of_uniform hne hU hi
  have hdiff : fwBranchLog N U k (i+1) - fwBranchLog N U k i =
      Real.logb 2 (Nf i) := by
    unfold fwBranchLog
    rw [hsucc, Nat.cast_mul, Real.logb_mul hApos.ne'
      (by linarith only [hNf1])]
    ring
  have hNf4 := Nf_le_of_uniform hk hkm hne hU hi
  have h4 : (Nf i : ℝ) ≤ (2 : ℝ)^(2 * (k (i+1) - k i)) := by
    rw [pow_mul]
    norm_num
    exact_mod_cast hNf4
  rw [hdiff]
  refine ⟨Real.logb_nonneg one_lt_two hNf1, ?_⟩
  calc
    Real.logb 2 (Nf i) ≤
        Real.logb 2 ((2 : ℝ)^(2 * (k (i+1) - k i))) :=
      Real.logb_le_logb_of_le one_lt_two (by linarith only [hNf1]) h4
    _ = 2 * ((k (i+1) : ℝ) - k i) := by
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      push_cast [Nat.cast_sub (hk (Nat.le_succ i))]
      rfl

private theorem branching_log_lower {N : ℕ} {U : Finset DyadicCellAddress}
    {t CP D : ℝ} (hCP : 1 ≤ CP)
    (hU : IsDyadicNonconcentrated N t ((2 : ℝ)^D * CP) U)
    {k : ℕ → ℕ} {i : ℕ} (hi : k i ≤ N) :
    t * (k i : ℝ) - (Real.logb 2 CP + D) ≤ fwBranchLog N U k i := by
  let A := U.image (osAnc (k i) N)
  have hUpos : (0 : ℝ) < U.card := by exact_mod_cast hU.nonempty.card_pos
  have hApos : (0 : ℝ) < A.card := by
    exact_mod_cast (hU.nonempty.image (osAnc (k i) N)).card_pos
  have hCPpos : 0 < CP := lt_of_lt_of_le zero_lt_one hCP
  have hsumNat : U.card =
      ∑ Q ∈ A, (dyadicDescendants (k i) N U Q).card := by
    unfold dyadicDescendants
    exact card_eq_sum_card_fiberwise (f := osAnc (k i) N) (t := A)
      (fun p hp => mem_image_of_mem _ hp)
  have hsum : (U.card : ℝ) =
      ∑ Q ∈ A, ((dyadicDescendants (k i) N U Q).card : ℝ) := by
    exact_mod_cast hsumNat
  have hmass : (U.card : ℝ) ≤
      ((A.card : ℝ) * ((2 : ℝ)^D * CP *
        FrostmanDyadic.side (k i) ^ t)) * U.card := by
    calc
      (U.card : ℝ) =
          ∑ Q ∈ A, ((dyadicDescendants (k i) N U Q).card : ℝ) := hsum
      _ ≤ ∑ _Q ∈ A, ((2 : ℝ)^D * CP *
          FrostmanDyadic.side (k i) ^ t * (U.card : ℝ)) :=
        sum_le_sum fun Q _ => hU.descendant_le (k i) hi Q
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hcoef : (1 : ℝ) ≤ (A.card : ℝ) * ((2 : ℝ)^D * CP *
      FrostmanDyadic.side (k i) ^ t) := by
    apply (mul_le_mul_iff_right₀ hUpos).mp
    rw [mul_one, mul_comm (U.card : ℝ)]
    exact hmass
  rw [side_rpow_eq_two_rpow] at hcoef
  have hAPow : (2 : ℝ) ^ Real.logb 2 (A.card : ℝ) = (A.card : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) hApos
  have hCPow : (2 : ℝ) ^ Real.logb 2 CP = CP :=
    Real.rpow_logb (by norm_num) (by norm_num) hCPpos
  have hExp : (1 : ℝ) ≤ (2 : ℝ) ^
      (Real.logb 2 (A.card : ℝ) + ((D + Real.logb 2 CP) +
        -(t * (k i : ℝ)))) := by
    rw [Real.rpow_add (by norm_num : 0 < (2 : ℝ)),
      Real.rpow_add (by norm_num : 0 < (2 : ℝ)),
      Real.rpow_add (by norm_num : 0 < (2 : ℝ)), hAPow, hCPow]
    exact hcoef
  have hlog := Real.logb_le_logb_of_le one_lt_two
    (by norm_num : (0 : ℝ) < 1) hExp
  rw [Real.logb_one, Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  change t * (k i : ℝ) - (Real.logb 2 CP + D) ≤ Real.logb 2 (A.card : ℝ)
  linarith only [hlog]

/-- For each `gamma > 0`, a positive gap cap `T` and a positive threshold
`N0` can be chosen uniformly before `N`, `P`, `t`, and `CP`.
For every `N ≥ N0` and every nonempty unit-square level-`N` dyadic
`(2^(-N), t, CP)`-family `P` with normalized nonconcentration,
`0 ≤ t ≤ 2` and `1 ≤ CP`, there is a nonempty subset `U` that is
exactly uniform on a mesh `0 = k 0 < ... < k m = N` with positive
gaps at most `T`. The construction uses gaps of size `T` up to a
possibly shorter final gap, and retains at least `2^(-gamma*N) |P|`
cells. Its sampled ancestor-count logarithm starts at zero, has each
increment between zero and twice the corresponding gap, and satisfies
the minorant `t * k i - log₂ CP - gamma * N` for every `i ≤ m`.
This is an auxiliary variable-gap extension of the uniformization and
branching dictionary of Orponen–Shmerkin, arXiv:2106.03338v3,
Lemma 7.3, equation (8.1) and Lemma 8.3; compare Ren–Wang,
arXiv:2308.08819, Definition 6.3 and Proposition 6.7. It is a tool
towards the incidence and complexity arguments, not the full
Ren–Wang Theorem 4.1 or Csörnyei–Stull, arXiv:2508.18228v4,
Theorem 3.7 (cf. equation (14)). -/
theorem fw_uniform_branch_profile (gamma : ℝ) (hg : 0 < gamma) :
    ∃ T N0 : ℕ, 0 < T ∧ 0 < N0 ∧ ∀ N ≥ N0,
      ∀ (P : Finset DyadicCellAddress) (t CP : ℝ),
      0 ≤ t → t ≤ 2 → 1 ≤ CP →
      (∀ p ∈ P, OSUnitCell N p) →
      IsDyadicNonconcentrated N t CP P →
      ∃ m : ℕ, ∃ k Nf : ℕ → ℕ, ∃ U ⊆ P,
        0 < m ∧ Monotone k ∧ k 0 = 0 ∧ k m = N ∧
        (∀ i < m, k i < k (i+1) ∧ k (i+1) - k i ≤ T) ∧
        U.Nonempty ∧ OSUniformOn k Nf 0 m N U ∧
        (P.card : ℝ) ≤ (2 : ℝ) ^ (gamma * (N : ℝ)) * U.card ∧
        fwBranchLog N U k 0 = 0 ∧
        (∀ i < m,
          0 ≤ fwBranchLog N U k (i+1) - fwBranchLog N U k i ∧
          fwBranchLog N U k (i+1) - fwBranchLog N U k i ≤
            2 * ((k (i+1) : ℝ) - k i)) ∧
        (∀ i ≤ m, t * (k i : ℝ) -
          (Real.logb 2 CP + gamma * (N : ℝ)) ≤ fwBranchLog N U k i) := by
  obtain ⟨T, hT, hTloss⟩ := exists_uniformization_gap gamma hg
  refine ⟨T, T, hT, hT, ?_⟩
  intro N hN P t CP ht0 ht2 hCP hcell hP
  obtain ⟨m, k, hm, hk, hk0, hkm, hgap, hbudget⟩ :=
    truncated_level_mesh hT hN
  obtain ⟨U, hUP, hUne, Nf, hU, hmass⟩ :=
    os_uniform_subset hk hkm hP.nonempty
  have hUcell : ∀ p ∈ U, OSUnitCell N p := fun p hp => hcell p (hUP hp)
  have hprod := uniformization_product_le (k := k) (m := m) (N := N)
    hg hTloss (fun i hi => (hgap i hi).2) hbudget
  have hmass' : (P.card : ℝ) ≤ (2 : ℝ) ^ (gamma * (N : ℝ)) * U.card :=
    hmass.trans (mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _))
  have hUnc : IsDyadicNonconcentrated N t
      ((2 : ℝ)^(gamma * (N : ℝ)) * CP) U :=
    hP.of_subset hUP hUne hmass'
  have hzero : fwBranchLog N U k 0 = 0 := by
    unfold fwBranchLog
    rw [occupied_ancestors_uniform hk hk0 hkm hUcell hUne hU (Nat.zero_le m)]
    simp
  refine ⟨m, k, Nf, U, hUP, hm, hk, hk0, hkm, hgap,
    hUne, hU, hmass', hzero, ?_, ?_⟩
  · intro i hi
    exact branching_log_increments hk hk0 hkm hUcell hUne hU hi
  · intro i hi
    have hki : k i ≤ N := by
      rw [← hkm]
      exact hk hi
    have hlognonneg : 0 ≤ fwBranchLog N U k i := by
      unfold fwBranchLog
      apply Real.logb_nonneg one_lt_two
      have hnat : 1 ≤ (U.image (osAnc (k i) N)).card :=
        (hUne.image (osAnc (k i) N)).card_pos
      exact_mod_cast hnat
    have hDnonneg : 0 ≤ Real.logb 2 CP + gamma * (N : ℝ) :=
      add_nonneg (Real.logb_nonneg one_lt_two hCP)
        (mul_nonneg hg.le (Nat.cast_nonneg _))
    -- At rate zero, and whenever the defect exceeds the largest
    -- possible affine rate, nonnegativity alone proves the bound.
    rcases ht0.eq_or_lt with hz | -
    · rw [← hz, zero_mul]
      linarith only [hDnonneg, hlognonneg]
    by_cases hlarge : 2 * (k i : ℝ) ≤ Real.logb 2 CP + gamma * (N : ℝ)
    · have hrate := mul_le_mul_of_nonneg_right ht2 (Nat.cast_nonneg (k i))
      linarith only [hlarge, hrate, hlognonneg]
    · exact branching_log_lower (k := k) (i := i) hCP hUnc hki

end
end Kolmogorov.PointToSet
