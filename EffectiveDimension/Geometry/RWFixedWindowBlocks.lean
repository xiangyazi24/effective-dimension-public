/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RWFixedWindowHullGain
import EffectiveDimension.Geometry.RWFixedWindowUniform

/-!
# Uniform reference blocks from a lower branching profile

The variable-gap version of the branching dictionary of Orponen–Shmerkin,
arXiv:2106.03338v3, Lemma 8.3, converts the exact lower supporting
inequalities into between-scale nonconcentration. The grouped branching
counts are products of the original counts. Rounding an intermediate
level down to a sampled level costs at most the original gap cap times
the rate, not the width of the rate mesh.

This supplies the point reference family for Ren–Wang, Theorem 4.1
and Proposition 6.7, in the proof of Csörnyei–Stull, arXiv:2508.18228v4,
Theorem 3.7, equation (14).
-/

namespace Kolmogorov.PointToSet
noncomputable section
open Finset
open scoped BigOperators

-- The ancestor counts have a multiplicative relation on sampled levels.
-- In particular, this identity does not require a single occupied root.
private theorem fw_card_ancestors_mul
    {N m : ℕ} {U : Finset DyadicCellAddress}
    {k Nf : ℕ → ℕ} (hk : Monotone k) (hkn : k m = N)
    (hU : OSUniformOn k Nf 0 m N U)
    {a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) :
    (U.image (osAnc (k b) N)).card =
      (U.image (osAnc (k a) N)).card * (∏ r ∈ Ico a b, Nf r) := by
  classical
  have habk : k a ≤ k b := hk hab
  have hbN : k b ≤ N := hkn ▸ hk hbm
  let A := U.image (osAnc (k a) N)
  let F := U.image (osAnc (k b) N)
  have himage : F.image (osAnc (k a) (k b)) = A := by
    dsimp only [F, A]
    rw [image_image]
    exact image_congr fun p _ => osAnc_comp habk hbN p
  have hfibre (Q : DyadicCellAddress) :
      (F.filter fun c => osAnc (k a) (k b) c = Q) =
        osChildren (k a) (k b) N U Q := by
    ext c
    constructor
    · intro hc
      obtain ⟨hcF, hcQ⟩ := mem_filter.mp hc
      obtain ⟨p, hp, hpc⟩ := mem_image.mp hcF
      have hpQ : osAnc (k a) N p = Q := by
        rw [← osAnc_comp habk hbN p, hpc]
        exact hcQ
      exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, hpQ⟩, hpc⟩
    · intro hc
      obtain ⟨hcQ, p, hp, -, hpc⟩ := mem_osChildren habk hbN hc
      exact mem_filter.mpr ⟨mem_image.mpr ⟨p, hp, hpc⟩, hcQ⟩
  change F.card = A.card * (∏ r ∈ Ico a b, Nf r)
  have hsum := card_eq_sum_card_image (osAnc (k a) (k b)) F
  rw [himage] at hsum
  calc
    F.card = ∑ Q ∈ A, (F.filter fun c => osAnc (k a) (k b) c = Q).card :=
      hsum
    _ = ∑ _Q ∈ A, (∏ r ∈ Ico a b, Nf r) := by
      apply sum_congr rfl
      intro Q hQ
      rw [hfibre Q]
      exact card_osChildren_of_uniform hk hkn hU hab hbm hQ
    _ = _ := by simp

-- The absolute ancestor-count logarithm has the same differences as
-- the logarithm of the product of branching numbers over an interval.
private theorem fw_product_eq_branch_log
    {N m : ℕ} {U : Finset DyadicCellAddress}
    (hne : U.Nonempty) {k Nf : ℕ → ℕ}
    (hk : Monotone k) (hkn : k m = N)
    (hU : OSUniformOn k Nf 0 m N U)
    {a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) :
    ((∏ r ∈ Ico a b, Nf r : ℕ) : ℝ) =
      (2 : ℝ) ^ (fwBranchLog N U k b - fwBranchLog N U k a) := by
  have hcount := fw_card_ancestors_mul (a := a) (b := b) hk hkn hU hab hbm
  have hapos : (0 : ℝ) < (U.image (osAnc (k a) N)).card := by
    exact_mod_cast (hne.image (osAnc (k a) N)).card_pos
  have hbpos : 0 < (U.image (osAnc (k b) N)).card :=
    (hne.image (osAnc (k b) N)).card_pos
  have hprodpos : 0 < ∏ r ∈ Ico a b, Nf r := by
    by_contra hn
    have hz : (∏ r ∈ Ico a b, Nf r) = 0 := by omega
    have hzero : (U.image (osAnc (k b) N)).card = 0 := by
      rw [hcount, hz, mul_zero]
    exact (Nat.ne_of_gt hbpos) hzero
  have hprodR : (0 : ℝ) < ((∏ r ∈ Ico a b, Nf r : ℕ) : ℝ) := by
    exact_mod_cast hprodpos
  have hdiff : fwBranchLog N U k b - fwBranchLog N U k a =
      Real.logb 2 ((∏ r ∈ Ico a b, Nf r : ℕ) : ℝ) := by
    unfold fwBranchLog
    rw [hcount, Nat.cast_mul, Real.logb_mul hapos.ne' hprodR.ne']
    ring
  rw [hdiff, Real.rpow_logb (by norm_num) (by norm_num) hprodR]

-- Select the last sampled index at or below a given level, up to b.
-- The starting index r permits the same argument on a sampled tail.
private theorem fw_sample_floor (k : ℕ → ℕ)
    {m T r b l : ℕ}
    (hk : Monotone k)
    (hstep : ∀ i < m, k i < k (i+1) ∧ k (i+1)-k i ≤ T)
    (hrb : r ≤ b) (hbm : b ≤ m)
    (hrl : k r ≤ l) (hlb : l ≤ k b) :
    ∃ x : ℕ, r ≤ x ∧ x ≤ b ∧ k x ≤ l ∧ l-k x ≤ T ∧
      (∀ j, r ≤ j → j ≤ b → k j ≤ l → j ≤ x) := by
  classical
  by_cases hlast : k b ≤ l
  · exact ⟨b, hrb, le_rfl, hlast, by omega, fun _ _ hj _ => hj⟩
  · have hbgt : l < k b := lt_of_not_ge hlast
    have hex : ∃ j, r ≤ j ∧ l < k j := ⟨b, hrb, hbgt⟩
    let y : ℕ := Nat.find hex
    have hyb : y ≤ b := Nat.find_min' hex ⟨hrb, hbgt⟩
    have hyspec : r ≤ y ∧ l < k y := Nat.find_spec hex
    have hry : r < y := by
      by_contra hn
      have heq : y = r := by omega
      have hgt := hyspec.2
      rw [heq] at hgt
      omega
    let x : ℕ := y-1
    have hxy : x+1 = y := by dsimp only [x]; omega
    have hrx : r ≤ x := by omega
    have hxb : x ≤ b := by omega
    have hxylt : x < y := by omega
    have hxl : k x ≤ l := by
      by_contra hn
      exact (Nat.find_min hex hxylt) ⟨hrx, lt_of_not_ge hn⟩
    have hxgap := (hstep x (show x < m by omega)).2
    rw [hxy] at hxgap
    have hgap : l-k x ≤ T := by omega
    refine ⟨x, hrx, hxb, hxl, hgap, ?_⟩
    intro j _ _ hjl
    by_contra hn
    have hyj : y ≤ j := by omega
    have hkyj := hk hyj
    exact (not_lt_of_ge hjl) (hyspec.2.trans_le hkyj)

-- Interpolation costs at most the rate times one sampled gap.
private theorem fw_between_exponent
    {N T : ℕ} {U : Finset DyadicCellAddress}
    (k : ℕ → ℕ) {a b x l : ℕ} {v : ℝ}
    (hal : k a ≤ l) (hxl : k x ≤ l) (hgap : l-k x ≤ T)
    (hv : 0 ≤ v) (hvtop : v ≤ 2)
    (hsupp : fwBranchLog N U k a + v*((k x : ℝ)-k a) ≤
      fwBranchLog N U k x) :
    fwBranchLog N U k b-fwBranchLog N U k x ≤
      ((2*T : ℕ) : ℝ) + -(v*((l-k a : ℕ) : ℝ)) +
        (fwBranchLog N U k b-fwBranchLog N U k a) := by
  have hgapR : (l : ℝ)-(k x : ℝ) ≤ (T : ℝ) := by
    have h : ((l-k x : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hgap
    rw [Nat.cast_sub hxl] at h
    exact h
  have hmul : v*((l : ℝ)-(k x : ℝ)) ≤ 2*(T : ℝ) :=
    (mul_le_mul_of_nonneg_left hgapR hv).trans
      (mul_le_mul_of_nonneg_right hvtop (Nat.cast_nonneg T))
  have htwo : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  rw [Nat.cast_sub hal, Nat.cast_mul, htwo]
  nlinarith only [hsupp, hmul]

/-- A reference family exactly uniform at sampled levels of gap at most
T is exactly uniform on the grouped contact levels. If each grouped
block has a lower supporting rate in [0,2] at all its sampled levels,
then it satisfies the between-scale nonconcentration inequality with
constant 2^(2T), at every intermediate integer level. This is the
variable-gap branching dictionary of Orponen–Shmerkin, Lemma 8.3
and Definition 7.1, used for Ren–Wang, Proposition 6.7 and
Csörnyei–Stull, Theorem 3.7, equation (14). -/
theorem fw_uniform_between_blocks
    {N T m B : ℕ} {U : Finset DyadicCellAddress}
    (hne : U.Nonempty) (k Nf e : ℕ → ℕ) (v : ℕ → ℝ)
    (hk : Monotone k) (hk0 : k 0 = 0) (hkn : k m = N)
    (hstep : ∀ i < m, k i < k (i+1) ∧ k (i+1)-k i ≤ T)
    (hU : OSUniformOn k Nf 0 m N U)
    (he : Monotone e) (he0 : e 0 = 0) (heB : e B = m)
    (heinc : ∀ i < B, e i < e (i+1))
    (hv : ∀ i < B, 0 ≤ v i ∧ v i ≤ 2)
    (hsupport : ∀ i < B, ∀ j, e i ≤ j → j ≤ e (i+1) →
      fwBranchLog N U k (e i) + v i *
        ((k j : ℝ) - k (e i)) ≤ fwBranchLog N U k j) :
    ∃ Bf : ℕ → ℕ,
      OSUniformOn (fun i => k (e i)) Bf 0 B N U ∧
      ∀ i < B, OSBetween (k (e i)) (k (e (i+1))) N
        (v i) ((2 : ℝ) ^ (2*T)) U := by
  let Bf : ℕ → ℕ := fun i => ∏ r ∈ Ico (e i) (e (i+1)), Nf r
  have hbound (i : ℕ) (hi : i < B) : e (i+1) ≤ m := by
    rw [← heB]
    exact he (show i+1 ≤ B by omega)
  have hroot : k (e 0) = 0 := by rw [he0, hk0]
  refine ⟨Bf, ?_, ?_⟩
  · intro i _ hi Q hQ
    change (osChildren (k (e i)) (k (e (i+1))) N U Q).card =
      ∏ r ∈ Ico (e i) (e (i+1)), Nf r
    exact card_osChildren_of_uniform hk hkn hU (heinc i hi).le
      (hbound i hi) hQ
  · intro i hi Q hQ l hl1 hl2 R
    have hlow : k (e 0) ≤ l := by rw [hroot]; exact Nat.zero_le l
    obtain ⟨x, -, hxb, hxl, hgap, hmax⟩ :=
      fw_sample_floor (r := e 0) (b := e (i+1)) k hk hstep
        (he (Nat.zero_le (i+1))) (hbound i hi) hlow hl2
    have hax : e i ≤ x :=
      hmax (e i) (he (Nat.zero_le i)) (heinc i hi).le hl1
    have hfilt := card_filter_osChildren_le hk hkn hU hax hxb
      (hbound i hi) hxl hl2 Q R
    have htot := card_osChildren_of_uniform hk hkn hU (heinc i hi).le
      (hbound i hi) hQ
    have hsupp := hsupport i hi x hax hxb
    have hexp := fw_between_exponent (b := e (i+1)) k hl1 hxl hgap
      (hv i hi).1 (hv i hi).2 hsupp
    calc
      (((osChildren (k (e i)) (k (e (i+1))) N U Q).filter
          fun c => osAnc l (k (e (i+1))) c = R).card : ℝ)
          ≤ ((∏ r ∈ Ico x (e (i+1)), Nf r : ℕ) : ℝ) := by
        exact_mod_cast hfilt
      _ = (2 : ℝ) ^ (fwBranchLog N U k (e (i+1)) -
          fwBranchLog N U k x) :=
        fw_product_eq_branch_log hne hk hkn hU hxb (hbound i hi)
      _ ≤ (2 : ℝ) ^ (((2*T : ℕ) : ℝ) +
          -(v i*((l-k (e i) : ℕ) : ℝ)) +
          (fwBranchLog N U k (e (i+1))-fwBranchLog N U k (e i))) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hexp
      _ = _ := by
        rw [htot, fw_product_eq_branch_log hne hk hkn hU
          (heinc i hi).le (hbound i hi), side_rpow_eq_two_rpow,
          ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : 0 < (2 : ℝ)),
          ← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]

/-- For any positive uniformization loss and any positive mesh size J,
a sufficiently fine nonconcentrated unit-square family admits a
nonempty uniform reference subset and at most J+1 grouped blocks.
The between-scale constants are bounded independently of the original
point concentration constant. The weighted Ren–Wang gain loses only
the logarithm of that original constant, the uniformization loss, and
one mesh step times the terminal precision. This combines the
branching construction of Orponen–Shmerkin, Lemma 8.3, and
Ren–Wang, Theorem 4.1 and Proposition 6.7, for the point reference
family used in Csörnyei–Stull, Theorem 3.7, equation (14). -/
theorem fw_reference_blocks
    (gamma : ℝ) (hg : 0 < gamma) (J : ℕ) (hJ : 0 < J)
    {s t : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (ht : 0 ≤ t) (ht2 : t ≤ 2) :
    ∃ T N0 : ℕ, 0 < T ∧ 0 < N0 ∧ ∀ N ≥ N0,
      ∀ (P : Finset DyadicCellAddress) (CP : ℝ), 1 ≤ CP →
      (∀ p ∈ P, OSUnitCell N p) →
      IsDyadicNonconcentrated N t CP P →
      ∃ U ⊆ P, ∃ B : ℕ, ∃ a Bf q : ℕ → ℕ,
        U.Nonempty ∧ 0 < B ∧ B ≤ J+1 ∧
        Monotone a ∧ a 0 = 0 ∧ a B = N ∧
        (∀ i < B, a i < a (i+1) ∧ q i ≤ J) ∧
        OSUniformOn a Bf 0 B N U ∧
        (∀ i < B, OSBetween (a i) (a (i+1)) N
          (fwMeshRate J (q i)) ((2 : ℝ) ^ (2*T)) U) ∧
        (renWangExponent s t - gamma - 2/(J : ℝ)) *
          (N : ℝ) - Real.logb 2 CP ≤
          ∑ i ∈ range B, ((a (i+1) - a i : ℕ) : ℝ) *
            renWangExponent s (fwMeshRate J (q i)) := by
  obtain ⟨T, N0, hT, hN0, hprofile⟩ := fw_uniform_branch_profile gamma hg
  refine ⟨T, N0, hT, hN0, ?_⟩
  intro N hN P CP hCP hunit hP
  obtain ⟨m, k, Nf, U, hUP, hm, hk, hk0, hkn, hstep,
      hne, hU, -, hf0, hf, hlow⟩ :=
    hprofile N hN P t CP ht ht2 hCP hunit hP
  have hD : 0 ≤ Real.logb 2 CP + gamma*(N : ℝ) :=
    add_nonneg (Real.logb_nonneg one_lt_two hCP)
      (mul_nonneg hg.le (Nat.cast_nonneg N))
  obtain ⟨B, e, q, hBpos, hBJ, he, he0, heB, heinc, hsupp, hgain⟩ :=
    fw_rounded_hull_blocks hm hJ k (fwBranchLog N U k)
      hk hk0 hf0 (fun i hi => (hstep i hi).1) hf
      hs hs1 ht ht2 hD hlow
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hv (i : ℕ) (hi : i < B) :
      0 ≤ fwMeshRate J (q i) ∧ fwMeshRate J (q i) ≤ 2 := by
    have hq : (q i : ℝ) ≤ (J : ℝ) := by
      exact_mod_cast (heinc i hi).2
    unfold fwMeshRate
    exact ⟨by positivity, (div_le_iff₀ hJr).mpr (by linarith only [hq])⟩
  obtain ⟨Bf, hBf, hBetween⟩ :=
    fw_uniform_between_blocks (T := T) hne k Nf e
      (fun i => fwMeshRate J (q i)) hk hk0 hkn hstep hU
      he he0 heB (fun i hi => (heinc i hi).1) hv hsupp
  refine ⟨U, hUP, B, fun i => k (e i), Bf, q, hne, hBpos, hBJ,
    hk.comp he, ?_, ?_, ?_, hBf, hBetween, ?_⟩
  · change k (e 0) = 0
    rw [he0, hk0]
  · change k (e B) = N
    rw [heB, hkn]
  · intro i hi
    have hlt := (heinc i hi).1
    have hbound : e (i+1) ≤ m := heB ▸ he (show i+1 ≤ B by omega)
    have hstep' := (hstep (e i) (hlt.trans_le hbound)).1
    exact ⟨hstep'.trans_le (hk (show e i+1 ≤ e (i+1) by omega)),
      (heinc i hi).2⟩
  · calc
      (renWangExponent s t-gamma-2/(J : ℝ))*(N : ℝ)-Real.logb 2 CP =
          (renWangExponent s t-2/(J : ℝ))*(k m : ℝ)-
            (Real.logb 2 CP+gamma*(N : ℝ)) := by rw [hkn]; ring
      _ ≤ _ := hgain

end
end Kolmogorov.PointToSet
