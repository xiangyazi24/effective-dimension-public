/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.ComplementaryKraftSelection
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic

/-!
# Finite rank descriptions of complementary geometric schedules

N. Lutz, Section 6, Lemma 12. For stages through J the schedule
is determined by the rank of the ratio among all integer-power
thresholds. The comparison of two tagged thresholds uses only
integer powers; ties are kept together. This establishes the
finite arithmetic reconstruction and rank-size bound, not yet
the computable binary description of the complete word.
-/

namespace Kolmogorov.PointToSet

open scoped BigOperators

noncomputable section

/-- Tagged thresholds (k,m) with 1 ≤ k ≤ J and 2 ≤ m ≤ 2^k.
N. Lutz, Section 6, geometric schedule information. -/
def complementaryScheduleTags (J : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (J + 1)).biUnion (fun k =>
    (Finset.Ico 2 (2 ^ k + 1)).image (fun m => (k,m)))

/-- Membership in the finite family of tagged power thresholds.
N. Lutz, Section 6, geometric schedule information. -/
theorem mem_complementaryScheduleTags (J : ℕ) (p : ℕ × ℕ) :
    p ∈ complementaryScheduleTags J ↔
      1 ≤ p.1 ∧ p.1 ≤ J ∧ 2 ≤ p.2 ∧ p.2 ≤ 2 ^ p.1 := by
  classical
  unfold complementaryScheduleTags
  constructor
  · intro hp
    obtain ⟨k, hk, hm⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨m, hmI, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hmI
    have hkpos : 1 ≤ k := by
      by_contra hn
      have he : k = 0 := by omega
      subst k
      norm_num at hhi
      omega
    exact ⟨hkpos, by
      have h := Finset.mem_range.mp hk
      omega, hlo, by show m ≤ 2 ^ k; omega⟩
  · rintro ⟨_, hk, hlo, hhi⟩
    refine Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_image.mpr ⟨p.2,
      Finset.mem_Ico.mpr ⟨hlo, by omega⟩, rfl⟩

private theorem complementarySchedule_sum_pow (N : ℕ) :
    (∑ k ∈ Finset.range N, (2 : ℕ) ^ k) + 1 = 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega

/-- The entire tagged family has fewer than 2^(J+1) elements.
N. Lutz, Section 6, one logarithmic schedule descriptor. -/
theorem complementaryScheduleTags_card_lt (J : ℕ) :
    (complementaryScheduleTags J).card < 2 ^ (J + 1) := by
  classical
  have hsum : (complementaryScheduleTags J).card ≤
      ∑ k ∈ Finset.range (J + 1), (2 : ℕ) ^ k := by
    unfold complementaryScheduleTags
    refine Finset.card_biUnion_le.trans ?_
    apply Finset.sum_le_sum
    intro k _
    rw [Finset.card_image_of_injective _
      (fun a b h => congrArg Prod.snd h), Nat.card_Ico]
    generalize (2 : ℕ) ^ k = t
    omega
  have he := complementarySchedule_sum_pow (J + 1)
  omega

/-- A threshold is below the geometric base if m ≤ a^k.
N. Lutz, Section 6, the rank of a real geometric base. -/
def complementaryTagBelow (a : ℝ) (p : ℕ × ℕ) : Prop :=
  (p.2 : ℝ) ≤ a ^ p.1

/-- The rank counts all tagged thresholds below the geometric base.
N. Lutz, Section 6, schedule information. -/
def complementaryScheduleRank (a : ℝ) (J : ℕ) : ℕ := by
  classical
  exact ((complementaryScheduleTags J).filter (complementaryTagBelow a)).card

/-- A threshold rank computed by exact cross-powers of naturals.
N. Lutz, Section 6, schedule decoding. -/
def complementaryTagRank (J : ℕ) (p : ℕ × ℕ) : ℕ :=
  ((complementaryScheduleTags J).filter
    (fun q => q.2 ^ p.1 ≤ p.2 ^ q.1)).card

/-- The rank of a real base fits in J+1 binary bits.
N. Lutz, Section 6, finite schedule coding. -/
theorem complementaryScheduleRank_lt (a : ℝ) (J : ℕ) :
    complementaryScheduleRank a J < 2 ^ (J + 1) := by
  classical
  unfold complementaryScheduleRank
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt
    (complementaryScheduleTags_card_lt J)

private theorem complementaryTag_power_comm (a : ℝ) (p q : ℕ × ℕ) :
    (a ^ p.1) ^ q.1 = (a ^ q.1) ^ p.1 := by
  simp only [← pow_mul]
  rw [Nat.mul_comm p.1 q.1]

private theorem complementaryTagBelow_of_cross (a : ℝ) (ha : 0 ≤ a)
    (p q : ℕ × ℕ) (hp : complementaryTagBelow a p)
    (hp0 : p.1 ≠ 0) (hcross : q.2 ^ p.1 ≤ p.2 ^ q.1) :
    complementaryTagBelow a q := by
  unfold complementaryTagBelow at hp ⊢
  by_contra h
  have hs : a ^ q.1 < (q.2 : ℝ) := lt_of_not_ge h
  have hs' := pow_lt_pow_left₀ hs (pow_nonneg ha _) hp0
  have hc : (q.2 : ℝ) ^ p.1 ≤ (p.2 : ℝ) ^ q.1 := by exact_mod_cast hcross
  have hp' := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) p.2) hp q.1
  have hn := hc.trans (hp'.trans_eq (complementaryTag_power_comm a p q))
  exact (not_le_of_gt hs') hn

private theorem complementaryTag_cross_of_below_not_below
    (a : ℝ) (ha : 0 ≤ a) (p q : ℕ × ℕ)
    (hp : ¬ complementaryTagBelow a p)
    (hq : complementaryTagBelow a q) (hq0 : q.1 ≠ 0) :
    q.2 ^ p.1 ≤ p.2 ^ q.1 := by
  unfold complementaryTagBelow at hp hq
  have hp' : a ^ p.1 < (p.2 : ℝ) := lt_of_not_ge hp
  have hs := pow_lt_pow_left₀ hp' (pow_nonneg ha _) hq0
  have hl := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) q.2) hq p.1
  have h := (hl.trans_eq (complementaryTag_power_comm a q p)).trans_lt hs
  exact_mod_cast h.le

/-- The tag lies below the real base exactly when its cross-power
rank does not exceed the base rank. All ties are included.
N. Lutz, Section 6, exact finite rank decoding. -/
theorem complementaryTagBelow_iff_rank (a : ℝ) (ha : 0 ≤ a)
    (J : ℕ) (p : ℕ × ℕ) (hp : p ∈ complementaryScheduleTags J) :
    complementaryTagBelow a p ↔
      complementaryTagRank J p ≤ complementaryScheduleRank a J := by
  classical
  let T := complementaryScheduleTags J
  let S := T.filter (complementaryTagBelow a)
  let R := T.filter (fun q => q.2 ^ p.1 ≤ p.2 ^ q.1)
  have hp0 : p.1 ≠ 0 := by
    have h := (mem_complementaryScheduleTags J p).mp hp
    omega
  change complementaryTagBelow a p ↔ R.card ≤ S.card
  constructor
  · intro h
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hqT, hcross⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr
      ⟨hqT, complementaryTagBelow_of_cross a ha p q h hp0 hcross⟩
  · intro h
    by_contra hnot
    have hpS : p ∉ S := fun hh => hnot (Finset.mem_filter.mp hh).2
    have hsub : insert p S ⊆ R := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact Finset.mem_filter.mpr ⟨hp, le_rfl⟩
      · obtain ⟨hqT, hbelow⟩ := Finset.mem_filter.mp hq
        have hq0 : q.1 ≠ 0 := by
          have h := (mem_complementaryScheduleTags J q).mp hqT
          omega
        exact Finset.mem_filter.mpr ⟨hqT,
          complementaryTag_cross_of_below_not_below a ha p q hnot hbelow hq0⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hpS] at hc
    omega

/-- Decode the k-th geometric endpoint from a single finite rank.
N. Lutz, Section 6, integer-power comparisons. -/
def complementaryRankDecodedScale (J q k : ℕ) : ℕ :=
  1 + ((Finset.Ico 2 (2 ^ k + 1)).filter
    (fun m => complementaryTagRank J (k,m) ≤ q)).card

/-- The finite rank recovers every endpoint through stage J,
including endpoints where a power is an integer.
N. Lutz, Section 6, exact floor-geometric schedule reconstruction. -/
theorem complementaryRankDecodedScale_eq (δ : ℝ)
    (hδ : 0 < δ) (hδone : δ < 1) (J k : ℕ) (hk : k ≤ J) :
    complementaryRankDecodedScale J
      (complementaryScheduleRank (1 + δ) J) k =
        complementaryScale δ k := by
  classical
  by_cases hk0 : k = 0
  · subst k
    simp [complementaryRankDecodedScale, complementaryScale_zero]
  have hkpos : 1 ≤ k := by omega
  have ha : (0 : ℝ) ≤ 1 + δ := by linarith
  have hupper : complementaryScale δ k ≤ 2 ^ k := by
    unfold complementaryScale
    calc
      _ ≤ ⌊(2 : ℝ) ^ k⌋₊ :=
        Nat.floor_mono (pow_le_pow_left₀ ha (by linarith) k)
      _ = 2 ^ k := by
        have he : (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) := by norm_cast
        rw [he, Nat.floor_natCast]
  have hset :
      (Finset.Ico 2 (2 ^ k + 1)).filter
        (fun m => complementaryTagRank J (k,m) ≤
          complementaryScheduleRank (1 + δ) J) =
      Finset.Ico 2 (complementaryScale δ k + 1) := by
    ext m
    constructor
    · intro hm
      obtain ⟨hmI, hRank⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ico.mp hmI
      have htag : (k,m) ∈ complementaryScheduleTags J :=
        (mem_complementaryScheduleTags J (k,m)).mpr
          ⟨hkpos, hk, hmlo, by show m ≤ 2 ^ k; omega⟩
      have hb := (complementaryTagBelow_iff_rank (1 + δ) ha J (k,m) htag).mpr hRank
      have hfloor : m ≤ complementaryScale δ k := by
        unfold complementaryScale
        exact (Nat.le_floor_iff (pow_nonneg ha k)).mpr hb
      exact Finset.mem_Ico.mpr ⟨hmlo, by omega⟩
    · intro hm
      obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ico.mp hm
      have htag : (k,m) ∈ complementaryScheduleTags J :=
        (mem_complementaryScheduleTags J (k,m)).mpr
          ⟨hkpos, hk, hmlo, by show m ≤ 2 ^ k; omega⟩
      have hb : complementaryTagBelow (1 + δ) (k,m) := by
        apply (Nat.le_floor_iff (pow_nonneg ha k)).mp
        change m ≤ complementaryScale δ k
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hmlo, by omega⟩,
        (complementaryTagBelow_iff_rank (1 + δ) ha J (k,m) htag).mp hb⟩
  unfold complementaryRankDecodedScale
  rw [hset, Nat.card_Ico]
  have hpos := complementaryScale_positive δ hδ k
  omega

/-- The Kraft-selected words satisfy the visible-bit lower bound
with a single logarithmic deficiency at every positive precision.
N. Lutz, Section 6, Lemma 12, global relative information. -/
theorem complementaryKraftVisibleBits_log {n : ℕ}
    (P : ComplementaryBlockParameters n) (W : CoherentInterleavedWords n)
    (hgood : ∀ r : ℕ, 1 ≤ r →
      complementaryPrecisionRandomBits P r (W.word r) ≤
        oracleComplexity (complementaryJoinedOracle P) (W.word r) +
          (complementaryPrecisionStage P r + 1) + complementaryKraftDeficit r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 1 ≤ r →
      (complementaryPrecisionRandomBits P r (W.word r) : ℝ) ≤
        (oracleComplexity (complementaryJoinedOracle P) (W.word r) : ℝ) +
          C * complementaryConditionalLog r + C := by
  obtain ⟨D, hD, hstage⟩ := complementaryScale_stage_log_bound P.ratio P.ratio_pos
  refine ⟨D + 3, by positivity, ?_⟩
  intro r hr
  have hj := hstage (complementaryPrecisionStage P r) r
    (complementaryPrecisionStage_spec P r hr).1
  change (complementaryPrecisionStage P r : ℝ) ≤
    D * complementaryConditionalLog r at hj
  have hd := complementaryKraftDeficit_le_log r
  have hg : (complementaryPrecisionRandomBits P r (W.word r) : ℝ) ≤
      (oracleComplexity (complementaryJoinedOracle P) (W.word r) : ℝ) +
        (complementaryPrecisionStage P r : ℝ) + 1 +
        (complementaryKraftDeficit r : ℝ) := by
    have h : (complementaryPrecisionRandomBits P r (W.word r) : ℝ) ≤
        (oracleComplexity (complementaryJoinedOracle P) (W.word r) : ℝ) +
          ((complementaryPrecisionStage P r + 1 : ℕ) : ℝ) +
          (complementaryKraftDeficit r : ℝ) := by
      exact_mod_cast hgood r hr
    push_cast at h
    linarith only [h]
  have hl := complementaryConditionalLog_nonneg r
  nlinarith only [hg, hd, hj, hD, hl]

end

end Kolmogorov.PointToSet
