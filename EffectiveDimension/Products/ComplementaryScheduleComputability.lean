/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.ComplementaryScheduleRank
import Mathlib.Computability.Primrec.List
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Computable reconstruction of geometric schedules

N. Lutz, Section 6, Lemma 12. The rank of the geometric base
is decoded by bounded integer sums. All comparisons use natural
powers, including at coincident tagged thresholds.
-/

namespace Kolmogorov.PointToSet

open scoped BigOperators

noncomputable section

private theorem scheduleNatPow_primrec :
    Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem scheduleSum_primrec {α : Type*} [Primcodable α]
    {f : α → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec₂ (fun a k => ∑ i ∈ Finset.range k, f a i) := by
  have hz : Primrec (fun _ : α => (0 : ℕ)) := Primrec.const 0
  have harg : Primrec (fun z : α × (ℕ × ℕ) => f z.1 z.2.1) :=
    hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hstep : Primrec (fun z : α × (ℕ × ℕ) => z.2.2 + f z.1 z.2.1) :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) harg
  have h := Primrec.nat_rec hz hstep.to₂
  exact h.of_eq (fun a k => by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ← ih])

private theorem scheduleIndicator_card (b : ℕ) (f : ℕ → Prop)
    [DecidablePred f] :
    (∑ m ∈ Finset.range b, if 2 ≤ m ∧ f m then (1 : ℕ) else 0) =
      ((Finset.Ico 2 b).filter f).card := by
  classical
  have he : (Finset.range b).filter (fun m => 2 ≤ m ∧ f m) =
      (Finset.Ico 2 b).filter f := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    tauto
  calc
    _ = ∑ _m ∈ (Finset.range b).filter (fun m => 2 ≤ m ∧ f m), (1 : ℕ) := by
      rw [Finset.sum_filter]
    _ = _ := by rw [he]; simp

private def scheduleCrossRow (p : ℕ × ℕ) (k : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (2 ^ k + 1),
    if 2 ≤ m ∧ m ^ p.1 ≤ p.2 ^ k then 1 else 0

private theorem scheduleCrossRow_primrec : Primrec₂ scheduleCrossRow := by
  have hp : Primrec (fun z : ((ℕ × ℕ) × ℕ) × ℕ => z.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hq : Primrec (fun z : ((ℕ × ℕ) × ℕ) × ℕ => z.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hk : Primrec (fun z : ((ℕ × ℕ) × ℕ) × ℕ => z.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hm : Primrec (fun z : ((ℕ × ℕ) × ℕ) × ℕ => z.2) :=
    Primrec.snd
  have hleft := scheduleNatPow_primrec.comp hm hp
  have hright := scheduleNatPow_primrec.comp hq hk
  have hguard := (Primrec.nat_le.comp (Primrec.const 2) hm).and
    (Primrec.nat_le.comp hleft hright)
  have hterm : Primrec₂ (fun (a : (ℕ × ℕ) × ℕ) (m : ℕ) =>
      if 2 ≤ m ∧ m ^ a.1.1 ≤ a.1.2 ^ a.2 then (1 : ℕ) else 0) :=
    (Primrec.ite hguard (Primrec.const 1) (Primrec.const 0)).to₂
  have hb : Primrec (fun a : (ℕ × ℕ) × ℕ => 2 ^ a.2 + 1) :=
    Primrec.succ.comp (scheduleNatPow_primrec.comp (Primrec.const 2) Primrec.snd)
  have h := (scheduleSum_primrec hterm).comp Primrec.id hb
  exact h.to₂.of_eq (fun _ _ => rfl)

private def scheduleCrossCount (J : ℕ) (p : ℕ × ℕ) : ℕ :=
  ∑ k ∈ Finset.range (J + 1), scheduleCrossRow p k

private theorem scheduleCrossCount_primrec : Primrec₂ scheduleCrossCount := by
  have hj : Primrec (fun z : ℕ × (ℕ × ℕ) => z.1 + 1) :=
    Primrec.succ.comp Primrec.fst
  have h := (scheduleSum_primrec scheduleCrossRow_primrec).comp Primrec.snd hj
  exact h.to₂.of_eq (fun _ _ => rfl)

private def scheduleCrossTags (p : ℕ × ℕ) (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ico 2 (2 ^ k + 1)).filter
    (fun m => m ^ p.1 ≤ p.2 ^ k)).image (fun m => (k,m))

private theorem scheduleCrossTags_card (p : ℕ × ℕ) (k : ℕ) :
    (scheduleCrossTags p k).card = scheduleCrossRow p k := by
  unfold scheduleCrossTags scheduleCrossRow
  rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)]
  exact (scheduleIndicator_card (2 ^ k + 1) (fun m => m ^ p.1 ≤ p.2 ^ k)).symm

private theorem scheduleCrossCount_eq_rank (J : ℕ) (p : ℕ × ℕ) :
    scheduleCrossCount J p = complementaryTagRank J p := by
  classical
  have he :
      (complementaryScheduleTags J).filter
        (fun q => q.2 ^ p.1 ≤ p.2 ^ q.1) =
        (Finset.range (J + 1)).biUnion (scheduleCrossTags p) := by
    ext q
    constructor
    · intro h
      obtain ⟨hmem, hcross⟩ := Finset.mem_filter.mp h
      obtain ⟨_, hk, hm, hmhi⟩ := (mem_complementaryScheduleTags J q).mp hmem
      refine Finset.mem_biUnion.mpr ⟨q.1, Finset.mem_range.mpr (by omega), ?_⟩
      exact Finset.mem_image.mpr ⟨q.2,
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm, by omega⟩, hcross⟩,
        by cases q; rfl⟩
    · intro h
      obtain ⟨k, hk, hq⟩ := Finset.mem_biUnion.mp h
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hmI, hcross⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ico.mp hmI
      have hkpos : 1 ≤ k := by
        by_contra hn
        have heq : k = 0 := by omega
        subst k
        norm_num at hmhi
        omega
      have hkJ : k ≤ J := by
        have ht := Finset.mem_range.mp hk
        omega
      exact Finset.mem_filter.mpr
        ⟨(mem_complementaryScheduleTags J (k,m)).mpr
          ⟨hkpos, hkJ, hmlo, by show m ≤ 2 ^ k; omega⟩, hcross⟩
  have hd : (↑(Finset.range (J + 1)) : Set ℕ).PairwiseDisjoint
      (scheduleCrossTags p) := by
    intro i _ k _ hik
    apply Finset.disjoint_left.mpr
    intro q hi hk
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hi
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hk
    exact hik ((congrArg Prod.fst ha).trans (congrArg Prod.fst hb).symm)
  unfold complementaryTagRank scheduleCrossCount
  rw [he, Finset.card_biUnion hd]
  exact Finset.sum_congr rfl (fun k _ => (scheduleCrossTags_card p k).symm)

/-- The rank of a tagged threshold is primitive recursive in its
finite horizon and tag. N. Lutz, Section 6, schedule decoding. -/
theorem complementaryTagRank_primrec : Primrec₂ complementaryTagRank :=
  scheduleCrossCount_primrec.of_eq scheduleCrossCount_eq_rank

private def scheduleScaleCount (z : ℕ × ℕ × ℕ) : ℕ :=
  1 + ∑ m ∈ Finset.range (2 ^ z.2.2 + 1),
    if 2 ≤ m ∧ complementaryTagRank z.1 (z.2.2,m) ≤ z.2.1 then 1 else 0

private theorem scheduleScaleCount_primrec : Primrec scheduleScaleCount := by
  have hJ : Primrec (fun z : (ℕ × ℕ × ℕ) × ℕ => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hq : Primrec (fun z : (ℕ × ℕ × ℕ) × ℕ => z.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hk : Primrec (fun z : (ℕ × ℕ × ℕ) × ℕ => z.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hm : Primrec (fun z : (ℕ × ℕ × ℕ) × ℕ => z.2) :=
    Primrec.snd
  have hrank := complementaryTagRank_primrec.comp hJ (hk.pair hm)
  have hp := (Primrec.nat_le.comp (Primrec.const 2) hm).and
    (Primrec.nat_le.comp hrank hq)
  have hterm : Primrec₂ (fun (z : ℕ × ℕ × ℕ) (m : ℕ) =>
      if 2 ≤ m ∧ complementaryTagRank z.1 (z.2.2,m) ≤ z.2.1
      then (1 : ℕ) else 0) :=
    (Primrec.ite hp (Primrec.const 1) (Primrec.const 0)).to₂
  have hb : Primrec (fun z : ℕ × ℕ × ℕ => 2 ^ z.2.2 + 1) :=
    Primrec.succ.comp (scheduleNatPow_primrec.comp (Primrec.const 2)
      (Primrec.snd.comp Primrec.snd))
  have hs := (scheduleSum_primrec hterm).comp Primrec.id hb
  have h := Primrec.nat_add.comp (Primrec.const 1) hs
  exact h.of_eq (fun _ => rfl)

/-- Integer schedule reconstruction is primitive recursive in the
horizon, rank and requested index. N. Lutz, Section 6, Lemma 12. -/
theorem complementaryRankDecodedScale_primrec :
    Primrec (fun z : ℕ × ℕ × ℕ =>
      complementaryRankDecodedScale z.1 z.2.1 z.2.2) := by
  apply scheduleScaleCount_primrec.of_eq
  intro z
  unfold scheduleScaleCount complementaryRankDecodedScale
  rw [scheduleIndicator_card]

end

end Kolmogorov.PointToSet
