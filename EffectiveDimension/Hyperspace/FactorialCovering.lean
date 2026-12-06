/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.FactorialOccupancy
import EffectiveDimension.Hyperspace.JumpGaugeDefinitions
import KolmogorovMathlib.PointToSet.Conformal.TheoremE.FactorialPackingGeometry
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Occupancy classes and open covers of factorial hyperspaces

A factorial hyperspace ball between successive distance levels
is a finite-depth occupancy class. Its actual diameter is
witnessed by a modification of a next-level occupancy pattern.
The open covering number counts nonempty occupancy patterns.

Reference: Lutz, Lutz and Mayordomo (2023), Theorem 5.2.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal

/-- All nonempty occupancy patterns on the depth-n factorial
alphabet. See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
noncomputable def factorialNonemptyPatterns (n : ℕ) :
    Finset (Finset (FactorialWord n)) :=
  (Finset.univ : Finset (Finset (FactorialWord n))).erase ∅

/-- A finite alphabet with D words has 2^D-1 nonempty
occupancy patterns. See Lutz, Lutz and Mayordomo (2023),
Theorem 5.2. -/
theorem factorialNonemptyPatterns_card (n : ℕ) :
    (factorialNonemptyPatterns n).card =
      2 ^ factorialWordCount n - 1 := by
  classical
  unfold factorialNonemptyPatterns
  rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp [Fintype.card_finset, factorialWordCount]

/-- Alter a nonempty finite child pattern while preserving
precisely its occupied parent words.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
private theorem exists_ne_finitePattern_same_image
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (parent : β → α)
    (hbranch : ∀ b : β, ∃ v : β,
      v ≠ b ∧ parent v = parent b)
    (S : Finset β) (hS : S.Nonempty) :
    ∃ T : Finset β, T.Nonempty ∧
      T.image parent = S.image parent ∧ T ≠ S := by
  obtain ⟨b, hb⟩ := hS
  obtain ⟨v, hvb, hpv⟩ := hbranch b
  by_cases hv : v ∈ S
  · have hbErase : b ∈ S.erase v :=
      Finset.mem_erase.mpr ⟨hvb.symm, hb⟩
    refine ⟨S.erase v, ⟨b, hbErase⟩, ?_, ?_⟩
    · apply Finset.Subset.antisymm
      · intro a ha
        obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp ha
        exact Finset.mem_image.mpr
          ⟨x, (Finset.mem_erase.mp hx).2, hxa⟩
      · intro a ha
        obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp ha
        by_cases hxv : x = v
        · subst x
          exact Finset.mem_image.mpr
            ⟨b, hbErase, hpv.symm.trans hxa⟩
        · exact Finset.mem_image.mpr
            ⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩, hxa⟩
    · intro h
      have hmem : v ∈ S.erase v := by rw [h]; exact hv
      exact (Finset.mem_erase.mp hmem).1 rfl
  · refine ⟨insert v S,
      ⟨b, Finset.mem_insert_of_mem hb⟩, ?_, ?_⟩
    · rw [Finset.image_insert, hpv]
      exact Finset.insert_eq_of_mem
        (Finset.mem_image_of_mem parent hb)
    · intro h
      have hmem : v ∈ S := by
        rw [← h]
        exact Finset.mem_insert_self v S
      exact hv hmem

/-- Every next-level occupancy pattern has another
realization with the same parent pattern and a different
child pattern. See Lutz, Lutz and Mayordomo (2023),
Theorem 5.2. -/
private theorem exists_nextOccupancy_variation
    {H α β : Type*} [DecidableEq α] [DecidableEq β]
    (coarse : H → Finset α) (fine : H → Finset β)
    (parent : β → α)
    (hnonempty : ∀ K : H, (fine K).Nonempty)
    (hcoarse : ∀ K : H, coarse K = (fine K).image parent)
    (hrepresented : ∀ T : Finset β, T.Nonempty →
      ∃ L : H, fine L = T)
    (hbranch : ∀ b : β, ∃ v : β,
      v ≠ b ∧ parent v = parent b)
    (K : H) :
    ∃ L : H, coarse L = coarse K ∧ fine L ≠ fine K := by
  obtain ⟨T, hT, himage, hneq⟩ :=
    exists_ne_finitePattern_same_image parent hbranch
      (fine K) (hnonempty K)
  obtain ⟨L, hL⟩ := hrepresented T hT
  refine ⟨L, ?_, ?_⟩
  · calc
      coarse L = (fine L).image parent := hcoarse L
      _ = T.image parent := by rw [hL]
      _ = (fine K).image parent := himage
      _ = coarse K := (hcoarse K).symm
  · intro heq
    exact hneq (hL.symm.trans heq)

/-- Restriction of a depth-(n+1) factorial word to depth n.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
def factorialParentWord (n : ℕ)
    (w : FactorialWord (n + 1)) : FactorialWord n :=
  fun j => w j.castSucc

private theorem factorialParentWord_prefix (n : ℕ)
    (x : FactorialProduct) :
    factorialParentWord n (factorialPrefix (n + 1) x) =
      factorialPrefix n x := by
  funext j
  rfl

private theorem factorialOccupancy_parent (n : ℕ)
    (K : FactorialHyperspace) :
    factorialOccupancy n K =
      (factorialOccupancy (n + 1) K).image
        (factorialParentWord n) := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨x, hx, hxw⟩ := (mem_factorialOccupancy n K w).mp hw
    apply Finset.mem_image.mpr
    refine ⟨factorialPrefix (n + 1) x,
      factorialPrefix_mem (n + 1) K x hx, ?_⟩
    exact (factorialParentWord_prefix n x).trans hxw
  · intro hw
    obtain ⟨v, hv, hvw⟩ := Finset.mem_image.mp hw
    obtain ⟨x, hx, hxv⟩ :=
      (mem_factorialOccupancy (n + 1) K v).mp hv
    apply (mem_factorialOccupancy n K w).mpr
    refine ⟨x, hx, ?_⟩
    calc
      factorialPrefix n x =
          factorialParentWord n (factorialPrefix (n + 1) x) :=
        (factorialParentWord_prefix n x).symm
      _ = factorialParentWord n v :=
        congrArg (factorialParentWord n) hxv
      _ = w := hvw

private theorem factorialParentWord_branch (n : ℕ)
    (b : FactorialWord (n + 1)) :
    ∃ v : FactorialWord (n + 1),
      v ≠ b ∧ factorialParentWord n v = factorialParentWord n b := by
  classical
  have : Nontrivial (Fin (factorialBranching ((Fin.last n : Fin (n + 1)) : ℕ))) :=
    Fin.nontrivial_iff_two_le.mpr (factorialBranching_two_le _)
  obtain ⟨u, hu⟩ := exists_ne (b (Fin.last n))
  refine ⟨Fin.snoc (factorialParentWord n b) u, ?_, ?_⟩
  · intro heq
    apply hu
    have hlast := congrFun heq (Fin.last n)
    simpa only [Fin.snoc_last] using hlast
  · funext j
    simp [factorialParentWord]

/-- Pattern equivalence classes are open balls if matching
patterns have distance at most ρ<R and different patterns
are separated by at least R.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
private theorem ball_eq_pattern_of_bounds
    {H α : Type*} [MetricSpace H]
    (pattern : H → α) (ρ R : ℝ) (hρ : ρ < R)
    (hupper : ∀ U V : H, pattern U = pattern V →
      dist U V ≤ ρ)
    (hlower : ∀ U V : H, pattern U ≠ pattern V →
      R ≤ dist U V)
    (K : H) :
    Metric.ball K R = {L | pattern L = pattern K} := by
  ext L
  simp only [Metric.mem_ball, Set.mem_ofPred_eq]
  constructor
  · intro hLK
    by_contra hne
    have hneq : pattern K ≠ pattern L := Ne.symm hne
    have hdist : R ≤ dist L K := by
      simpa only [dist_comm] using hlower K L hneq
    exact (not_lt_of_ge hdist) hLK
  · intro hsame
    exact lt_of_le_of_lt
      (by simpa only [dist_comm] using
        hupper K L hsame.symm) hρ

/-- The actual diameter equals ρ when a second point of
the same pattern is explicitly found at distance ρ.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
private theorem ediam_ball_eq_of_pattern_witness
    {H α : Type*} [MetricSpace H]
    (pattern : H → α) (K : H) (R ρ : ℝ)
    (hR : 0 < R)
    (hball : Metric.ball K R = {L | pattern L = pattern K})
    (hupper : ∀ U V : H, pattern U = pattern V →
      dist U V ≤ ρ)
    (hwitness : ∃ L : H,
      pattern L = pattern K ∧ dist K L = ρ) :
    Metric.ediam (Metric.ball K R) = ENNReal.ofReal ρ := by
  apply le_antisymm
  · apply Metric.ediam_le
    intro U hU V hV
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have hUK : pattern U = pattern K := by
      simpa only [hball, Set.mem_ofPred_eq] using hU
    have hVK : pattern V = pattern K := by
      simpa only [hball, Set.mem_ofPred_eq] using hV
    exact hupper U V (hUK.trans hVK.symm)
  · obtain ⟨L, hLK, hdist⟩ := hwitness
    have hKmem : K ∈ Metric.ball K R :=
      Metric.mem_ball.mpr (by simpa using hR)
    have hLmem : L ∈ Metric.ball K R := by
      rw [hball]
      exact hLK
    calc
      ENNReal.ofReal ρ = edist K L := by
        rw [edist_dist, hdist]
      _ ≤ Metric.ediam (Metric.ball K R) :=
        Metric.edist_le_ediam_of_mem hKmem hLmem

/-- A finite partition into open metric balls requires
exactly as many external centers as realized pattern
classes. See Lutz, Lutz and Mayordomo (2023),
Theorem 5.2. -/
theorem openBallCoveringNumber_eq_card_of_patterns
    {H α : Type*} [MetricSpace H] [DecidableEq α]
    (pattern : H → α) (P : Finset α) (R : ℝ)
    (hrange : ∀ a : α,
      a ∈ P ↔ ∃ K : H, pattern K = a)
    (hball : ∀ K : H,
      Metric.ball K R = {L | pattern L = pattern K}) :
    openBallCoveringNumber (Set.univ : Set H) R =
      (P.card : ℝ≥0∞) := by
  classical
  let I := {a : α // a ∈ P}
  have hchoose (a : I) : ∃ K : H, pattern K = a.val :=
    (hrange a.val).mp a.property
  let center : I → H := fun a => Classical.choose (hchoose a)
  have hcenter (a : I) : pattern (center a) = a.val :=
    Classical.choose_spec (hchoose a)
  have hcover :
      (Set.univ : Set H) ⊆
        ⋃ K ∈ (Set.range center), Metric.ball K R := by
    intro K _
    have hp : pattern K ∈ P :=
      (hrange (pattern K)).mpr ⟨K, rfl⟩
    let a : I := ⟨pattern K, hp⟩
    apply Set.mem_iUnion₂.mpr
    refine ⟨center a, ⟨a, rfl⟩, ?_⟩
    rw [hball (center a)]
    exact (hcenter a).symm
  have hupper :
      openBallCoveringNumber (Set.univ : Set H) R ≤
        (P.card : ℝ≥0∞) := by
    have hcard :
        (Set.range center).encard ≤ (P.card : ℕ∞) := by
      calc
        (Set.range center).encard ≤
            (Set.univ : Set I).encard := by
          rw [← Set.image_univ]
          exact Set.encard_image_le center _
        _ = (P.card : ℕ∞) := by
          simp [I, Fintype.card_coe]
    unfold openBallCoveringNumber
    exact (iInf_le_of_le (Set.range center)
      (iInf_le _ hcover)).trans
      (by exact_mod_cast hcard)
  have hlower :
      (P.card : ℝ≥0∞) ≤
        openBallCoveringNumber (Set.univ : Set H) R := by
    unfold openBallCoveringNumber
    refine le_iInf fun C => le_iInf fun hC => ?_
    have hPsubset : (P : Set α) ⊆ pattern '' C := by
      intro a ha
      obtain ⟨K, hK⟩ := (hrange a).mp ha
      obtain ⟨V, hVC, hKV⟩ :=
        Set.mem_iUnion₂.mp (hC (Set.mem_univ K))
      have hpat : pattern K = pattern V := by
        simpa only [hball V, Set.mem_ofPred_eq] using hKV
      exact ⟨V, hVC, hpat.symm.trans hK⟩
    have hcard : (P.card : ℕ∞) ≤ C.encard := by
      calc
        (P.card : ℕ∞) = (P : Set α).encard :=
          (Set.encard_coe_eq_coe_finsetCard P).symm
        _ ≤ (pattern '' C).encard :=
          Set.encard_le_encard hPsubset
        _ ≤ C.encard := Set.encard_image_le pattern C
    exact_mod_cast hcard
  exact le_antisymm hupper hlower

/-- Realized depth-n occupancies are exactly the nonempty
subsets of the finite word alphabet.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialOccupancy_range_patterns (n : ℕ) :
    ∀ S : Finset (FactorialWord n),
      S ∈ factorialNonemptyPatterns n ↔
        ∃ K : FactorialHyperspace,
          factorialOccupancy n K = S := by
  classical
  intro S
  simp only [factorialNonemptyPatterns, Finset.mem_erase,
    Finset.mem_univ, and_true]
  constructor
  · intro h
    exact factorialOccupancy_represented n S
      (Finset.nonempty_iff_ne_empty.mpr h)
  · rintro ⟨K, hK⟩
    intro hS
    exact (factorialOccupancy_nonempty n K).ne_empty (hK.trans hS)

/-- The lower and upper Hausdorff occupancy-distance
estimates identify an open ball with its depth-n pattern.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialHyperspace_ball_eq_pattern_of_bounds
    (n : ℕ) (R : ℝ) (hlo : factorialScale n < R)
    (hlower :
      ∀ K L : FactorialHyperspace,
        factorialOccupancy n K ≠ factorialOccupancy n L →
          R ≤ dist K L)
    (K : FactorialHyperspace) :
    Metric.ball K R =
      {L | factorialOccupancy n L = factorialOccupancy n K} :=
  ball_eq_pattern_of_bounds (factorialOccupancy n)
    (factorialScale n) R hlo
    (factorialHyperspace_dist_le_of_same_pattern n) hlower K

/-- An open Hausdorff ball whose radius lies between consecutive
factorial scales is exactly its finer occupancy class.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialHyperspace_ball_eq_pattern_of_gap
    (n : ℕ) (R : ℝ)
    (hlo : factorialScale (n + 1) < R)
    (hhi : R ≤ factorialScale n)
    (K : FactorialHyperspace) :
    Metric.ball K R =
      {L | factorialOccupancy (n + 1) L =
        factorialOccupancy (n + 1) K} := by
  apply factorialHyperspace_ball_eq_pattern_of_bounds
    (n + 1) R hlo
  · intro U V hneq
    exact hhi.trans
      (factorialHyperspace_scale_le_of_diff_pattern n U V hneq)

/-- Two next-level realizations witness the actual diameter
of a depth-n occupancy ball using the canonical factorial parent.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialHyperspace_ball_pattern_ediam_of_next_level
    (n : ℕ) (R : ℝ) (hlo : factorialScale n < R)
    (hball :
      ∀ K : FactorialHyperspace,
        Metric.ball K R =
          {L | factorialOccupancy n L = factorialOccupancy n K})
    (K : FactorialHyperspace) :
    Metric.ediam (Metric.ball K R) =
      ENNReal.ofReal (factorialScale n) := by
  classical
  obtain ⟨L, hsame, hdiff⟩ :=
    exists_nextOccupancy_variation
      (factorialOccupancy n)
      (factorialOccupancy (n + 1))
      (factorialParentWord n)
      (fun U => factorialOccupancy_nonempty (n + 1) U)
      (fun U => factorialOccupancy_parent n U)
      (factorialOccupancy_represented (n + 1))
      (fun b => factorialParentWord_branch n b) K
  exact ediam_ball_eq_of_pattern_witness
    (factorialOccupancy n) K R (factorialScale n)
    ((factorialScale_pos n).trans hlo) (hball K)
    (factorialHyperspace_dist_le_of_same_pattern n)
    ⟨L, hsame,
      factorialHyperspace_firstDifferentOccupancy n K L
        hsame.symm hdiff.symm⟩

/-- At an open radius between consecutive factorial scales,
the actual diameter equals the finer scale.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialHyperspace_ball_pattern_ediam_of_gap
    (n : ℕ) (R : ℝ)
    (hlo : factorialScale (n + 1) < R)
    (hhi : R ≤ factorialScale n)
    (K : FactorialHyperspace) :
    Metric.ediam (Metric.ball K R) =
      ENNReal.ofReal (factorialScale (n + 1)) :=
  factorialHyperspace_ball_pattern_ediam_of_next_level
    (n + 1) R hlo
    (fun U => factorialHyperspace_ball_eq_pattern_of_gap
      n R hlo hhi U) K

/-- An open radius with depth-n occupancy classes has
covering number 2^(D_n)-1, even with external centers.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialHyperspace_openCoveringNumber_of_patterns
    (n : ℕ) (R : ℝ)
    (hball :
      ∀ K : FactorialHyperspace,
        Metric.ball K R =
          {L | factorialOccupancy n L = factorialOccupancy n K}) :
    openBallCoveringNumber (Set.univ : Set FactorialHyperspace) R =
      ((2 ^ factorialWordCount n - 1 : ℕ) : ℝ≥0∞) := by
  classical
  have hrange := factorialOccupancy_range_patterns n
  have hcount :=
    openBallCoveringNumber_eq_card_of_patterns
      (factorialOccupancy n)
      (factorialNonemptyPatterns n) R hrange hball
  simpa only [factorialNonemptyPatterns_card n] using hcount

/-- Open balls of radius between adjacent factorial scales
cover the hyperspace with precisely the finer occupancy count.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialHyperspace_openCoveringNumber_of_gap
    (n : ℕ) (R : ℝ)
    (hlo : factorialScale (n + 1) < R)
    (hhi : R ≤ factorialScale n) :
    openBallCoveringNumber (Set.univ : Set FactorialHyperspace) R =
      ((2 ^ factorialWordCount (n + 1) - 1 : ℕ) : ℝ≥0∞) := by
  apply factorialHyperspace_openCoveringNumber_of_patterns (n + 1) R
  intro K
  exact factorialHyperspace_ball_eq_pattern_of_gap n R hlo hhi K

private theorem factorialScale_succ_lt_quarter
    (n : ℕ) (hn : 2 ≤ n) :
    factorialScale (n + 1) < factorialScale n / 4 := by
  have hzero : n ≠ 0 := by omega
  have hfact : 2 ≤ n.factorial :=
    hn.trans (Nat.self_le_factorial n)
  have hmul : 2 < n * n.factorial := by
    have hfour : 4 ≤ n * n.factorial := by
      calc
        4 = 2 * 2 := by norm_num
        _ ≤ n * n.factorial := Nat.mul_le_mul hn hfact
    omega
  have hsmall :
      (1 / 2 : ℝ) ^ (n * n.factorial) <
        (1 / 2 : ℝ) ^ 2 :=
    pow_lt_pow_right_of_lt_one₀
      (by norm_num) (by norm_num) hmul
  have hsucc :
      factorialScale (n + 1) =
        (1 / 2 : ℝ) ^ (n + 1).factorial := by
    simp [factorialScale]
  have hcurrent :
      factorialScale n = (1 / 2 : ℝ) ^ n.factorial := by
    simp [factorialScale, hzero]
  have hexp :
      (n + 1) * n.factorial =
        n.factorial + n * n.factorial := by ring
  rw [hsucc, hcurrent, Nat.factorial_succ, hexp, pow_add]
  calc
    (1 / 2 : ℝ) ^ n.factorial *
        (1 / 2 : ℝ) ^ (n * n.factorial) <
      (1 / 2 : ℝ) ^ n.factorial * (1 / 2 : ℝ) ^ 2 :=
        mul_lt_mul_of_pos_left hsmall (by positivity)
    _ = (1 / 2 : ℝ) ^ n.factorial / 4 := by
        norm_num
        ring

/-- Quarter-scale open balls use depth n+1 and exactly
2^(D_(n+1))-1 centers, with no occupancy hypotheses.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialHyperspace_openCoveringNumber_at_quarter_scale
    (n : ℕ) (hn : 2 ≤ n) :
    openBallCoveringNumber
      (Set.univ : Set FactorialHyperspace)
      (factorialScale n / 4) =
      ((2 ^ factorialWordCount (n + 1) - 1 : ℕ) : ℝ≥0∞) := by
  have hlo :
      factorialScale (n + 1) < factorialScale n / 4 :=
    factorialScale_succ_lt_quarter n hn
  have hhi : factorialScale n / 4 ≤ factorialScale n := by
    have hp := factorialScale_pos n
    linarith
  exact factorialHyperspace_openCoveringNumber_of_gap
    n (factorialScale n / 4) hlo hhi

/-- Unbounded weighted counts along radii approaching
zero imply jump upper Minkowski dimension at least one.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem one_le_jumpUpperMinkowskiDimension_of_scale_growth
    {H : Type*} [MetricSpace H]
    (S : Set H) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)))
    (hgrowth : ∀ s : ℝ, 0 < s → s < 1 →
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        (1 : ℝ≥0∞) ≤ openBallCoveringNumber S (ε n) *
          jumpPowerWeight s (ENNReal.ofReal (ε n))) :
    (1 : ℝ≥0∞) ≤ jumpUpperMinkowskiDimension S := by
  unfold jumpUpperMinkowskiDimension
  refine le_iInf fun s => le_iInf fun hs => le_iInf fun hz => ?_
  have hsge : (1 : ℝ) ≤ s := by
    by_contra hnot
    have hslt : s < 1 := lt_of_not_ge hnot
    have hlim :
        limsup (fun e : ℝ =>
          openBallCoveringNumber S e *
            jumpPowerWeight s (ENNReal.ofReal e))
          (𝓝[>] (0 : ℝ)) < (1 : ℝ≥0∞) := by
      rw [hz]
      norm_num
    have heventual :
        ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
          openBallCoveringNumber S e *
            jumpPowerWeight s (ENNReal.ofReal e) < 1 :=
      Filter.eventually_lt_of_limsup_lt hlim
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (hε.eventually heventual)
    obtain ⟨n, hn, hbig⟩ := hgrowth s hs hslt N
    exact (not_lt_of_ge hbig) (hN n hn)
  simpa only [ENNReal.ofReal_one] using
    (ENNReal.ofReal_le_ofReal hsge)

/-- Factorial quarter-scale growth entails the jump
Minkowski lower endpoint once its numerical estimate
has been established.
See Lutz, Lutz and Mayordomo (2023), Theorem 5.2. -/
theorem factorialHyperspace_one_le_jumpMinkowski_of_growth
    (hscale :
      Tendsto (fun n : ℕ => factorialScale n / 4)
        atTop (𝓝[>] (0 : ℝ)))
    (hgrowth : ∀ s : ℝ, 0 < s → s < 1 →
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        (1 : ℝ≥0∞) ≤
          openBallCoveringNumber
            (Set.univ : Set
              (FactorialHyperspace))
            (factorialScale n / 4) *
          jumpPowerWeight s
            (ENNReal.ofReal (factorialScale n / 4))) :
    (1 : ℝ≥0∞) ≤
      jumpUpperMinkowskiDimension
        (Set.univ : Set
          (FactorialHyperspace)) :=
  one_le_jumpUpperMinkowskiDimension_of_scale_growth
    (Set.univ : Set
      (FactorialHyperspace))
    (fun n => factorialScale n / 4) hscale hgrowth

end Kolmogorov.PointToSet
