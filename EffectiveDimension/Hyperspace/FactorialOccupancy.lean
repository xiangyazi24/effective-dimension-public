/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.FactorialMetric
import KolmogorovMathlib.PointToSet.Conformal.TheoremE.ActualDiameterBounds
import Mathlib.Data.Fintype.Powerset
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.NormNum

/-!
# Finite-level occupancy of the factorial hyperspace

The factorial-product coordinates start at zero. The first branching
factor is two and the first distance scale is one.

The occupancy of a nonempty compact set is a nonempty finite collection
of words. Matching occupancy controls its Hausdorff distance; the first
level at which occupancy differs determines the distance exactly.
These are the finite-level geometric ingredients for
Lutz–Lutz–Mayordomo, Theorem 5.2.
-/

namespace Kolmogorov.PointToSet

open TopologicalSpace Metric
open scoped Topology ENNReal

noncomputable section

/-- A finite factorial word on coordinates strictly below n,
with the indexing used in Lutz–Lutz–Mayordomo, Theorem 5.2. -/
abbrev FactorialWord (n : ℕ) : Type :=
  ∀ j : Fin n, Fin (factorialBranching j.1)

/-- The initial word of a point of the factorial product, using the
coordinate convention in Lutz–Lutz–Mayordomo, Theorem 5.2. -/
def factorialPrefix (n : ℕ) (x : FactorialProduct) :
    FactorialWord n :=
  fun j => x j.1

/-- The number of factorial words at depth n, equal to the product
of the first n branching factors in the factorial construction for
Lutz–Lutz–Mayordomo, Theorem 5.2. -/
def factorialWordCount (n : ℕ) : ℕ :=
  Fintype.card (FactorialWord n)

/-- The word count agrees with the upstream factorial cylinder count,
Lutz–Lutz–Mayordomo, Theorem 5.2. -/
theorem factorialWordCount_eq_factorialCylinderCount
    (n : ℕ) :
    factorialWordCount n = factorialCylinderCount n := by
  classical
  simpa [factorialWordCount, FactorialWord, factorialCylinderCount,
    Fintype.card_pi] using
      (Fin.prod_univ_eq_prod_range
        (fun j => factorialBranching j) n)

/-- At depth zero there is one empty word,
Lutz–Lutz–Mayordomo, Theorem 5.2. -/
@[simp] theorem factorialWordCount_zero :
    factorialWordCount 0 = 1 := by
  rw [factorialWordCount_eq_factorialCylinderCount]
  simp [factorialCylinderCount]

/-- At depth one there are exactly two words,
Lutz–Lutz–Mayordomo, Theorem 5.2. -/
@[simp] theorem factorialWordCount_one :
    factorialWordCount 1 = 2 := by
  rw [factorialWordCount_eq_factorialCylinderCount]
  norm_num [factorialCylinderCount, factorialBranching]

/-- The factorial word count satisfies the product recursion,
Lutz–Lutz–Mayordomo, Theorem 5.2. -/
theorem factorialWordCount_succ (n : ℕ) :
    factorialWordCount (n + 1) =
      factorialWordCount n * factorialBranching n := by
  simp [factorialWordCount_eq_factorialCylinderCount,
    factorialCylinderCount, Finset.prod_range_succ]

/-- The number of nonempty subsets of all depth-n factorial words,
Lutz–Lutz–Mayordomo, Theorem 5.2. -/
def factorialPatternCount (n : ℕ) : ℕ :=
  2 ^ factorialWordCount n - 1

/-- The finite nonempty occupancy patterns at depth n of the
factorial hyperspace in Lutz–Lutz–Mayordomo, Theorem 5.2. -/
abbrev FactorialPattern (n : ℕ) : Type :=
  {S : Finset (FactorialWord n) // S.Nonempty}

/-- The exact number of nonempty occupancy patterns is
2^(D_n)-1, Lutz–Lutz–Mayordomo, Theorem 5.2. -/
theorem factorialPattern_card (n : ℕ) :
    Fintype.card (FactorialPattern n) =
      factorialPatternCount n := by
  classical
  let U : Finset (Finset (FactorialWord n)) :=
    (Finset.univ : Finset (FactorialWord n)).powerset
  have hU : U = Finset.univ := by
    ext S
    simp [U]
  have hfilter :
      (U.filter (fun S : Finset (FactorialWord n) => S.Nonempty)) =
        U.erase ∅ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hSU, hS⟩
      exact ⟨Finset.nonempty_iff_ne_empty.mp hS, hSU⟩
    · rintro ⟨hne, hSU⟩
      exact ⟨hSU, Finset.nonempty_iff_ne_empty.mpr hne⟩
  have hsub :
      Fintype.card (FactorialPattern n) =
        (U.filter (fun S : Finset (FactorialWord n) => S.Nonempty)).card := by
    change Fintype.card {S : Finset (FactorialWord n) // S.Nonempty} =
      (U.filter (fun S : Finset (FactorialWord n) => S.Nonempty)).card
    rw [hU]
    exact Fintype.card_subtype _
  have hempty : (∅ : Finset (FactorialWord n)) ∈ U := by
    simp [U]
  have hUcard : U.card = 2 ^ factorialWordCount n := by
    calc
      U.card =
          2 ^ (Finset.univ : Finset (FactorialWord n)).card := by
        dsimp [U]
        exact Finset.card_powerset _
      _ = 2 ^ factorialWordCount n := rfl
  calc
    Fintype.card (FactorialPattern n) =
        (U.filter (fun S : Finset (FactorialWord n) => S.Nonempty)).card := hsub
    _ = (U.erase ∅).card := congrArg Finset.card hfilter
    _ = U.card - 1 := Finset.card_erase_of_mem hempty
    _ = 2 ^ factorialWordCount n - 1 := by rw [hUcard]
    _ = factorialPatternCount n := rfl

/-- All depth-n words realized by some member of a nonempty
compact set, Lutz–Lutz–Mayordomo, Theorem 5.2. -/
def factorialOccupancy (n : ℕ) (K : FactorialHyperspace) :
    Finset (FactorialWord n) := by
  classical
  exact Finset.univ.filter
    (fun w : FactorialWord n =>
      ∃ x ∈ (K : Set FactorialProduct),
        factorialPrefix n x = w)

/-- Membership in the occupancy finset is realized by a point of
the compact set, Lutz–Lutz–Mayordomo, Theorem 5.2. -/
theorem mem_factorialOccupancy
    (n : ℕ) (K : FactorialHyperspace) (w : FactorialWord n) :
    w ∈ factorialOccupancy n K ↔
      ∃ x ∈ (K : Set FactorialProduct),
        factorialPrefix n x = w := by
  classical
  simp [factorialOccupancy]

/-- Each point of a compact set realizes its own word, as in
Lutz–Lutz–Mayordomo, Theorem 5.2. -/
theorem factorialPrefix_mem
    (n : ℕ) (K : FactorialHyperspace)
    (x : FactorialProduct) (hx : x ∈ (K : Set FactorialProduct)) :
    factorialPrefix n x ∈ factorialOccupancy n K :=
  (mem_factorialOccupancy n K _).2 ⟨x, hx, rfl⟩

/-- Every nonempty compact set has a nonempty occupancy pattern,
Lutz–Lutz–Mayordomo, Theorem 5.2. -/
theorem factorialOccupancy_nonempty
    (n : ℕ) (K : FactorialHyperspace) :
    (factorialOccupancy n K).Nonempty := by
  obtain ⟨x, hx⟩ := K.nonempty
  exact ⟨factorialPrefix n x, factorialPrefix_mem n K x hx⟩

/-- Extend a finite factorial word to a full product point by
choosing coordinate zero above the word,
Lutz–Lutz–Mayordomo, Theorem 5.2. -/
def factorialWordExtend
    (n : ℕ) (w : FactorialWord n) : FactorialProduct :=
  fun j =>
    if h : j < n then w ⟨j, h⟩
    else ⟨0, factorialBranching_pos j⟩

/-- The extension of a factorial word has that word as its prefix,
Lutz–Lutz–Mayordomo, Theorem 5.2. -/
@[simp] theorem factorialPrefix_extend
    (n : ℕ) (w : FactorialWord n) :
    factorialPrefix n (factorialWordExtend n w) = w := by
  funext j
  simp [factorialPrefix, factorialWordExtend, j.isLt]

/-- A nonempty finite collection of words is represented by a finite,
nonempty compact subset of the factorial product,
Lutz–Lutz–Mayordomo, Theorem 5.2. -/
def factorialPatternCompact
    (n : ℕ) (S : Finset (FactorialWord n))
    (hS : S.Nonempty) : FactorialHyperspace :=
  { carrier := factorialWordExtend n '' (S : Set (FactorialWord n))
    isCompact' :=
      (S.finite_toSet.image (factorialWordExtend n)).isCompact
    nonempty' := by
      obtain ⟨w, hw⟩ := hS
      exact ⟨factorialWordExtend n w, w, hw, rfl⟩ }

/-- The finite compact representation realizes exactly its chosen
occupancy pattern, Lutz–Lutz–Mayordomo, Theorem 5.2. -/
theorem factorialOccupancy_patternCompact
    (n : ℕ) (S : Finset (FactorialWord n)) (hS : S.Nonempty) :
    factorialOccupancy n (factorialPatternCompact n S hS) = S := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨x, hx, hword⟩ :=
      (mem_factorialOccupancy n _ _).1 hw
    change x ∈ factorialWordExtend n '' (S : Set (FactorialWord n)) at hx
    obtain ⟨v, hv, hvx⟩ := hx
    have heq : v = w := by
      calc
        v = factorialPrefix n (factorialWordExtend n v) :=
          (factorialPrefix_extend n v).symm
        _ = factorialPrefix n x := congrArg (factorialPrefix n) hvx
        _ = w := hword
    simpa [heq] using hv
  · intro hw
    exact (mem_factorialOccupancy n _ _).2
      ⟨factorialWordExtend n w, ⟨w, hw, rfl⟩,
        factorialPrefix_extend n w⟩

/-- Every nonempty depth-n occupancy pattern is realized by a
nonempty finite compact set, Lutz–Lutz–Mayordomo, Theorem 5.2. -/
theorem factorialOccupancy_represented
    (n : ℕ) (S : Finset (FactorialWord n)) (hS : S.Nonempty) :
    ∃ K : FactorialHyperspace, factorialOccupancy n K = S :=
  ⟨factorialPatternCompact n S hS,
    factorialOccupancy_patternCompact n S hS⟩

/-- Equal depth-n prefixes force the base-space distance to be
at most the n-th factorial scale,
Lutz–Lutz–Mayordomo, Theorem 5.2. -/
private theorem factorialDist_le_of_prefix_eq
    (n : ℕ) (x y : FactorialProduct)
    (h : factorialPrefix n x = factorialPrefix n y) :
    dist x y ≤ factorialScale n := by
  classical
  by_cases hxy : x = y
  · subst y
    simpa using (factorialScale_pos n).le
  · have hex : ∃ k, x k ≠ y k := Function.ne_iff.mp hxy
    have hminimal : ∀ k < Nat.find hex, x k = y k := by
      intro k hk
      exact not_not.mp (Nat.find_min hex hk)
    have hdepth : n ≤ Nat.find hex := by
      by_contra hbad
      have hk : Nat.find hex < n := Nat.lt_of_not_ge hbad
      have heq : x (Nat.find hex) = y (Nat.find hex) := by
        have hh := congrFun h ⟨Nat.find hex, hk⟩
        exact hh
      exact (Nat.find_spec hex) heq
    rw [factorialProduct_first_difference x y
      (Nat.find hex) hminimal (Nat.find_spec hex)]
    exact factorialScale_antitone hdepth

/-- A difference among the first n+1 coordinates forces a distance
at least the n-th factorial scale,
Lutz–Lutz–Mayordomo, Theorem 5.2. -/
private theorem factorialScale_le_dist_of_prefix_ne
    (n : ℕ) (x y : FactorialProduct)
    (h : factorialPrefix (n + 1) x ≠ factorialPrefix (n + 1) y) :
    factorialScale n ≤ dist x y := by
  classical
  have hdiff : ∃ j : Fin (n + 1), x j.1 ≠ y j.1 := by
    by_contra hnone
    apply h
    funext j
    by_contra hj
    exact hnone ⟨j, hj⟩
  obtain ⟨j, hj⟩ := hdiff
  have hxy : x ≠ y := by
    intro hxy
    subst y
    exact hj rfl
  have hex : ∃ k, x k ≠ y k := Function.ne_iff.mp hxy
  have hminimal : ∀ k < Nat.find hex, x k = y k := by
    intro k hk
    exact not_not.mp (Nat.find_min hex hk)
  have hindex : Nat.find hex ≤ n :=
    (Nat.find_le hj).trans (Nat.lt_succ_iff.mp j.isLt)
  rw [factorialProduct_first_difference x y
    (Nat.find hex) hminimal (Nat.find_spec hex)]
  exact factorialScale_antitone hindex

/-- Matching depth-n occupancy bounds the Hausdorff distance by
the n-th factorial scale, Lutz–Lutz–Mayordomo, Theorem 5.2. -/
theorem factorialHyperspace_dist_le_of_same_pattern
    (n : ℕ) (K L : FactorialHyperspace)
    (hsame : factorialOccupancy n K = factorialOccupancy n L) :
    dist K L ≤ factorialScale n := by
  rw [factorialHyperspace_dist]
  refine Metric.hausdorffDist_le_of_mem_dist
    (factorialScale_pos n).le ?_ ?_
  · intro x hx
    have hw : factorialPrefix n x ∈ factorialOccupancy n L := by
      rw [← hsame]
      exact factorialPrefix_mem n K x hx
    obtain ⟨y, hy, hprefix⟩ :=
      (mem_factorialOccupancy n L _).1 hw
    exact ⟨y, hy,
      factorialDist_le_of_prefix_eq n x y hprefix.symm⟩
  · intro y hy
    have hw : factorialPrefix n y ∈ factorialOccupancy n K := by
      rw [hsame]
      exact factorialPrefix_mem n L y hy
    obtain ⟨x, hx, hprefix⟩ :=
      (mem_factorialOccupancy n K _).1 hw
    exact ⟨x, hx,
      factorialDist_le_of_prefix_eq n y x hprefix.symm⟩

/-- A word occupied by K but not L at depth n+1 forces the
Hausdorff distance to be at least the n-th scale,
Lutz–Lutz–Mayordomo, Theorem 5.2. -/
private theorem factorialHyperspace_dist_lower_of_missing
    (n : ℕ) (K L : FactorialHyperspace)
    (w : FactorialWord (n + 1))
    (hwK : w ∈ factorialOccupancy (n + 1) K)
    (hwL : w ∉ factorialOccupancy (n + 1) L) :
    factorialScale n ≤ dist K L := by
  obtain ⟨x, hx, hxw⟩ :=
    (mem_factorialOccupancy (n + 1) K w).1 hwK
  have haway : ∀ y ∈ (L : Set FactorialProduct),
      factorialScale n ≤ dist x y := by
    intro y hy
    have hne : factorialPrefix (n + 1) x ≠
        factorialPrefix (n + 1) y := by
      intro heq
      apply hwL
      apply (mem_factorialOccupancy (n + 1) L w).2
      exact ⟨y, hy, heq.symm.trans hxw⟩
    exact factorialScale_le_dist_of_prefix_ne n x y hne
  have hinf : factorialScale n ≤
      Metric.infDist x (L : Set FactorialProduct) :=
    (Metric.le_infDist L.nonempty).2 (fun y hy => haway y hy)
  have hfin : Metric.hausdorffEDist
      (K : Set FactorialProduct) (L : Set FactorialProduct) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      K.nonempty L.nonempty K.isCompact.isBounded L.isCompact.isBounded
  calc
    factorialScale n ≤
        Metric.infDist x (L : Set FactorialProduct) := hinf
    _ ≤ Metric.hausdorffDist
        (K : Set FactorialProduct) (L : Set FactorialProduct) :=
      Metric.infDist_le_hausdorffDist_of_mem hx hfin
    _ = dist K L := (factorialHyperspace_dist K L).symm

/-- Different depth-(n+1) occupancy patterns give Hausdorff
distance at least the n-th factorial scale,
Lutz–Lutz–Mayordomo, Theorem 5.2. -/
theorem factorialHyperspace_scale_le_of_diff_pattern
    (n : ℕ) (K L : FactorialHyperspace)
    (hdiff : factorialOccupancy (n + 1) K ≠
      factorialOccupancy (n + 1) L) :
    factorialScale n ≤ dist K L := by
  classical
  by_cases hsub :
      factorialOccupancy (n + 1) K ⊆
        factorialOccupancy (n + 1) L
  · have hsub' : ¬ factorialOccupancy (n + 1) L ⊆
        factorialOccupancy (n + 1) K := by
      intro h
      exact hdiff (Finset.Subset.antisymm hsub h)
    obtain ⟨w, hwL, hwK⟩ := Finset.not_subset.mp hsub'
    simpa only [dist_comm] using
      (factorialHyperspace_dist_lower_of_missing n L K w hwL hwK)
  · obtain ⟨w, hwK, hwL⟩ := Finset.not_subset.mp hsub
    exact factorialHyperspace_dist_lower_of_missing n K L w hwK hwL

/-- The first different occupancy level determines the exact
Hausdorff distance, Lutz–Lutz–Mayordomo, Theorem 5.2. -/
theorem factorialHyperspace_firstDifferentOccupancy
    (n : ℕ) (K L : FactorialHyperspace)
    (hsame : factorialOccupancy n K = factorialOccupancy n L)
    (hdiff : factorialOccupancy (n + 1) K ≠
      factorialOccupancy (n + 1) L) :
    dist K L = factorialScale n :=
  le_antisymm
    (factorialHyperspace_dist_le_of_same_pattern n K L hsame)
    (factorialHyperspace_scale_le_of_diff_pattern n K L hdiff)

/-- Every compact factorial set occupies the unique empty word at
depth zero, Lutz–Lutz–Mayordomo, Theorem 5.2. -/
theorem factorialOccupancy_zero_eq_univ (K : FactorialHyperspace) :
    factorialOccupancy 0 K = Finset.univ := by
  classical
  ext w
  constructor
  · intro _
    exact Finset.mem_univ w
  · intro _
    obtain ⟨x, hx⟩ := K.nonempty
    apply (mem_factorialOccupancy 0 K w).2
    refine ⟨x, hx, ?_⟩
    funext j
    exact Fin.elim0 j

/-- If two nonempty compact sets are distinct, their Hausdorff
distance is one of the positive factorial scales,
Lutz–Lutz–Mayordomo, Theorem 5.2. -/
theorem factorialHyperspace_dist_eq_scale_of_ne
    (K L : FactorialHyperspace) (hne : K ≠ L) :
    ∃ n : ℕ, dist K L = factorialScale n := by
  classical
  have hpos : 0 < dist K L := dist_pos.mpr hne
  have hex : ∃ k : ℕ,
      factorialOccupancy k K ≠ factorialOccupancy k L := by
    by_contra hnone
    have hsame : ∀ k : ℕ,
        factorialOccupancy k K = factorialOccupancy k L := by
      intro k
      by_contra hd
      exact hnone ⟨k, hd⟩
    obtain ⟨N, hN⟩ := factorialScale_eventually_lt (dist K L) hpos
    have hle :=
      factorialHyperspace_dist_le_of_same_pattern N K L (hsame N)
    exact (not_le_of_gt (hN N le_rfl)) hle
  have hzero : factorialOccupancy 0 K = factorialOccupancy 0 L := by
    rw [factorialOccupancy_zero_eq_univ,
      factorialOccupancy_zero_eq_univ]
  have hfind_pos : 0 < Nat.find hex := by
    by_contra hbad
    have hfind_zero : Nat.find hex = 0 := Nat.eq_zero_of_not_pos hbad
    have hspec := Nat.find_spec hex
    rw [hfind_zero] at hspec
    exact hspec hzero
  let n := Nat.find hex - 1
  have hn : n + 1 = Nat.find hex :=
    Nat.sub_add_cancel hfind_pos
  have hsame : factorialOccupancy n K = factorialOccupancy n L := by
    by_contra hd
    have hnlt : n < Nat.find hex := by
      calc
        n < n + 1 := Nat.lt_succ_self n
        _ = Nat.find hex := hn
    exact (Nat.find_min hex hnlt) hd
  have hdiff : factorialOccupancy (n + 1) K ≠
      factorialOccupancy (n + 1) L := by
    rw [hn]
    exact Nat.find_spec hex
  exact ⟨n, factorialHyperspace_firstDifferentOccupancy n K L hsame hdiff⟩

/-- Every factorial scale is realized by two singleton compact sets
in the hyperspace, Lutz–Lutz–Mayordomo, Theorem 5.2. -/
theorem factorialHyperspace_scale_realized (n : ℕ) :
    ∃ K L : FactorialHyperspace,
      dist K L = factorialScale n := by
  classical
  have : Nontrivial (Fin (factorialBranching n)) :=
    Fin.nontrivial_iff_two_le.mpr (factorialBranching_two_le n)
  obtain ⟨v, hv⟩ := exists_ne (factorialZero n)
  let y : FactorialProduct := Function.update factorialZero n v
  have hy : ∀ k < n, y k = factorialZero k := by
    intro k hk
    exact Function.update_of_ne (Nat.ne_of_lt hk) v factorialZero
  have hyn : y n = v := Function.update_self n v factorialZero
  have hdist : dist factorialZero y = factorialScale n := by
    apply factorialProduct_first_difference factorialZero y n
      (fun k hk => (hy k hk).symm)
    rw [hyn]
    exact hv.symm
  refine ⟨({factorialZero} : FactorialHyperspace),
    ({y} : FactorialHyperspace), ?_⟩
  calc
    dist ({factorialZero} : FactorialHyperspace)
        ({y} : FactorialHyperspace) = dist factorialZero y :=
      (TopologicalSpace.NonemptyCompacts.isometry_singleton
        (α := FactorialProduct)).dist_eq factorialZero y
    _ = factorialScale n := hdist

/-- The exact positive distance spectrum of the factorial
nonempty-compact hyperspace consists of the factorial scales,
Lutz–Lutz–Mayordomo, Theorem 5.2. -/
theorem factorialHyperspace_positive_distance_spectrum :
    {r : ℝ | 0 < r ∧
      ∃ K L : FactorialHyperspace, dist K L = r} =
      Set.range factorialScale := by
  ext r
  constructor
  · rintro ⟨hr, K, L, hKL⟩
    have hne : K ≠ L := by
      intro heq
      subst L
      simp at hKL
      linarith
    obtain ⟨n, hn⟩ :=
      factorialHyperspace_dist_eq_scale_of_ne K L hne
    exact ⟨n, (hKL.symm.trans hn).symm⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨K, L, hKL⟩ := factorialHyperspace_scale_realized n
    exact ⟨factorialScale_pos n, K, L, hKL⟩

end

end Kolmogorov.PointToSet
