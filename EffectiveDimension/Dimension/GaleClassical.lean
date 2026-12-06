/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.AlgorithmicRandomness.Cylinders
import KolmogorovMathlib.MonotoneComplexity.AntichainSum
import KolmogorovMathlib.PointToSet.Conformal.Classical.PackingModifiedBox
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import KolmogorovMathlib.MonotoneComplexity.APrioriAtoms.Mixture
import KolmogorovMathlib.MonotoneComplexity.Dimension.Basic
import KolmogorovMathlib.PointToSet.Conformal.Classical.PackingPointDimension
import EffectiveDimension.Metric.HausdorffEquivalence
import EffectiveDimension.Metric.CantorCoveringNumbers

/-!
# Gales and prefix-antichain bounds on Cantor space

An exact gale satisfies the capital-splitting identity, whereas a supergale
satisfies its inequality. Both have finite initial capital. The discounted
capital of a supergale is a nonnegative tree flow, so the Kraft inequality
follows from the antichain bound for continuous tree semimeasures.

The module proves the Kraft inequality for supergales over arbitrary prefix-free
sets, the level-sum bound, and the first-crossing antichain estimates: the first
words at which the capital reaches a threshold form a prefix-free set that covers
every successful sequence, and their dyadic cost is at most `2^((s-α)N)` times the
root capital. The critical exponents `galeHausdorffDimension` and
`galePackingDimension` are only defined here; their equality with the Hausdorff and
packing dimensions is not proved in this module.

References: Lutz (2003), Lemma 3.3 and Observation 3.4;
Athreya–Hitchcock–Lutz–Mayordomo (2007), Lemma 4.1 and §4.
-/

namespace Kolmogorov

open scoped ENNReal BigOperators

/-- The factor \(2^s\) in a binary \(s\)-gale's capital equation
(Lutz 2003, §3; AHLM 2007, §4). -/
noncomputable def galeScale (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ s)

/-- A binary \(s\)-gale with finite initial capital
(Lutz 2003, §3; AHLM 2007, §4). -/
def IsGale (s : ℝ) (d : BitString → ℝ≥0∞) : Prop :=
  d [] ≠ ⊤ ∧
    ∀ w, d (w ++ [false]) + d (w ++ [true]) = galeScale s * d w

/-- A binary \(s\)-supergale with finite initial capital
(Lutz 2003, §3; AHLM 2007, §4). -/
def IsSupergale (s : ℝ) (d : BitString → ℝ≥0∞) : Prop :=
  d [] ≠ ⊤ ∧
    ∀ w, d (w ++ [false]) + d (w ++ [true]) ≤ galeScale s * d w

/-- Ordinary unbounded-capital success along arbitrarily late prefixes
(Lutz 2003, §3; AHLM 2007, §4). -/
def GaleSucceeds (d : BitString → ℝ≥0∞) (S : CantorSeq) : Prop :=
  ∀ (B N : ℕ), ∃ n : ℕ, N ≤ n ∧
    (B : ℝ≥0∞) ≤ d (cantorPrefix S n)

/-- Eventual unbounded-capital success along all sufficiently long prefixes
(AHLM 2007, §4). -/
def GaleStronglySucceeds (d : BitString → ℝ≥0∞) (S : CantorSeq) : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (B : ℝ≥0∞) ≤ d (cantorPrefix S n)

/-- The critical ordinary-success gale exponent for a subset of Cantor space
(Lutz 2003, Observation 3.4; AHLM 2007, Theorem 4.3). -/
noncomputable def galeHausdorffDimension (X : Set CantorSeq) : ℝ≥0∞ :=
  ⨅ s : ℝ, ⨅ (_ : 0 ≤ s),
    ⨅ (_ : ∃ d : BitString → ℝ≥0∞,
      IsGale s d ∧ ∀ S ∈ X, GaleSucceeds d S),
      ENNReal.ofReal s

/-- The critical strong-success gale exponent for a subset of Cantor space
(AHLM 2007, Theorem 4.4). -/
noncomputable def galePackingDimension (X : Set CantorSeq) : ℝ≥0∞ :=
  ⨅ s : ℝ, ⨅ (_ : 0 ≤ s),
    ⨅ (_ : ∃ d : BitString → ℝ≥0∞,
      IsGale s d ∧ ∀ S ∈ X, GaleStronglySucceeds d S),
      ENNReal.ofReal s

/-- The multiplier of a binary gale is positive
(Lutz 2003, §3). -/
theorem galeScale_pos (s : ℝ) : 0 < galeScale s := by
  unfold galeScale
  exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) s)

/-- The multiplier of a binary gale is nonzero
(Lutz 2003, §3). -/
theorem galeScale_ne_zero (s : ℝ) : galeScale s ≠ 0 :=
  ne_of_gt (galeScale_pos s)

/-- The multiplier of a binary gale is finite
(Lutz 2003, §3). -/
theorem galeScale_ne_top (s : ℝ) : galeScale s ≠ ⊤ := by
  unfold galeScale
  exact ENNReal.ofReal_ne_top

/-- Every exact binary gale is a binary supergale
(Lutz 2003, Observation 3.4; AHLM 2007, Observation 4.2). -/
theorem IsGale.isSupergale {s : ℝ} {d : BitString → ℝ≥0∞}
    (hd : IsGale s d) : IsSupergale s d :=
  ⟨hd.1, fun w => le_of_eq (hd.2 w)⟩

/-- Strong success implies ordinary success
(AHLM 2007, §4). -/
theorem GaleStronglySucceeds.succeeds {d : BitString → ℝ≥0∞}
    {S : CantorSeq} (h : GaleStronglySucceeds d S) : GaleSucceeds d S := by
  intro B N
  obtain ⟨M, hM⟩ := h B
  exact ⟨max N M, Nat.le_max_left _ _, hM _ (Nat.le_max_right _ _)⟩

/-- Each capital is bounded by the root capital multiplied by \(2^{s|w|}\)
(Lutz 2003, §3). -/
theorem IsSupergale.capital_le_root {s : ℝ} {d : BitString → ℝ≥0∞}
    (hd : IsSupergale s d) (w : BitString) :
    d w ≤ (galeScale s) ^ w.length * d [] := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    calc
      d (w ++ [b]) ≤ galeScale s * d w := by
        cases b
        · exact le_trans le_self_add (hd.2 w)
        · exact le_trans le_add_self (hd.2 w)
      _ ≤ galeScale s * ((galeScale s) ^ w.length * d []) :=
        mul_le_mul' le_rfl ih
      _ = (galeScale s) ^ (w ++ [b]).length * d [] := by
        simp only [List.length_append, List.length_singleton, pow_succ]
        ac_rfl

/-- Finite initial capital makes every binary-supergale capital finite
(Lutz 2003, §3; AHLM 2007, §4). -/
theorem IsSupergale.capital_ne_top {s : ℝ} {d : BitString → ℝ≥0∞}
    (hd : IsSupergale s d) (w : BitString) : d w ≠ ⊤ :=
  ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (galeScale_ne_top s)) hd.1)
    (hd.capital_le_root w)

/-- The normalized capital at a word, obtained by discounting each
successive bit by the inverse of the capital multiplier
(Lutz 2003, Lemma 3.3). -/
private noncomputable def discountedCapital
    (c : ℝ≥0∞) (d : BitString → ℝ≥0∞) (w : BitString) : ℝ≥0∞ :=
  d w * (c⁻¹) ^ w.length

/-- Discounting a supergale gives a tree mass whose two children sum to
at most the mass at their parent (AHLM 2007, Lemma 4.1). -/
private theorem discountedCapital_children_le
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hcTop : c ≠ ⊤)
    {d : BitString → ℝ≥0∞}
    (hd : ∀ w, d (w ++ [false]) + d (w ++ [true]) ≤ c * d w)
    (w : BitString) :
    discountedCapital c d (w ++ [false]) +
      discountedCapital c d (w ++ [true]) ≤ discountedCapital c d w := by
  have hcancel : c * c⁻¹ = 1 := ENNReal.mul_inv_cancel hc0 hcTop
  unfold discountedCapital
  simp only [List.length_append, List.length_singleton, pow_succ]
  calc
    d (w ++ [false]) * ((c⁻¹) ^ w.length * c⁻¹) +
        d (w ++ [true]) * ((c⁻¹) ^ w.length * c⁻¹)
        = (d (w ++ [false]) + d (w ++ [true])) *
            ((c⁻¹) ^ w.length * c⁻¹) := by rw [add_mul]
    _ ≤ (c * d w) * ((c⁻¹) ^ w.length * c⁻¹) :=
      mul_le_mul' (hd w) le_rfl
    _ = d w * (c⁻¹) ^ w.length := by
      calc
        (c * d w) * ((c⁻¹) ^ w.length * c⁻¹)
            = (c * c⁻¹) * (d w * (c⁻¹) ^ w.length) := by ac_rfl
        _ = d w * (c⁻¹) ^ w.length := by simp [hcancel]

/-- A nonnegative tree mass with zero root and child-mass monotonicity
vanishes on every word (Lutz 2003, Lemma 3.3). -/
private theorem treeMass_zero_of_root_zero
    {a : BitString → ℝ≥0∞}
    (ha : ∀ w, a (w ++ [false]) + a (w ++ [true]) ≤ a w)
    (hzero : a [] = 0) (w : BitString) : a w = 0 := by
  induction w using List.reverseRecOn with
  | nil => exact hzero
  | append_singleton w b ih =>
    have hchild : a (w ++ [b]) ≤ a w := by
      cases b
      · exact le_trans le_self_add (ha w)
      · exact le_trans le_add_self (ha w)
    exact le_antisymm (by simpa [ih] using hchild) bot_le

/-- Any finite-root nonnegative tree mass satisfies the generalized Kraft
inequality on a prefix antichain. The proof normalizes by the root
when it is positive and uses the continuous-tree-semimeasure antichain theorem
(Lutz 2003, Lemma 3.3; AHLM 2007, Lemma 4.1). -/
private theorem treeMass_tsum_antichain_le
    {a : BitString → ℝ≥0∞} (hroot : a [] ≠ ⊤)
    (ha : ∀ w, a (w ++ [false]) + a (w ++ [true]) ≤ a w)
    (S : Set BitString) (hS : IsPrefixFree S) :
    (∑' w : S, a (w : BitString)) ≤ a [] := by
  classical
  by_cases hzero : a [] = 0
  · have hz : ∀ w, a w = 0 := treeMass_zero_of_root_zero ha hzero
    simp [hz]
  · have hnorm : IsContinuousTreeSemimeasure
        (fun w => a w * (a [])⁻¹) := by
      constructor
      · simpa using (ENNReal.mul_inv_cancel hzero hroot)
      · intro w
        change a (w ++ [false]) * (a [])⁻¹ +
          a (w ++ [true]) * (a [])⁻¹ ≤ a w * (a [])⁻¹
        rw [← add_mul]
        exact mul_le_mul' (ha w) le_rfl
    have hsum : (∑' w : S, a (w : BitString) * (a [])⁻¹) ≤ 1 :=
      hnorm.tsum_antichain_le S (fun _ hy _ hz hyz => hS hy hz hyz)
    have hcancel : a [] * (a [])⁻¹ = 1 :=
      ENNReal.mul_inv_cancel hzero hroot
    calc
      (∑' w : S, a (w : BitString)) =
          a [] * (∑' w : S, a (w : BitString) * (a [])⁻¹) := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro w
        calc
          a (w : BitString) =
              (a [] * (a [])⁻¹) * a (w : BitString) := by
            rw [hcancel, one_mul]
          _ = a [] * (a (w : BitString) * (a [])⁻¹) := by ac_rfl
      _ ≤ a [] * 1 := mul_le_mul' le_rfl hsum
      _ = a [] := mul_one _

/-- The finite-antichain form of the generalized Kraft bound
(Lutz 2003, Lemma 3.3; AHLM 2007, Lemma 4.1). -/
private theorem treeMass_sum_antichain_le
    {a : BitString → ℝ≥0∞} (hroot : a [] ≠ ⊤)
    (ha : ∀ w, a (w ++ [false]) + a (w ++ [true]) ≤ a w)
    (F : Finset BitString) (hF : IsPrefixFree (F : Set BitString)) :
    (∑ w ∈ F, a w) ≤ a [] := by
  have h := treeMass_tsum_antichain_le hroot ha (F : Set BitString) hF
  have hsum : (∑ w ∈ F, a w) =
      ∑' w : (F : Set BitString), a (w : BitString) := by
    have hfinite : (∑ w ∈ F, a w) =
        ∑ w ∈ Finset.univ (α := F), a w :=
      (Finset.sum_attach F a).symm
    rw [hfinite]
    exact (tsum_eq_sum
      (fun (w : F) hw => (hw (Finset.mem_univ w)).elim)).symm
  rwa [hsum]

/-- Generalized Kraft inequality for any finite-root binary supergale
and arbitrary prefix-free set, including infinite sets
(Lutz 2003, Lemma 3.3; AHLM 2007, Lemma 4.1). -/
theorem IsSupergale.kraft_antichain {s : ℝ} {d : BitString → ℝ≥0∞}
    (hd : IsSupergale s d) (S : Set BitString) (hS : IsPrefixFree S) :
    (∑' w : S, d (w : BitString) *
      ((galeScale s)⁻¹) ^ (w : BitString).length) ≤ d [] := by
  have hroot : discountedCapital (galeScale s) d [] ≠ ⊤ := by
    simpa [discountedCapital] using hd.1
  have hchildren : ∀ w,
      discountedCapital (galeScale s) d (w ++ [false]) +
        discountedCapital (galeScale s) d (w ++ [true]) ≤
          discountedCapital (galeScale s) d w :=
    discountedCapital_children_le (galeScale_ne_zero s) (galeScale_ne_top s) hd.2
  have hbound := treeMass_tsum_antichain_le hroot hchildren S hS
  simpa [discountedCapital] using hbound

/-- The capital sum over the length-\(n\) binary words is at most
\(2^{sn}\) times the root capital
(Lutz 2003, Lemma 3.3; AHLM 2007, Lemma 4.1). -/
theorem IsSupergale.level_sum_le {s : ℝ} {d : BitString → ℝ≥0∞}
    (hd : IsSupergale s d) (n : ℕ) :
    (∑ w ∈ (exactLengthPrograms n).toFinset, d w) ≤
      (galeScale s) ^ n * d [] := by
  classical
  let c : ℝ≥0∞ := galeScale s
  let F : Finset BitString := (exactLengthPrograms n).toFinset
  change (∑ w ∈ F, d w) ≤ c ^ n * d []
  have hc0 : c ≠ 0 := galeScale_ne_zero s
  have hcTop : c ≠ ⊤ := galeScale_ne_top s
  have hlen : ∀ w ∈ F, w.length = n := by
    intro w hw
    exact exactLengthPrograms_length_eq n w (by simpa [F] using hw)
  have hF : IsPrefixFree (F : Set BitString) := by
    intro x hx y hy hxy
    exact hxy.eq_of_length
      ((hlen x (by simpa using hx)).trans
        (hlen y (by simpa using hy)).symm)
  have hroot : discountedCapital c d [] ≠ ⊤ := by
    simpa [discountedCapital] using hd.1
  have hchildren : ∀ w,
      discountedCapital c d (w ++ [false]) +
        discountedCapital c d (w ++ [true]) ≤
          discountedCapital c d w :=
    discountedCapital_children_le hc0 hcTop hd.2
  have hbound := treeMass_sum_antichain_le hroot hchildren F hF
  have hdiscount : (∑ w ∈ F, d w * (c⁻¹) ^ n) ≤ d [] := by
    calc
      (∑ w ∈ F, d w * (c⁻¹) ^ n) =
          ∑ w ∈ F, discountedCapital c d w := by
        apply Finset.sum_congr rfl
        intro w hw
        change d w * (c⁻¹) ^ n = d w * (c⁻¹) ^ w.length
        rw [hlen w hw]
      _ ≤ discountedCapital c d [] := hbound
      _ = d [] := by simp [discountedCapital]
  have hcancel : c⁻¹ * c = 1 := ENNReal.inv_mul_cancel hc0 hcTop
  have hpow : (c⁻¹) ^ n * c ^ n = 1 := by
    rw [← mul_pow, hcancel, one_pow]
  calc
    (∑ w ∈ F, d w) =
        (∑ w ∈ F, d w * (c⁻¹) ^ n) * c ^ n := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro w _
      rw [mul_assoc, hpow, mul_one]
    _ ≤ d [] * c ^ n := mul_le_mul' hdiscount le_rfl
    _ = c ^ n * d [] := mul_comm _ _


open Filter
open scoped Topology

/-- The first words at which a path's capital reaches a given threshold
after a prescribed length. These frontiers are the stopping antichains
used in the gale proof of AHLM (2007), Theorem 4.3. -/
def firstCrossingWords
    (d : BitString → ℝ≥0∞) (B N : ℕ) : Set BitString :=
  {w | N ≤ w.length ∧ (B : ℝ≥0∞) ≤ d w ∧
    ∀ v : BitString, v <+: w → N ≤ v.length →
      v.length < w.length → ¬ (B : ℝ≥0∞) ≤ d v}

/-- First-crossing words form a prefix antichain, as in the
stopping-time argument of AHLM (2007), Theorem 4.3. -/
theorem firstCrossingWords_prefixFree
    (d : BitString → ℝ≥0∞) (B N : ℕ) :
    IsPrefixFree (firstCrossingWords d B N) := by
  intro u hu v hv huv
  change N ≤ u.length ∧ (B : ℝ≥0∞) ≤ d u ∧
    (∀ z : BitString, z <+: u → N ≤ z.length →
      z.length < u.length → ¬ (B : ℝ≥0∞) ≤ d z) at hu
  change N ≤ v.length ∧ (B : ℝ≥0∞) ≤ d v ∧
    (∀ z : BitString, z <+: v → N ≤ z.length →
      z.length < v.length → ¬ (B : ℝ≥0∞) ≤ d z) at hv
  by_contra hne
  have hlt : u.length < v.length := by
    have hle : u.length ≤ v.length := huv.length_le
    exact lt_of_le_of_ne hle
      (fun heq => hne (huv.eq_of_length heq))
  exact (hv.2.2 u huv hu.1 hlt) hu.2.1

/-- A successful path meets a first-crossing cylinder after
every prescribed length. This is the stopping-prefix lemma in the
Hausdorff-dimension gale characterization of AHLM (2007),
Theorem 4.3. -/
theorem GaleSucceeds.exists_firstCrossingWord
    {d : BitString → ℝ≥0∞} {S : CantorSeq}
    (h : GaleSucceeds d S) (B N : ℕ) :
    ∃ w : BitString, w ∈ firstCrossingWords d B N ∧
      IsCantorPrefix w S := by
  classical
  have hex : ∃ n : ℕ, N ≤ n ∧
      (B : ℝ≥0∞) ≤ d (cantorPrefix S n) := h B N
  let n : ℕ := Nat.find hex
  have hn : N ≤ n ∧ (B : ℝ≥0∞) ≤ d (cantorPrefix S n) :=
    Nat.find_spec hex
  refine ⟨cantorPrefix S n, ?_, ?_⟩
  · change N ≤ (cantorPrefix S n).length ∧
      (B : ℝ≥0∞) ≤ d (cantorPrefix S n) ∧
      (∀ v : BitString, v <+: cantorPrefix S n →
        N ≤ v.length → v.length < (cantorPrefix S n).length →
        ¬ (B : ℝ≥0∞) ≤ d v)
    refine ⟨by simpa using hn.1, hn.2, ?_⟩
    intro v hv hNv hlt
    have hlen : v.length ≤ n := by
      simpa only [cantorPrefix_length] using hv.length_le
    have hlt' : v.length < n := by
      simpa only [cantorPrefix_length] using hlt
    have htake : v <+: (cantorPrefix S n).take v.length :=
      List.prefix_take_iff.mpr ⟨hv, le_refl _⟩
    have hlenEq :
        v.length = ((cantorPrefix S n).take v.length).length := by
      simp [List.length_take, hlen]
    have hvEq : v = cantorPrefix S v.length := by
      calc
        v = (cantorPrefix S n).take v.length :=
          htake.eq_of_length hlenEq
        _ = cantorPrefix S v.length :=
          cantorPrefix_take S v.length n hlen
    have hmin : ¬ (N ≤ v.length ∧
        (B : ℝ≥0∞) ≤ d (cantorPrefix S v.length)) :=
      Nat.find_min hex hlt'
    intro hvB
    apply hmin
    exact ⟨hNv, by simpa only [← hvEq] using hvB⟩
  · apply (isCantorPrefix_iff_cantorPrefix_eq
      (cantorPrefix S n) S).mpr
    simp

/-- A set on which one gale succeeds is covered by the
first-crossing cylinders at every horizon. This is the covering
construction of AHLM (2007), Theorem 4.3. -/
theorem GaleSucceeds.subset_firstCrossing_cylinders
    {X : Set CantorSeq} {d : BitString → ℝ≥0∞}
    (h : ∀ S ∈ X, GaleSucceeds d S) (B N : ℕ) :
    X ⊆ ⋃ w ∈ firstCrossingWords d B N, cantorCylinder w := by
  intro S hS
  obtain ⟨w, hw, hprefix⟩ :=
    GaleSucceeds.exists_firstCrossingWord (h S hS) B N
  exact Set.mem_iUnion₂.mpr ⟨w, hw, hprefix⟩

/-- The first-crossing antichain satisfies the discounted
Kraft inequality for any finite-root supergale.
See Lutz (2003), Lemma 3.3, and AHLM (2007), Lemma 4.1. -/
theorem IsSupergale.firstCrossing_kraft
    {s : ℝ} {d : BitString → ℝ≥0∞}
    (hd : IsSupergale s d) (B N : ℕ) :
    (∑' w : firstCrossingWords d B N,
      d (w : BitString) *
        ((galeScale s)⁻¹) ^ (w : BitString).length) ≤ d [] :=
  hd.kraft_antichain (firstCrossingWords d B N)
    (firstCrossingWords_prefixFree d B N)

/-- If an exponent α is strictly greater than the gale exponent s,
the α-dyadic mass of the first-crossing antichain after length N
is bounded by the root capital times 2^((s-α)N).
This is the geometric estimate of AHLM (2007), Theorem 4.3. -/
theorem IsSupergale.firstCrossing_dyadic_cost_le
    {s : ℝ} {d : BitString → ℝ≥0∞}
    (hd : IsSupergale s d) {α : ℝ} (hsα : s < α)
    (N : ℕ) :
    (∑' w : firstCrossingWords d 1 N,
      (2 : ℝ≥0∞) ^ (-α * ((w : BitString).length : ℝ))) ≤
      ((2 : ℝ≥0∞) ^ (s - α)) ^ N * d [] := by
  let r : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (s - α)
  have hr : r < 1 := by
    dsimp [r]
    exact ENNReal.rpow_lt_one_of_one_lt_of_neg
      (by norm_num) (sub_neg.mpr hsα)
  have hscale : galeScale s = (2 : ℝ≥0∞) ^ s := by
    unfold galeScale
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hcost (w : BitString) :
      (2 : ℝ≥0∞) ^ (-α * (w.length : ℝ)) =
        r ^ w.length * ((galeScale s)⁻¹) ^ w.length := by
    dsimp only [r]
    rw [hscale, ← ENNReal.rpow_neg,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
    congr 1
    ring
  have hpoint (w : firstCrossingWords d 1 N) :
      (2 : ℝ≥0∞) ^ (-α * (w.val.length : ℝ)) ≤
        r ^ N * (d w.val *
          ((galeScale s)⁻¹) ^ w.val.length) := by
    have hlen : N ≤ w.val.length := w.property.1
    have hone : (1 : ℝ≥0∞) ≤ d w.val := by simpa using w.property.2.1
    have hpow : r ^ w.val.length ≤ r ^ N :=
      pow_le_pow_of_le_one zero_le hr.le hlen
    have hcapital :
        ((galeScale s)⁻¹) ^ w.val.length ≤
          d w.val * ((galeScale s)⁻¹) ^ w.val.length := by
      simpa only [one_mul] using
        (mul_le_mul' hone le_rfl)
    calc
      (2 : ℝ≥0∞) ^ (-α * (w.val.length : ℝ)) =
          r ^ w.val.length * ((galeScale s)⁻¹) ^ w.val.length :=
        hcost w.val
      _ ≤ r ^ N * ((galeScale s)⁻¹) ^ w.val.length :=
        mul_le_mul' hpow le_rfl
      _ ≤ r ^ N * (d w.val *
          ((galeScale s)⁻¹) ^ w.val.length) :=
        mul_le_mul' le_rfl hcapital
  change (∑' w : firstCrossingWords d 1 N,
      (2 : ℝ≥0∞) ^ (-α * ((w : BitString).length : ℝ))) ≤
      r ^ N * d []
  calc
    (∑' w : firstCrossingWords d 1 N,
      (2 : ℝ≥0∞) ^ (-α * ((w : BitString).length : ℝ)))
        ≤ ∑' w : firstCrossingWords d 1 N,
          r ^ N * (d (w : BitString) *
            ((galeScale s)⁻¹) ^ (w : BitString).length) :=
      ENNReal.tsum_le_tsum hpoint
    _ = r ^ N * (∑' w : firstCrossingWords d 1 N,
        d (w : BitString) *
          ((galeScale s)⁻¹) ^ (w : BitString).length) := by
      rw [ENNReal.tsum_mul_left]
    _ ≤ r ^ N * d [] :=
      mul_le_mul' le_rfl (hd.firstCrossing_kraft 1 N)

/-- The quantitative first-crossing cost bound tends to zero
as the stopping horizon grows, because the supergale root
is finite and α > s. See AHLM (2007), Theorem 4.3. -/
theorem IsSupergale.firstCrossing_bound_tendsto_zero
    {s : ℝ} {d : BitString → ℝ≥0∞}
    (hd : IsSupergale s d) {α : ℝ} (hsα : s < α) :
    Tendsto
      (fun N : ℕ =>
        ((2 : ℝ≥0∞) ^ (s - α)) ^ N * d [])
      atTop (𝓝 0) := by
  have hr : (2 : ℝ≥0∞) ^ (s - α) < 1 :=
    ENNReal.rpow_lt_one_of_one_lt_of_neg
      (by norm_num) (sub_neg.mpr hsα)
  simpa only [zero_mul] using
    ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
      (Or.inr hd.1)

/-- The cylinder weight is the usual dyadic length power.
Lutz (2003), Lemma 3.3; AHLM (2007), Theorem 4.3. -/
private theorem intervalAlphaMass_eq_two_rpow
    (α : ℝ) (w : BitString) :
    intervalAlphaMass α w =
      (2 : ℝ≥0∞) ^ (-α * (w.length : ℝ)) := by
  rw [intervalAlphaMass_eq_inv_two_pow]
  have hpow : (2 : ℝ≥0∞)⁻¹ ^ w.length =
      (2 : ℝ≥0∞) ^ (-(w.length : ℝ)) := by
    rw [ENNReal.rpow_neg, ENNReal.rpow_natCast]
    exact ENNReal.inv_pow.symm
  rw [hpow, ← ENNReal.rpow_mul]
  congr 1; ring_nf

/-- Enumerating an encodable family by its partial decoder preserves
the sum of nonnegative weights.
AHLM (2007), Theorem 4.3, enumeration of cylinder covers. -/
private theorem tsum_decode_weight {ι : Type} [Encodable ι]
    (F : ι → ℝ≥0∞) :
    (∑' n : ℕ, (Encodable.decode₂ ι n).elim 0 F) = ∑' i, F i := by
  let e := Encodable.equivRangeEncode ι
  have he := e.tsum_eq (fun j => F (e.symm j))
  simp only [Equiv.symm_apply_apply] at he
  calc
    (∑' n : ℕ, (Encodable.decode₂ ι n).elim 0 F) =
        ∑' n : ℕ, (Set.range (@Encodable.encode ι _)).indicator
          (fun n => (Encodable.decode₂ ι n).elim 0 F) n := by
      refine tsum_congr fun n => ?_
      by_cases hn : n ∈ Set.range (@Encodable.encode ι _)
      · simp [Set.indicator_of_mem hn]
      · simp only [Set.indicator, hn, ↓reduceIte]
        have hnone : Encodable.decode₂ ι n = none := by
          apply Option.eq_none_iff_forall_not_mem.mpr
          intro i hi
          exact hn ⟨i, Encodable.mem_decode₂.mp hi⟩
        simp [hnone]
    _ = ∑' j : Set.range (@Encodable.encode ι _),
        (Encodable.decode₂ ι j.1).elim 0 F :=
      (tsum_subtype (Set.range (@Encodable.encode ι _))
        (fun n => (Encodable.decode₂ ι n).elim 0 F)).symm
    _ = ∑' j : Set.range (@Encodable.encode ι _), F (e.symm j) := by
      refine tsum_congr fun j => ?_
      have henc : Encodable.encode (e.symm j) = j.1 := by
        change (e (e.symm j)).1 = j.1
        exact congrArg Subtype.val (e.apply_symm_apply j)
      rw [Encodable.decode₂_eq_some.mpr henc]
      rfl
    _ = ∑' i, F i := he.symm

/-- Every ordinary-success set of a finite-root supergale is
α-null for every α exceeding the gale exponent.
Lutz (2003), Lemma 3.3; AHLM (2007), Theorem 4.3. -/
theorem IsSupergale.isAlphaNull_of_succeeds
    {s : ℝ} {d : BitString → ℝ≥0∞}
    (hd : IsSupergale s d) {α : ℝ} (hsα : s < α)
    (X : Set CantorSeq)
    (hX : ∀ S ∈ X, GaleSucceeds d S) :
    IsAlphaNull α X := by
  classical
  intro ε hε
  have hε' : (0 : ℝ≥0∞) < ENNReal.ofReal ε :=
    ENNReal.ofReal_pos.mpr hε
  obtain ⟨N, hN⟩ :
      ∃ N : ℕ,
        ((2 : ℝ≥0∞) ^ (s - α)) ^ N * d [] < ENNReal.ofReal ε :=
    ((hd.firstCrossing_bound_tendsto_zero hsα).eventually
      (gt_mem_nhds hε')).exists
  let C : Set BitString := firstCrossingWords d 1 N
  let : Encodable C := Encodable.ofCountable C
  let I : ℕ → Option BitString :=
    fun n => (Encodable.decode₂ C n).map Subtype.val
  refine ⟨I, ?_, ?_⟩
  · intro S hS
    obtain ⟨w, hw, hprefix⟩ :=
      GaleSucceeds.exists_firstCrossingWord (hX S hS) 1 N
    let j : C := ⟨w, hw⟩
    have hdecode :
        Encodable.decode₂ C (Encodable.encode j) = some j :=
      Encodable.decode₂_eq_some.mpr rfl
    refine Set.mem_iUnion.mpr ⟨Encodable.encode j, ?_⟩
    simpa [I, hdecode, j, cantorCylinder] using hprefix
  · have hterm (n : ℕ) :
        coverAlphaMass α (I n) =
          (Encodable.decode₂ C n).elim 0
            (fun w : C =>
              (2 : ℝ≥0∞) ^ (-α * ((w : BitString).length : ℝ))) := by
        cases h : Encodable.decode₂ C n with
        | none => simp [I, h, coverAlphaMass]
        | some w =>
            simp [I, h, coverAlphaMass, intervalAlphaMass_eq_two_rpow]
    calc
      (∑' n, coverAlphaMass α (I n)) =
          ∑' n, (Encodable.decode₂ C n).elim 0
            (fun w : C =>
              (2 : ℝ≥0∞) ^ (-α * ((w : BitString).length : ℝ))) :=
        tsum_congr hterm
      _ = ∑' w : C,
          (2 : ℝ≥0∞) ^ (-α * ((w : BitString).length : ℝ)) :=
        tsum_decode_weight _
      _ ≤ ((2 : ℝ≥0∞) ^ (s - α)) ^ N * d [] := by
        simpa only [C] using hd.firstCrossing_dyadic_cost_le hsα N
      _ < ENNReal.ofReal ε := hN

/-- A classical α-null cylinder cover stays α'-null at every
larger exponent.
Lutz (2003), §3; AHLM (2007), Theorem 4.3. -/
theorem IsAlphaNull.mono_alpha {α β : ℝ} {X : Set CantorSeq}
    (h : IsAlphaNull α X) (hαβ : α ≤ β) :
    IsAlphaNull β X := by
  intro ε hε
  obtain ⟨I, hcover, hcost⟩ := h ε hε
  refine ⟨I, hcover, ?_⟩
  exact (ENNReal.tsum_le_tsum
    (fun n => coverAlphaMass_mono hαβ (I n))).trans_lt hcost

/-- Every exponent strictly above the cylinder-cover Hausdorff
dimension is classically null.
Lutz (2003), §3; AHLM (2007), Theorem 4.3. -/
theorem isAlphaNull_of_hausdorffDim_lt
    {X : Set CantorSeq} {α : ℝ}
    (h : hausdorffDim X < α) : IsAlphaNull α X := by
  have hne : {t : ℝ | 0 < t ∧ IsAlphaNull t X}.Nonempty :=
    ⟨2, by
      constructor
      · norm_num
      · exact (isEffectiveAlphaNull_of_one_lt (by norm_num) X).isAlphaNull⟩
  obtain ⟨β, hβ, hβα⟩ := exists_lt_of_csInf_lt hne h
  exact hβ.2.mono_alpha hβα.le

noncomputable local instance : MetricSpace CantorSeq := PiNat.metricSpace

/-- A finite-root supergale succeeding everywhere on X bounds the
Hausdorff dimension of X by its exponent.
Lutz (2003), Observation 3.4; AHLM (2007), Theorem 4.3. -/
theorem IsSupergale.dimH_le_of_succeeds
    {s : ℝ} {d : BitString → ℝ≥0∞}
    (hd : IsSupergale s d) (hs : 0 ≤ s)
    (X : Set CantorSeq)
    (hX : ∀ S ∈ X, GaleSucceeds d S) :
    dimH X ≤ ENNReal.ofReal s := by
  rw [EffectiveDimension.CantorMetric.dimH_eq_ofReal_cylinderHausdorffDim]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_forall_gt_imp_ge_of_dense
  intro α hsα
  exact csInf_le (bddBelow_alphaSet X)
    ⟨lt_of_le_of_lt hs hsα, hd.isAlphaNull_of_succeeds hsα X hX⟩

/-- The classical Hausdorff dimension is no larger than the
ordinary-success gale critical exponent.
Lutz (2003), Observation 3.4; AHLM (2007), Theorem 4.3. -/
theorem dimH_le_galeHausdorffDimension (X : Set CantorSeq) :
    dimH X ≤ galeHausdorffDimension X := by
  unfold galeHausdorffDimension
  refine le_iInf fun s => le_iInf fun hs => le_iInf fun h => ?_
  obtain ⟨d, hd, hX⟩ := h
  exact hd.isSupergale.dimH_le_of_succeeds hs X hX

/-- A Dirac mass on a binary branch splits exactly between its two
children. AHLM (2007), Theorem 4.3, cylinder-mixture construction. -/
private theorem branchMeasure_children_eq (S : CantorSeq)
    (w : BitString) :
    branchMeasure S (w ++ [false]) +
      branchMeasure S (w ++ [true]) = branchMeasure S w := by
  by_cases hw : cantorPrefix S w.length = w
  · cases hbit : S w.length <;>
      simp [branchMeasure, cantorPrefix_succ, hw, hbit]
  · have hchild : ∀ b : Bool,
        cantorPrefix S (w ++ [b]).length ≠ w ++ [b] := by
      intro b hb
      apply hw
      have hbpre : IsCantorPrefix (w ++ [b]) S :=
        (isCantorPrefix_iff_cantorPrefix_eq (w ++ [b]) S).mpr hb
      have hwpre : IsCantorPrefix w S := by
        intro i hi
        have hi' : i < (w ++ [b]).length := by simp; omega
        calc
          S i = (w ++ [b])[i] := hbpre i hi'
          _ = w[i] := List.getElem_append_left hi
      exact (isCantorPrefix_iff_cantorPrefix_eq w S).mp hwpre
    have hfalse : cantorPrefix S (w.length + 1) ≠ w ++ [false] := by
      simpa only [List.length_append, List.length_singleton] using hchild false
    have htrue : cantorPrefix S (w.length + 1) ≠ w ++ [true] := by
      simpa only [List.length_append, List.length_singleton] using hchild true
    simp [branchMeasure, hw, hfalse, htrue]

/-- A countable nonnegative mixture of Dirac branch masses splits
exactly at every binary node.
AHLM (2007), Theorem 4.3. -/
private theorem branchMixture_children_eq {ι : Type}
    (mass : ι → ℝ≥0∞) (branch : ι → CantorSeq)
    (w : BitString) :
    branchMixture mass branch (w ++ [false]) +
      branchMixture mass branch (w ++ [true]) =
      branchMixture mass branch w := by
  unfold branchMixture
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro i
  rw [← mul_add, branchMeasure_children_eq]

/-- A finite-root mixture of Dirac branch masses, multiplied by
the length-dependent gale factor, is an exact binary gale.
AHLM (2007), Theorem 4.3. -/
private theorem isGale_branchMixture (s : ℝ) {ι : Type}
    (mass : ι → ℝ≥0∞) (branch : ι → CantorSeq)
    (hroot : (∑' i, mass i) < ⊤) :
    IsGale s
      (fun w => (galeScale s) ^ w.length *
        branchMixture mass branch w) := by
  constructor
  · simpa [branchMixture_root] using (ne_of_lt hroot)
  · intro w
    change
      (galeScale s) ^ (w ++ [false]).length *
          branchMixture mass branch (w ++ [false]) +
        (galeScale s) ^ (w ++ [true]).length *
          branchMixture mass branch (w ++ [true]) =
        galeScale s * ((galeScale s) ^ w.length *
          branchMixture mass branch w)
    simp only [List.length_append, List.length_singleton, pow_succ]
    rw [← mul_add, branchMixture_children_eq]
    ac_rfl

/-- The binary gale multiplier agrees with extended-real
exponentiation. Lutz (2003), §3. -/
private theorem galeScale_eq_two_rpow (s : ℝ) :
    galeScale s = (2 : ℝ≥0∞) ^ s := by
  unfold galeScale
  rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- An α-null set admits a finite-root exact s-gale succeeding
on all of its elements, whenever 0 < α < s.
AHLM (2007), Theorem 4.3, reverse implication. -/
theorem exists_isGale_succeeds_of_isAlphaNull
    {X : Set CantorSeq} {α s : ℝ}
    (hα : 0 < α) (hαs : α < s)
    (hnull : IsAlphaNull α X) :
    ∃ d : BitString → ℝ≥0∞,
      IsGale s d ∧ ∀ S ∈ X, GaleSucceeds d S := by
  classical
  let r : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-α)
  have hr : r < 1 := by
    dsimp [r]
    exact ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hchoice :
      ∀ k : ℕ, ∃ I : ℕ → Option BitString,
        X ⊆ ⋃ n, (I n).elim ∅ cantorCylinder ∧
          (∑' n, coverAlphaMass α (I n)) < r ^ (k + 1) := by
    intro k
    obtain ⟨I, hcover, hcost⟩ :=
      hnull ((2 : ℝ) ^ (-α * ((k + 1 : ℕ) : ℝ)))
        (Real.rpow_pos_of_pos (by norm_num) _)
    refine ⟨I, hcover, ?_⟩
    have heq : ENNReal.ofReal
        ((2 : ℝ) ^ (-α * ((k + 1 : ℕ) : ℝ))) = r ^ (k + 1) := by
      dsimp [r]
      rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      congr 1; norm_num
    rw [heq] at hcost
    exact hcost
  choose I hcover hcost using hchoice
  have hgeom : (∑' k : ℕ, r ^ k) < ⊤ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hr)
  let mass : ℕ × ℕ → ℝ≥0∞ :=
    fun p => coverAlphaMass α (I p.1 p.2)
  let zeroBranch : CantorSeq := fun _ => false
  let branches : ℕ × ℕ → CantorSeq :=
    fun p => (I p.1 p.2).elim zeroBranch
      (fun w => prependCantor w zeroBranch)
  have hroot : (∑' p : ℕ × ℕ, mass p) < ⊤ := by
    calc
      (∑' p : ℕ × ℕ, mass p) =
          ∑' k : ℕ, ∑' n : ℕ, coverAlphaMass α (I k n) := by
        simpa only [mass] using
          (ENNReal.tsum_prod
            (f := fun k n => coverAlphaMass α (I k n)))
      _ ≤ ∑' k : ℕ, r ^ k := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        exact (hcost k).le.trans
          (pow_le_pow_of_le_one zero_le hr.le (Nat.le_succ k))
      _ < ⊤ := hgeom
  let g : BitString → ℝ≥0∞ :=
    fun w => (galeScale s) ^ w.length *
      branchMixture mass branches w
  have hg : IsGale s g := isGale_branchMixture s mass branches hroot
  have hcostWord (w : BitString) :
      intervalAlphaMass α w = r ^ w.length := by
    rw [intervalAlphaMass_eq_two_rpow]
    dsimp [r]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  have hlength {k n : ℕ} {w : BitString}
      (hw : I k n = some w) : k ≤ w.length := by
    have hterm : coverAlphaMass α (I k n) ≤
        ∑' j : ℕ, coverAlphaMass α (I k j) :=
      ENNReal.le_tsum (f := fun j : ℕ => coverAlphaMass α (I k j)) n
    have hstrict : r ^ w.length < r ^ (k + 1) := by
      calc
        r ^ w.length = coverAlphaMass α (I k n) := by
          simp [hw, coverAlphaMass_some, hcostWord]
        _ ≤ ∑' j : ℕ, coverAlphaMass α (I k j) := hterm
        _ < r ^ (k + 1) := hcost k
    by_contra hbad
    have hle : w.length ≤ k := by omega
    exact (not_lt_of_ge
      (pow_le_pow_of_le_one zero_le hr.le
        (Nat.le_succ_of_le hle))) hstrict
  have hfactor :
      (2 : ℝ≥0∞) ^ (s - α) = galeScale s * r := by
    rw [galeScale_eq_two_rpow]
    dsimp [r]
    rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
    congr 1
  have hcapital {k n : ℕ} {w : BitString}
      (hw : I k n = some w) :
      (galeScale s * r) ^ w.length ≤ g w := by
    have hpre : cantorPrefix (branches (k, n)) w.length = w := by
      change cantorPrefix
        ((I k n).elim zeroBranch (fun v => prependCantor v zeroBranch))
        w.length = w
      rw [hw]
      exact cantorPrefix_prepend w zeroBranch
    have hmass : r ^ w.length ≤ branchMixture mass branches w := by
      have hle := le_branchMixture mass branches (k, n) hpre
      have hterm : mass (k, n) = r ^ w.length := by
        simp [mass, hw, coverAlphaMass_some, hcostWord]
      simpa only [hterm] using hle
    change (galeScale s * r) ^ w.length ≤
      (galeScale s) ^ w.length * branchMixture mass branches w
    rw [mul_pow]
    exact mul_le_mul' le_rfl hmass
  have hqReal : (1 : ℝ) < (2 : ℝ) ^ (s - α) := by
    calc
      (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := by norm_num
      _ < (2 : ℝ) ^ (s - α) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (sub_pos.mpr hαs)
  have hexponent (B : ℕ) :
      ∃ K : ℕ, (B : ℝ≥0∞) ≤
        ((2 : ℝ≥0∞) ^ (s - α)) ^ K := by
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (B : ℝ) hqReal
    refine ⟨K, ?_⟩
    have hrealNonneg : 0 ≤ (2 : ℝ) ^ (s - α) :=
      (Real.rpow_pos_of_pos (by norm_num) _).le
    have hcast :
        ENNReal.ofReal (((2 : ℝ) ^ (s - α)) ^ K) =
          ((2 : ℝ≥0∞) ^ (s - α)) ^ K := by
      rw [ENNReal.ofReal_pow hrealNonneg]
      rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    calc
      (B : ℝ≥0∞) = ENNReal.ofReal (B : ℝ) := by simp
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (s - α)) ^ K) :=
        ENNReal.ofReal_le_ofReal hK.le
      _ = ((2 : ℝ≥0∞) ^ (s - α)) ^ K := hcast
  refine ⟨g, hg, ?_⟩
  intro S hS B N
  obtain ⟨K, hK⟩ := hexponent B
  let k := max N K
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hcover k hS)
  cases hw : I k n with
  | none => simp [hw] at hn
  | some w =>
      have hwS : IsCantorPrefix w S := by
        simpa [hw, cantorCylinder] using hn
      have hp : cantorPrefix S w.length = w :=
        (isCantorPrefix_iff_cantorPrefix_eq w S).mp hwS
      refine ⟨w.length, (Nat.le_max_left N K).trans (hlength hw), ?_⟩
      rw [hp]
      calc
        (B : ℝ≥0∞) ≤ ((2 : ℝ≥0∞) ^ (s - α)) ^ K := hK
        _ ≤ ((2 : ℝ≥0∞) ^ (s - α)) ^ w.length :=
          pow_le_pow_right₀
            (ENNReal.one_lt_rpow (by norm_num) (sub_pos.mpr hαs)).le
            ((Nat.le_max_right N K).trans (hlength hw))
        _ = (galeScale s * r) ^ w.length := by rw [hfactor]
        _ ≤ g w := hcapital hw

/-- An exponent above the cylinder-cover Hausdorff dimension
admits an exact successful gale.
AHLM (2007), Theorem 4.3. -/
theorem exists_isGale_succeeds_of_hausdorffDim_lt
    (X : Set CantorSeq) {s : ℝ}
    (h : hausdorffDim X < s) :
    ∃ d : BitString → ℝ≥0∞,
      IsGale s d ∧ ∀ S ∈ X, GaleSucceeds d S := by
  have hne : {t : ℝ | 0 < t ∧ IsAlphaNull t X}.Nonempty :=
    ⟨2, by
      constructor
      · norm_num
      · exact (isEffectiveAlphaNull_of_one_lt (by norm_num) X).isAlphaNull⟩
  have hnonneg : 0 ≤ hausdorffDim X :=
    le_csInf hne (fun β hβ => hβ.1.le)
  obtain ⟨α, hα, hαs⟩ := exists_between h
  exact exists_isGale_succeeds_of_isAlphaNull
    (lt_of_le_of_lt hnonneg hα) hαs
    (isAlphaNull_of_hausdorffDim_lt hα)

/-- Bounding a nonnegative extended-real number by every larger real
upper bound also bounds it by the limiting real upper bound.
AHLM (2007), Theorem 4.3. -/
private theorem le_ofReal_of_forall_real_gt
    {a : ℝ≥0∞} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ t : ℝ, s < t → a ≤ ENNReal.ofReal t) :
    a ≤ ENNReal.ofReal s := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  rcases eq_top_or_lt_top b with rfl | hlt
  · exact le_top
  rw [← ENNReal.ofReal_toReal hlt.ne] at hb ⊢
  obtain ⟨t, hst, htb⟩ :=
    exists_between ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs).mp hb)
  exact (h t hst).trans (ENNReal.ofReal_le_ofReal htb.le)

/-- The critical exact-gale success exponent is no greater than
the classical Hausdorff dimension.
AHLM (2007), Theorem 4.3. -/
theorem galeHausdorffDimension_le_dimH (X : Set CantorSeq) :
    galeHausdorffDimension X ≤ dimH X := by
  rw [EffectiveDimension.CantorMetric.dimH_eq_ofReal_cylinderHausdorffDim]
  have hne : {t : ℝ | 0 < t ∧ IsAlphaNull t X}.Nonempty :=
    ⟨2, by
      constructor
      · norm_num
      · exact (isEffectiveAlphaNull_of_one_lt (by norm_num) X).isAlphaNull⟩
  have hnonneg : 0 ≤ hausdorffDim X :=
    le_csInf hne (fun β hβ => hβ.1.le)
  apply le_ofReal_of_forall_real_gt hnonneg
  intro s hdim
  obtain ⟨d, hd, hX⟩ :=
    exists_isGale_succeeds_of_hausdorffDim_lt X hdim
  unfold galeHausdorffDimension
  exact iInf_le_of_le s
    (iInf_le_of_le (lt_of_le_of_lt hnonneg hdim).le
      (iInf_le_of_le ⟨d, hd, hX⟩ le_rfl))

/-- The Hausdorff dimension of any subset of binary Cantor space
equals the infimum of exponents of finite-root exact gales that
succeed everywhere on the set.
AHLM (2007), Theorem 4.3; Lutz (2003), Observation 3.4. -/
theorem galeHausdorffDimension_eq_dimH (X : Set CantorSeq) :
    galeHausdorffDimension X = dimH X := by
  exact le_antisymm
    (galeHausdorffDimension_le_dimH X)
    (dimH_le_galeHausdorffDimension X)

end Kolmogorov
