/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.Basic
import EffectiveDimension.Distance.FrostmanDyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic point cells, tube parameters, and normalized nonconcentration

The physical cells are origin-anchored half-open dyadic squares, using
`FrostmanDyadic.cell`. The tube cells are the same squares in the nonvertical
slope-intercept parameter plane. In particular, a tube cell denotes a
family of affine lines, rather than a single Euclidean strip.

Csörnyei–Stull, §2.1, (6), Definition 3.1 and Remarks 3.2–3.3;
the discrete geometry stage of the radial-projection plan.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Set

/-- Integer addresses of origin-anchored planar dyadic cells.
Csörnyei–Stull, Definition 3.1, and the geometric setting of (6). -/
abbrev DyadicCellAddress := FrostmanDyadic.Index

/-- The address of the unique half-open square containing a point.
Csörnyei–Stull, Definition 3.1. -/
def dyadicPointLabel (k : ℕ) (p : PlanePoint) : DyadicCellAddress :=
  FrostmanDyadic.label k p

/-- The square of side `2⁻ᵏ` with the given address, anchored at the origin.
Csörnyei–Stull, Definition 3.1. -/
def dyadicPointCell (k : ℕ) (Q : DyadicCellAddress) : Set PlanePoint :=
  FrostmanDyadic.cell k Q

/-- The address of a slope-intercept parameter pair.
Csörnyei–Stull, §2.1 and (6), nonvertical tube chart. -/
def dyadicTubeLabel (k : ℕ) (parameters : PlanePoint) : DyadicCellAddress :=
  FrostmanDyadic.label k parameters

/-- A dyadic parameter cell for the affine lines `y = a*x + b`.
It is half-open in the `(a,b)` parameter plane, not a strip in physical space.
Csörnyei–Stull, §2.1, (6). -/
def dyadicTubeCell (k : ℕ) (L : DyadicCellAddress) : Set PlanePoint :=
  FrostmanDyadic.cell k L

/-- The coarse ancestor of a dyadic address; each parent divides both
integer coordinates by two with Euclidean integer division.
Csörnyei–Stull, Definition 3.1. -/
def dyadicAncestor (m n : ℕ) (Q : DyadicCellAddress) : DyadicCellAddress :=
  (FrostmanDyadic.parent^[n - m]) Q

private theorem label_ancestor (m n : ℕ) (hmn : m ≤ n) (p : PlanePoint) :
    dyadicAncestor m n (FrostmanDyadic.label n p) =
      FrostmanDyadic.label m p := by
  unfold dyadicAncestor
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
      rw [show n + 1 - m = (n - m) + 1 by omega]
      rw [Function.iterate_succ_apply]
      rw [FrostmanDyadic.label_parent]
      exact ih

/-- Each point belongs to exactly one half-open dyadic square at every scale.
Csörnyei–Stull, Definition 3.1. -/
theorem dyadicPointCell_existsUnique (k : ℕ) (p : PlanePoint) :
    ∃! Q : DyadicCellAddress, p ∈ dyadicPointCell k Q := by
  refine ⟨dyadicPointLabel k p, rfl, ?_⟩
  intro Q hQ
  exact hQ.symm

/-- Distinct same-scale dyadic point squares are disjoint, including on
their boundaries under the half-open convention.
Csörnyei–Stull, Definition 3.1. -/
theorem dyadicPointCell_disjoint (k : ℕ) {Q R : DyadicCellAddress}
    (hQR : Q ≠ R) : Disjoint (dyadicPointCell k Q) (dyadicPointCell k R) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  exact hQR (hp.symm.trans hq)

/-- Each slope-intercept parameter pair lies in exactly one dyadic tube cell.
Csörnyei–Stull, §2.1, (6). -/
theorem dyadicTubeCell_existsUnique (k : ℕ) (parameters : PlanePoint) :
    ∃! L : DyadicCellAddress, parameters ∈ dyadicTubeCell k L := by
  refine ⟨dyadicTubeLabel k parameters, rfl, ?_⟩
  intro L hL
  exact hL.symm

/-- Distinct same-scale tube parameter cells are disjoint in the dual plane.
Csörnyei–Stull, §2.1, (6). -/
theorem dyadicTubeCell_disjoint (k : ℕ) {L R : DyadicCellAddress}
    (hLR : L ≠ R) : Disjoint (dyadicTubeCell k L) (dyadicTubeCell k R) := by
  exact dyadicPointCell_disjoint k hLR

/-- Every fine point square is contained in its coarse dyadic ancestor.
Csörnyei–Stull, Definition 3.1, descendant relation. -/
theorem dyadicPointCell_subset_ancestor (m n : ℕ) (hmn : m ≤ n)
    (Q : DyadicCellAddress) :
    dyadicPointCell n Q ⊆ dyadicPointCell m (dyadicAncestor m n Q) := by
  intro p hp
  change FrostmanDyadic.label m p = dyadicAncestor m n Q
  rw [← label_ancestor m n hmn p, hp]

/-- Dyadic tube-parameter squares satisfy the same ancestor containment.
Csörnyei–Stull, §2.1, (6), dual nonconcentration. -/
theorem dyadicTubeCell_subset_ancestor (m n : ℕ) (hmn : m ≤ n)
    (L : DyadicCellAddress) :
    dyadicTubeCell n L ⊆ dyadicTubeCell m (dyadicAncestor m n L) :=
  dyadicPointCell_subset_ancestor m n hmn L

/-- The finite set of dyadic squares hit by a finite point family.
Csörnyei–Stull, §2.1, normalized cardinality `|P|_δ`. -/
def dyadicPointCells (k : ℕ) (P : Finset PlanePoint) : Finset DyadicCellAddress :=
  P.image (dyadicPointLabel k)

/-- The finite set of slope-intercept parameter squares hit by a finite
family of line parameters. Csörnyei–Stull, §2.1, `|T|_δ`. -/
def dyadicTubeCells (k : ℕ) (T : Finset PlanePoint) : Finset DyadicCellAddress :=
  T.image (dyadicTubeLabel k)

/-- The number of distinct scale-`k` dyadic point cells hit by `P`,
rather than the number of points of `P`. Csörnyei–Stull, §2.1, (5). -/
def dyadicPointCount (k : ℕ) (P : Finset PlanePoint) : ℕ :=
  (dyadicPointCells k P).card

/-- The number of distinct dual cells hit by the line parameters in `T`.
Csörnyei–Stull, §2.1, (6). -/
def dyadicTubeCount (k : ℕ) (T : Finset PlanePoint) : ℕ :=
  (dyadicTubeCells k T).card

/-- The finite family of normalized cells covers every original point.
Csörnyei–Stull, §2.1 and Definition 3.1. -/
theorem dyadicPointCells_cover (k : ℕ) (P : Finset PlanePoint)
    (p : PlanePoint) (hp : p ∈ P) :
    ∃ Q ∈ dyadicPointCells k P, p ∈ dyadicPointCell k Q := by
  refine ⟨dyadicPointLabel k p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
  rfl

/-- The finite family of normalized parameter cells covers every original
slope-intercept parameter. Csörnyei–Stull, §2.1, (6). -/
theorem dyadicTubeCells_cover (k : ℕ) (T : Finset PlanePoint)
    (parameters : PlanePoint) (hp : parameters ∈ T) :
    ∃ L ∈ dyadicTubeCells k T, parameters ∈ dyadicTubeCell k L := by
  refine ⟨dyadicTubeLabel k parameters,
    Finset.mem_image.mpr ⟨parameters, hp, rfl⟩, ?_⟩
  rfl

/-- A nonempty finite point family has a positive normalized dyadic count
at every scale, with no small-scale assumption.
Csörnyei–Stull, §2.1, (5). -/
theorem dyadicPointCount_pos (k : ℕ) (P : Finset PlanePoint)
    (hP : P.Nonempty) : 0 < dyadicPointCount k P := by
  obtain ⟨p, hp⟩ := hP
  apply Finset.card_pos.mpr
  exact ⟨dyadicPointLabel k p, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩

/-- A nonempty finite line-parameter family has positive normalized tube
count at every scale. Csörnyei–Stull, §2.1, (6). -/
theorem dyadicTubeCount_pos (k : ℕ) (T : Finset PlanePoint)
    (hT : T.Nonempty) : 0 < dyadicTubeCount k T := by
  obtain ⟨a, ha⟩ := hT
  apply Finset.card_pos.mpr
  exact ⟨dyadicTubeLabel k a, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩

/-- The normalized count does not exceed the original finite cardinality.
Csörnyei–Stull, §2.1, (5), finite cell normalization. -/
theorem dyadicPointCount_le_card (k : ℕ) (P : Finset PlanePoint) :
    dyadicPointCount k P ≤ P.card :=
  Finset.card_image_le

/-- The dual normalized count does not exceed the number of line parameters.
Csörnyei–Stull, §2.1, (6). -/
theorem dyadicTubeCount_le_card (k : ℕ) (T : Finset PlanePoint) :
    dyadicTubeCount k T ≤ T.card :=
  Finset.card_image_le

/-- A finite dyadic point family lies in the coordinate box `[-R,R]²`.
The bound is on the whole cells, not only their addresses.
Csörnyei–Stull, §2.1, bounded normalization chart for (6). -/
def IsBoundedDyadicPointFamily (k : ℕ) (R : ℝ)
    (P : Finset DyadicCellAddress) : Prop :=
  ∀ Q ∈ P, ∀ p ∈ dyadicPointCell k Q, |p 0| ≤ R ∧ |p 1| ≤ R

/-- A finite tube family lies in the bounded slope-intercept parameter box.
Csörnyei–Stull, §2.1, the nonvertical chart of (6). -/
def IsBoundedDyadicTubeFamily (k : ℕ) (R : ℝ)
    (T : Finset DyadicCellAddress) : Prop :=
  ∀ L ∈ T, ∀ par ∈ dyadicTubeCell k L, |par 0| ≤ R ∧ |par 1| ≤ R

/-- Scale-`m` descendants of a normalized scale-`n` cell family.
The same definition is used in physical and dual parameter space.
Csörnyei–Stull, Definition 3.1. -/
def dyadicDescendants (m n : ℕ) (P : Finset DyadicCellAddress)
    (Q : DyadicCellAddress) : Finset DyadicCellAddress :=
  P.filter (fun R => dyadicAncestor m n R = Q)

/-- A dyadic `(δ,s,C)`-family has a positive normalized cardinality and,
for each coarse address at level `m ≤ n`, at most
`C * (2⁻ᵐ)^s * |P|` descendants. The same predicate applies to tube
parameter cells. Csörnyei–Stull, Definition 3.1, §2.1, (5)–(6). -/
def IsDyadicNonconcentrated (n : ℕ) (s C : ℝ)
    (P : Finset DyadicCellAddress) : Prop :=
  P.Nonempty ∧ 0 ≤ s ∧ 0 ≤ C ∧
    ∀ m : ℕ, m ≤ n → ∀ Q : DyadicCellAddress,
      ((dyadicDescendants m n P Q).card : ℝ) ≤
        C * (FrostmanDyadic.side m) ^ s * (P.card : ℝ)

/-- Normalized nonconcentration implies nonemptiness of the cell family.
Csörnyei–Stull, Definition 3.1. -/
theorem IsDyadicNonconcentrated.nonempty {n : ℕ} {s C : ℝ}
    {P : Finset DyadicCellAddress} (hP : IsDyadicNonconcentrated n s C P) :
    P.Nonempty := hP.1

/-- The exact normalized descendant inequality, including `|P|`.
Csörnyei–Stull, Definition 3.1, not the Katz–Tao counting bound. -/
theorem IsDyadicNonconcentrated.descendant_le {n : ℕ} {s C : ℝ}
    {P : Finset DyadicCellAddress} (hP : IsDyadicNonconcentrated n s C P)
    (m : ℕ) (hm : m ≤ n) (Q : DyadicCellAddress) :
    ((dyadicDescendants m n P Q).card : ℝ) ≤
      C * (FrostmanDyadic.side m) ^ s * (P.card : ℝ) :=
  hP.2.2.2 m hm Q

/-- An affine line through `p` with slope `a` determines a dyadic cell
in the nonvertical slope-intercept chart.
Csörnyei–Stull, §2.1, (6). -/
def dyadicTubeOfPointSlope (k : ℕ) (p : PlanePoint) (a : ℝ) :
    DyadicCellAddress :=
  dyadicTubeLabel k (lineParameters a (p 1 - a * p 0))

/-- A dual tube cell meets a physical point cell when one of its lines has
a point in that physical cell. Csörnyei–Stull, §2.1, (6). -/
def DyadicTubeMeetsPointCell (k : ℕ) (Q L : DyadicCellAddress) : Prop :=
  ∃ a b : ℝ, lineParameters a b ∈ dyadicTubeCell k L ∧
    ∃ p : PlanePoint, p ∈ dyadicPointCell k Q ∧ p 1 = a * p 0 + b

/-- The tube label of a point and slope is incident with that point's
dyadic square. Csörnyei–Stull, §2.1, the incidence hypothesis in (6). -/
theorem dyadicTubeOfPointSlope_incident (k : ℕ) (p : PlanePoint) (a : ℝ) :
    DyadicTubeMeetsPointCell k (dyadicPointLabel k p)
      (dyadicTubeOfPointSlope k p a) := by
  refine ⟨a, p 1 - a * p 0, ?_, p, ?_, ?_⟩
  · rfl
  · rfl
  · ring

/-- A physical tube of vertical half-width `w` around a nonvertical
affine line. Csörnyei–Stull, §2.1, (6), bounded slope chart. -/
def dyadicSlopeStrip (a b w : ℝ) : Set PlanePoint :=
  {p | |p 1 - (a * p 0 + b)| ≤ w}

private theorem pointCell_coordinate_dist_lt {k : ℕ}
    {Q : DyadicCellAddress} {p q : PlanePoint}
    (hp : p ∈ dyadicPointCell k Q) (hq : q ∈ dyadicPointCell k Q)
    (i : Fin 2) :
    |p i - q i| < FrostmanDyadic.side k := by
  have heq : FrostmanDyadic.label k p = FrostmanDyadic.label k q :=
    hp.trans hq.symm
  have hc : FrostmanDyadic.coord k p i = FrostmanDyadic.coord k q i := by
    fin_cases i
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq
  obtain ⟨hpl, hpu⟩ := FrostmanDyadic.coord_interval k p i
  obtain ⟨hql, hqu⟩ := FrostmanDyadic.coord_interval k q i
  rw [hc] at hpl hpu
  apply abs_lt.mpr
  constructor <;> linarith only [hpl, hpu, hql, hqu, FrostmanDyadic.side_pos k]

/-- A whole scale-`k` point cell meeting a line of slope at most one
is inside the strip of *vertical half-width* `2 * 2⁻ᵏ`.
The width cannot in general be reduced to `2⁻ᵏ` at the same scale.
Csörnyei–Stull, §2.1, geometric comparison for (6). -/
theorem dyadicPointCell_subset_slopeStrip (k : ℕ)
    (Q : DyadicCellAddress) (a b : ℝ) (ha : |a| ≤ 1)
    (hmeet : ∃ p ∈ dyadicPointCell k Q, p 1 = a * p 0 + b) :
    dyadicPointCell k Q ⊆
      dyadicSlopeStrip a b (2 * FrostmanDyadic.side k) := by
  obtain ⟨p, hp, hline⟩ := hmeet
  intro z hz
  have hdx := pointCell_coordinate_dist_lt hz hp (0 : Fin 2)
  have hdy := pointCell_coordinate_dist_lt hz hp (1 : Fin 2)
  have hm : |a| * |z 0 - p 0| ≤ FrostmanDyadic.side k := by
    calc
      |a| * |z 0 - p 0| ≤ 1 * |z 0 - p 0| :=
        mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _ ≤ 1 * FrostmanDyadic.side k := by
        simpa using hdx.le
      _ = FrostmanDyadic.side k := one_mul _
  change |z 1 - (a * z 0 + b)| ≤ 2 * FrostmanDyadic.side k
  calc
    |z 1 - (a * z 0 + b)| =
        |(z 1 - p 1) - a * (z 0 - p 0)| := by
          congr 1
          rw [hline]
          ring
    _ ≤ |z 1 - p 1| + |a| * |z 0 - p 0| := by
      simpa only [sub_eq_add_neg, abs_neg, abs_mul] using
        (abs_add_le (z 1 - p 1) (-(a * (z 0 - p 0))))
    _ ≤ 2 * FrostmanDyadic.side k := by
      linarith only [hdy.le, hm]

/-- A point cell one dyadic level finer than a tube width, meeting its
central line, is contained in a strip of half-width `2⁻ᵏ`, provided
the slope has absolute value at most one.
Csörnyei–Stull, §2.1, (6), scale comparison. -/
theorem dyadicPointCell_succ_subset_slopeStrip (k : ℕ)
    (Q : DyadicCellAddress) (a b : ℝ) (ha : |a| ≤ 1)
    (hmeet : ∃ p ∈ dyadicPointCell (k + 1) Q, p 1 = a * p 0 + b) :
    dyadicPointCell (k + 1) Q ⊆
      dyadicSlopeStrip a b (FrostmanDyadic.side k) := by
  have h := dyadicPointCell_subset_slopeStrip (k + 1) Q a b ha hmeet
  have hw : 2 * FrostmanDyadic.side (k + 1) = FrostmanDyadic.side k := by
    rw [FrostmanDyadic.side_succ]
    ring
  simpa only [hw] using h

/-- A dyadic incidence has a representative line whose doubled-width
strip contains the whole point cell, when the dual cell consists of
slopes of absolute value at most one.
Csörnyei–Stull, §2.1, (6), bounded chart comparison. -/
theorem dyadicTubeMeetsPointCell_strip (k : ℕ)
    (Q L : DyadicCellAddress)
    (hinc : DyadicTubeMeetsPointCell k Q L)
    (hslope : ∀ a b, lineParameters a b ∈ dyadicTubeCell k L → |a| ≤ 1) :
    ∃ a b : ℝ, lineParameters a b ∈ dyadicTubeCell k L ∧
      dyadicPointCell k Q ⊆
        dyadicSlopeStrip a b (2 * FrostmanDyadic.side k) := by
  obtain ⟨a, b, hab, p, hp, hline⟩ := hinc
  exact ⟨a, b, hab,
    dyadicPointCell_subset_slopeStrip k Q a b (hslope a b hab) ⟨p, hp, hline⟩⟩

/-- The bounded, normalized dyadic incidence configuration of (6).
For every point cell `Q`, the fiber `T Q` is nonconcentrated in the
dual chart, has a common cardinality scale `M`, and all its tubes meet `Q`.
The constants and chart radius are fixed before `P`, `T`, and the scale
in applications of the incidence estimate.
Csörnyei–Stull, Theorem 2.1, (6), and Definition 3.1. -/
def IsDyadicIncidenceConfiguration
    (k : ℕ) (s t η cmin cmax R : ℝ) (M : ℕ)
    (P : Finset DyadicCellAddress)
    (T : DyadicCellAddress → Finset DyadicCellAddress) : Prop :=
  0 < R ∧ 0 < cmin ∧ cmin ≤ cmax ∧
  IsBoundedDyadicPointFamily k R P ∧
  IsDyadicNonconcentrated k t ((FrostmanDyadic.side k) ^ (-η)) P ∧
  ∀ Q ∈ P,
    IsBoundedDyadicTubeFamily k R (T Q) ∧
    IsDyadicNonconcentrated k s ((FrostmanDyadic.side k) ^ (-η)) (T Q) ∧
    cmin * (M : ℝ) ≤ ((T Q).card : ℝ) ∧
    ((T Q).card : ℝ) ≤ cmax * (M : ℝ) ∧
    ∀ L ∈ T Q, DyadicTubeMeetsPointCell k Q L

/-- The union of the per-point tube fibers, counted without duplicates.
Csörnyei–Stull, Theorem 2.1, (6), `|⋃ T(Q)|`. -/
def activeDyadicTubes (P : Finset DyadicCellAddress)
    (T : DyadicCellAddress → Finset DyadicCellAddress) :
    Finset DyadicCellAddress :=
  P.biUnion T

/-- If the point family and all its tube fibers are nonempty, then their
union is nonempty; in particular the normalized tube count is positive.
Csörnyei–Stull, Theorem 2.1, (6). -/
theorem activeDyadicTubes_nonempty
    (P : Finset DyadicCellAddress)
    (T : DyadicCellAddress → Finset DyadicCellAddress)
    (hP : P.Nonempty) (hT : ∀ Q ∈ P, (T Q).Nonempty) :
    (activeDyadicTubes P T).Nonempty := by
  obtain ⟨Q, hQ⟩ := hP
  obtain ⟨L, hL⟩ := hT Q hQ
  exact ⟨L, Finset.mem_biUnion.mpr ⟨Q, hQ, hL⟩⟩

private theorem label_mem_nearby_of_closedBall {k : ℕ}
    {x y : PlanePoint} {r : ℝ}
    (hy : y ∈ Metric.closedBall x r) (hr : r ≤ FrostmanDyadic.side k) :
    FrostmanDyadic.label k y ∈ FrostmanDyadic.nearby k x := by
  have hd : dist y x ≤ FrostmanDyadic.side k :=
    (Metric.mem_closedBall.mp hy).trans hr
  have H (i : Fin 2) :
      FrostmanDyadic.coord k x i - 1 ≤ FrostmanDyadic.coord k y i ∧
      FrostmanDyadic.coord k y i ≤ FrostmanDyadic.coord k x i + 1 := by
    have hb := (FrostmanDyadic.coord_distance_le y x i).trans hd
    obtain ⟨hl, hu⟩ := abs_le.mp hb
    have h₁ : (x i / FrostmanDyadic.side k) - 1 ≤
        y i / FrostmanDyadic.side k := by
      apply (le_div_iff₀ (FrostmanDyadic.side_pos k)).mpr
      rw [sub_mul, div_mul_cancel₀ _ (FrostmanDyadic.side_pos k).ne', one_mul]
      linarith only [hl]
    have h₂ : y i / FrostmanDyadic.side k ≤
        (x i / FrostmanDyadic.side k) + 1 := by
      apply (div_le_iff₀ (FrostmanDyadic.side_pos k)).mpr
      rw [add_mul, div_mul_cancel₀ _ (FrostmanDyadic.side_pos k).ne', one_mul]
      linarith only [hu]
    have A := Int.floor_mono h₁
    have B := Int.floor_mono h₂
    have AA : ⌊(x i / FrostmanDyadic.side k) - ((1 : ℤ) : ℝ)⌋ ≤
        ⌊y i / FrostmanDyadic.side k⌋ := by
      simpa only [Int.cast_one] using A
    have BB : ⌊y i / FrostmanDyadic.side k⌋ ≤
        ⌊(x i / FrostmanDyadic.side k) + ((1 : ℤ) : ℝ)⌋ := by
      simpa only [Int.cast_one] using B
    rw [Int.floor_sub_intCast] at AA
    rw [Int.floor_add_intCast] at BB
    exact ⟨AA, BB⟩
  simp only [FrostmanDyadic.nearby, Finset.mem_product,
    Finset.mem_Icc, FrostmanDyadic.label]
  exact ⟨H 0, H 1⟩

/-- A closed Euclidean ball of radius at most `2⁻ᵏ` is covered by
at most nine origin-anchored half-open dyadic squares of side `2⁻ᵏ`.
The nine-cell constant includes boundary contacts.
Csörnyei–Stull, Remark 3.2, dyadic-to-ball comparison. -/
theorem dyadicClosedBall_covered_by_nine (k : ℕ) (x : PlanePoint)
    {r : ℝ} (hr : r ≤ FrostmanDyadic.side k) :
    ∃ S : Finset DyadicCellAddress, S.card ≤ 9 ∧
      Metric.closedBall x r ⊆
        ⋃ Q ∈ S, dyadicPointCell k Q := by
  refine ⟨FrostmanDyadic.nearby k x, (FrostmanDyadic.card_nearby k x).le, ?_⟩
  intro y hy
  exact Set.mem_iUnion.mpr
    ⟨FrostmanDyadic.label k y, Set.mem_iUnion.mpr
      ⟨label_mem_nearby_of_closedBall hy hr, rfl⟩⟩

end

end Kolmogorov.PointToSet
