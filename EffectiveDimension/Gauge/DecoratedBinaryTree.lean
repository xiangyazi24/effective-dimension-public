/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.Interface.ComputableReals
import Mathlib.Computability.Primrec.List
import KolmogorovMathlib.PointToSet.ComputableMetric.Presentation
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# Decorated binary tree

At depth `k` the remaining height is `1 / (k + 1)`. The stem distance is twice the
remaining height of the common ancestor minus the two remaining heights. A stub
adds its coordinate to the stem distance, except that two points on the same
stub are separated by the absolute difference of their coordinates.
The completed space has a dense enumeration of finite vertices and rational
stub points. A finite scan gives exact rational distances between these centers.
-/

namespace EffectiveDimension.DecoratedBinaryTree

/-- The remaining height at a binary vertex of depth `k`. -/
noncomputable def height (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

/-- The finite prefix of length `k` of a binary end. -/
def vertexPrefix (x : ℕ → Bool) (k : ℕ) : List Bool :=
  List.ofFn (fun i : Fin k => x i)

/-- A positive rational coordinate on a unit segment. -/
abbrev StubCoord := {q : ℚ // 0 < q ∧ q ≤ 1}

/-- The vertices, binary ends, and rational points of the two unit stubs at each vertex. -/
inductive Point
  /-- The vertex reached by the finite binary word. -/
  | vertex (p : List Bool)
  /-- The end following the infinite binary word. -/
  | endPoint (x : ℕ → Bool)
  /-- A point on the designated stub at the finite vertex. -/
  | stub (p : List Bool) (side : Bool) (t : StubCoord)

export Point (vertex endPoint stub)

private theorem height_pos (k : ℕ) : 0 < height k := by
  unfold height
  positivity

private theorem height_strict : StrictAnti height := by
  intro a b hab
  unfold height
  exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ hab)

private theorem height_le {a b : ℕ} (h : a ≤ b) : height b ≤ height a :=
  height_strict.antitone h

private def padded (p : List Bool) (i : ℕ) : Bool := p[i]?.getD false

private def branch : Point → ℕ → Bool
  | .vertex p => padded p
  | .endPoint x => x
  | .stub p _ _ => padded p

private noncomputable def level : Point → ℝ
  | .vertex p => height p.length
  | .endPoint _ => 0
  | .stub p _ _ => height p.length

private theorem level_nonneg (x : Point) : 0 ≤ level x := by
  cases x <;> simp [level, (height_pos _).le]

private theorem has_diff {a b : ℕ → Bool} (h : a ≠ b) :
    ∃ n, a n ≠ b n := by
  by_contra hn
  apply h
  funext n
  by_contra hne
  exact hn ⟨n, hne⟩

private noncomputable def gap (a b : ℕ → Bool) : ℝ := by
  classical
  exact if h : a = b then 0 else height (Nat.find (has_diff h))

private theorem gap_self (x : ℕ → Bool) : gap x x = 0 := by
  classical
  simp [gap]

private theorem gap_nonneg (x y : ℕ → Bool) : 0 ≤ gap x y := by
  classical
  unfold gap
  split
  · rfl
  · exact (height_pos _).le

private theorem height_le_gap {a b : ℕ → Bool} {n : ℕ} (h : a n ≠ b n) :
    height n ≤ gap a b := by
  classical
  have hab : a ≠ b := fun he => h (congrFun he n)
  rw [gap, dite_eq_right hab]
  exact height_le (Nat.find_min' (has_diff hab) h)

private theorem gap_eq_of_first {a b : ℕ → Bool} {n : ℕ}
    (h₁ : ∀ i < n, a i = b i) (h₂ : a n ≠ b n) : gap a b = height n := by
  classical
  have hab : a ≠ b := fun he => h₂ (congrFun he n)
  rw [gap, dite_eq_right hab]
  congr 1
  apply le_antisymm (Nat.find_min' (has_diff hab) h₂)
  exact Nat.le_of_not_gt (fun h => Nat.find_spec (has_diff hab) (h₁ _ h))

private theorem gap_comm (a b : ℕ → Bool) : gap a b = gap b a := by
  classical
  by_cases h : a = b
  · subst b
    rfl
  · rw [gap, dite_eq_right h]
    symm
    apply gap_eq_of_first (a := b) (b := a)
    · intro i hi
      exact (not_ne_iff.mp (Nat.find_min (has_diff h) hi)).symm
    · exact Ne.symm (Nat.find_spec (has_diff h))

private theorem gap_triangle (a b c : ℕ → Bool) : gap a c ≤ max (gap a b) (gap b c) := by
  classical
  by_cases h : a = c
  · subst c
    rw [gap_self]
    exact (gap_nonneg a b).trans (le_max_left _ _)
  · rw [gap, dite_eq_right h]
    let n := Nat.find (has_diff h)
    have hn : a n ≠ c n := Nat.find_spec (has_diff h)
    by_cases hab : a n = b n
    · exact (height_le_gap (fun hbc => hn (hab.trans hbc))).trans (le_max_right _ _)
    · exact (height_le_gap hab).trans (le_max_left _ _)

private theorem gap_le_height {a b : ℕ → Bool} {n : ℕ}
    (h : ∀ i < n, a i = b i) : gap a b ≤ height n := by
  classical
  by_cases hab : a = b
  · subst b
    rw [gap_self]
    exact (height_pos _).le
  · rw [gap, dite_eq_right hab]
    apply height_le
    exact Nat.le_of_not_gt (fun hn => Nat.find_spec (has_diff hab) (h _ hn))

private theorem padded_prefix (x : ℕ → Bool) {k i : ℕ} (hi : i < k) :
    padded (vertexPrefix x k) i = x i := by
  simp [padded, vertexPrefix, getElem?_pos, hi]

private theorem eq_list_of_agree {p q : List Bool} (h : p.length = q.length)
    (ha : ∀ i < p.length, padded p i = padded q i) : p = q := by
  apply List.ext_get h
  intro i hi hj
  simpa [padded, getElem?_pos, hi, hj] using ha i hi

private noncomputable def meetLevel (x y : Point) : ℝ :=
  max (max (level x) (level y)) (gap (branch x) (branch y))

private theorem level_le_meet_left (x y : Point) : level x ≤ meetLevel x y :=
  (le_max_left _ _).trans (le_max_left _ _)

private theorem level_le_meet_right (x y : Point) : level y ≤ meetLevel x y :=
  (le_max_right _ _).trans (le_max_left _ _)

private theorem meet_comm (x y : Point) : meetLevel x y = meetLevel y x := by
  simp only [meetLevel, max_comm (level x) (level y), gap_comm (branch x) (branch y)]

private theorem meet_triangle (x y z : Point) :
    meetLevel x z ≤ max (meetLevel x y) (meetLevel y z) := by
  unfold meetLevel
  apply max_le
  · exact max_le
      ((level_le_meet_left x y).trans (le_max_left _ _))
      ((level_le_meet_right y z).trans (le_max_right _ _))
  · exact (gap_triangle _ _ _).trans <| max_le
      ((le_max_right (max (level x) (level y)) _).trans (le_max_left _ _))
      ((le_max_right (max (level y) (level z)) _).trans (le_max_right _ _))

private noncomputable def baseDist (x y : Point) : ℝ :=
  2 * meetLevel x y - level x - level y

private theorem base_self (x : Point) : baseDist x x = 0 := by
  simp [baseDist, meetLevel, gap_self, max_eq_left (level_nonneg x)]
  ring

private theorem base_nonneg (x y : Point) : 0 ≤ baseDist x y := by
  unfold baseDist
  linarith [level_le_meet_left x y, level_le_meet_right x y]

private theorem base_comm (x y : Point) : baseDist x y = baseDist y x := by
  unfold baseDist
  rw [meet_comm x y]
  ring

private theorem base_triangle (x y z : Point) :
    baseDist x z ≤ baseDist x y + baseDist y z := by
  have hm := meet_triangle x y z
  rw [max_def] at hm
  unfold baseDist
  split at hm <;> linarith [level_le_meet_right x y, level_le_meet_left y z]

private def tag : Point → Option (List Bool × Bool)
  | .stub p s _ => some (p, s)
  | _ => none

private def offset : Point → ℝ
  | .stub _ _ t => (t.val : ℝ)
  | _ => 0

private theorem offset_nonneg (x : Point) : 0 ≤ offset x := by
  cases x with
  | stub p s t =>
    change (0 : ℝ) ≤ (t.val : ℝ)
    exact_mod_cast t.property.1.le
  | vertex => rfl
  | endPoint => rfl

private def stubDist (x y : Point) : ℝ :=
  if tag x = tag y then |offset x - offset y| else offset x + offset y

private theorem stub_self (x : Point) : stubDist x x = 0 := by simp [stubDist]

private theorem stub_nonneg (x y : Point) : 0 ≤ stubDist x y := by
  unfold stubDist
  split
  · exact abs_nonneg _
  · exact add_nonneg (offset_nonneg _) (offset_nonneg _)

private theorem stub_comm (x y : Point) : stubDist x y = stubDist y x := by
  simp only [stubDist, eq_comm (a := tag x) (b := tag y), abs_sub_comm, add_comm]

private theorem stub_triangle (x y z : Point) :
    stubDist x z ≤ stubDist x y + stubDist y z := by
  have hx := offset_nonneg x
  have hy := offset_nonneg y
  have hz := offset_nonneg z
  have hx' := le_abs_self (offset x - offset y)
  have hz' := neg_le_abs (offset y - offset z)
  have hsum : |offset x - offset z| ≤
      |offset x - offset y| + |offset y - offset z| := by
    convert abs_add_le (offset x - offset y) (offset y - offset z) using 2; ring
  by_cases hxy : tag x = tag y <;> by_cases hyz : tag y = tag z
  · simpa [stubDist, hxy, hyz, hxy.trans hyz] using hsum
  · have hxz : tag x ≠ tag z := fun h => hyz (hxy.symm.trans h)
    simp [stubDist,hxy,hyz]
    linarith
  · have hxz : tag x ≠ tag z := fun h => hxy (h.trans hyz.symm)
    simp [stubDist,hyz,hxz]
    linarith
  · simp only [stubDist, ite_eq_right hxy, ite_eq_right hyz]
    split
    · rw [abs_le]
      constructor <;> linarith
    · linarith

private theorem base_eq_zero_levels {x y : Point} (h : baseDist x y = 0) :
    level x = level y ∧ gap (branch x) (branch y) ≤ level x := by
  have h1 := level_le_meet_left x y
  have h2 := level_le_meet_right x y
  have h3 : gap (branch x) (branch y) ≤ meetLevel x y := le_max_right _ _
  unfold baseDist at h
  constructor <;> linarith

private theorem finite_same {p q : List Bool}
    (h : height p.length = height q.length) (hg : gap (padded p) (padded q) ≤ height p.length) :
    p = q := by
  have he : p.length = q.length := height_strict.injective h
  apply eq_list_of_agree he
  intro i hi
  by_contra hh
  exact (not_le_of_gt (height_strict hi)) ((height_le_gap hh).trans hg)

private theorem end_same {a b : ℕ → Bool} (hg : gap a b ≤ 0) : a = b := by
  by_contra h
  obtain ⟨n, hn⟩ := has_diff h
  exact (not_le_of_gt (height_pos n)) ((height_le_gap hn).trans hg)

private theorem separated {x y : Point} (hb : baseDist x y = 0) (hs : stubDist x y = 0) :
    x = y := by
  have ⟨hl, hg⟩ := base_eq_zero_levels hb
  cases x <;> cases y
  case vertex.vertex p q =>
    exact congrArg vertex (finite_same hl hg)
  case endPoint.endPoint a b =>
    exact congrArg endPoint (end_same hg)
  case vertex.endPoint p a =>
    exact ((height_pos p.length).ne' hl).elim
  case endPoint.vertex a p =>
    exact ((height_pos p.length).ne' hl.symm).elim
  case stub.endPoint p side t a =>
    exact ((height_pos p.length).ne' hl).elim
  case endPoint.stub a p side t =>
    exact ((height_pos p.length).ne' hl.symm).elim
  case vertex.stub p q s t =>
    have h : (0 : ℝ) < (t.val : ℝ) := by exact_mod_cast t.property.1
    simp [stubDist, tag, offset, h.ne'] at hs
  case stub.vertex p s t q =>
    have h : (0 : ℝ) < (t.val : ℝ) := by exact_mod_cast t.property.1
    simp [stubDist, tag, offset, h.ne'] at hs
  case stub.stub p s t q v w =>
    have ht : (0 : ℝ) < (t.val : ℝ) := by exact_mod_cast t.property.1
    have hw : (0 : ℝ) < (w.val : ℝ) := by exact_mod_cast w.property.1
    by_cases hh : (p,s) = (q,v)
    · have hp : p = q := congrArg Prod.fst hh
      have hv : s = v := congrArg Prod.snd hh
      subst q
      subst v
      have hn : (t.val : ℝ) - (w.val : ℝ) = 0 := by
        simpa [stubDist, tag, offset] using hs
      have h : t = w := Subtype.ext (by exact_mod_cast sub_eq_zero.mp hn)
      subst w
      rfl
    · simp [stubDist, tag, offset, hh] at hs
      linarith

/-- The path metric on the decorated binary tree, restricted to its named points and ends. -/
noncomputable instance instDecoratedPointMetricSpace : MetricSpace Point where
  dist x y := baseDist x y + stubDist x y
  dist_self x := by simp [base_self, stub_self]
  dist_comm x y := by rw [base_comm x y, stub_comm x y]
  dist_triangle x y z := by linarith [base_triangle x y z, stub_triangle x y z]
  eq_of_dist_eq_zero {x y} h := separated (by linarith [base_nonneg x y, stub_nonneg x y])
    (by linarith [base_nonneg x y, stub_nonneg x y])

/-- Every end is at the remaining height from its prefix vertex. -/
theorem dist_end_prefix (x : ℕ → Bool) (k : ℕ) :
    dist (endPoint x) (vertex (vertexPrefix x k)) = height k := by
  have hk : (vertexPrefix x k).length = k := by simp [vertexPrefix]
  have hg : gap x (padded (vertexPrefix x k)) ≤ height k :=
    gap_le_height (fun i hi => (padded_prefix x hi).symm)
  change baseDist (endPoint x) (vertex (vertexPrefix x k)) + _ = _
  simp [baseDist, meetLevel, level, branch, hk, max_eq_right (height_pos k).le,
    max_eq_left hg, stubDist, tag, offset]
  ring

/-- The distance between distinct ends is twice the remaining height of their common prefix. -/
theorem dist_end_end_of_first_diff (a b : ℕ → Bool) (n : ℕ)
    (h₁ : ∀ i < n, a i = b i) (h₂ : a n ≠ b n) :
    dist (endPoint a) (endPoint b) = 2 * height n := by
  change baseDist (endPoint a) (endPoint b) + _ = _
  simp [baseDist, meetLevel, level, branch, gap_eq_of_first h₁ h₂,
    max_eq_right (height_pos n).le, stubDist, tag, offset]


/-- A depth whose remaining height is smaller than any given positive radius. -/
theorem exists_height_lt {r : ℝ} (hr : 0 < r) : ∃ n, height n < r := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1/r)
  refine ⟨n, (div_lt_iff₀ (by positivity)).2 ?_⟩
  rw [div_lt_iff₀ hr] at hn
  linarith

private theorem dist_end_stub_prefix (x : ℕ → Bool) (k : ℕ) (b : Bool) (t : StubCoord) :
    dist (endPoint x) (stub (vertexPrefix x k) b t) = height k + (t.val : ℝ) := by
  have hk : (vertexPrefix x k).length = k := by simp [vertexPrefix]
  have hg : gap x (padded (vertexPrefix x k)) ≤ height k :=
    gap_le_height (fun i hi => (padded_prefix x hi).symm)
  change baseDist (endPoint x) (stub (vertexPrefix x k) b t) + _ = _
  simp [baseDist, meetLevel, level, branch, hk, max_eq_right (height_pos k).le,
    max_eq_left hg, stubDist, tag, offset]
  ring

private theorem dist_two_stubs (p : List Bool) (t : StubCoord) :
    dist (stub p false t) (stub p true t) = 2 * (t.val : ℝ) := by
  change baseDist (stub p false t) (stub p true t) + _ = _
  simp [baseDist, meetLevel, level, branch, gap_self,
    max_eq_left (height_pos p.length).le, stubDist, tag, offset]
  ring

/-- The complete ambient metric space of the decorated tree. -/
abbrev Space := UniformSpace.Completion Point

/-- A binary end in the complete ambient space. -/
noncomputable def leaf (x : ℕ → Bool) : Space := (endPoint x : Space)

/-- A finite vertex in the complete ambient space. -/
noncomputable def node (p : List Bool) : Space := (vertex p : Space)

/-- Distances from an end to its finite prefixes are preserved in the completion. -/
theorem dist_leaf_prefix (x : ℕ → Bool) (k : ℕ) :
    dist (leaf x) (node (vertexPrefix x k)) = height k := by
  simpa only [leaf, node, UniformSpace.Completion.dist_eq] using dist_end_prefix x k

/-- The distance formula for two ends is preserved in the completion. -/
theorem dist_leaf_leaf_of_first_diff (a b : ℕ → Bool) (n : ℕ)
    (h₁ : ∀ i < n, a i = b i) (h₂ : a n ≠ b n) :
    dist (leaf a) (leaf b) = 2 * height n := by
  simpa only [leaf, UniformSpace.Completion.dist_eq] using dist_end_end_of_first_diff a b n h₁ h₂

/-- Actual diameter, not just the radius bound, of a small ambient ball about an end. -/
theorem diam_ball_leaf (x : ℕ → Bool) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    Metric.diam (Metric.ball (leaf x) r) = 2 * r := by
  apply le_antisymm (Metric.diam_ball hr.le)
  by_contra! h
  let d := Metric.diam (Metric.ball (leaf x) r)
  have hd : 0 ≤ d := Metric.diam_nonneg
  obtain ⟨k, hk⟩ := exists_height_lt (show 0 < r - d/2 by dsimp [d]; linarith)
  obtain ⟨q, hq₀, hq₁⟩ := exists_rat_btwn (show d/2 < r - height k by linarith)
  have hqpos : 0 < (q : ℝ) := by linarith
  have hqtop : (q : ℝ) ≤ 1 := by linarith [height_pos k]
  let t : StubCoord := ⟨q, by exact_mod_cast hqpos, by exact_mod_cast hqtop⟩
  let u : Space := (stub (vertexPrefix x k) false t : Point)
  let v : Space := (stub (vertexPrefix x k) true t : Point)
  have hu : u ∈ Metric.ball (leaf x) r := by
    rw [Metric.mem_ball, dist_comm]
    change dist (↑(endPoint x) : Space) (↑(stub (vertexPrefix x k) false t)) < r
    rw [UniformSpace.Completion.dist_eq, dist_end_stub_prefix]
    change height k + (q : ℝ) < r
    linarith
  have hv : v ∈ Metric.ball (leaf x) r := by
    rw [Metric.mem_ball, dist_comm]
    change dist (↑(endPoint x) : Space) (↑(stub (vertexPrefix x k) true t)) < r
    rw [UniformSpace.Completion.dist_eq, dist_end_stub_prefix]
    change height k + (q : ℝ) < r
    linarith
  have huv := Metric.dist_le_diam_of_mem Metric.isBounded_ball hu hv
  change dist (↑(stub (vertexPrefix x k) false t) : Space)
    (↑(stub (vertexPrefix x k) true t)) ≤ d at huv
  rw [UniformSpace.Completion.dist_eq, dist_two_stubs] at huv
  change 2 * (q : ℝ) ≤ d at huv
  linarith

open scoped Computability

private abbrev Names := List Bool ⊕ (List Bool × Bool × ℚ)

private def decodeName (n : ℕ) : Point :=
  match (@Encodable.decode Names (@Primcodable.toEncodable _ _) n) with
  | some (.inl p) => vertex p
  | some (.inr (p,b,q)) =>
    if h : 0 < q ∧ q ≤ 1 then stub p b ⟨q,h⟩ else vertex []
  | none => vertex []

/-- The index of the finite vertex specified by the given binary word. -/
def name (p : List Bool) : ℕ :=
  @Encodable.encode Names (@Primcodable.toEncodable _ _) (.inl p)

/-- Vertex indices are computed uniformly from finite binary words. -/
theorem name_computable : Computable name :=
  Computable.encode.comp Computable.sumInl

private theorem decodeName_name (p : List Bool) : decodeName (name p) = vertex p := by
  unfold decodeName name
  rw [@Encodable.encodek Names (@Primcodable.toEncodable _ _)]

private theorem decodeName_stub (p : List Bool) (b : Bool) (t : StubCoord) :
    decodeName (@Encodable.encode Names (@Primcodable.toEncodable _ _) (.inr (p,b,t.val))) =
      stub p b t := by
  unfold decodeName
  rw [@Encodable.encodek Names (@Primcodable.toEncodable _ _)]
  exact dite_eq_left t.property

private theorem denseNames : DenseRange decodeName := by
  rw [Metric.denseRange_iff]
  intro x e he
  cases x with
  | vertex p => exact ⟨name p, by rw [decodeName_name, dist_self]; exact he⟩
  | stub p b t =>
    refine ⟨@Encodable.encode Names (@Primcodable.toEncodable _ _) (.inr (p,b,t.val)), ?_⟩
    rw [decodeName_stub, dist_self]
    exact he
  | endPoint s =>
    obtain ⟨k,hk⟩ := exists_height_lt he
    exact ⟨name (vertexPrefix s k), by simpa only [decodeName_name, dist_end_prefix] using hk⟩

/-- The ambient presentation given by finite vertices and rational stub coordinates. -/
noncomputable def presentation : Kolmogorov.PointToSet.Presentation Space where
  ι n := (decodeName n : Space)
  dense := (UniformSpace.Completion.denseRange_coe).comp denseNames
    (UniformSpace.Completion.continuous_coe Point)
  complete := inferInstance

/-- A vertex index names precisely that finite vertex in the presentation. -/
theorem presentation_name (p : List Bool) : presentation.ι (name p) = node p := by
  simp [presentation, decodeName_name, node]

/-- The chosen word index of a prefix attains its tree distance to the end. -/
theorem dist_named_prefix_leaf (x : ℕ → Bool) (k : ℕ) :
    dist (presentation.ι (name (vertexPrefix x k))) (leaf x) = height k := by
  rw [presentation_name, dist_comm, dist_leaf_prefix]

/-- The word for the vertex at depth `k` has length `k`. -/
theorem vertexPrefix_length (x : ℕ → Bool) (k : ℕ) : (vertexPrefix x k).length = k := by
  simp [vertexPrefix]


private abbrev NameData := List Bool × Bool × ℚ

private def decodeData (n : ℕ) : NameData :=
  (((@Encodable.decode Names (@Primcodable.toEncodable _ _) n).getD (.inl [])).elim
    (fun p => (p, false, 0)) (fun p => if 0 < p.2.2 ∧ p.2.2 ≤ 1 then p else ([], false, 0)))

private def meetDepth (pq : List Bool × List Bool) : ℕ :=
  (List.range (min pq.1.length pq.2.length)).findIdx
    (fun i => decide (padded pq.1 i ≠ padded pq.2 i))

private theorem meetDepth_height (p q : List Bool) :
    max (max (height p.length) (height q.length)) (gap (padded p) (padded q)) =
      height (meetDepth (p,q)) := by
  let n := min p.length q.length
  let d := meetDepth (p,q)
  have hmax : max (height p.length) (height q.length) = height n := by
    by_cases h : p.length ≤ q.length
    · simp [n, min_eq_left h, max_eq_left (height_le h)]
    · have h' : q.length ≤ p.length := by omega
      simp [n, min_eq_right h', max_eq_right (height_le h')]
  rw [hmax]
  change max (height n) (gap (padded p) (padded q)) = height d
  have hle : d ≤ n := by
    simpa [d, meetDepth, n] using (List.findIdx_le_length
      (xs := List.range n) (p := fun i => decide (padded p i ≠ padded q i)))
  have hagree : ∀ i < d, padded p i = padded q i := by
    intro i hi
    have h := List.not_of_lt_findIdx
      (p := fun i => decide (padded p i ≠ padded q i)) (xs := List.range n)
      (show i < (List.range n).findIdx (fun i => decide (padded p i ≠ padded q i)) from hi)
    simpa using h
  rcases lt_or_eq_of_le hle with hd | hd
  · have hd' : d < (List.range n).length := by simpa using hd
    have hdiff : padded p d ≠ padded q d := by
      simpa [d, meetDepth, n] using (List.findIdx_getElem (xs := List.range n)
        (p := fun i => decide (padded p i ≠ padded q i)) (w := hd'))
    rw [gap_eq_of_first hagree hdiff, max_eq_right (height_le hle)]
  · rw [max_eq_left]
    · rw [hd]
    · apply gap_le_height
      simpa [hd] using hagree

private def distanceData (ab : NameData × NameData) : ℚ :=
  let a := ab.1
  let b := ab.2
  let k := meetDepth (a.1, b.1)
  let f := fun (n : ℕ) => (1 : ℚ)/((n : ℚ)+1)
  let s := a.2.2
  let t := b.2.2
  (f k + f k - f a.1.length - f b.1.length) +
    if (a.1,a.2.1) = (b.1,b.2.1) then |s-t| else s+t

private theorem decodeData_fields (n : ℕ) :
    branch (decodeName n) = padded (decodeData n).1 ∧
      level (decodeName n) = height (decodeData n).1.length ∧
      offset (decodeName n) = ((decodeData n).2.2 : ℝ) ∧
      tag (decodeName n) =
        if (decodeData n).2.2 = 0 then none else some ((decodeData n).1,(decodeData n).2.1) := by
  unfold decodeData decodeName
  generalize @Encodable.decode Names (@Primcodable.toEncodable _ _) n = y
  rcases y with _ | (p | ⟨p,b,q⟩)
  · simp [branch, level, offset, tag]
  · simp [branch, level, offset, tag]
  · by_cases h : 0 < q ∧ q ≤ 1
    · simp [h, branch, level, offset, tag, h.1.ne']
    · simp [h, branch, level, offset, tag]

private theorem distanceData_eq (i j : ℕ) : (distanceData (decodeData i, decodeData j) : ℝ) =
    dist (presentation.ι i) (presentation.ι j) := by
  rw [show dist (presentation.ι i) (presentation.ι j) =
    dist (decodeName i) (decodeName j) from UniformSpace.Completion.dist_eq _ _]
  change _ = baseDist (decodeName i) (decodeName j) + stubDist (decodeName i) (decodeName j)
  obtain ⟨ha,hal,hao,hat⟩ := decodeData_fields i
  obtain ⟨hb,hbl,hbo,hbt⟩ := decodeData_fields j
  unfold baseDist meetLevel stubDist
  rw [ha,hb,hal,hbl,hao,hbo,hat,hbt,meetDepth_height]
  unfold distanceData
  push_cast
  simp only [height, one_div, two_mul]
  by_cases hx : (decodeData i).2.2 = 0 <;> by_cases hy : (decodeData j).2.2 = 0
  · simp [hx,hy]
  · have hy' : 0 ≤ (((decodeData j).2.2 : ℚ) : ℝ) := hbo ▸ offset_nonneg _
    split <;> simp_all [abs_neg,abs_of_nonneg]
  · have hx' : 0 ≤ (((decodeData i).2.2 : ℚ) : ℝ) := hao ▸ offset_nonneg _
    split <;> simp_all [abs_of_nonneg]
  · simp [hx,hy]
    split <;> simp_all


open Kolmogorov.ComputableReals

private theorem meetDepth_prim : Primrec meetDepth := by
  have hp : Primrec₂ padded := Primrec.list_getD false
  have hn : Primrec (fun pq : List Bool × List Bool => min pq.1.length pq.2.length) :=
    Primrec.nat_min.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)
  have h₁ : Primrec (fun v : (List Bool × List Bool) × ℕ => padded v.1.1 v.2) :=
    hp.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have h₂ : Primrec (fun v : (List Bool × List Bool) × ℕ => padded v.1.2 v.2) :=
    hp.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact Primrec.list_findIdx (Primrec.list_range.comp hn)
    ((PrimrecPred.not (Primrec.eq.comp h₁ h₂)).decide.to₂)

private theorem decodeData_comp : Computable decodeData := by
  have hd : Computable (fun n : ℕ => (@Encodable.decode Names (@Primcodable.toEncodable _ _) n)) :=
    Computable.decode
  have hl : Computable (fun p : List Bool => (p,false,(0 : ℚ))) :=
    Computable.id.pair (Computable.const (false, (0 : ℚ)))
  have hlt : PrimrecPred (fun p : NameData => 0 < p.2.2) :=
    primrec_ratLt.comp (Primrec.const 0) (Primrec.snd.comp Primrec.snd)
  have hle : PrimrecPred (fun p : NameData => p.2.2 ≤ 1) :=
    primrec_ratLe.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
  have hr : Computable (fun p : NameData => if 0 < p.2.2 ∧ p.2.2 ≤ 1 then p else ([],false,0)) :=
    (Primrec.ite (hlt.and hle) Primrec.id (Primrec.const ([],false,0))).to_comp
  exact Computable.sumCasesOn (Computable.option_getD hd (Computable.const (Sum.inl [] : Names))) (hl.comp Computable.snd)
    (hr.comp Computable.snd)

private theorem distanceData_comp : Computable distanceData := by
  let C := NameData × NameData
  have ha : Primrec (fun a : C => a.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun a : C => a.2.1) := Primrec.fst.comp Primrec.snd
  have hs : Computable (fun a : C => a.1.2.2) := Computable.snd.comp (Computable.snd.comp Computable.fst)
  have ht : Computable (fun a : C => a.2.2.2) := Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hc : PrimrecPred (fun a : C => (a.1.1,a.1.2.1) = (a.2.1,a.2.2.1)) :=
    Primrec.eq.comp (ha.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (hb.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have hk := computable_invSucc.comp (meetDepth_prim.comp (ha.pair hb)).to_comp
  have hp := computable_invSucc.comp (Primrec.list_length.comp ha).to_comp
  have hq := computable_invSucc.comp (Primrec.list_length.comp hb).to_comp
  have hstem := computable_ratSub.comp (computable_ratSub.comp (computable_ratAdd.comp hk hk) hp) hq
  have hdiff := computable_ratSub.comp hs ht
  have habs : Computable (fun a : C => |a.1.2.2 - a.2.2.2|) := by
    have hge := (primrec_ratLe.decide.to_comp.comp (Computable.const 0) hdiff)
    refine (Computable.cond hge hdiff (computable_ratNeg.comp hdiff)).of_eq ?_
    intro a
    by_cases h : 0 ≤ a.1.2.2 - a.2.2.2
    · simp [h, abs_of_nonneg]
    · simp [h, abs_of_neg (lt_of_not_ge h)]
  have hstub := Computable.cond hc.decide.to_comp habs (computable_ratAdd.comp hs ht)
  exact (computable_ratAdd.comp hstem hstub).of_eq <| by
    intro a
    by_cases h : (a.1.1,a.1.2.1) = (a.2.1,a.2.2.1) <;> simp [distanceData, h]

/-- A uniform exact rational table computes all distances between named centers. -/
theorem computable_centerDistances :
    ∃ f : ℕ × ℕ → ℚ, Computable f ∧
      ∀ ij, (f ij : ℝ) = dist (presentation.ι ij.1) (presentation.ι ij.2) := by
  exact ⟨_, distanceData_comp.comp ((decodeData_comp.comp Computable.fst).pair
    (decodeData_comp.comp Computable.snd)), fun ij => distanceData_eq ij.1 ij.2⟩

/-- No oracle information is needed for the metric table of the decorated tree. -/
theorem presentation_computable :
    Kolmogorov.PointToSet.ComputablePresentationIn presentation (∅ : Set ℕ) := by
  obtain ⟨f,hf,he⟩ := computable_centerDistances
  refine ⟨fun ip => f ip.1, (hf.comp Computable.fst).computableIn, ?_⟩
  intro i p
  rw [he i, sub_self, abs_zero]
  positivity


/-- Ends that agree on their first `k` bits have distance at most twice the remaining height. -/
theorem dist_leaf_leaf_le_of_agree (x y : ℕ → Bool) (k : ℕ)
    (h : ∀ i < k, x i = y i) : dist (leaf x) (leaf y) ≤ 2 * height k := by
  rw [leaf, leaf, UniformSpace.Completion.dist_eq]
  change baseDist (endPoint x) (endPoint y) + stubDist (endPoint x) (endPoint y) ≤ _
  simp [baseDist, meetLevel, level, branch, max_eq_right (gap_nonneg x y), stubDist, tag, offset]
  linarith [gap_le_height h]

/-- The Cantor parametrization of the ends is continuous for the product topology. -/
theorem continuous_leaf : Continuous leaf := by
  rw [Metric.continuous_iff']
  intro x ε hε
  obtain ⟨k,hk⟩ := exists_height_lt (show 0 < ε/2 by positivity)
  let s : Set (ℕ → Bool) := Set.pi (Set.Iio k) (fun i => {x i})
  have ho : IsOpen s := isOpen_set_pi (Set.finite_Iio k) (fun _ _ => isOpen_discrete _)
  have hm : x ∈ s := by
    intro i _
    exact Set.mem_singleton _
  filter_upwards [ho.mem_nhds hm] with y hy
  have hd := dist_leaf_leaf_le_of_agree y x k (fun i hi => hy i hi)
  linarith

/-- The set of all binary ends is compact in the ambient decorated tree. -/
theorem isCompact_range_leaf : IsCompact (Set.range leaf) :=
  isCompact_range continuous_leaf

end EffectiveDimension.DecoratedBinaryTree
