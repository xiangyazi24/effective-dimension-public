/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.KaryPrefix
import EffectiveDimension.Euclidean.PointChainGrid
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-!
# Geometry of equal-ratio affine iterated-function systems

The Open Set Condition gives pairwise disjoint open cylinders of each
fixed word length. A quantitative open-set certificate supplies an inscribed
ball in every cylinder. The least rational stopping depth admits a strict
lower scale band, and a single finite packing constant bounds all nearby
cylinders independently of the approximation centers and rational hubs.

J. H. Lutz and E. Mayordomo, *Dimensions of Points in Self-Similar
Fractals*, SIAM Journal on Computing 38 (2008), Theorem 4.6,
equal-ratio geometric reduction.
-/

namespace Kolmogorov.PointToSet

open Filter Metric Set
open scoped Topology BigOperators

/-- The Euclidean ambient space for Lutz–Mayordomo (2008), Theorem 4.6. -/
abbrev EqualRatioSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- An affine iterated-function system with common positive rational
contraction ratio and orthogonal linear parts.
Lutz–Mayordomo (2008), Theorem 4.6, equal-ratio case. -/
structure EqualRatioAffineIFS (n k : ℕ) where
  card_ge_two : 2 ≤ k
  ratio : ℚ
  ratio_pos : 0 < ratio
  ratio_lt_one : ratio < 1
  offset : Fin k → EqualRatioSpace n
  orthogonal : Fin k →
    (EqualRatioSpace n ≃ₗᵢ[ℝ] EqualRatioSpace n)

/-- One contractive affine similarity of an equal-ratio system.
Lutz–Mayordomo (2008), Theorem 4.6. -/
def EqualRatioAffineIFS.step {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (i : Fin k)
    (x : EqualRatioSpace n) : EqualRatioSpace n :=
  S.offset i + (S.ratio : ℝ) • S.orthogonal i x

/-- The composition associated with a finite word; the first letter
acts last in the evaluation of an interior point.
Lutz–Mayordomo (2008), Section 4. -/
def EqualRatioAffineIFS.wordStep {n k : ℕ}
    (S : EqualRatioAffineIFS n k)
    (w : List (Fin k)) (x : EqualRatioSpace n) : EqualRatioSpace n :=
  w.foldr (fun i y => S.step i y) x

@[simp] theorem EqualRatioAffineIFS.wordStep_nil {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (x : EqualRatioSpace n) :
    S.wordStep [] x = x := rfl

@[simp] theorem EqualRatioAffineIFS.wordStep_cons {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (i : Fin k)
    (w : List (Fin k)) (x : EqualRatioSpace n) :
    S.wordStep (i :: w) x = S.step i (S.wordStep w x) := rfl

/-- Composition of word similarities agrees with list concatenation.
Lutz–Mayordomo (2008), Section 4. -/
theorem EqualRatioAffineIFS.wordStep_append {n k : ℕ}
    (S : EqualRatioAffineIFS n k)
    (u v : List (Fin k)) (x : EqualRatioSpace n) :
    S.wordStep (u ++ v) x = S.wordStep u (S.wordStep v x) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
      simp only [List.cons_append, S.wordStep_cons]
      rw [ih]

/-- Every affine step multiplies Euclidean distances by the
common contraction ratio. Lutz–Mayordomo (2008), Section 4. -/
theorem EqualRatioAffineIFS.step_dist {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (i : Fin k)
    (x y : EqualRatioSpace n) :
    dist (S.step i x) (S.step i y) =
      (S.ratio : ℝ) * dist x y := by
  have hc : 0 ≤ (S.ratio : ℝ) := by exact_mod_cast S.ratio_pos.le
  simp only [EqualRatioAffineIFS.step, dist_eq_norm, add_sub_add_left_eq_sub,
    ← smul_sub, ← map_sub, norm_smul_of_nonneg hc,
    LinearIsometryEquiv.norm_map]

/-- A word of length m is an exact similarity of ratio c^m.
Lutz–Mayordomo (2008), Section 4. -/
theorem EqualRatioAffineIFS.wordStep_dist {n k : ℕ}
    (S : EqualRatioAffineIFS n k)
    (w : List (Fin k)) (x y : EqualRatioSpace n) :
    dist (S.wordStep w x) (S.wordStep w y) =
      (S.ratio : ℝ) ^ w.length * dist x y := by
  induction w with
  | nil => simp
  | cons i w ih =>
      rw [S.wordStep_cons, S.wordStep_cons, S.step_dist, ih]
      simp only [List.length_cons, pow_succ]
      ring

/-- Every affine word is injective, since its contraction ratio
is positive. Lutz–Mayordomo (2008), Section 4. -/
theorem EqualRatioAffineIFS.wordStep_injective {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (w : List (Fin k)) :
    Function.Injective (S.wordStep w) := by
  intro x y hxy
  have hd := S.wordStep_dist w x y
  rw [hxy, dist_self] at hd
  have hp : 0 < (S.ratio : ℝ) ^ w.length := by
    have hc : 0 < (S.ratio : ℝ) := by exact_mod_cast S.ratio_pos
    exact pow_pos hc _
  have he : dist x y = 0 :=
    (mul_eq_zero.mp hd.symm).resolve_left hp.ne'
  exact dist_eq_zero.mp he

/-- Each affine similarity, hence each word similarity, is onto
Euclidean space. Lutz–Mayordomo (2008), Section 4. -/
theorem EqualRatioAffineIFS.step_surjective {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (i : Fin k) :
    Function.Surjective (S.step i) := by
  intro z
  let x : EqualRatioSpace n :=
    (S.orthogonal i).symm
      (((S.ratio : ℝ)⁻¹) • (z - S.offset i))
  refine ⟨x, ?_⟩
  have hc : (S.ratio : ℝ) ≠ 0 := by
    exact_mod_cast S.ratio_pos.ne'
  simp only [EqualRatioAffineIFS.step, x, LinearIsometryEquiv.apply_symm_apply,
    map_smul, smul_smul]
  rw [mul_inv_cancel₀ hc, one_smul]
  abel

/-- Every finite composition of affine similarities is surjective.
Lutz–Mayordomo (2008), Section 4. -/
theorem EqualRatioAffineIFS.wordStep_surjective {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (w : List (Fin k)) :
    Function.Surjective (S.wordStep w) := by
  induction w with
  | nil => intro x; exact ⟨x, rfl⟩
  | cons i w ih =>
      intro z
      obtain ⟨y, hy⟩ := S.step_surjective i z
      obtain ⟨x, hx⟩ := ih y
      exact ⟨x, by simpa only [S.wordStep_cons, hx] using hy⟩

/-- The image of an open bounded feasible set under every word
remains in that set. Lutz–Mayordomo (2008), OSC argument. -/
structure EqualRatioOSC {n k : ℕ}
    (S : EqualRatioAffineIFS n k) where
  G : Set (EqualRatioSpace n)
  nonemptyG : G.Nonempty
  openG : IsOpen G
  boundedG : Bornology.IsBounded G
  stableG : ∀ i, S.step i '' G ⊆ G
  disjointG : ∀ i j, i ≠ j →
    Disjoint (S.step i '' G) (S.step j '' G)

/-- A rational inner ball and a rational diameter control for
an open-set-condition witness.
Lutz–Mayordomo (2008), Theorem 4.6, geometric constants. -/
structure EqualRatioOSCGeometry {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (W : EqualRatioOSC S) where
  q₀ : Fin n → ℚ
  a : ℚ
  D : ℚ
  a_pos : 0 < a
  a_le_D : a ≤ D
  D_ge_one : 1 ≤ D
  inner_ball :
    Metric.ball (rationalEuclideanPoint q₀) (a : ℝ) ⊆ W.G
  diameter_bound :
    ∀ x ∈ W.G, ∀ y ∈ W.G, dist x y ≤ (D : ℝ)

/-- The OSC feasible set is preserved by every finite word.
Lutz–Mayordomo (2008), open-cylinder induction. -/
theorem EqualRatioOSC.wordStep_stable {n k : ℕ}
    {S : EqualRatioAffineIFS n k} (W : EqualRatioOSC S)
    (w : List (Fin k)) :
    S.wordStep w '' W.G ⊆ W.G := by
  induction w with
  | nil =>
      rintro z ⟨x, hx, rfl⟩
      simpa only [S.wordStep_nil] using hx
  | cons i w ih =>
      rintro z ⟨x, hx, rfl⟩
      change S.step i (S.wordStep w x) ∈ W.G
      exact W.stableG i
        ⟨S.wordStep w x, ih ⟨x, hx, rfl⟩, rfl⟩

/-- An open OSC cylinder is the image of the feasible open set
under the corresponding word similarity.
Lutz–Mayordomo (2008), Section 4. -/
def EqualRatioOSC.cylinder {n k : ℕ}
    {S : EqualRatioAffineIFS n k} (W : EqualRatioOSC S)
    (w : List (Fin k)) : Set (EqualRatioSpace n) :=
  S.wordStep w '' W.G

/-- Two distinct equal-length words produce disjoint open cylinders,
even when their closures touch.
Lutz–Mayordomo (2008), open set condition. -/
theorem EqualRatioOSC.wordStep_ne {n k : ℕ}
    {S : EqualRatioAffineIFS n k} (W : EqualRatioOSC S)
    (w v : List (Fin k)) (hlen : w.length = v.length)
    (hne : w ≠ v) (x y : EqualRatioSpace n)
    (hx : x ∈ W.G) (hy : y ∈ W.G) :
    S.wordStep w x ≠ S.wordStep v y := by
  induction w generalizing v x y with
  | nil =>
      cases v with
      | nil => exact (hne rfl).elim
      | cons j v => simp at hlen
  | cons i w ih =>
      cases v with
      | nil => simp at hlen
      | cons j v =>
          have hlen' : w.length = v.length := by simpa using hlen
          by_cases hij : i = j
          · subst j
            have hwv : w ≠ v := by
              intro h
              exact hne (by simp [h])
            intro heq
            have hi := S.step_dist i (S.wordStep w x) (S.wordStep v y)
            change S.step i (S.wordStep w x) =
              S.step i (S.wordStep v y) at heq
            rw [heq, dist_self] at hi
            have hc : 0 < (S.ratio : ℝ) := by exact_mod_cast S.ratio_pos
            have heq' : S.wordStep w x = S.wordStep v y := by
              apply dist_eq_zero.mp
              exact (mul_eq_zero.mp hi.symm).resolve_left hc.ne'
            exact ih v hlen' hwv x y hx hy heq'
          · intro heq
            have hu : S.wordStep w x ∈ W.G :=
              W.wordStep_stable w ⟨x, hx, rfl⟩
            have hv : S.wordStep v y ∈ W.G :=
              W.wordStep_stable v ⟨y, hy, rfl⟩
            have hu' : S.step i (S.wordStep w x) ∈ S.step i '' W.G :=
              ⟨_, hu, rfl⟩
            have hv' : S.step j (S.wordStep v y) ∈ S.step j '' W.G :=
              ⟨_, hv, rfl⟩
            have hstep :
                S.step i (S.wordStep w x) =
                  S.step j (S.wordStep v y) := by
              simpa only [S.wordStep_cons] using heq
            have hv'' :
                S.step i (S.wordStep w x) ∈ S.step j '' W.G := by
              rw [hstep]
              exact hv'
            exact (Set.disjoint_left.mp (W.disjointG i j hij)) hu' hv''

/-- Distinct equal-level OSC cylinders are disjoint as open sets;
their closures are not required to be disjoint.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem EqualRatioOSC.cylinder_disjoint {n k : ℕ}
    {S : EqualRatioAffineIFS n k} (W : EqualRatioOSC S)
    (w v : List (Fin k)) (hlen : w.length = v.length)
    (hne : w ≠ v) :
    Disjoint (W.cylinder w) (W.cylinder v) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
  exact (W.wordStep_ne w v hlen hne x y hx hy) heq.symm

/-- The diameter bound contracts by the exact word ratio.
Lutz–Mayordomo (2008), OSC cylinder estimates. -/
theorem EqualRatioOSCGeometry.cylinder_distance {n k : ℕ}
    {S : EqualRatioAffineIFS n k} {W : EqualRatioOSC S}
    (g : EqualRatioOSCGeometry S W) (w : List (Fin k))
    (x y : EqualRatioSpace n) (hx : x ∈ W.cylinder w)
    (hy : y ∈ W.cylinder w) :
    dist x y ≤ (g.D : ℝ) * (S.ratio : ℝ) ^ w.length := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rw [S.wordStep_dist]
  have hr : 0 ≤ (S.ratio : ℝ) ^ w.length := by
    have hp : 0 < (S.ratio : ℝ) := by exact_mod_cast S.ratio_pos
    exact (pow_pos hp _).le
  have hdist := g.diameter_bound a ha b hb
  calc
    (S.ratio : ℝ) ^ w.length * dist a b ≤
        (S.ratio : ℝ) ^ w.length * (g.D : ℝ) :=
      mul_le_mul_of_nonneg_left hdist hr
    _ = (g.D : ℝ) * (S.ratio : ℝ) ^ w.length := by ring

/-- Every open OSC cylinder contains a ball whose radius contracts
at the same rate as the word.
Lutz–Mayordomo (2008), Theorem 4.6, packing argument. -/
theorem EqualRatioOSCGeometry.cylinder_inner_ball {n k : ℕ}
    {S : EqualRatioAffineIFS n k} {W : EqualRatioOSC S}
    (g : EqualRatioOSCGeometry S W) (w : List (Fin k)) :
    Metric.ball (S.wordStep w (rationalEuclideanPoint g.q₀))
      ((g.a : ℝ) * (S.ratio : ℝ) ^ w.length) ⊆
        W.cylinder w := by
  intro z hz
  obtain ⟨x, rfl⟩ := S.wordStep_surjective w z
  have hpositive : 0 < (S.ratio : ℝ) ^ w.length := by
    have hc : 0 < (S.ratio : ℝ) := by exact_mod_cast S.ratio_pos
    exact pow_pos hc _
  have ha : 0 < (g.a : ℝ) := by exact_mod_cast g.a_pos
  have hd := S.wordStep_dist w x (rationalEuclideanPoint g.q₀)
  have hx : x ∈ Metric.ball (rationalEuclideanPoint g.q₀) (g.a : ℝ) := by
    rw [Metric.mem_ball]
    have hz' := Metric.mem_ball.mp hz
    rw [hd] at hz'
    nlinarith
  exact ⟨x, g.inner_ball hx, rfl⟩

/-- The inscribed balls of distinct equal-level OSC cylinders
are disjoint. Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem EqualRatioOSCGeometry.inner_balls_disjoint {n k : ℕ}
    {S : EqualRatioAffineIFS n k} {W : EqualRatioOSC S}
    (g : EqualRatioOSCGeometry S W)
    (w v : List (Fin k)) (hlen : w.length = v.length)
    (hne : w ≠ v) :
    Disjoint
      (Metric.ball (S.wordStep w (rationalEuclideanPoint g.q₀))
        ((g.a : ℝ) * (S.ratio : ℝ) ^ w.length))
      (Metric.ball (S.wordStep v (rationalEuclideanPoint g.q₀))
        ((g.a : ℝ) * (S.ratio : ℝ) ^ v.length)) :=
  (W.cylinder_disjoint w v hlen hne).mono
    (g.cylinder_inner_ball w) (g.cylinder_inner_ball v)



/-- A longer symbolic prefix extends a shorter one.
Lutz–Mayordomo (2008), coding addresses. -/
theorem kAryPrefix_extension {k : ℕ}
    (T : ℕ → Fin k) {m p : ℕ} (hmp : m ≤ p) :
    ∃ v : List (Fin k), kAryPrefix T p = kAryPrefix T m ++ v := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmp
  refine ⟨(List.range j).map (fun l => T (m + l)), ?_⟩
  simp [kAryPrefix, List.range_add, List.map_append,
    List.map_map, Function.comp_def]

/-- A positive contraction ratio has zero powers at infinity.
Lutz–Mayordomo (2008), elementary contraction estimate. -/
theorem EqualRatioAffineIFS.ratio_pow_tendsto_zero {n k : ℕ}
    (S : EqualRatioAffineIFS n k) :
    Tendsto (fun m : ℕ => (S.ratio : ℝ) ^ m) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_lt_one
  · exact_mod_cast S.ratio_pos.le
  · exact_mod_cast S.ratio_lt_one

/-- A bounded invariant ball for every finite affine-word map.
Lutz–Mayordomo (2008), elementary contraction geometry. -/
noncomputable def EqualRatioAffineIFS.invariantRadius {n k : ℕ}
    (S : EqualRatioAffineIFS n k) : ℝ :=
  ((∑ i : Fin k, ‖S.offset i‖) + 1) / (1 - (S.ratio : ℝ))

/-- The invariant radius is positive.
Lutz–Mayordomo (2008), contraction geometry. -/
theorem EqualRatioAffineIFS.invariantRadius_pos {n k : ℕ}
    (S : EqualRatioAffineIFS n k) : 0 < S.invariantRadius := by
  have hc : (S.ratio : ℝ) < 1 := by exact_mod_cast S.ratio_lt_one
  have hsum : 0 ≤ ∑ i : Fin k, ‖S.offset i‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  unfold EqualRatioAffineIFS.invariantRadius
  exact div_pos (by linarith) (by linarith)

/-- A single affine step preserves the invariant closed ball.
Lutz–Mayordomo (2008), contraction geometry. -/
theorem EqualRatioAffineIFS.step_invariantRadius {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (i : Fin k)
    (x : EqualRatioSpace n) (hx : ‖x‖ ≤ S.invariantRadius) :
    ‖S.step i x‖ ≤ S.invariantRadius := by
  let c : ℝ := (S.ratio : ℝ)
  let K : ℝ := ∑ j : Fin k, ‖S.offset j‖
  have hc0 : 0 ≤ c := by
    dsimp [c]
    exact_mod_cast S.ratio_pos.le
  have hc1 : c < 1 := by
    dsimp [c]
    exact_mod_cast S.ratio_lt_one
  have hK : ‖S.offset i‖ ≤ K := by
    dsimp [K]
    exact Finset.single_le_sum
      (fun j _ => norm_nonneg (S.offset j)) (Finset.mem_univ i)
  have hden : 1 - c ≠ 0 := ne_of_gt (by linarith)
  have hrad : (1 - c) * S.invariantRadius = K + 1 := by
    change (1 - c) * ((K + 1) / (1 - c)) = K + 1
    field_simp [hden]
  have hnorm :
      ‖S.step i x‖ ≤ ‖S.offset i‖ + c * ‖x‖ := by
    unfold EqualRatioAffineIFS.step
    calc
      ‖S.offset i + (S.ratio : ℝ) • S.orthogonal i x‖ ≤
          ‖S.offset i‖ + ‖(S.ratio : ℝ) • S.orthogonal i x‖ :=
        norm_add_le _ _
      _ = ‖S.offset i‖ + c * ‖x‖ := by
        simp [c, norm_smul_of_nonneg hc0]
  calc
    ‖S.step i x‖ ≤ ‖S.offset i‖ + c * ‖x‖ := hnorm
    _ ≤ K + c * S.invariantRadius := by
      exact add_le_add hK (mul_le_mul_of_nonneg_left hx hc0)
    _ ≤ S.invariantRadius := by linarith only [hrad]

/-- Every affine word preserves the same invariant closed ball.
Lutz–Mayordomo (2008), contraction geometry. -/
theorem EqualRatioAffineIFS.wordStep_invariantRadius {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (w : List (Fin k))
    (x : EqualRatioSpace n) (hx : ‖x‖ ≤ S.invariantRadius) :
    ‖S.wordStep w x‖ ≤ S.invariantRadius := by
  induction w with
  | nil => simpa only [S.wordStep_nil] using hx
  | cons i w ih =>
      simpa only [S.wordStep_cons] using S.step_invariantRadius i
        (S.wordStep w x) ih

/-- Distances between prefix approximants have a uniform geometric
tail bound, independent of the symbolic address.
Lutz–Mayordomo (2008), contraction argument. -/
theorem EqualRatioAffineIFS.prefix_approximation_distance {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (T : ℕ → Fin k)
    {m p : ℕ} (hmp : m ≤ p) :
    dist (S.wordStep (kAryPrefix T m) 0)
      (S.wordStep (kAryPrefix T p) 0) ≤
        S.invariantRadius * (S.ratio : ℝ) ^ m := by
  obtain ⟨v, hv⟩ := kAryPrefix_extension T hmp
  have h0 : ‖(0 : EqualRatioSpace n)‖ ≤ S.invariantRadius := by
    simpa using S.invariantRadius_pos.le
  have htail : ‖S.wordStep v (0 : EqualRatioSpace n)‖ ≤
      S.invariantRadius := S.wordStep_invariantRadius v 0 h0
  have hc : 0 ≤ (S.ratio : ℝ) ^ m :=
    (pow_pos (by exact_mod_cast S.ratio_pos) m).le
  rw [hv, S.wordStep_append, S.wordStep_dist, kAryPrefix_length]
  have ht : dist (0 : EqualRatioSpace n)
      (S.wordStep v 0) ≤ S.invariantRadius := by
    simpa only [dist_zero_left] using htail
  exact (mul_le_mul_of_nonneg_left ht hc).trans_eq (mul_comm _ _)

/-- Finite symbolic approximants form a Cauchy sequence in Euclidean
space. Lutz–Mayordomo (2008), coding-limit construction. -/
theorem EqualRatioAffineIFS.prefix_approximations_cauchy {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (T : ℕ → Fin k) :
    CauchySeq (fun m : ℕ => S.wordStep (kAryPrefix T m) 0) := by
  let f : ℕ → EqualRatioSpace n :=
    fun m => S.wordStep (kAryPrefix T m) 0
  let bound : ℕ → ℝ :=
    fun m => S.invariantRadius * (S.ratio : ℝ) ^ m
  have ht : Tendsto bound atTop (𝓝 0) := by
    dsimp only [bound]
    simpa using (S.ratio_pow_tendsto_zero.const_mul S.invariantRadius)
  have hb : ∀ m p : ℕ, m ≤ p → dist (f m) (f p) ≤ bound m := by
    intro m p hmp
    exact S.prefix_approximation_distance T hmp
  exact cauchySeq_of_le_tendsto_0' bound hb ht

/-- The point coded by an infinite address is the limit of its
finite affine-word approximants, with base point zero.
Lutz–Mayordomo (2008), Theorem 4.6, symbolic coding. -/
@[irreducible]
noncomputable def equalRatioCodePoint {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (T : ℕ → Fin k) :
    EqualRatioSpace n :=
  limUnder atTop (fun m : ℕ => S.wordStep (kAryPrefix T m) 0)

/-- The symbolic limit is the limit of the prefix approximations.
Lutz–Mayordomo (2008), symbolic coding. -/
private theorem equalRatioCodePoint_eq_limUnder {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (T : ℕ → Fin k) :
    equalRatioCodePoint S T =
      limUnder atTop (fun m : ℕ => S.wordStep (kAryPrefix T m) 0) := by
  unfold equalRatioCodePoint
  congr

/-- The finite symbolic approximants converge to their coded point.
Lutz–Mayordomo (2008), symbolic coding. -/
theorem EqualRatioAffineIFS.tendsto_codePoint {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (T : ℕ → Fin k) :
    Tendsto (fun m : ℕ => S.wordStep (kAryPrefix T m) 0)
      atTop (𝓝 (equalRatioCodePoint S T)) := by
  rw [equalRatioCodePoint_eq_limUnder S T]
  exact (S.prefix_approximations_cauchy T).tendsto_limUnder

/-- The self-similar attractor is the image of the complete
symbolic address space. Lutz–Mayordomo (2008), Theorem 4.6. -/
def equalRatioAttractor {n k : ℕ}
    (S : EqualRatioAffineIFS n k) : Set (EqualRatioSpace n) :=
  Set.range (fun T : ℕ → Fin k => equalRatioCodePoint S T)

/-- An eventual bound on distance persists at the limit of a sequence.
Lutz–Mayordomo (2008), symbolic coding estimate. -/
private theorem equalRatio_distance_of_limit
    {X : Type*} [PseudoMetricSpace X]
    (f : ℕ → X) (x y : X) (R : ℝ)
    (hf : Tendsto f atTop (𝓝 y))
    (hbound : ∀ᶠ p : ℕ in atTop, dist x (f p) ≤ R) :
    dist x y ≤ R := by
  have hmem : y ∈ Metric.closedBall x R := by
    apply Metric.isClosed_closedBall.mem_of_tendsto hf
    filter_upwards [hbound] with p hp
    apply Metric.mem_closedBall.mpr
    calc
      dist (f p) x = dist x (f p) := dist_comm _ _
      _ ≤ R := hp
  have hdist : dist y x ≤ R := Metric.mem_closedBall.mp hmem
  calc
    dist x y = dist y x := dist_comm _ _
    _ ≤ R := hdist

/-- A coded point is geometrically close to its length-m affine
prefix evaluated at the origin. Lutz–Mayordomo (2008). -/
theorem EqualRatioAffineIFS.codePoint_prefix_distance {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (T : ℕ → Fin k) (m : ℕ) :
    dist (S.wordStep (kAryPrefix T m) 0)
      (equalRatioCodePoint S T) ≤
        S.invariantRadius * (S.ratio : ℝ) ^ m := by
  let f : ℕ → EqualRatioSpace n :=
    fun p => S.wordStep (kAryPrefix T p) (0 : EqualRatioSpace n)
  let centre : EqualRatioSpace n :=
    S.wordStep (kAryPrefix T m) (0 : EqualRatioSpace n)
  let y : EqualRatioSpace n := equalRatioCodePoint S T
  let R : ℝ := S.invariantRadius * (S.ratio : ℝ) ^ m
  have hf : Tendsto f atTop (𝓝 y) := S.tendsto_codePoint T
  have hbound : ∀ᶠ p : ℕ in atTop, dist centre (f p) ≤ R := by
    filter_upwards [eventually_ge_atTop m] with p hp
    exact S.prefix_approximation_distance T hp
  exact equalRatio_distance_of_limit f centre y R hf hbound

/-- Coding is independent of the base point: finite word images
of any fixed point converge to the same address point.
Lutz–Mayordomo (2008), contraction geometry. -/
theorem EqualRatioAffineIFS.tendsto_codePoint_of_base {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (T : ℕ → Fin k)
    (x : EqualRatioSpace n) :
    Tendsto (fun m : ℕ => S.wordStep (kAryPrefix T m) x)
      atTop (𝓝 (equalRatioCodePoint S T)) := by
  have hdiff :
      Tendsto (fun m : ℕ =>
        dist (S.wordStep (kAryPrefix T m) x)
          (S.wordStep (kAryPrefix T m) 0))
        atTop (𝓝 (0 : ℝ)) := by
    have ht := (S.ratio_pow_tendsto_zero.mul_const (dist x (0 : EqualRatioSpace n)))
    simpa only [S.wordStep_dist, kAryPrefix_length, zero_mul] using ht
  have hmain :
      Tendsto (fun m : ℕ =>
        dist (S.wordStep (kAryPrefix T m) 0) (equalRatioCodePoint S T))
        atTop (𝓝 (0 : ℝ)) :=
    (tendsto_iff_dist_tendsto_zero).mp (S.tendsto_codePoint T)
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun m => dist_nonneg) (fun m => dist_triangle _ _ _)
  simpa using hdiff.add hmain

/-- A coded point belongs to the closure of each open cylinder
specified by its finite prefix.
Lutz–Mayordomo (2008), OSC cylinder closure. -/
theorem EqualRatioOSCGeometry.codePoint_mem_closure_cylinder
    {n k : ℕ} {S : EqualRatioAffineIFS n k}
    {W : EqualRatioOSC S} (g : EqualRatioOSCGeometry S W)
    (T : ℕ → Fin k) (m : ℕ) :
    equalRatioCodePoint S T ∈
      closure (W.cylinder (kAryPrefix T m)) := by
  have ha : 0 < (g.a : ℝ) := by exact_mod_cast g.a_pos
  have hbase : rationalEuclideanPoint g.q₀ ∈ W.G :=
    g.inner_ball (Metric.mem_ball.mpr (by simpa only [dist_self] using ha))
  have hevent :
      ∀ᶠ p : ℕ in atTop,
        S.wordStep (kAryPrefix T p) (rationalEuclideanPoint g.q₀) ∈
          closure (W.cylinder (kAryPrefix T m)) := by
    filter_upwards [eventually_ge_atTop m] with p hp
    obtain ⟨v, hv⟩ := kAryPrefix_extension T hp
    have htail : S.wordStep v (rationalEuclideanPoint g.q₀) ∈ W.G :=
      W.wordStep_stable v ⟨_, hbase, rfl⟩
    apply subset_closure
    exact ⟨S.wordStep v (rationalEuclideanPoint g.q₀),
      htail, by rw [hv, S.wordStep_append]⟩
  exact isClosed_closure.mem_of_tendsto
    (S.tendsto_codePoint_of_base T (rationalEuclideanPoint g.q₀))
    hevent

/-- A coded point lies within the contracted feasible-set diameter
of the cylinder's rational interior base point.
Lutz–Mayordomo (2008), Theorem 4.6, geometric estimate. -/
theorem EqualRatioOSCGeometry.codePoint_anchor_distance
    {n k : ℕ} {S : EqualRatioAffineIFS n k}
    {W : EqualRatioOSC S} (g : EqualRatioOSCGeometry S W)
    (T : ℕ → Fin k) (m : ℕ) :
    dist (equalRatioCodePoint S T)
      (S.wordStep (kAryPrefix T m) (rationalEuclideanPoint g.q₀)) ≤
        (g.D : ℝ) * (S.ratio : ℝ) ^ m := by
  have hcyl := g.codePoint_mem_closure_cylinder T m
  have ha : 0 < (g.a : ℝ) := by exact_mod_cast g.a_pos
  have hbase : rationalEuclideanPoint g.q₀ ∈ W.G :=
    g.inner_ball (Metric.mem_ball.mpr (by simpa only [dist_self] using ha))
  have hpoint : S.wordStep (kAryPrefix T m)
      (rationalEuclideanPoint g.q₀) ∈
      W.cylinder (kAryPrefix T m) :=
    ⟨rationalEuclideanPoint g.q₀, hbase, rfl⟩
  have hcont : Continuous
      (fun x : EqualRatioSpace n =>
        dist x (S.wordStep (kAryPrefix T m)
          (rationalEuclideanPoint g.q₀))) :=
    continuous_id.dist continuous_const
  have hclosed : IsClosed
      {x : EqualRatioSpace n |
        dist x (S.wordStep (kAryPrefix T m)
          (rationalEuclideanPoint g.q₀)) ≤
            (g.D : ℝ) * (S.ratio : ℝ) ^ m} :=
    isClosed_le hcont continuous_const
  have hsubset : W.cylinder (kAryPrefix T m) ⊆
      {x : EqualRatioSpace n |
        dist x (S.wordStep (kAryPrefix T m)
          (rationalEuclideanPoint g.q₀)) ≤
            (g.D : ℝ) * (S.ratio : ℝ) ^ m} := by
    intro x hx
    exact g.cylinder_distance _ x _ hx hpoint |>.trans_eq (by
      rw [kAryPrefix_length])
  exact (closure_minimal hsubset hclosed) hcyl


/-- Rational powers of the common contraction eventually pass every
positive dyadic stopping threshold. Lutz–Mayordomo (2008), scale selection. -/
private theorem equalRatioScale_exists {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (D : ℚ) (hD : 1 ≤ D)
    (r : ℕ) :
    ∃ m : ℕ, 4 * D * S.ratio ^ m ≤ (2 : ℚ)⁻¹ ^ r := by
  have hDpos : 0 < (D : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hD)
  have hlim :
      Tendsto (fun m : ℕ => 4 * (D : ℝ) * (S.ratio : ℝ) ^ m)
        atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (S.ratio_pow_tendsto_zero.const_mul (4 * (D : ℝ)))
  have hr : (0 : ℝ) < (2 : ℝ)⁻¹ ^ r := by positivity
  obtain ⟨m, hm⟩ :=
    (hlim.eventually (gt_mem_nhds hr)).exists
  refine ⟨m, ?_⟩
  have hcast :
      ((4 * D * S.ratio ^ m : ℚ) : ℝ) ≤
        (((2 : ℚ)⁻¹ ^ r : ℚ) : ℝ) := by
    push_cast
    exact hm.le
  exact_mod_cast hcast

/-- The rational stopping depth is the least natural number m
with 4 D c^m no larger than the dyadic radius.
Lutz–Mayordomo (2008), Theorem 4.6, stopping band. -/
noncomputable def equalRatioScale {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (D : ℚ)
    (hD : 1 ≤ D) (r : ℕ) : ℕ :=
  Nat.find (equalRatioScale_exists S D hD r)

/-- The stopping depth attains the rational threshold.
Lutz–Mayordomo (2008), stopping band. -/
theorem equalRatioScale_spec {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (D : ℚ)
    (hD : 1 ≤ D) (r : ℕ) :
    4 * D * S.ratio ^ (equalRatioScale S D hD r) ≤
      (2 : ℚ)⁻¹ ^ r :=
  Nat.find_spec (equalRatioScale_exists S D hD r)

/-- The stopping depth is positive, including at precision zero.
Lutz–Mayordomo (2008), stopping band. -/
theorem equalRatioScale_pos {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (D : ℚ)
    (hD : 1 ≤ D) (r : ℕ) :
    0 < equalRatioScale S D hD r := by
  by_contra h
  have hm : equalRatioScale S D hD r = 0 := Nat.eq_zero_of_not_pos h
  have hs := equalRatioScale_spec S D hD r
  rw [hm, pow_zero] at hs
  have hr : (2 : ℚ)⁻¹ ^ r ≤ 1 :=
    pow_le_one₀ (by norm_num : (0 : ℚ) ≤ (2 : ℚ)⁻¹)
      (by norm_num : (2 : ℚ)⁻¹ ≤ 1)
  nlinarith [hs, hr, hD]

/-- Minimality gives the strict preceding-power threshold.
Lutz–Mayordomo (2008), stopping band. -/
theorem equalRatioScale_strict_previous {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (D : ℚ)
    (hD : 1 ≤ D) (r : ℕ) :
    (2 : ℚ)⁻¹ ^ r <
      4 * D * S.ratio ^ (equalRatioScale S D hD r - 1) := by
  let m := equalRatioScale S D hD r
  have hm : 0 < m := equalRatioScale_pos S D hD r
  have hless : m - 1 < m := by omega
  have hn := Nat.find_min
    (equalRatioScale_exists S D hD r) hless
  exact lt_of_not_ge hn

/-- Exact strict/weak rational stopping band:
c R/(4D) < c^m ≤ R/(4D).
Lutz–Mayordomo (2008), Theorem 4.6, equal-ratio scale choice. -/
theorem equalRatioScale_band {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (D : ℚ)
    (hD : 1 ≤ D) (r : ℕ) :
    S.ratio * ((2 : ℚ)⁻¹ ^ r) / (4 * D) <
        S.ratio ^ (equalRatioScale S D hD r) ∧
      S.ratio ^ (equalRatioScale S D hD r) ≤
        ((2 : ℚ)⁻¹ ^ r) / (4 * D) := by
  let m := equalRatioScale S D hD r
  have hm : 0 < m := equalRatioScale_pos S D hD r
  have hd : 0 < 4 * D := by
    have hp : 0 < D := lt_of_lt_of_le zero_lt_one hD
    positivity
  have hpow : S.ratio ^ m =
      S.ratio ^ (m - 1) * S.ratio := by
    have hlen : m - 1 + 1 = m := by omega
    calc
      S.ratio ^ m = S.ratio ^ (m - 1 + 1) := by rw [hlen]
      _ = S.ratio ^ (m - 1) * S.ratio := by rw [pow_succ]
  have hstop : 4 * D * S.ratio ^ m ≤ (2 : ℚ)⁻¹ ^ r :=
    equalRatioScale_spec S D hD r
  have hprev : (2 : ℚ)⁻¹ ^ r < 4 * D * S.ratio ^ (m - 1) :=
    equalRatioScale_strict_previous S D hD r
  constructor
  · apply (div_lt_iff₀ hd).2
    have ht := mul_lt_mul_of_pos_right hprev S.ratio_pos
    calc
      S.ratio * ((2 : ℚ)⁻¹ ^ r) =
          ((2 : ℚ)⁻¹ ^ r) * S.ratio := by ring
      _ < (4 * D * S.ratio ^ (m - 1)) * S.ratio := ht
      _ = S.ratio ^ m * (4 * D) := by rw [hpow]; ring
  · apply (le_div_iff₀ hd).2
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hstop

/-- A dimension-independent dyadic scale step is bounded by a fixed
number of symbolic steps, uniform in precision.
Lutz–Mayordomo (2008), Theorem 4.6, equal-ratio stopping. -/
theorem equalRatioScale_bounded_gaps {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (D : ℚ)
    (hD : 1 ≤ D) :
    ∃ L : ℕ, 0 < L ∧
      ∀ r : ℕ,
        equalRatioScale S D hD r ≤ equalRatioScale S D hD (r + 1) ∧
        equalRatioScale S D hD (r + 1) ≤
          equalRatioScale S D hD r + L := by
  have hzero :
      Tendsto (fun m : ℕ => (S.ratio : ℝ) ^ m) atTop (𝓝 0) :=
    S.ratio_pow_tendsto_zero
  obtain ⟨L₀, hL₀⟩ :=
    (hzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  let L := L₀ + 1
  have hL : S.ratio ^ L ≤ (2 : ℚ)⁻¹ := by
    have hp : 0 ≤ S.ratio ^ L₀ := pow_nonneg S.ratio_pos.le L₀
    have hle : S.ratio ^ L ≤ S.ratio ^ L₀ := by
      calc
        S.ratio ^ L = S.ratio ^ L₀ * S.ratio := by
          dsimp only [L]
          rw [pow_succ]
        _ ≤ S.ratio ^ L₀ * 1 :=
          mul_le_mul_of_nonneg_left S.ratio_lt_one.le hp
        _ = S.ratio ^ L₀ := by ring
    have hhalf : S.ratio ^ L₀ ≤ (2 : ℚ)⁻¹ := by
      have hcast :
          ((S.ratio ^ L₀ : ℚ) : ℝ) ≤
            (((2 : ℚ)⁻¹ : ℚ) : ℝ) := by
        push_cast
        simpa only [one_div] using hL₀.le
      exact_mod_cast hcast
    exact hle.trans hhalf
  refine ⟨L, by dsimp [L]; omega, ?_⟩
  intro r
  let m := equalRatioScale S D hD r
  let p := equalRatioScale S D hD (r + 1)
  have hstopM := equalRatioScale_spec S D hD r
  have hstopP := equalRatioScale_spec S D hD (r + 1)
  have hstep :
      (2 : ℚ)⁻¹ ^ (r + 1) =
        ((2 : ℚ)⁻¹ ^ r) * (2 : ℚ)⁻¹ := by rw [pow_succ]
  have hR : (2 : ℚ)⁻¹ ^ (r + 1) ≤ (2 : ℚ)⁻¹ ^ r := by
    rw [hstep]
    exact mul_le_of_le_one_right
      (pow_nonneg (by norm_num : (0 : ℚ) ≤ (2 : ℚ)⁻¹) r)
      (by norm_num : (2 : ℚ)⁻¹ ≤ 1)
  constructor
  · exact Nat.find_min' (equalRatioScale_exists S D hD r)
      (hstopP.trans hR)
  · apply Nat.find_min' (equalRatioScale_exists S D hD (r + 1))
    rw [pow_add]
    have hp : 0 ≤ 4 * D * S.ratio ^ m :=
      mul_nonneg
        (mul_nonneg (by norm_num : (0 : ℚ) ≤ 4)
          (le_trans (by norm_num : (0 : ℚ) ≤ 1) hD))
        (pow_nonneg S.ratio_pos.le m)
    calc
      4 * D * (S.ratio ^ m * S.ratio ^ L) =
          (4 * D * S.ratio ^ m) * S.ratio ^ L := by ring
      _ ≤ (4 * D * S.ratio ^ m) * (2 : ℚ)⁻¹ :=
        mul_le_mul_of_nonneg_left hL hp
      _ ≤ ((2 : ℚ)⁻¹ ^ r) * (2 : ℚ)⁻¹ :=
        mul_le_mul_of_nonneg_right hstopM (by norm_num)
      _ = (2 : ℚ)⁻¹ ^ (r + 1) := hstep.symm


/-- A rational hub approximates every translated-and-contracted
interior base point to less than half the inner-ball radius.
Lutz–Mayordomo (2008), geometric coding hubs. -/
def EqualRatioHubAccurate {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (W : EqualRatioOSC S)
    (g : EqualRatioOSCGeometry S W)
    (hub : List (Fin k) → Fin n → ℚ) : Prop :=
  ∀ w : List (Fin k),
    dist (rationalEuclideanPoint (hub w))
      (S.wordStep w (rationalEuclideanPoint g.q₀)) <
        ((g.a : ℝ) / 2) * (S.ratio : ℝ) ^ w.length

/-- A finite enumeration of exactly the k-letter words of length m.
Lutz–Mayordomo (2008), finite symbolic cylinders. -/
def equalRatioWords (k m : ℕ) : Finset (List (Fin k)) :=
  (Finset.univ : Finset (Fin m → Fin k)).image List.ofFn

/-- Every enumerated word has its prescribed length.
Lutz–Mayordomo (2008), finite symbolic cylinders. -/
theorem equalRatioWords_length {k m : ℕ}
    {w : List (Fin k)} (hw : w ∈ equalRatioWords k m) :
    w.length = m := by
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
  simp

/-- The squared rational Euclidean displacement between two
rational vectors. Lutz–Mayordomo (2008), hub enumeration. -/
def equalRatioSquaredDistance {n : ℕ}
    (q v : Fin n → ℚ) : ℚ :=
  ∑ j : Fin n, (q j - v j) ^ 2

/-- Squared rational coordinate distance equals squared Euclidean
distance after embedding in the real Euclidean space.
Lutz–Mayordomo (2008), hub enumeration. -/
theorem equalRatioSquaredDistance_eq {n : ℕ}
    (q v : Fin n → ℚ) :
    (equalRatioSquaredDistance q v : ℝ) =
      dist (rationalEuclideanPoint q)
        (rationalEuclideanPoint v) ^ 2 := by
  rw [EuclideanSpace.dist_eq]
  have hs : 0 ≤ ∑ j : Fin n,
      dist (rationalEuclideanPoint q j)
        (rationalEuclideanPoint v j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [Real.sq_sqrt hs]
  simp only [equalRatioSquaredDistance, rationalEuclideanPoint_apply,
    Real.dist_eq, sq_abs]
  norm_cast

/-- The finite set of stopped words whose rational hubs lie within
twice the target dyadic radius of a rational center.
The comparison is a decidable rational sum of coordinate squares.
Lutz–Mayordomo (2008), Theorem 4.6, overlap enumeration. -/
noncomputable def equalRatioNearbyWords {n k : ℕ}
    (S : EqualRatioAffineIFS n k)
    {W : EqualRatioOSC S} (g : EqualRatioOSCGeometry S W)
    (hub : List (Fin k) → Fin n → ℚ)
    (r : ℕ) (q : Fin n → ℚ) : Finset (List (Fin k)) :=
  (equalRatioWords k (equalRatioScale S g.D g.D_ge_one r)).filter
    (fun w => equalRatioSquaredDistance q (hub w) ≤
      (2 * ((2 : ℚ)⁻¹ ^ r)) ^ 2)

/-- Every nearby word has exactly the stopped length.
Lutz–Mayordomo (2008), finite overlap enumeration. -/
theorem equalRatioNearbyWords_length {n k : ℕ}
    (S : EqualRatioAffineIFS n k)
    {W : EqualRatioOSC S} (g : EqualRatioOSCGeometry S W)
    (hub : List (Fin k) → Fin n → ℚ)
    (r : ℕ) (q : Fin n → ℚ) {w : List (Fin k)}
    (hw : w ∈ equalRatioNearbyWords S g hub r q) :
    w.length = equalRatioScale S g.D g.D_ge_one r :=
  equalRatioWords_length (Finset.mem_filter.mp hw).1

/-- Membership in the nearby list implies a genuine Euclidean
distance bound of twice the dyadic radius.
Lutz–Mayordomo (2008), hub enumeration. -/
theorem equalRatioNearbyWords_dist_le {n k : ℕ}
    (S : EqualRatioAffineIFS n k)
    {W : EqualRatioOSC S} (g : EqualRatioOSCGeometry S W)
    (hub : List (Fin k) → Fin n → ℚ)
    (r : ℕ) (q : Fin n → ℚ) {w : List (Fin k)}
    (hw : w ∈ equalRatioNearbyWords S g hub r q) :
    dist (rationalEuclideanPoint q)
      (rationalEuclideanPoint (hub w)) ≤
        2 * dyadicRadius r := by
  have hq := (Finset.mem_filter.mp hw).2
  have hreal :
      dist (rationalEuclideanPoint q)
        (rationalEuclideanPoint (hub w)) ^ 2 ≤
          (2 * dyadicRadius r) ^ 2 := by
    rw [← equalRatioSquaredDistance_eq]
    have hcast :
        (((2 * ((2 : ℚ)⁻¹ ^ r)) ^ 2 : ℚ) : ℝ) =
          (2 * dyadicRadius r) ^ 2 := by
      simp [dyadicRadius]
    have hrealQ :
        (equalRatioSquaredDistance q (hub w) : ℝ) ≤
          (((2 * ((2 : ℚ)⁻¹ ^ r)) ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast hq
    simpa only [hcast] using hrealQ
  have hp : 0 < dyadicRadius r := dyadicRadius_pos r
  have hd : 0 ≤ dist (rationalEuclideanPoint q)
      (rationalEuclideanPoint (hub w)) := dist_nonneg
  nlinarith only [hreal, hp, hd]

/-- Every candidate's true inner-ball center lies inside the
radius-three target ball; this bound is independent of the hub.
Lutz–Mayordomo (2008), geometric overlap estimate (B2). -/
theorem EqualRatioOSCGeometry.nearby_anchor_distance
    {n k : ℕ} {S : EqualRatioAffineIFS n k}
    {W : EqualRatioOSC S} (g : EqualRatioOSCGeometry S W)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : EqualRatioHubAccurate S W g hub)
    (r : ℕ) (q : Fin n → ℚ) {w : List (Fin k)}
    (hw : w ∈ equalRatioNearbyWords S g hub r q) :
    dist (S.wordStep w (rationalEuclideanPoint g.q₀))
      (rationalEuclideanPoint q) < 3 * dyadicRadius r := by
  let m := equalRatioScale S g.D g.D_ge_one r
  have hlen : w.length = m :=
    equalRatioNearbyWords_length S g hub r q hw
  have hD : 0 ≤ (g.D : ℝ) := by
    exact_mod_cast (le_trans (by norm_num : (0 : ℚ) ≤ 1) g.D_ge_one)
  have ha : (g.a : ℝ) ≤ (g.D : ℝ) := by exact_mod_cast g.a_le_D
  have hc : 0 ≤ (S.ratio : ℝ) ^ m :=
    (pow_pos (by exact_mod_cast S.ratio_pos) m).le
  have hb :
      4 * (g.D : ℝ) * (S.ratio : ℝ) ^ m ≤
        dyadicRadius r := by
    change 4 * (g.D : ℝ) * (S.ratio : ℝ) ^
      (equalRatioScale S g.D g.D_ge_one r) ≤
        (2 : ℝ)⁻¹ ^ r
    have h2 := (Rat.cast_le (K := ℝ)).mpr
      (equalRatioScale_spec S g.D g.D_ge_one r)
    push_cast at h2
    exact h2
  have hsmall :
      (g.a : ℝ) * (S.ratio : ℝ) ^ m ≤ dyadicRadius r / 4 := by
    have hmul := mul_le_mul_of_nonneg_right ha hc
    nlinarith only [hb, hmul]
  have hh : dist
      (S.wordStep w (rationalEuclideanPoint g.q₀))
      (rationalEuclideanPoint (hub w)) <
      ((g.a : ℝ) / 2) * (S.ratio : ℝ) ^ m := by
    rw [dist_comm]
    simpa only [hlen] using hhub w
  have hq : dist (rationalEuclideanPoint (hub w))
      (rationalEuclideanPoint q) ≤ 2 * dyadicRadius r := by
    simpa only [dist_comm] using
      equalRatioNearbyWords_dist_le S g hub r q hw
  have ht := dist_triangle
    (S.wordStep w (rationalEuclideanPoint g.q₀))
    (rationalEuclideanPoint (hub w))
    (rationalEuclideanPoint q)
  have hr := dyadicRadius_pos r
  nlinarith only [hh, hq, ht, hsmall, hr, hc]

/-- Finite-dimensional Euclidean balls support a uniform finite
bound on separated finite subsets of a fixed closed ball.
This is the compactness form of the volume-packing step
in Lutz–Mayordomo (2008), Theorem 4.6. -/
private theorem euclidean_separated_card_bound
    (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Γ : ℕ, 0 < Γ ∧
      ∀ {α : Type*} [DecidableEq α]
        (s : Finset α) (f : α → EqualRatioSpace n),
        (∀ u ∈ s, f u ∈ Metric.closedBall 0 (3 : ℝ)) →
        (∀ u ∈ s, ∀ v ∈ s, u ≠ v → ε < dist (f u) (f v)) →
        s.card < Γ := by
  classical
  have hcover :
      Metric.closedBall (0 : EqualRatioSpace n) (3 : ℝ) ⊆
        ⋃ z : EqualRatioSpace n, Metric.ball z (ε / 3) := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨z,
      by simp only [Metric.mem_ball, dist_self]; positivity⟩
  obtain ⟨F, hF⟩ :=
    (isCompact_closedBall (0 : EqualRatioSpace n) (3 : ℝ)).elim_finite_subcover
      (fun z : EqualRatioSpace n => Metric.ball z (ε / 3))
      (fun _ => Metric.isOpen_ball) hcover
  refine ⟨F.card + 1, by omega, ?_⟩
  intro α _ s f hb hsep
  have hchoose (u : s) :
      ∃ z : F, dist (f u.val) z.val < ε / 3 := by
    have hu := hF (hb u.val u.property)
    simp only [Set.mem_iUnion, Metric.mem_ball] at hu
    obtain ⟨z, hz, hdist⟩ := hu
    exact ⟨⟨z, hz⟩, hdist⟩
  let choosePoint : s → F := fun u => Classical.choose (hchoose u)
  have hdist (u : s) :
      dist (f u.val) (choosePoint u).val < ε / 3 :=
    Classical.choose_spec (hchoose u)
  have hinjective : Function.Injective choosePoint := by
    intro u v huv
    by_contra hne
    have hneval : u.val ≠ v.val := by
      intro h
      exact hne (Subtype.ext h)
    have hsep' := hsep u.val u.property v.val v.property hneval
    have ht := dist_triangle (f u.val) (choosePoint u).val (f v.val)
    rw [huv] at ht
    have hv := hdist v
    have hu := hdist u
    have hupper : dist (f u.val) (f v.val) < ε / 3 + ε / 3 := by
      calc
        dist (f u.val) (f v.val) ≤
            dist (f u.val) (choosePoint v).val +
            dist (choosePoint v).val (f v.val) := by
          simpa only [huv] using ht
        _ < ε / 3 + ε / 3 := by
          exact add_lt_add (by simpa only [huv] using hu)
            (by simpa only [dist_comm] using hv)
    have htwothirds : ε / 3 + ε / 3 < ε := by
      linarith only [hε]
    exact (lt_irrefl ε) (hsep'.trans (hupper.trans htwothirds))
  have hcard : s.card ≤ F.card := by
    simpa using Fintype.card_le_of_injective choosePoint hinjective
  omega

/-- Scaling a difference about a common center multiplies Euclidean
distances by the absolute scaling factor.
Lutz–Mayordomo (2008), overlap normalization. -/
private theorem equalRatio_normalized_distance {n : ℕ}
    (p v q : EqualRatioSpace n) (R : ℝ) (hR : 0 < R) :
    dist (R⁻¹ • (p - q)) (R⁻¹ • (v - q)) =
      R⁻¹ * dist p v := by
  have hsub : (p - q) - (v - q) = p - v := by abel
  rw [dist_eq_norm, ← smul_sub, hsub]
  rw [norm_smul_of_nonneg (inv_nonneg.mpr hR.le)]
  rw [dist_eq_norm]

/-- The overlap count is uniformly finite with a constant chosen
from the OSC geometry before the hub, target point, or precision.
This theorem does not assume computability of the hub.
Lutz–Mayordomo (2008), Theorem 4.6, equal-ratio OSC argument. -/
theorem equalRatio_nearby_bound_uniform
    {n k : ℕ}
    (S : EqualRatioAffineIFS n k)
    (W : EqualRatioOSC S)
    (g : EqualRatioOSCGeometry S W) :
    ∃ Γ : ℕ, 0 < Γ ∧
      ∀ hub : List (Fin k) → Fin n → ℚ,
        EqualRatioHubAccurate S W g hub →
        ∀ (r : ℕ) (q : Fin n → ℚ),
          (equalRatioNearbyWords S g hub r q).card < Γ := by
  let a : ℝ := (g.a : ℝ)
  let D : ℝ := (g.D : ℝ)
  let c : ℝ := (S.ratio : ℝ)
  let ε : ℝ := a * c / (2 * D)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast g.a_pos
  have hD : 0 < D := by dsimp [D]; exact_mod_cast
    (lt_of_lt_of_le zero_lt_one g.D_ge_one)
  have hc : 0 < c := by dsimp [c]; exact_mod_cast S.ratio_pos
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨Γ, hΓpos, hΓ⟩ := euclidean_separated_card_bound n ε hε
  refine ⟨Γ, hΓpos, ?_⟩
  intro hub hhub r q
  let m := equalRatioScale S g.D g.D_ge_one r
  let R : ℝ := dyadicRadius r
  let qpoint : EqualRatioSpace n := rationalEuclideanPoint q
  let anchor : List (Fin k) → EqualRatioSpace n :=
    fun w => S.wordStep w (rationalEuclideanPoint g.q₀)
  let scaled : List (Fin k) → EqualRatioSpace n :=
    fun w => R⁻¹ • (anchor w - qpoint)
  have hR : 0 < R := dyadicRadius_pos r
  have hband : c * R / (4 * D) < c ^ m := by
    change (S.ratio : ℝ) * ((2 : ℝ)⁻¹ ^ r) /
      (4 * (g.D : ℝ)) <
        (S.ratio : ℝ) ^ (equalRatioScale S g.D g.D_ge_one r)
    have h2 := (Rat.cast_lt (K := ℝ)).mpr
      (equalRatioScale_band S g.D g.D_ge_one r).1
    push_cast at h2
    exact h2
  have hp : 0 < a * c / (2 * D) := hε
  have hb :
      ∀ w ∈ equalRatioNearbyWords S g hub r q,
        scaled w ∈ Metric.closedBall 0 (3 : ℝ) := by
    intro w hw
    have hd := g.nearby_anchor_distance hub hhub r q hw
    have hscale :
        dist (scaled w) (0 : EqualRatioSpace n) =
          R⁻¹ * dist (anchor w) qpoint := by
      dsimp [scaled]
      rw [dist_eq_norm, sub_zero,
        norm_smul_of_nonneg (inv_nonneg.mpr hR.le)]
      simp only [dist_eq_norm]
    rw [Metric.mem_closedBall, hscale]
    have hh := mul_lt_mul_of_pos_left hd (inv_pos.mpr hR)
    have hrInv : R⁻¹ * R = 1 := inv_mul_cancel₀ hR.ne'
    nlinarith only [hh, hrInv]
  have hs :
      ∀ w ∈ equalRatioNearbyWords S g hub r q,
        ∀ v ∈ equalRatioNearbyWords S g hub r q,
          w ≠ v → ε < dist (scaled w) (scaled v) := by
    intro w hw v hv hne
    have hlenw : w.length = m :=
      equalRatioNearbyWords_length S g hub r q hw
    have hlenv : v.length = m :=
      equalRatioNearbyWords_length S g hub r q hv
    have hdis := g.inner_balls_disjoint w v (hlenw.trans hlenv.symm) hne
    have hradius : 0 < a * c ^ m := by positivity
    have hdis' :
        Disjoint (Metric.ball (anchor w) (a * c ^ m))
          (Metric.ball (anchor v) (a * c ^ m)) := by
      simpa only [anchor, a, c, hlenw, hlenv] using hdis
    have hsep : 2 * (a * c ^ m) ≤ dist (anchor w) (anchor v) := by
      by_contra hnot
      have hlt : dist (anchor w) (anchor v) <
          (a * c ^ m) + (a * c ^ m) := by
        have ht : dist (anchor w) (anchor v) <
            2 * (a * c ^ m) := lt_of_not_ge hnot
        linarith only [ht]
      obtain ⟨z, hwz, hzv⟩ := exists_dist_lt_lt hradius hradius hlt
      have hzW : z ∈ Metric.ball (anchor w) (a * c ^ m) := by
        apply Metric.mem_ball.mpr
        calc
          dist z (anchor w) = dist (anchor w) z := dist_comm _ _
          _ < a * c ^ m := hwz
      have hzV : z ∈ Metric.ball (anchor v) (a * c ^ m) :=
        Metric.mem_ball.mpr hzv
      exact (Set.disjoint_left.mp hdis') hzW hzV
    have hratio : ε * R < 2 * (a * c ^ m) := by
      have hmult :
          (2 * a) * (c * R / (4 * D)) < (2 * a) * c ^ m :=
        mul_lt_mul_of_pos_left hband (by positivity : 0 < 2 * a)
      have heq : ε * R = (2 * a) * (c * R / (4 * D)) := by
        dsimp [ε]
        field_simp [hD.ne']; ring
      calc
        ε * R = (2 * a) * (c * R / (4 * D)) := heq
        _ < (2 * a) * c ^ m := hmult
        _ = 2 * (a * c ^ m) := by ring
    have hdst : ε * R < dist (anchor w) (anchor v) :=
      hratio.trans_le hsep
    rw [equalRatio_normalized_distance _ _ _ R hR]
    have hRne : R ≠ 0 := hR.ne'
    have hmul := mul_lt_mul_of_pos_left hdst (inv_pos.mpr hR)
    have hi : R⁻¹ * (ε * R) = ε := by field_simp
    rw [hi] at hmul
    exact hmul
  exact hΓ (equalRatioNearbyWords S g hub r q) scaled hb hs


end Kolmogorov.PointToSet
