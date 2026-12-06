/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib

/-!
# A tree measure from a packing splitting property

Let `K` be a closed nonempty subset of a complete metric space. Suppose every ball
centred in `K` contains many well-separated points of `K` at some small scale:
for each `x ∈ K` and `ρ > 0` there are a radius `δ ≤ ρ/4` and a nonempty finite set
`F ⊆ K ∩ ball x (ρ/2)` of points pairwise at distance at least `4δ` with
`1 ≤ #F · (4δ)^s`. Splitting each node into the balls `closedBall f δ`, `f ∈ F`, and
dividing mass evenly along the tree gives a probability measure on `K` (the push-forward
of Lebesgue measure on `[0,1)` along nested intervals) such that every point of its
support has arbitrarily small balls of mass at most `2^s R^s`.

This is the measure-construction step behind the packing-dimension half of
Stull, *Optimal Oracles for Point-to-Set Principles* (arXiv:2101.11152v2),
Lemma 40, for compact sets: frequent small balls force upper point dimension.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

variable {X : Type*} [MetricSpace X]

/-- The splitting property at exponent `s`. -/
def PackingSplit (K : Set X) (s : ℝ) : Prop :=
  ∀ x ∈ K, ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, ∃ F : Finset X, 0 < δ ∧ δ ≤ ρ / 4 ∧ F.Nonempty ∧
    (∀ f ∈ F, f ∈ K ∧ dist f x < ρ / 2) ∧
    (∀ f ∈ F, ∀ g ∈ F, f ≠ g → 4 * δ ≤ dist f g) ∧
    1 ≤ (F.card : ℝ) * (4 * δ) ^ s

namespace PackingTree

/-- A node: a centre in `K` and a positive radius. -/
structure Node (K : Set X) where
  x : X
  hx : x ∈ K
  ρ : ℝ
  hρ : 0 < ρ

variable {K : Set X} {s : ℝ}

/-- The chosen split of a node. -/
def split (h : PackingSplit K s) (v : Node K) :
    {p : ℝ × Finset X // 0 < p.1 ∧ p.1 ≤ v.ρ / 4 ∧ p.2.Nonempty ∧
      (∀ f ∈ p.2, f ∈ K ∧ dist f v.x < v.ρ / 2) ∧
      (∀ f ∈ p.2, ∀ g ∈ p.2, f ≠ g → 4 * p.1 ≤ dist f g) ∧
      1 ≤ (p.2.card : ℝ) * (4 * p.1) ^ s} :=
  let e := h v.x v.hx v.ρ v.hρ
  ⟨(Classical.choose e, Classical.choose (Classical.choose_spec e)),
    Classical.choose_spec (Classical.choose_spec e)⟩

/-- Number of children. -/
def card (h : PackingSplit K s) (v : Node K) : ℕ := (split h v).1.2.card

theorem card_pos (h : PackingSplit K s) (v : Node K) : 0 < card h v :=
  Finset.card_pos.mpr (split h v).2.2.2.1

/-- The `i`-th child (index taken modulo the number of children). -/
def child (h : PackingSplit K s) (v : Node K) (i : ℕ) : Node K :=
  let F := (split h v).1.2
  let j : Fin F.card := ⟨i % F.card, Nat.mod_lt _ (card_pos h v)⟩
  let f := (F.equivFin.symm j : X)
  { x := f
    hx := ((split h v).2.2.2.2.1 f (F.equivFin.symm j).2).1
    ρ := (split h v).1.1
    hρ := (split h v).2.1 }

theorem child_ρ (h : PackingSplit K s) (v : Node K) (i : ℕ) :
    (child h v i).ρ = (split h v).1.1 := rfl

theorem child_ρ_le (h : PackingSplit K s) (v : Node K) (i : ℕ) :
    (child h v i).ρ ≤ v.ρ / 4 := (split h v).2.2.1

theorem child_dist (h : PackingSplit K s) (v : Node K) (i : ℕ) :
    dist (child h v i).x v.x < v.ρ / 2 := by
  unfold child
  exact ((split h v).2.2.2.2.1 _ (Finset.coe_mem _)).2

theorem child_sep (h : PackingSplit K s) (v : Node K) {i j : ℕ}
    (hi : i < card h v) (hj : j < card h v) (hij : i ≠ j) :
    4 * (split h v).1.1 ≤ dist (child h v i).x (child h v j).x := by
  unfold child
  apply (split h v).2.2.2.2.2.1 _ (Finset.coe_mem _) _ (Finset.coe_mem _)
  intro heq
  apply hij
  have := (split h v).1.2.equivFin.symm.injective (Subtype.ext heq)
  simp only [Fin.mk.injEq] at this
  unfold card at hi hj
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

theorem card_mass (h : PackingSplit K s) (v : Node K) :
    1 ≤ (card h v : ℝ) * (4 * (split h v).1.1) ^ s := (split h v).2.2.2.2.2.2

variable (x₀ : X) (hx₀ : x₀ ∈ K)

/-- The root node. -/
def root : Node K := ⟨x₀, hx₀, 1, one_pos⟩

/-- The node at a path, listed from the last step to the first. -/
def node (h : PackingSplit K s) : List ℕ → Node K
  | [] => root x₀ hx₀
  | i :: p => child h (node h p) i

/-- The nested-interval scale `D p = ∏ (number of children)` along the path. -/
def D (h : PackingSplit K s) : List ℕ → ℝ
  | [] => 1
  | _ :: p => D h p * (card h (node x₀ hx₀ h p) : ℝ)

/-- The left end of the interval of a path. -/
def lo (h : PackingSplit K s) : List ℕ → ℝ
  | [] => 0
  | i :: p => lo h p + i / D x₀ hx₀ h (i :: p)

theorem D_pos (h : PackingSplit K s) : ∀ p, 0 < D x₀ hx₀ h p
  | [] => one_pos
  | i :: p => mul_pos (D_pos h p) (by exact_mod_cast card_pos h _)

theorem one_le_D (h : PackingSplit K s) : ∀ p, 1 ≤ D x₀ hx₀ h p
  | [] => le_rfl
  | i :: p => by
    have h1 := one_le_D h p
    have h2 : (1 : ℝ) ≤ card h (node x₀ hx₀ h p) := by exact_mod_cast card_pos h _
    change 1 ≤ D x₀ hx₀ h p * (card h (node x₀ hx₀ h p) : ℝ)
    nlinarith

/-- One step of the digit expansion: choose the child and renormalize. -/
def step (h : PackingSplit K s) (q : ℝ × List ℕ) : ℝ × List ℕ :=
  let N : ℝ := card h (node x₀ hx₀ h q.2)
  (Int.fract (q.1 * N), ⌊q.1 * N⌋₊ :: q.2)

/-- The state after `m` steps. -/
def traj (h : PackingSplit K s) (m : ℕ) (u : ℝ) : ℝ × List ℕ :=
  (step x₀ hx₀ h)^[m] (u, [])

theorem traj_succ (h : PackingSplit K s) (m : ℕ) (u : ℝ) :
    traj x₀ hx₀ h (m + 1) u = step x₀ hx₀ h (traj x₀ hx₀ h m u) := by
  simp only [traj, Function.iterate_succ_apply']

theorem traj_length (h : PackingSplit K s) (m : ℕ) (u : ℝ) :
    (traj x₀ hx₀ h m u).2.length = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [traj_succ]; simp [step, ih]

/-- Invariants on `[0,1)`: the remainder stays in `[0,1)`, each digit is below the
number of children, and the remainder is the affine renormalization of `u`. -/
theorem traj_inv (h : PackingSplit K s) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (m : ℕ) :
    (traj x₀ hx₀ h m u).1 ∈ Ico (0 : ℝ) 1 ∧
      (traj x₀ hx₀ h m u).1 =
        (u - lo x₀ hx₀ h (traj x₀ hx₀ h m u).2) * D x₀ hx₀ h (traj x₀ hx₀ h m u).2 := by
  induction m with
  | zero => simp [traj, lo, D, hu.1, hu.2]
  | succ m ih =>
    obtain ⟨⟨h0, h1⟩, heq⟩ := ih
    set w := (traj x₀ hx₀ h m u).1
    set p := (traj x₀ hx₀ h m u).2
    have hN : (0 : ℝ) < (card h (node x₀ hx₀ h p) : ℝ) := by
      exact_mod_cast card_pos h (node x₀ hx₀ h p)
    set N : ℝ := (card h (node x₀ hx₀ h p) : ℝ)
    rw [traj_succ]
    simp only [step]
    change Int.fract (w * N) ∈ Ico (0:ℝ) 1 ∧ Int.fract (w * N) =
      (u - lo x₀ hx₀ h (⌊w * N⌋₊ :: p)) * D x₀ hx₀ h (⌊w * N⌋₊ :: p)
    refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    have hwN : 0 ≤ w * N := mul_nonneg h0 hN.le
    have hfl : ((⌊w * N⌋₊ : ℕ) : ℝ) = ((⌊w * N⌋ : ℤ) : ℝ) := by
      rw [← Int.natCast_floor_eq_floor hwN]; rfl
    have hD : D x₀ hx₀ h (⌊w * N⌋₊ :: p) = D x₀ hx₀ h p * N := rfl
    have hDp := D_pos x₀ hx₀ h p
    have hlo : lo x₀ hx₀ h (⌊w * N⌋₊ :: p) =
        lo x₀ hx₀ h p + (⌊w * N⌋₊ : ℝ) / (D x₀ hx₀ h p * N) := by
      simp only [lo, hD]
    rw [hlo, hD, Int.fract, ← hfl, heq]
    field_simp
    ring

theorem digit_lt (h : PackingSplit K s) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (m : ℕ) :
    ∃ i, (traj x₀ hx₀ h (m + 1) u).2 = i :: (traj x₀ hx₀ h m u).2 ∧
      i < card h (node x₀ hx₀ h (traj x₀ hx₀ h m u).2) := by
  obtain ⟨⟨h0, h1⟩, -⟩ := traj_inv x₀ hx₀ h hu m
  refine ⟨_, by rw [traj_succ]; rfl, ?_⟩
  have hN : (0 : ℝ) < card h (node x₀ hx₀ h (traj x₀ hx₀ h m u).2) := by
    exact_mod_cast card_pos h _
  apply Nat.floor_lt (mul_nonneg h0 hN.le) |>.mpr
  calc _ < 1 * (card h (node x₀ hx₀ h (traj x₀ hx₀ h m u).2) : ℝ) :=
        mul_lt_mul_of_pos_right h1 hN
    _ = _ := one_mul _

/-- The centre of the node reached after `m` steps. -/
def centre (h : PackingSplit K s) (m : ℕ) (u : ℝ) : X :=
  (node x₀ hx₀ h (traj x₀ hx₀ h m u).2).x

/-- The radius of the node reached after `m` steps. -/
def radius (h : PackingSplit K s) (m : ℕ) (u : ℝ) : ℝ :=
  (node x₀ hx₀ h (traj x₀ hx₀ h m u).2).ρ

theorem node_succ (h : PackingSplit K s) (m : ℕ) (u : ℝ) :
    node x₀ hx₀ h (traj x₀ hx₀ h (m + 1) u).2 =
      child h (node x₀ hx₀ h (traj x₀ hx₀ h m u).2)
        ⌊(traj x₀ hx₀ h m u).1 * card h (node x₀ hx₀ h (traj x₀ hx₀ h m u).2)⌋₊ := by
  rw [traj_succ]; rfl

theorem radius_succ_le (h : PackingSplit K s) (m : ℕ) (u : ℝ) :
    radius x₀ hx₀ h (m + 1) u ≤ radius x₀ hx₀ h m u / 4 := by
  unfold radius; rw [node_succ]; exact child_ρ_le h _ _

theorem radius_pos (h : PackingSplit K s) (m : ℕ) (u : ℝ) : 0 < radius x₀ hx₀ h m u :=
  (node x₀ hx₀ h _).hρ

theorem radius_le_geom (h : PackingSplit K s) (u : ℝ) (n j : ℕ) :
    radius x₀ hx₀ h (n + j) u ≤ radius x₀ hx₀ h n u * (1 / 4) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc radius x₀ hx₀ h (n + (j + 1)) u ≤ radius x₀ hx₀ h (n + j) u / 4 :=
          radius_succ_le x₀ hx₀ h (n + j) u
      _ ≤ radius x₀ hx₀ h n u * (1 / 4) ^ j / 4 := by linarith
      _ = _ := by ring

theorem radius_anti (h : PackingSplit K s) (u : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    radius x₀ hx₀ h n u ≤ radius x₀ hx₀ h m u := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have := radius_le_geom x₀ hx₀ h u m j
  have hp := radius_pos x₀ hx₀ h m u
  have : radius x₀ hx₀ h m u * (1 / 4) ^ j ≤ radius x₀ hx₀ h m u :=
    mul_le_of_le_one_right hp.le (pow_le_one₀ (by norm_num) (by norm_num))
  linarith

theorem centre_step (h : PackingSplit K s) (m : ℕ) (u : ℝ) :
    dist (centre x₀ hx₀ h m u) (centre x₀ hx₀ h (m + 1) u) ≤ radius x₀ hx₀ h m u / 2 := by
  unfold centre radius
  rw [node_succ, dist_comm]
  exact (child_dist h _ _).le

theorem centre_shift_step (h : PackingSplit K s) (n : ℕ) (u : ℝ) (j : ℕ) :
    dist (centre x₀ hx₀ h (n + j) u) (centre x₀ hx₀ h (n + (j + 1)) u) ≤
      (radius x₀ hx₀ h n u / 2) * (1 / 4) ^ j := by
  calc _ ≤ radius x₀ hx₀ h (n + j) u / 2 := centre_step x₀ hx₀ h (n + j) u
    _ ≤ radius x₀ hx₀ h n u * (1 / 4) ^ j / 2 := by
        linarith [radius_le_geom x₀ hx₀ h u n j]
    _ = _ := by ring

variable [CompleteSpace X]

omit [CompleteSpace X] in
theorem centre_cauchy (h : PackingSplit K s) (u : ℝ) :
    CauchySeq (fun m => centre x₀ hx₀ h m u) := by
  apply cauchySeq_of_le_geometric (1 / 4) (radius x₀ hx₀ h 0 u / 2) (by norm_num)
  intro j
  simpa using centre_shift_step x₀ hx₀ h 0 u j

/-- The limit point of the digit expansion of `u`. -/
def point (h : PackingSplit K s) (u : ℝ) : X :=
  haveI : Nonempty X := ⟨x₀⟩
  limUnder atTop (fun m => centre x₀ hx₀ h m u)

theorem tendsto_point (h : PackingSplit K s) (u : ℝ) :
    Tendsto (fun m => centre x₀ hx₀ h m u) atTop (𝓝 (point x₀ hx₀ h u)) :=
  (centre_cauchy x₀ hx₀ h u).tendsto_limUnder

theorem dist_centre_point (h : PackingSplit K s) (u : ℝ) (n : ℕ) :
    dist (centre x₀ hx₀ h n u) (point x₀ hx₀ h u) ≤ (2 / 3) * radius x₀ hx₀ h n u := by
  have ht : Tendsto (fun j => centre x₀ hx₀ h (n + j) u) atTop (𝓝 (point x₀ hx₀ h u)) :=
    (tendsto_point x₀ hx₀ h u).comp (tendsto_atTop_atTop_of_monotone
      (fun a b hab => by omega) fun b => ⟨b, by omega⟩)
  have := dist_le_of_le_geometric_of_tendsto (1 / 4) (radius x₀ hx₀ h n u / 2) (by norm_num)
    (centre_shift_step x₀ hx₀ h n u) ht 0
  simp only [add_zero, pow_zero, mul_one] at this
  have e : radius x₀ hx₀ h n u / 2 / (1 - 1 / 4) = 2 / 3 * radius x₀ hx₀ h n u := by ring
  linarith

theorem point_mem (h : PackingSplit K s) (hK : IsClosed K) (u : ℝ) : point x₀ hx₀ h u ∈ K :=
  hK.mem_of_tendsto (tendsto_point x₀ hx₀ h u)
    (Eventually.of_forall fun m => (node x₀ hx₀ h (traj x₀ hx₀ h m u).2).hx)

/-- Two points whose digit paths agree up to step `m` but differ at step `m+1` are
at distance at least twice the radius at step `m+1`. -/
theorem sep_of_diverge (h : PackingSplit K s) {u u' : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (hu' : u' ∈ Ico (0 : ℝ) 1) (m : ℕ)
    (heq : (traj x₀ hx₀ h m u).2 = (traj x₀ hx₀ h m u').2)
    (hne : (traj x₀ hx₀ h (m + 1) u).2 ≠ (traj x₀ hx₀ h (m + 1) u').2) :
    2 * radius x₀ hx₀ h (m + 1) u ≤ dist (point x₀ hx₀ h u) (point x₀ hx₀ h u') := by
  obtain ⟨i, hi, hiN⟩ := digit_lt x₀ hx₀ h hu m
  obtain ⟨j, hj, hjN⟩ := digit_lt x₀ hx₀ h hu' m
  set p := (traj x₀ hx₀ h m u).2
  have hp' : (traj x₀ hx₀ h m u').2 = p := heq.symm
  rw [hp'] at hj hjN
  have hij : i ≠ j := by
    intro e; apply hne; rw [hi, hj, e]
  have hni : node x₀ hx₀ h (traj x₀ hx₀ h (m + 1) u).2 = child h (node x₀ hx₀ h p) i := by
    rw [hi]; rfl
  have hnj : node x₀ hx₀ h (traj x₀ hx₀ h (m + 1) u').2 = child h (node x₀ hx₀ h p) j := by
    rw [hj]; rfl
  have hsep := child_sep h (node x₀ hx₀ h p) hiN hjN hij
  have hr : radius x₀ hx₀ h (m + 1) u = (split h (node x₀ hx₀ h p)).1.1 := by
    unfold radius; rw [hni]; rfl
  have hr' : radius x₀ hx₀ h (m + 1) u' = (split h (node x₀ hx₀ h p)).1.1 := by
    unfold radius; rw [hnj]; rfl
  have hci : centre x₀ hx₀ h (m + 1) u = (child h (node x₀ hx₀ h p) i).x := by
    unfold centre; rw [hni]
  have hcj : centre x₀ hx₀ h (m + 1) u' = (child h (node x₀ hx₀ h p) j).x := by
    unfold centre; rw [hnj]
  have d1 := dist_centre_point x₀ hx₀ h u (m + 1)
  have d2 := dist_centre_point x₀ hx₀ h u' (m + 1)
  rw [hci, hr] at d1
  rw [hcj, hr'] at d2
  have tri := dist_triangle4 (child h (node x₀ hx₀ h p) i).x (point x₀ hx₀ h u)
    (point x₀ hx₀ h u') (child h (node x₀ hx₀ h p) j).x
  rw [dist_comm (child h (node x₀ hx₀ h p) i).x] at tri
  rw [dist_comm (point x₀ hx₀ h u') _] at tri
  rw [hr]
  have hδ := (split h (node x₀ hx₀ h p)).2.1
  have hc := dist_comm (child h (node x₀ hx₀ h p) i).x (child h (node x₀ hx₀ h p) j).x
  linarith

/-- Points closer than twice the radius at step `k` share the first `k` digits. -/
theorem path_eq_of_close (h : PackingSplit K s) {u u' : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (hu' : u' ∈ Ico (0 : ℝ) 1) (k : ℕ)
    (hclose : dist (point x₀ hx₀ h u) (point x₀ hx₀ h u') < 2 * radius x₀ hx₀ h k u) :
    ∀ m ≤ k, (traj x₀ hx₀ h m u).2 = (traj x₀ hx₀ h m u').2 := by
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    by_contra hne
    have := sep_of_diverge x₀ hx₀ h hu hu' m (ih (by omega)) hne
    have := radius_anti x₀ hx₀ h u hm
    linarith

omit [CompleteSpace X] in
theorem measurable_traj (h : PackingSplit K s) (m : ℕ) :
    @Measurable ℝ (ℝ × List ℕ) _ (Prod.instMeasurableSpace (β := List ℕ)
      (m₂ := ⊤)) (traj x₀ hx₀ h m) := by
  let : MeasurableSpace (List ℕ) := ⊤
  have : MeasurableSingletonClass (List ℕ) := ⟨fun _ => trivial⟩
  induction m with
  | zero => exact measurable_id.prodMk measurable_const
  | succ m ih =>
    have hstep : Measurable (step x₀ hx₀ h) := by
      apply measurable_from_prod_countable_left
      intro p
      have hm : Measurable fun x : ℝ => x * (card h (node x₀ hx₀ h p) : ℝ) :=
        measurable_id.mul_const _
      refine (measurable_fract.comp hm).prodMk ?_
      exact (measurable_from_top (f := fun n : ℕ => n :: p)).comp
        (Nat.measurable_floor.comp hm)
    have : traj x₀ hx₀ h (m + 1) = step x₀ hx₀ h ∘ traj x₀ hx₀ h m := by
      funext u; exact traj_succ x₀ hx₀ h m u
    rw [this]; exact hstep.comp ih

variable [MeasurableSpace X] [BorelSpace X]

omit [CompleteSpace X] [BorelSpace X] in
theorem measurable_centre (h : PackingSplit K s) (m : ℕ) :
    Measurable (centre x₀ hx₀ h m) := by
  let : MeasurableSpace (List ℕ) := ⊤
  have := measurable_traj x₀ hx₀ h m
  exact (measurable_from_top (f := fun p : List ℕ => (node x₀ hx₀ h p).x)).comp
    (measurable_snd.comp this)

theorem measurable_point (h : PackingSplit K s) : Measurable (point x₀ hx₀ h) :=
  measurable_of_tendsto_metrizable (measurable_centre x₀ hx₀ h)
    (tendsto_pi_nhds.mpr fun u => tendsto_point x₀ hx₀ h u)

omit [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The set of `u ∈ [0,1)` whose first `k` digits form the path `p` lies in an interval
of length `1 / D p`. -/
theorem volume_path_le (h : PackingSplit K s) (k : ℕ) (p : List ℕ) :
    volume {u ∈ Ico (0 : ℝ) 1 | (traj x₀ hx₀ h k u).2 = p} ≤
      ENNReal.ofReal (1 / D x₀ hx₀ h p) := by
  have hDp := D_pos x₀ hx₀ h p
  calc volume {u ∈ Ico (0 : ℝ) 1 | (traj x₀ hx₀ h k u).2 = p} ≤
        volume (Ico (lo x₀ hx₀ h p) (lo x₀ hx₀ h p + 1 / D x₀ hx₀ h p)) := by
        apply measure_mono
        rintro u ⟨hu, hpu⟩
        obtain ⟨⟨h0, h1⟩, heq⟩ := traj_inv x₀ hx₀ h hu k
        rw [hpu] at heq
        rw [heq] at h0 h1
        constructor
        · nlinarith
        · have : (u - lo x₀ hx₀ h p) < 1 / D x₀ hx₀ h p := by
            rw [lt_div_iff₀ hDp]; exact h1
          linarith
    _ = _ := by rw [Real.volume_Ico]; ring_nf

omit [MeasurableSpace X] [BorelSpace X] in
/-- Ball mass along the tree: at every step `k ≥ 1`, the ball of radius twice the step-`k`
radius around the limit point has mass at most `(4 r_k)^s`, measured by the push-forward of
Lebesgue measure on `[0,1)`. -/
theorem ball_mass_le (h : PackingSplit K s) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (k : ℕ) :
    (volume.restrict (Ico (0 : ℝ) 1))
        (point x₀ hx₀ h ⁻¹' ball (point x₀ hx₀ h u) (2 * radius x₀ hx₀ h (k + 1) u)) ≤
      ENNReal.ofReal ((4 * radius x₀ hx₀ h (k + 1) u) ^ s) := by
  set p := (traj x₀ hx₀ h (k + 1) u).2
  have hsub : point x₀ hx₀ h ⁻¹' ball (point x₀ hx₀ h u) (2 * radius x₀ hx₀ h (k + 1) u) ∩
      Ico (0 : ℝ) 1 ⊆ {u' ∈ Ico (0 : ℝ) 1 | (traj x₀ hx₀ h (k + 1) u').2 = p} := by
    rintro u' ⟨hb, hu'⟩
    refine ⟨hu', ?_⟩
    have hd : dist (point x₀ hx₀ h u) (point x₀ hx₀ h u') <
        2 * radius x₀ hx₀ h (k + 1) u := by
      rw [dist_comm]; exact hb
    exact (path_eq_of_close x₀ hx₀ h hu hu' (k + 1) hd (k + 1) le_rfl).symm
  rw [Measure.restrict_apply' measurableSet_Ico]
  refine (measure_mono hsub).trans ((volume_path_le x₀ hx₀ h (k + 1) p).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨i, hi, -⟩ := digit_lt x₀ hx₀ h hu k
  set q := (traj x₀ hx₀ h k u).2
  have hpq : p = i :: q := hi
  have hD : D x₀ hx₀ h p = D x₀ hx₀ h q * card h (node x₀ hx₀ h q) := by rw [hpq]; rfl
  have hrad : radius x₀ hx₀ h (k + 1) u = (split h (node x₀ hx₀ h q)).1.1 := by
    unfold radius; rw [show (traj x₀ hx₀ h (k + 1) u).2 = i :: q from hi]; rfl
  have hmass := card_mass h (node x₀ hx₀ h q)
  have hDq := one_le_D x₀ hx₀ h q
  have hN : (0 : ℝ) < card h (node x₀ hx₀ h q) := by exact_mod_cast card_pos h _
  rw [hD, hrad]
  set N : ℝ := (card h (node x₀ hx₀ h q) : ℝ)
  set a := (4 * (split h (node x₀ hx₀ h q)).1.1) ^ s
  have ha : 0 ≤ a := Real.rpow_nonneg (by linarith [(split h (node x₀ hx₀ h q)).2.1]) _
  rw [div_le_iff₀ (mul_pos (by linarith) hN)]
  nlinarith

end PackingTree

open PackingTree in
/-- A closed nonempty set with the splitting property at exponent `s` carries a
probability measure such that every point of a full-measure set has arbitrarily small balls
of mass at most `2^s R^s`. The measure is the push-forward of Lebesgue measure on `[0,1)`. -/
theorem exists_treeMeasure_of_packingSplit [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    {K : Set X} (hK : IsClosed K) (hne : K.Nonempty) {s : ℝ}
    (h : PackingSplit K s) :
    ∃ φ : ℝ → X, Measurable φ ∧ (∀ u, φ u ∈ K) ∧
      ∀ u ∈ Ico (0 : ℝ) 1, ∀ ε > 0, ∃ R : ℝ, 0 < R ∧ R < ε ∧
        (volume.restrict (Ico (0 : ℝ) 1)) (φ ⁻¹' ball (φ u) R) ≤
          ENNReal.ofReal ((2 : ℝ) ^ s * R ^ s) := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨point x₀ hx₀ h, measurable_point x₀ hx₀ h, point_mem x₀ hx₀ h hK, ?_⟩
  intro u hu ε hε
  -- radius at step k+1 is at most (1/4)^(k+1)
  have hgeom : Tendsto (fun k : ℕ => 2 * ((1 : ℝ) / 4) ^ (k + 1)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 4) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
    simpa using this.const_mul 2
  obtain ⟨k, hk⟩ := (hgeom.eventually (gt_mem_nhds hε)).exists
  refine ⟨2 * radius x₀ hx₀ h (k + 1) u, by linarith [radius_pos x₀ hx₀ h (k + 1) u], ?_, ?_⟩
  · have := radius_le_geom x₀ hx₀ h u 0 (k + 1)
    simp only [zero_add] at this
    have h0 : radius x₀ hx₀ h 0 u = 1 := rfl
    rw [h0, one_mul] at this
    have hpow : (1 / 4 : ℝ) ^ (k + 1) = 1 / 4 * (1 / 4) ^ k := by ring
    have hk' : 2 * ((1:ℝ) / 4) ^ (k + 1) < ε := hk
    linarith
  · refine (ball_mass_le x₀ hx₀ h hu k).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have hr := (radius_pos x₀ hx₀ h (k + 1) u).le
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    ring_nf

end

end Kolmogorov.PointToSet
