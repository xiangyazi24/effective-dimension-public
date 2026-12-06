/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.DaviesLower
import EffectiveDimension.Optimal.DaviesFibre
import EffectiveDimension.Optimal.MaskedPointSupply
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Stull's Theorem 25: a CH counterexample for projections

Assuming the continuum hypothesis, for every `s ∈ (0, 1)` there is a plane set
`E` with `dimH E = 1 + s` whose projection in every direction
`θ ∈ (π/4, 3π/4)` has Hausdorff dimension exactly `s`.

## Construction

Index the oracles `Set ℕ` by a well-order with countable initial segments
(this is where CH is used) and let `dir : Set ℕ → (π/4, 3π/4)` be onto. For an
index `α`:

* `x_α` is random relative to `α`;
* `y_α` is random relative to `α` joined with the point oracle of `x_α`;
* `z_α` copies `y_α` except on the Lemma 18 blocks `[a_n, b_n)`, where the
  selector of Observation 26 writes digits making
  `cos θ · x_α + sin θ · z_α` simple for `θ = dir β_n`, `β_n` running through
  the predecessors of `α`, each infinitely often.

`E = {(x_α, z_α)}`. No transfinite recursion is needed: each point depends only
on its own index and on the fixed direction map.

## Proof

* Lower bound `dimH E ≥ 1 + s`: the point indexed by an oracle `A` has
  dimension at least `1 + s` relative to `A` (`daviesPlanePoint_dimension_lower`),
  so every oracle sees a point of dimension `1 + s`.
* Lemma 27, `dimH(p_θ E) ≤ s` for `θ = dir γ`: relative to the join of the point
  oracles of the projections of points with index at most `γ`, those
  projections have dimension zero; every later index `α` has `γ` as a
  predecessor, so infinitely many blocks were written for `θ` and the uniform
  selector bound gives lower dimension at most `s`.
* `dimH E ≤ dimH(p_θ E) + 1` for every `θ` in the range (`davies_dimH_le_proj_add_one`),
  which with Lemma 27 at `θ = π/2` gives `dimH E ≤ 1 + s`, and with the lower
  bound gives `dimH(p_θ E) ≥ s`.

Reference: D. M. Stull, *Optimal Oracles for Point-to-Set Principles*, §4.1.
-/

namespace Kolmogorov.PointToSet

open Filter Real
open scoped Topology ENNReal Computability

/-! ### Directions -/

/-- The directions used in Theorem 25 satisfy `1/2 ≤ sin θ`. -/
theorem half_le_sin_of_mem_Ioo {θ : ℝ} (h : θ ∈ Set.Ioo (π / 4) (3 * π / 4)) :
    1 / 2 ≤ Real.sin θ := by
  obtain ⟨h1, h2⟩ := h
  have hpi := Real.pi_pos
  rw [← Real.sin_pi_div_six]
  rcases le_or_gt θ (π / 2) with hθ | hθ
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθ (by linarith)
  · rw [← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

theorem pi_div_two_mem_Ioo : π / 2 ∈ Set.Ioo (π / 4) (3 * π / 4) := by
  have := Real.pi_pos
  constructor <;> linarith

/-- The data of the construction: a well-order of the oracles with countable
initial segments and a surjection onto the directions. -/
structure DaviesData where
  O : CountablePredecessorOrder (Set ℕ)
  dir : Set ℕ → ℝ
  dir_mem : ∀ γ, dir γ ∈ Set.Ioo (π / 4) (3 * π / 4)
  dir_onto : ∀ θ ∈ Set.Ioo (π / 4) (3 * π / 4), ∃ γ, dir γ = θ

/-- Under CH the construction data exist. -/
theorem exists_daviesData_of_CH (CH : Cardinal.mk ℝ = Cardinal.aleph 1) :
    Nonempty DaviesData := by
  obtain ⟨O⟩ := countablePredecessorOrder_sets_of_CH CH
  have hlt : π / 4 < 3 * π / 4 := by have := Real.pi_pos; linarith
  have hcard : Cardinal.mk (Set ℕ) = Cardinal.mk (Set.Ioo (π / 4) (3 * π / 4)) := by
    rw [Cardinal.mk_set_nat, Cardinal.mk_Ioo_real hlt]
  obtain ⟨e⟩ := Cardinal.eq.1 hcard
  exact ⟨{ O := O
           dir := fun γ => (e γ).1
           dir_mem := fun γ => (e γ).2
           dir_onto := fun θ hθ => ⟨e.symm ⟨θ, hθ⟩, by simp⟩ }⟩

namespace DaviesData

variable (D : DaviesData)

/-- The direction assigned to block `n` of the point indexed by `α`: the
direction of the `n`-th repeated predecessor, or `π/2` at an initial index. -/
noncomputable def angle (α : Set ℕ) (n : ℕ) : ℝ :=
  match stullPredecessorRepeat D.O α n with
  | none => π / 2
  | some b => D.dir b.1

theorem angle_mem (α : Set ℕ) (n : ℕ) :
    D.angle α n ∈ Set.Ioo (π / 4) (3 * π / 4) := by
  unfold angle
  split
  · exact pi_div_two_mem_Ioo
  · exact D.dir_mem _

theorem angle_often (α γ : Set ℕ) (h : D.O.r γ α) (N : ℕ) :
    ∃ n, N ≤ n ∧ D.angle α n = D.dir γ := by
  obtain ⟨n, hn, hrep⟩ := stullPredecessorRepeat_often D.O α ⟨γ, h⟩ N
  exact ⟨n, hn, by simp [angle, hrep]⟩

/-- The first coordinate source, random relative to the index. -/
noncomputable def xSource (α : Set ℕ) : EuclideanSpace ℝ (Fin 1) :=
  stullRelativeChoices.point α

/-- The donor for the second coordinate. -/
noncomputable def ySource (α : Set ℕ) : EuclideanSpace ℝ (Fin 1) :=
  stullRelativeChoices.point
    (oracleJoin α (euclideanPointOracle 1 (euclideanOne (xSource α 0))))

variable (sch : DaviesSchedule)

/-- The digit stream of the second coordinate over a block schedule. -/
noncomputable def zStream (α : Set ℕ) : ℕ → Bool :=
  daviesSelectedStream sch (fun n => Real.cos (D.angle α n))
    (fun n => Real.sin (D.angle α n)) (signedBinaryBit (xSource α 0))
    (signedBinaryBit (ySource α 0))

/-- The point indexed by `α`, as a pair of reals. -/
noncomputable def point (α : Set ℕ) : ℝ × ℝ :=
  (xSource α 0, binaryReal (D.zStream sch α))

/-- The constructed set, as pairs of reals. -/
noncomputable def pairs : Set (ℝ × ℝ) := Set.range (D.point sch)

/-- The constructed plane set. -/
noncomputable def set : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun q : ℝ × ℝ => kakeyaPlanePoint q.1 q.2) '' D.pairs sch

theorem euclideanOne_eta (v : EuclideanSpace ℝ (Fin 1)) : euclideanOne (v 0) = v := by
  ext i
  fin_cases i
  rfl

theorem xSource_random (α : Set ℕ) :
    IsRelativePrefixRandom α (euclideanOne (xSource α 0)) := by
  rw [euclideanOne_eta]
  exact stullRelativeChoices.point_random α

theorem ySource_random (α : Set ℕ) :
    IsRelativePrefixRandom
      (oracleJoin α (euclideanPointOracle 1 (euclideanOne (xSource α 0))))
      (ySource α) :=
  stullRelativeChoices.point_random _

theorem point_mem_square (α : Set ℕ) :
    0 ≤ (D.point sch α).1 ∧ (D.point sch α).1 ≤ 1 ∧
      0 ≤ (D.point sch α).2 ∧ (D.point sch α).2 ≤ 1 := by
  have hx := stullRelativeChoices.point_random α
  refine ⟨hx.1, hx.2.1.le, binaryReal_nonneg_of _, ?_⟩
  have h := (binaryReal_mem_daviesPrefix (D.zStream sch α) 0).2
  simpa [daviesPrefixNat, point] using h

theorem pairs_mem_square : ∀ q ∈ D.pairs sch,
    0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 := by
  rintro _ ⟨α, rfl⟩
  exact D.point_mem_square sch α

/-- Every oracle sees a point of the set whose dimension is at least that of
the point indexed by the oracle. -/
theorem le_dimH_set_of_point (t : ℝ≥0∞)
    (h : ∀ α : Set ℕ, t ≤ (staticPointDimensions (euclideanPresentation 2) α
      (kakeyaPlanePoint (D.point sch α).1 (D.point sch α).2)).1) :
    t ≤ dimH (D.set sch) := by
  obtain ⟨A, hA⟩ := hausdorffAchievingOracle (euclideanPresentation 2) (D.set sch)
  refine le_trans ?_ hA
  refine (h A).trans ?_
  exact le_iSup₂ (f := fun w (_ : w ∈ D.set sch) =>
    (staticPointDimensions (euclideanPresentation 2) A w).1) _
    ⟨D.point sch A, ⟨A, rfl⟩, rfl⟩

/-- Every point of the set has dimension at least one relative to its own
index, since its first coordinate is random. -/
theorem point_dimension_one (α : Set ℕ) :
    1 ≤ (staticPointDimensions (euclideanPresentation 2) α
      (kakeyaPlanePoint (D.point sch α).1 (D.point sch α).2)).1 := by
  set z := euclideanOne (D.point sch α).2
  have h1 := isRelativePrefixRandom_dimension_one α _ (xSource_random α)
  have h4 := euclideanProduct_pointwise_chain_lower_right 1 1 one_pos one_pos α
    z (euclideanOne (xSource α 0))
  have h5 := euclideanAppend_dimension_swap 1 1 α z (euclideanOne (xSource α 0))
  calc (1 : ℝ≥0∞) ≤ _ := h1
    _ ≤ _ := le_self_add
    _ ≤ _ := h4
    _ = _ := h5

/-! ### The projection upper bound (Lemma 27) -/

/-- The projection of the point indexed by `α` in direction `θ`. -/
noncomputable def proj (θ : ℝ) (α : Set ℕ) : ℝ :=
  Real.cos θ * (D.point sch α).1 + Real.sin θ * (D.point sch α).2

private theorem log_ratio_tendsto (C : ℝ) :
    Tendsto (fun r : ℕ => (C * Real.logb 2 ((r : ℝ) + 2) + C) / (r : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun r : ℕ => Real.logb 2 ((r : ℝ) + 2) / (r : ℝ)) atTop (𝓝 0) :=
    stullCopiedBlock_logarithm_tendsto_zero
  have hinv : Tendsto (fun r : ℕ => C / (r : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C
  have h := (hlog.const_mul C).add hinv
  simp only [mul_zero, add_zero] at h
  refine h.congr fun r => ?_
  ring

theorem _root_.Kolmogorov.PointToSet.DaviesSchedule.upper_tendsto :
    Tendsto sch.upper atTop atTop :=
  tendsto_atTop_mono (fun n => (sch.lt_upper n).le) tendsto_id

/-- For a later index, the projection in an assigned direction has lower
dimension at most the limiting block ratio, relative to every oracle. -/
theorem proj_dimension_upper_of_lt {t : ℝ} (ht : 0 ≤ t)
    (hratio : Tendsto (fun n => (sch.lower n : ℝ) / (sch.upper n : ℝ)) atTop (𝓝 t))
    (B : Set ℕ) (γ α : Set ℕ) (h : D.O.r γ α) :
    (staticPointDimensions (euclideanPresentation 1) B
      (euclideanOne (D.proj sch (D.dir γ) α))).1 ≤ ENNReal.ofReal t := by
  obtain ⟨C, hC, hsel⟩ := daviesSelectedStream_projection_upper B
  have hx := stullRelativeChoices.point_random α
  have hxbits : binaryReal (signedBinaryBit (xSource α 0)) = xSource α 0 :=
    binaryReal_signedBinaryBit _ hx.1 hx.2.1
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := hε
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add ht hε'.le]
  apply lowerDimension_le_of_frequently_dyadic
  have hratio' : ∀ᶠ n : ℕ in atTop,
      (sch.lower n : ℝ) / (sch.upper n : ℝ) < t + ε / 2 :=
    (tendsto_order.1 hratio).2 _ (by linarith)
  have herr : ∀ᶠ n : ℕ in atTop,
      (C * Real.logb 2 ((sch.upper n : ℝ) + 2) + C) / (sch.upper n : ℝ) < ε / 2 :=
    (tendsto_order.1 ((log_ratio_tendsto C).comp sch.upper_tendsto)).2 _ (by linarith)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hratio'.and herr)
  rw [frequently_atTop]
  intro N
  obtain ⟨n, hn, hangle⟩ := D.angle_often α γ h (N + M + 1)
  have hup := sch.lt_upper n
  refine ⟨sch.upper n, by omega, ?_⟩
  have hb := hsel sch (fun n => Real.cos (D.angle α n))
    (fun n => Real.sin (D.angle α n)) (fun n => Real.abs_cos_le_one _)
    (fun n => half_le_sin_of_mem_Ioo (D.angle_mem α n))
    (fun n => Real.sin_le_one _) (signedBinaryBit (xSource α 0))
    (signedBinaryBit (ySource α 0)) n (by omega)
  have hpt : D.proj sch (D.dir γ) α =
      Real.cos (D.angle α n) * binaryReal (signedBinaryBit (xSource α 0)) +
        Real.sin (D.angle α n) * binaryReal (daviesSelectedStream
          sch (fun n => Real.cos (D.angle α n))
          (fun n => Real.sin (D.angle α n)) (signedBinaryBit (xSource α 0))
          (signedBinaryBit (ySource α 0))) := by
    rw [hxbits, hangle]
    rfl
  rw [hpt]
  refine hb.trans ?_
  obtain ⟨h1, h2⟩ := hM n (by omega)
  have hbpos : (0 : ℝ) < sch.upper n := by exact_mod_cast (show 0 < sch.upper n by omega)
  rw [div_lt_iff₀ hbpos] at h1 h2
  nlinarith

/-- The oracle used for the direction `dir γ`: the projections of `γ` and of
all its predecessors. -/
noncomputable def projOracle (γ : Set ℕ) : Set ℕ :=
  oracleJoin (pointOracle (euclideanOne (D.proj sch (D.dir γ) γ)))
    (predecessorOracle D.O
      (fun β => pointOracle (euclideanOne (D.proj sch (D.dir γ) β))) γ)

theorem proj_dimension_upper {t : ℝ} (ht : 0 ≤ t)
    (hratio : Tendsto (fun n => (sch.lower n : ℝ) / (sch.upper n : ℝ)) atTop (𝓝 t))
    (γ α : Set ℕ) :
    (staticPointDimensions (euclideanPresentation 1) (D.projOracle sch γ)
      (euclideanOne (D.proj sch (D.dir γ) α))).1 ≤ ENNReal.ofReal t := by
  have := D.O.isWellOrder
  rcases trichotomous_of D.O.r α γ with hαγ | rfl | hγα
  · have hc : charOracle (pointOracle (euclideanOne (D.proj sch (D.dir γ) α))) ≤ᵀ
        charOracle (D.projOracle sch γ) :=
      (predecessorOracle_computes D.O
        (fun β => pointOracle (euclideanOne (D.proj sch (D.dir γ) β))) γ α hαγ).trans
        (oracle_joins_right _ _)
    rw [(stullPointOracle_pointDimensions_zero _ _ hc).1]
    exact bot_le
  · have hc : charOracle (pointOracle (euclideanOne (D.proj sch (D.dir α) α))) ≤ᵀ
        charOracle (D.projOracle sch α) := oracle_joins _ _
    rw [(stullPointOracle_pointDimensions_zero _ _ hc).1]
    exact bot_le
  · exact D.proj_dimension_upper_of_lt sch ht hratio _ γ α hγα

/-- Lemma 27 (repaired: `≤`), in pair coordinates, for any block schedule. -/
theorem dimH_proj_upper {t : ℝ} (ht : 0 ≤ t)
    (hratio : Tendsto (fun n => (sch.lower n : ℝ) / (sch.upper n : ℝ)) atTop (𝓝 t))
    (θ : ℝ) (hθ : θ ∈ Set.Ioo (π / 4) (3 * π / 4)) :
    dimH ((fun q : ℝ × ℝ => Real.cos θ * q.1 + Real.sin θ * q.2) '' D.pairs sch) ≤
      ENNReal.ofReal t := by
  obtain ⟨γ, rfl⟩ := D.dir_onto θ hθ
  refine (hausdorffLeSupPointDimension realPresentation _ (D.projOracle sch γ)).trans ?_
  refine iSup₂_le fun p hp => ?_
  obtain ⟨_, ⟨α, rfl⟩, rfl⟩ := hp
  rw [← staticPointDimensions_real_euclideanOne]
  exact D.proj_dimension_upper sch ht hratio γ α

/-! ### Fibres -/

theorem set_proj_image (θ : ℝ) :
    projectionImage (kakeyaPlanePoint (Real.cos θ) (Real.sin θ)) (D.set sch) =
      (fun q : ℝ × ℝ => Real.cos θ * q.1 + Real.sin θ * q.2) '' D.pairs sch := by
  rw [projectionImage, set, Set.image_image]
  simp only [projectionScalar_kakeyaPlanePoint]

theorem dimH_set_le_proj_add_one (θ : ℝ) (hθ : θ ∈ Set.Ioo (π / 4) (3 * π / 4)) :
    dimH (D.set sch) ≤
      dimH ((fun q : ℝ × ℝ => Real.cos θ * q.1 + Real.sin θ * q.2) '' D.pairs sch) + 1 :=
  davies_dimH_le_proj_add_one _ _ (Real.abs_cos_le_one θ) (half_le_sin_of_mem_Ioo hθ)
    (Real.sin_le_one θ) _ (D.pairs_mem_square sch)

/-- The general shape of Theorems 25 and 29: if every oracle sees a point of
dimension at least `1 + t` and the block ratios tend to `t`, the set has
dimension `1 + t` and every projection in `(π/4, 3π/4)` has dimension `t`. -/
theorem dimH_set_and_proj {t : ℝ} (ht : 0 ≤ t)
    (hratio : Tendsto (fun n => (sch.lower n : ℝ) / (sch.upper n : ℝ)) atTop (𝓝 t))
    (hlower : ENNReal.ofReal (1 + t) ≤ dimH (D.set sch)) :
    dimH (D.set sch) = ENNReal.ofReal (1 + t) ∧
      ∀ θ ∈ Set.Ioo (π / 4) (3 * π / 4),
        dimH (projectionImage (kakeyaPlanePoint (Real.cos θ) (Real.sin θ)) (D.set sch)) =
          ENNReal.ofReal t := by
  have hsplit : ENNReal.ofReal (1 + t) = ENNReal.ofReal t + 1 := by
    rw [ENNReal.ofReal_add zero_le_one ht, ENNReal.ofReal_one, add_comm]
  refine ⟨le_antisymm ?_ hlower, fun θ hθ => ?_⟩
  · refine (D.dimH_set_le_proj_add_one sch _ pi_div_two_mem_Ioo).trans ?_
    rw [hsplit]
    exact add_le_add (D.dimH_proj_upper sch ht hratio _ pi_div_two_mem_Ioo) le_rfl
  · rw [set_proj_image]
    refine le_antisymm (D.dimH_proj_upper sch ht hratio θ hθ) ?_
    have h := hlower.trans (D.dimH_set_le_proj_add_one sch θ hθ)
    rw [hsplit] at h
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 h

/-! ### Theorem 25 -/

theorem dimH_set_stull {s : ℝ} (hs : 0 < s) (hsone : s < 1) :
    ENNReal.ofReal (1 + s) ≤ dimH (D.set (stullDaviesSchedule hs hsone)) :=
  D.le_dimH_set_of_point _ _ fun α =>
    daviesPlanePoint_dimension_lower hs hsone _ _ _ α _ (xSource_random α) _
      (ySource_random α)

end DaviesData

/-- **Stull, Theorem 25** (AC + CH). For every `s ∈ (0, 1)` there is a plane
set of Hausdorff dimension `1 + s` whose orthogonal projection onto every
direction `θ ∈ (π/4, 3π/4)` has Hausdorff dimension `s`. -/
theorem stull_theorem25_of_CH (CH : Cardinal.mk ℝ = Cardinal.aleph 1)
    {s : ℝ} (hs : 0 < s) (hsone : s < 1) :
    ∃ E : Set (EuclideanSpace ℝ (Fin 2)),
      dimH E = ENNReal.ofReal (1 + s) ∧
      ∀ θ ∈ Set.Ioo (π / 4) (3 * π / 4),
        dimH (projectionImage (kakeyaPlanePoint (Real.cos θ) (Real.sin θ)) E) =
          ENNReal.ofReal s := by
  obtain ⟨D⟩ := exists_daviesData_of_CH CH
  exact ⟨_, D.dimH_set_and_proj (stullDaviesSchedule hs hsone) hs.le
    (stullBlock_ratio_tendsto hs hsone) (D.dimH_set_stull hs hsone)⟩

end Kolmogorov.PointToSet
