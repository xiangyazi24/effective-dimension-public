/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ShmTubeGeom
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Plate geometry for Shmerkin, Proposition B.2 -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace

/-- The ambient Euclidean space of Shmerkin, Proposition B.2. -/
abbrev ShmPoint (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The open neighbourhood of an affine subspace in Shmerkin, Proposition B.2. -/
def shmPlaneTube {d : ℕ} (p : ShmPoint d) (U : Submodule ℝ (ShmPoint d))
    (r : ℝ) : Set (ShmPoint d) :=
  {z | ∃ u ∈ U, ‖z - (p + u)‖ < r}

/-- A plate in Shmerkin, Proposition B.2 is an affine subspace neighbourhood clipped to the unit ball. -/
def shmPlate {d : ℕ} (p : ShmPoint d) (U : Submodule ℝ (ShmPoint d))
    (r : ℝ) : Set (ShmPoint d) :=
  shmPlaneTube p U r ∩ closedBall 0 1

/-- The directed gap between the direction subspaces in Shmerkin, Proposition B.2. -/
def shmGapLE {d : ℕ} (U V : Submodule ℝ (ShmPoint d)) (t : ℝ) : Prop :=
  ∀ v ∈ U, ‖v‖ ≤ 1 → ∃ w ∈ V, ‖v - w‖ ≤ t

/-- The subspace neighbourhood in Shmerkin, Proposition B.2 is open. -/
theorem isOpen_shmPlaneTube {d : ℕ} (p : ShmPoint d)
    (U : Submodule ℝ (ShmPoint d)) (r : ℝ) : IsOpen (shmPlaneTube p U r) := by
  have heq : shmPlaneTube p U r = ⋃ u : U, ball (p + (u : ShmPoint d)) r := by
    ext z
    simp only [shmPlaneTube, mem_ofPred_eq, mem_iUnion, mem_ball, dist_eq_norm]
    constructor
    · rintro ⟨u, hu, hz⟩
      exact ⟨⟨u, hu⟩, hz⟩
    · rintro ⟨u, hz⟩
      exact ⟨u, u.property, hz⟩
  rw [heq]
  exact isOpen_iUnion fun _ => isOpen_ball

/-- The plates in Shmerkin, Proposition B.2 are measurable. -/
theorem measurableSet_shmPlate {d : ℕ} (p : ShmPoint d)
    (U : Submodule ℝ (ShmPoint d)) (r : ℝ) : MeasurableSet (shmPlate p U r) :=
  (isOpen_shmPlaneTube p U r).measurableSet.inter isClosed_closedBall.measurableSet

/-- Enlargement preserves plate containment in Shmerkin, Proposition B.2. -/
theorem shmPlate_mono {d : ℕ} (p : ShmPoint d)
    (U : Submodule ℝ (ShmPoint d)) {r s : ℝ} (hrs : r ≤ s) :
    shmPlate p U r ⊆ shmPlate p U s := by
  rintro z ⟨⟨u, hu, hz⟩, hb⟩
  exact ⟨⟨u, hu, hz.trans_le hrs⟩, hb⟩

private theorem norm_sub_sub_bound {d : ℕ} {z z₀ a a₀ : ShmPoint d} {r : ℝ}
    (hz : ‖z - a‖ < r) (hz₀ : ‖z₀ - a₀‖ < r)
    (hB : z ∈ closedBall (0 : ShmPoint d) 1)
    (hB₀ : z₀ ∈ closedBall (0 : ShmPoint d) 1) : ‖a - a₀‖ ≤ 2 + 2 * r := by
  rw [mem_closedBall_zero_iff] at hB hB₀
  calc
    ‖a - a₀‖ = ‖(a - z) + (z - z₀) + (z₀ - a₀)‖ := by congr 1; abel
    _ ≤ ‖a - z‖ + ‖z - z₀‖ + ‖z₀ - a₀‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ 2 + 2 * r := by
      rw [norm_sub_rev a z]
      linarith [norm_sub_le z z₀]

/-- Nearly parallel intersecting plates are contained in a common enlarged plate
in Shmerkin, Proposition B.2. -/
theorem shmPlate_transfer {d : ℕ} {p q : ShmPoint d}
    {U V : Submodule ℝ (ShmPoint d)} {r t : ℝ}
    (_hr : 0 < r) (hr1 : r ≤ 1) (_ht : 0 ≤ t) (hgap : shmGapLE U V t)
    (hz : (shmPlate p U r ∩ shmPlate q V r).Nonempty) :
    shmPlate p U r ⊆ shmPlate q V (3 * r + 4 * t) := by
  obtain ⟨z₀, ⟨⟨u₀, hu₀, hz₀U⟩, hB₀⟩, ⟨v₀, hv₀, hz₀V⟩, _⟩ := hz
  rintro z ⟨⟨u, hu, hzU⟩, hB⟩
  have hdiff : ‖u - u₀‖ ≤ 4 := by
    have h := norm_sub_sub_bound hzU hz₀U hB hB₀
    rw [show p + u - (p + u₀) = u - u₀ by abel] at h
    linarith
  obtain ⟨v, hv, hd⟩ := hgap ((1 / 4 : ℝ) • (u - u₀))
    (U.smul_mem _ (U.sub_mem hu hu₀)) (by rw [norm_smul, Real.norm_eq_abs]; norm_num; linarith)
  have hdist : ‖u - u₀ - (4 : ℝ) • v‖ ≤ 4 * t := by
    calc
      _ = ‖(4 : ℝ) • ((1 / 4 : ℝ) • (u - u₀) - v)‖ := by
        rw [smul_sub, smul_smul]
        norm_num
      _ = 4 * ‖(1 / 4 : ℝ) • (u - u₀) - v‖ := by rw [norm_smul, Real.norm_eq_abs]; norm_num
      _ ≤ _ := by linarith
  refine ⟨⟨v₀ + (4 : ℝ) • v, V.add_mem hv₀ (V.smul_mem _ hv), ?_⟩, hB⟩
  have heq : z - (q + (v₀ + (4 : ℝ) • v)) =
      (z - (p + u)) + ((p + u₀) - z₀) + (z₀ - (q + v₀)) +
        (u - u₀ - (4 : ℝ) • v) := by abel
  rw [heq]
  calc
    _ ≤ ‖z - (p + u)‖ + ‖(p + u₀) - z₀‖ + ‖z₀ - (q + v₀)‖ +
        ‖u - u₀ - (4 : ℝ) • v‖ :=
      (norm_add_le _ _).trans (add_le_add_left
        ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
    _ < _ := by rw [norm_sub_rev (p + u₀) z₀]; linarith

private theorem scalar_slice {d k : ℕ} (U : Submodule ℝ (ShmPoint d))
    (hU : Module.finrank ℝ U = k) (f : ShmPoint d →L[ℝ] ℝ)
    (v : ShmPoint d) (hv : v ∈ U) (hfv : f v ≠ 0) :
    ∃ K : Submodule ℝ (ShmPoint d), Module.finrank ℝ K = k - 1 ∧
      ∀ u ∈ U, u - (f u / f v) • v ∈ K := by
  let g : U →ₗ[ℝ] ℝ := f.toLinearMap.comp U.subtype
  let K := (LinearMap.ker g).map U.subtype
  have hsur : Function.Surjective g := by
    intro x
    refine ⟨(x / f v) • (⟨v, hv⟩ : U), ?_⟩
    change f ((x / f v) • v) = x
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfv]
  have hd := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_self, hU] at hd
  refine ⟨K, ?_, ?_⟩
  · rw [show Module.finrank ℝ K = Module.finrank ℝ (LinearMap.ker g) from
      Submodule.finrank_map_subtype_eq U (LinearMap.ker g)]
    omega
  · intro u hu
    let z : U := ⟨u - (f u / f v) • v, U.sub_mem hu (U.smul_mem _ hv)⟩
    refine Submodule.mem_map.2 ⟨z, ?_, rfl⟩
    change f (u - (f u / f v) • v) = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfv, sub_self]

private theorem exists_shmNet (d : ℕ) :
    ∃ F : Finset (ShmPoint d), closedBall (0 : ShmPoint d) 2 ⊆ ⋃ c ∈ F, ball c 1 := by
  classical
  have hc : closedBall (0 : ShmPoint d) 2 ⊆ ⋃ c : ShmPoint d, ball c 1 :=
    fun z _ => mem_iUnion.2 ⟨z, mem_ball_self one_pos⟩
  exact (isCompact_closedBall (0 : ShmPoint d) 2).elim_finite_subcover _ (fun _ => isOpen_ball) hc

private theorem measure_scalar_slice_le {d k : ℕ} (F : Finset (ShmPoint d))
    (hF : closedBall (0 : ShmPoint d) 2 ⊆ ⋃ c ∈ F, ball c 1)
    (m : Measure (ShmPoint d)) {M r t : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (ht : 0 < t)
    (ht1 : t ≤ 1)
    (hbound : ∀ (p : ShmPoint d) (K : Submodule ℝ (ShmPoint d)), Module.finrank ℝ K = k - 1 →
      m (shmPlaneTube p K r) ≤ ENNReal.ofReal M)
    (a v : ShmPoint d) (hv : ‖v‖ ≤ 1) (K : Submodule ℝ (ShmPoint d))
    (hK : Module.finrank ℝ K = k - 1) (S : Set (ShmPoint d))
    (hS : ∀ z ∈ S, ∃ u ∈ K, ∃ s : ℝ, |s| ≤ 4 * r / t ∧ ‖z - (a + u + s • v)‖ < r) :
    m S ≤ ENNReal.ofReal (11 * ((F.card : ℝ) + 1) / t * M) := by
  classical
  let N : ℕ := ⌈4 / t⌉₊
  let J := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let p : ℤ → ShmPoint d → ShmPoint d := fun j c => a + ((j : ℝ) * r) • v + r • c
  have hcov : S ⊆ ⋃ j ∈ J, ⋃ c ∈ F, shmPlaneTube (p j c) K r := by
    intro z hz
    obtain ⟨u, hu, s, hs, hdist⟩ := hS z hz
    let b : ℝ := s / r
    have hb : |b| ≤ 4 / t := by
      dsimp [b]
      rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
      calc |s| ≤ 4 * r / t := hs
           _ = 4 / t * r := by ring
    let j : ℤ := round b
    have hbj : |b - j| ≤ 1 / 2 := abs_sub_round b
    have hN : 4 / t ≤ (N : ℝ) := Nat.le_ceil _
    have hj : |(j : ℝ)| < (N : ℝ) + 1 := by
      have h := abs_sub_abs_le_abs_sub (j : ℝ) b
      rw [abs_sub_comm (j : ℝ) b] at h
      linarith
    have hjN : j ∈ J := by
      rw [abs_lt] at hj
      have hl : (-(N : ℤ) - 1 : ℤ) < j := by
        exact_mod_cast (show ((-(N : ℤ) - 1 : ℤ) : ℝ) < (j : ℝ) by push_cast; linarith [hj.1])
      have hh : j < (N : ℤ) + 1 := by
        exact_mod_cast (show (j : ℝ) < (((N : ℤ) + 1 : ℤ) : ℝ) by push_cast; linarith [hj.2])
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hjdist : |s - (j : ℝ) * r| ≤ r / 2 := by
      rw [show s - (j : ℝ) * r = (b - j) * r by dsimp [b]; field_simp]
      rw [abs_mul, abs_of_pos hr]
      exact (mul_le_mul_of_nonneg_right hbj hr.le).trans_eq (by ring)
    let e := z - (a + u + ((j : ℝ) * r) • v)
    have he : ‖e‖ ≤ 2 * r := by
      have hdiff : ‖(s - (j : ℝ) * r) • v‖ ≤ r / 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        calc
          _ ≤ |s - (j : ℝ) * r| * 1 := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
          _ ≤ _ := by simpa using hjdist
      have heq : e = z - (a + u + s • v) + (s - (j : ℝ) * r) • v := by
        dsimp [e]
        rw [sub_smul]
        abel
      rw [heq]
      exact (norm_add_le _ _).trans (by linarith)
    have heB : r⁻¹ • e ∈ closedBall (0 : ShmPoint d) 2 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
      calc
        _ ≤ r⁻¹ * (2 * r) := mul_le_mul_of_nonneg_left he (inv_nonneg.2 hr.le)
        _ = 2 := by field_simp
    obtain ⟨c, hc, hce⟩ := mem_iUnion₂.1 (hF heB)
    have hce' : ‖r⁻¹ • e - c‖ < 1 := by simpa [dist_eq_norm] using hce
    have hres : ‖e - r • c‖ < r := by
      rw [show e - r • c = r • (r⁻¹ • e - c) by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      simpa only [mul_one] using mul_lt_mul_of_pos_left hce' hr
    refine mem_iUnion₂.2 ⟨j, hjN, mem_iUnion₂.2 ⟨c, hc, ⟨u, hu, ?_⟩⟩⟩
    rw [show z - (p j c + u) = e - r • c by dsimp [p, e]; abel]
    exact hres
  refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hcard : J.card = 2 * N + 1 := by
    dsimp [J]
    rw [Int.card_Icc]
    omega
  have hN : (N : ℝ) < 4 / t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hcardR : (J.card : ℝ) ≤ 11 / t := by
    rw [hcard]
    push_cast
    have htinv : 1 ≤ 1 / t := (le_div_iff₀ ht).2 (by simpa using ht1)
    have h := mul_le_mul_of_nonneg_left htinv (by norm_num : (0 : ℝ) ≤ 3)
    have eq : 11 / t = 2 * (4 / t) + 3 * (1 / t) := by ring
    rw [eq]
    linarith
  calc
    _ ≤ ∑ j ∈ J, ∑ c ∈ F, m (shmPlaneTube (p j c) K r) :=
      Finset.sum_le_sum fun j _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ J, ∑ _c ∈ F, ENNReal.ofReal M :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hbound _ _ hK
    _ = ENNReal.ofReal ((J.card : ℝ) * ((F.card : ℝ) * M)) := by
      rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hf : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
      calc
        _ ≤ 11 / t * ((F.card : ℝ) * M) := mul_le_mul_of_nonneg_right hcardR (by positivity)
        _ ≤ _ := by
          rw [show 11 * ((F.card : ℝ) + 1) / t * M =
            (11 / t) * (((F.card : ℝ) + 1) * M) by ring]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith) hM) (by positivity)

private theorem measure_shmPlate_inter_le_aux {d k : ℕ} (F : Finset (ShmPoint d))
    (hF : closedBall (0 : ShmPoint d) 2 ⊆ ⋃ c ∈ F, ball c 1)
    (m : Measure (ShmPoint d)) {M r t : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (ht : 0 < t)
    (ht1 : t ≤ 1)
    (hbound : ∀ (p : ShmPoint d) (K : Submodule ℝ (ShmPoint d)), Module.finrank ℝ K = k - 1 →
      m (shmPlaneTube p K r) ≤ ENNReal.ofReal M)
    (p q : ShmPoint d) (U V : Submodule ℝ (ShmPoint d)) (hU : Module.finrank ℝ U = k)
    (hgap : ¬ shmGapLE U V t) :
    m (shmPlate p U r ∩ shmPlate q V r) ≤
      ENNReal.ofReal (11 * ((F.card : ℝ) + 1) / t * M) := by
  classical
  rcases (shmPlate p U r ∩ shmPlate q V r).eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
  · rw [h0, measure_empty]
    exact bot_le
  unfold shmGapLE at hgap
  push Not at hgap
  obtain ⟨v, hv, hvnorm, hfar⟩ := hgap
  let w : ShmPoint d := v - V.starProjection v
  have hw : t < ‖w‖ := hfar _ (V.starProjection_apply_mem v)
  let f : ShmPoint d →L[ℝ] ℝ := innerSL ℝ w
  have hfV : ∀ x ∈ V, f x = 0 := fun x hx => V.starProjection_inner_eq_zero v x hx
  have hfv : f v = ‖w‖ ^ 2 := by
    have he : v = w + V.starProjection v := by dsimp [w]; abel
    nth_rw 1 [he]
    rw [map_add, hfV _ (V.starProjection_apply_mem v), add_zero]
    change inner ℝ w w = _
    exact real_inner_self_eq_norm_sq w
  have hwpos : 0 < ‖w‖ := ht.trans hw
  have hfvpos : 0 < f v := by rw [hfv]; positivity
  obtain ⟨K, hK, hslice⟩ := scalar_slice U hU f v hv hfvpos.ne'
  obtain ⟨⟨⟨u₀, hu₀, hz₀U⟩, _⟩, ⟨⟨v₀, hv₀, hz₀V⟩, _⟩⟩ := hz₀
  refine measure_scalar_slice_le F hF m hM hr ht ht1 hbound (p + u₀) v hvnorm K hK _ ?_
  rintro z ⟨⟨⟨u, hu, hzU⟩, _⟩, ⟨⟨v', hv', hzV⟩, _⟩⟩
  let s := f (u - u₀) / f v
  have huK : u - u₀ - s • v ∈ K := hslice _ (U.sub_mem hu hu₀)
  have hdiff : ‖(u - u₀) - (v' - v₀)‖ < 4 * r := by
    have heq : u - u₀ - (v' - v₀) =
        ((p + u) - z) + (z - (q + v')) + ((q + v₀) - z₀) + (z₀ - (p + u₀)) := by abel
    rw [heq]
    calc
      _ ≤ ‖p + u - z‖ + ‖z - (q + v')‖ + ‖q + v₀ - z₀‖ + ‖z₀ - (p + u₀)‖ :=
        (norm_add_le _ _).trans (add_le_add_left
          ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
      _ < _ := by rw [norm_sub_rev (p + u) z, norm_sub_rev (q + v₀) z₀]; linarith
  have hfzero : f (v' - v₀) = 0 := hfV _ (V.sub_mem hv' hv₀)
  have hfbd : |f (u - u₀)| ≤ ‖w‖ * (4 * r) := by
    have h := f.le_opNorm ((u - u₀) - (v' - v₀))
    rw [map_sub, hfzero, sub_zero, Real.norm_eq_abs] at h
    calc
      _ ≤ ‖f‖ * ‖u - u₀ - (v' - v₀)‖ := h
      _ ≤ _ := by
        rw [show ‖f‖ = ‖w‖ from innerSL_apply_norm ℝ w]
        exact mul_le_mul_of_nonneg_left hdiff.le (norm_nonneg _)
  refine ⟨u - u₀ - s • v, huK, s, ?_, ?_⟩
  · dsimp [s]
    rw [abs_div, abs_of_pos hfvpos, hfv]
    calc
      _ ≤ (‖w‖ * (4 * r)) / ‖w‖ ^ 2 := div_le_div_of_nonneg_right hfbd (by positivity)
      _ = 4 * r / ‖w‖ := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) ht hw.le
  · rw [show p + u₀ + (u - u₀ - s • v) + s • v = p + u by abel]
    exact hzU

private theorem measure_shmPlate_le_aux {d k : ℕ} (F : Finset (ShmPoint d))
    (hF : closedBall (0 : ShmPoint d) 2 ⊆ ⋃ c ∈ F, ball c 1)
    (m : Measure (ShmPoint d)) {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hr1 : r ≤ 1)
    (hk : 0 < k)
    (hbound : ∀ (p : ShmPoint d) (K : Submodule ℝ (ShmPoint d)), Module.finrank ℝ K = k - 1 →
      m (shmPlaneTube p K r) ≤ ENNReal.ofReal M)
    (p : ShmPoint d) (U : Submodule ℝ (ShmPoint d)) (hU : Module.finrank ℝ U = k) :
    m (shmPlate p U r) ≤ ENNReal.ofReal (11 * ((F.card : ℝ) + 1) / r * M) := by
  classical
  rcases (shmPlate p U r).eq_empty_or_nonempty with hempty | ⟨z₀, hz₀⟩
  · rw [hempty, measure_empty]
    exact bot_le
  have : Nontrivial U := Module.nontrivial_of_finrank_pos (by rwa [hU] : 0 < Module.finrank ℝ U)
  obtain ⟨x, hx⟩ := exists_ne (0 : U)
  have hx' : (x : ShmPoint d) ≠ 0 := fun h => hx (Subtype.ext h)
  let v : ShmPoint d := ‖(x : ShmPoint d)‖⁻¹ • (x : ShmPoint d)
  have hv : v ∈ U := U.smul_mem _ x.property
  have hnorm : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (norm_pos_iff.2 hx'))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hx')
  let f : ShmPoint d →L[ℝ] ℝ := innerSL ℝ v
  have hfv : f v = 1 := by
    change inner ℝ v v = 1
    rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  obtain ⟨K, hK, hslice⟩ := scalar_slice U hU f v hv (by rw [hfv]; norm_num)
  obtain ⟨⟨u₀, hu₀, hz₀U⟩, hB₀⟩ := hz₀
  refine measure_scalar_slice_le F hF m hM hr hr hr1 hbound (p + u₀) v hnorm.le K hK _ ?_
  rintro z ⟨⟨u, hu, hzU⟩, hB⟩
  let s := f (u - u₀) / f v
  have huK : u - u₀ - s • v ∈ K := hslice _ (U.sub_mem hu hu₀)
  have hdiff : ‖u - u₀‖ ≤ 4 := by
    have h := norm_sub_sub_bound hzU hz₀U hB hB₀
    rw [show p + u - (p + u₀) = u - u₀ by abel] at h
    linarith
  refine ⟨u - u₀ - s • v, huK, s, ?_, ?_⟩
  · dsimp [s]
    rw [hfv, div_one, show 4 * r / r = 4 by field_simp]
    have hb := f.le_opNorm (u - u₀)
    rw [Real.norm_eq_abs, show ‖f‖ = ‖v‖ from innerSL_apply_norm ℝ v, hnorm, one_mul] at hb
    exact hb.trans hdiff
  · rw [show p + u₀ + (u - u₀ - s • v) + s • v = p + u by abel]
    exact hzU

/-- The two single-width plate covering estimates of Shmerkin, Proposition B.2.
The constant depends only on the ambient dimension. -/
theorem exists_shmPlate_cover_constant (d : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧
      (∀ (k : ℕ) (m : Measure (ShmPoint d)) (M r t : ℝ), 0 < k → 0 ≤ M → 0 < r →
        0 < t → t ≤ 1 → (∀ (p : ShmPoint d) (K : Submodule ℝ (ShmPoint d)), Module.finrank ℝ K = k - 1 →
          m (shmPlaneTube p K r) ≤ ENNReal.ofReal M) →
        ∀ (p q : ShmPoint d) (U V : Submodule ℝ (ShmPoint d)), Module.finrank ℝ U = k → ¬ shmGapLE U V t →
          m (shmPlate p U r ∩ shmPlate q V r) ≤ ENNReal.ofReal (D / t * M)) ∧
      (∀ (k : ℕ) (m : Measure (ShmPoint d)) (M r : ℝ), 0 < k → 0 ≤ M → 0 < r →
        r ≤ 1 → (∀ (p : ShmPoint d) (K : Submodule ℝ (ShmPoint d)), Module.finrank ℝ K = k - 1 →
          m (shmPlaneTube p K r) ≤ ENNReal.ofReal M) →
        ∀ (p : ShmPoint d) (U : Submodule ℝ (ShmPoint d)), Module.finrank ℝ U = k → m (shmPlate p U r) ≤ ENNReal.ofReal (D / r * M)) := by
  classical
  obtain ⟨F, hF⟩ := exists_shmNet d
  refine ⟨11 * ((F.card : ℝ) + 1), ?_, ?_, ?_⟩
  · linarith [Nat.cast_nonneg (α := ℝ) F.card]
  · intro k m M r t _ hM hr ht ht1 hbound p q U V hU hgap
    exact measure_shmPlate_inter_le_aux F hF m hM hr ht ht1 hbound p q U V hU hgap
  · intro k m M r hk hM hr hr1 hbound p U hU
    exact measure_shmPlate_le_aux F hF m hM hr hr1 hk hbound p U hU

end Kolmogorov.PointToSet
