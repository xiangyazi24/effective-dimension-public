/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.HyperspaceGaugedMinkowski
import EffectiveDimension.Gauge.ExponentialGauge
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Lutz–Lutz–Mayordomo, arXiv v3 Theorem 5.1 without a gauge condition is false

ArXiv v3 of Lutz–Lutz–Mayordomo states the hyperspace Minkowski identity
for every gauge family. The later editions add φ_t(2r) = O(φ_s(r)); that
form is `gaugedHyperspaceMinkowskiDimensions`. Here the unconditional
upper identity is refuted.

The space is ℓ²(ℕ × ℕ). Block m consists of 2^(n_m) orthogonal vertices
of norm 11/(10 n_m), with n_m = 2^(m+4). The gauge is the exponential
family 2^(-s/r). -/

namespace Kolmogorov.PointToSet.LutzLutzMayordomoTheorem51

open Metric Filter TopologicalSpace
open scoped ENNReal Topology

attribute [local instance] Classical.propDecidable

/-- The ambient Hilbert space ℓ²(ℕ × ℕ). -/
abbrev H := lp (fun _ : ℕ × ℕ => ℝ) 2

/-- Orthonormal basis vectors. -/
noncomputable def e (a : ℕ × ℕ) : H := lp.single 2 a (1 : ℝ)

theorem inner_e (a b : ℕ × ℕ) : inner ℝ (e a) (e b) = if a = b then 1 else 0 := by
  unfold e
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [Pi.single_eq_of_ne h]; simp [h]

theorem norm_e (a : ℕ × ℕ) : ‖e a‖ = 1 := by
  unfold e
  rw [lp.norm_single (by norm_num)]
  simp

theorem normsq_two (a b : ℕ × ℕ) (hab : a ≠ b) (x y : ℝ) :
    ‖x • e a + y • e b‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, norm_e, norm_e, real_inner_smul_left,
    real_inner_smul_right, inner_e]
  simp only [hab, ite_false]
  simp [sq_abs]

/-- n_m = 2^(m+4). -/
def nn (m : ℕ) : ℕ := 2 ^ (m + 4)

/-- Number of vertices in block m. -/
def MM (m : ℕ) : ℕ := 2 ^ nn m

/-- Vertex norm in block m. -/
noncomputable def cc (m : ℕ) : ℝ := 11 / (10 * (nn m : ℝ))

/-- Base test radius at block m. -/
noncomputable def ρ (m : ℕ) : ℝ := 1 / (nn m : ℝ)

/-- Vertex i of block m. -/
noncomputable def p (m i : ℕ) : H := cc m • e (m, i)

/-- Midpoint of two vertices of block m. -/
noncomputable def q (m i j : ℕ) : H := (1 / 2 : ℝ) • (p m i + p m j)

/-- The set E. -/
def E : Set H := {x | ∃ m, ∃ i < MM m, x = p m i}

theorem nn_pos (m : ℕ) : 0 < (nn m : ℝ) := by unfold nn; positivity

theorem nn_ge (m : ℕ) : 16 ≤ nn m := by
  unfold nn
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ (m + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem nn_succ (m : ℕ) : nn (m + 1) = 2 * nn m := by
  unfold nn; rw [show m + 1 + 4 = (m + 4) + 1 by omega, pow_succ]; ring

theorem cc_pos (m : ℕ) : 0 < cc m := by unfold cc; have := nn_pos m; positivity

theorem cc_succ (m : ℕ) : cc (m + 1) = cc m / 2 := by
  unfold cc; rw [nn_succ]; push_cast; have := nn_pos m; field_simp

theorem cc_antitone : Antitone cc := by
  refine antitone_nat_of_succ_le fun m => ?_
  rw [cc_succ]; have := cc_pos m; linarith

theorem MM_two_le (m : ℕ) : 2 ≤ MM m := by
  unfold MM
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ nn m := Nat.pow_le_pow_right (by norm_num) (by have := nn_ge m; omega)

theorem norm_p (m i : ℕ) : ‖p m i‖ = cc m := by
  unfold p; rw [norm_smul, norm_e, Real.norm_eq_abs, abs_of_pos (cc_pos m)]; ring

theorem normsq_p_sub (m i j : ℕ) (hij : i ≠ j) : ‖p m i - p m j‖ ^ 2 = 2 * cc m ^ 2 := by
  have h : p m i - p m j = cc m • e (m, i) + (-cc m) • e (m, j) := by
    unfold p; rw [neg_smul, sub_eq_add_neg]
  rw [h, normsq_two _ _ (by simp [hij])]; ring

/-- Half the side: the distance from a vertex to a midpoint. -/
noncomputable def δ (m : ℕ) : ℝ := Real.sqrt (cc m ^ 2 / 2)

theorem dist_p_q_left (m i j : ℕ) (hij : i ≠ j) : dist (p m i) (q m i j) = δ m := by
  have h : p m i - q m i j = (cc m / 2) • e (m, i) + (-(cc m / 2)) • e (m, j) := by
    unfold q p; module
  rw [dist_eq_norm, δ, ← Real.sqrt_sq (norm_nonneg _), h, normsq_two _ _ (by simp [hij])]
  congr 1; ring

theorem dist_p_q_right (m i j : ℕ) (hij : i ≠ j) : dist (p m j) (q m i j) = δ m := by
  have h : p m j - q m i j = (-(cc m / 2)) • e (m, i) + (cc m / 2) • e (m, j) := by
    unfold q p; module
  rw [dist_eq_norm, δ, ← Real.sqrt_sq (norm_nonneg _), h, normsq_two _ _ (by simp [hij])]
  congr 1; ring

theorem dist_p_zero (m i : ℕ) : dist (p m i) 0 = cc m := by
  rw [dist_zero_right, norm_p]

theorem cc_succ_le_δ (m : ℕ) : cc (m + 1) ≤ δ m := by
  rw [δ, ← Real.sqrt_sq (cc_pos (m+1)).le]
  apply Real.sqrt_le_sqrt
  rw [cc_succ]; have := cc_pos m; nlinarith

theorem δ_nonneg (m : ℕ) : 0 ≤ δ m := Real.sqrt_nonneg _

theorem δ_lt {m : ℕ} {r : ℝ} (hr : 0 < r) (h : cc m ^ 2 < 2 * r ^ 2) : δ m < r := by
  rw [δ, ← Real.sqrt_sq hr.le]
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

/-- Pairwise-distance identity in a real inner-product space. -/
theorem sum_sum_normsq_sub {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : Finset ι) (u : ι → V) :
    ∑ i ∈ S, ∑ j ∈ S, ‖u i - u j‖ ^ 2 =
      2 * S.card * ∑ i ∈ S, ‖u i‖ ^ 2 - 2 * ‖∑ i ∈ S, u i‖ ^ 2 := by
  simp_rw [norm_sub_sq_real]
  have hinner : ∑ i ∈ S, ∑ j ∈ S, inner ℝ (u i) (u j) = ‖∑ i ∈ S, u i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun i _ => (inner_sum _ _ _).symm
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hinner,
    Finset.sum_const, nsmul_eq_mul]
  ring

/-- An open ball of radius ρ_m holds at most five vertices of block m. -/
theorem card_le_five (m : ℕ) (x : H) (S : Finset ℕ)
    (hS : ∀ i ∈ S, dist (p m i) x < ρ m) : S.card ≤ 5 := by
  by_contra hk
  push Not at hk
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  set k : ℝ := (S.card : ℝ) with hkdef
  have hk6 : (6 : ℝ) ≤ k := by rw [hkdef]; exact_mod_cast hk
  have hid := sum_sum_normsq_sub S (fun i => p m i - x)
  simp only [sub_sub_sub_cancel_right] at hid
  have hL : ∑ i ∈ S, ∑ j ∈ S, ‖p m i - p m j‖ ^ 2 = k * (k - 1) * (2 * cc m ^ 2) := by
    have h1 : ∀ i ∈ S, ∑ j ∈ S, ‖p m i - p m j‖ ^ 2 = (k - 1) * (2 * cc m ^ 2) := by
      intro i hi
      have h2 : ∀ j ∈ S, ‖p m i - p m j‖ ^ 2 =
          2 * cc m ^ 2 - (if i = j then 2 * cc m ^ 2 else 0) := by
        intro j _
        by_cases hij : i = j
        · subst hij; simp
        · rw [normsq_p_sub m i j hij]; simp [hij]
      rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.sum_ite_eq S i, ite_eq_left_iff.mpr (fun h => (h hi).elim), nsmul_eq_mul, ← hkdef]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, ← hkdef]; ring
  have hR : ∑ i ∈ S, ‖p m i - x‖ ^ 2 < k * ρ m ^ 2 := by
    have : ∑ i ∈ S, ‖p m i - x‖ ^ 2 < ∑ _i ∈ S, ρ m ^ 2 := by
      apply Finset.sum_lt_sum_of_nonempty hne
      intro i hi
      have h := hS i hi
      rw [dist_eq_norm] at h
      exact pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num)
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hsq : 0 ≤ ‖∑ i ∈ S, (p m i - x)‖ ^ 2 := by positivity
  have hcc : cc m ^ 2 = 121 / 100 * ρ m ^ 2 := by
    unfold cc ρ; have := nn_pos m; field_simp; ring
  have hρ : 0 < ρ m ^ 2 := by unfold ρ; have := nn_pos m; positivity
  rw [hL, hcc] at hid
  have hk0 : 0 < k := by linarith
  rw [← hkdef] at hid
  have : k * (k - 1) * (2 * (121 / 100 * ρ m ^ 2)) < 2 * k * (k * ρ m ^ 2) := by
    nlinarith
  have hkp := mul_pos hk0 hρ
  nlinarith [mul_nonneg hkp.le (by linarith : (0:ℝ) ≤ 42 / 100 * k - 242 / 100)]

/-- Every cover of E by open balls of radius ρ_m needs at least M_m/5 balls. -/
theorem MM_le_five_mul_cover (m : ℕ) :
    (MM m : ℝ≥0∞) ≤ 5 * openBallCoveringNumber E (ρ m) := by
  classical
  unfold openBallCoveringNumber
  rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)]
  refine le_iInf fun C => ?_
  rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)]
  refine le_iInf fun hC => ?_
  by_cases hfin : C.Finite
  swap
  · rw [Set.Infinite.encard_eq hfin]; simp
  have hcov : ∀ i, i < MM m → ∃ c ∈ C, dist (p m i) c < ρ m := by
    intro i hi
    have hx : p m i ∈ E := ⟨m, i, hi, rfl⟩
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (hC hx)
    exact ⟨c, hc, mem_ball.mp hxc⟩
  let f : ℕ → H := fun i => if h : i < MM m then Classical.choose (hcov i h) else 0
  have hf : ∀ i ∈ Finset.range (MM m), f i ∈ C ∧ dist (p m i) (f i) < ρ m := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp only [f, hi', dite_true]
    exact Classical.choose_spec (hcov i hi')
  have hcard := Finset.card_le_mul_card_image (f := f) (Finset.range (MM m)) 5 (by
    intro c _
    apply card_le_five m c
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
    rw [← hi2]; exact (hf i hi1).2)
  rw [Finset.card_range] at hcard
  have himg : Finset.image f (Finset.range (MM m)) ⊆ hfin.toFinset := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    exact hfin.mem_toFinset.mpr (hf i hi).1
  have h2 := Finset.card_le_card himg
  rw [hfin.encard_eq_coe_toFinset_card]
  have : (MM m : ℝ≥0∞) ≤ ((5 * hfin.toFinset.card : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hcard.trans (Nat.mul_le_mul_left 5 h2)
  simpa using this

theorem tendsto_ρ : Tendsto ρ atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall fun m => ?_⟩
  · have h : Tendsto (fun m => (nn m : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono (fun m => ?_) tendsto_natCast_atTop_atTop
      have h1 : m < 2 ^ m := Nat.lt_two_pow_self
      have h2 : 2 ^ m ≤ nn m := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (h1.trans_le h2).le
    have h2 := h.inv_tendsto_atTop
    refine h2.congr fun m => ?_
    simp [ρ]
  · show 0 < ρ m
    unfold ρ; have := nn_pos m; positivity

theorem ofReal_two_rpow_neg_nat (n : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ))) = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  simp

/-- At ρ_m the base covering mass of every index u ≤ 1 is at least 1/5. -/
theorem base_mass_ge (u : PositiveGaugeIndex) (hu : u.1 ≤ 1) (m : ℕ) :
    1 / 5 ≤ openBallCoveringNumber E (ρ m) *
      (exponentialGauge.gaugeAt u).weight (ENNReal.ofReal (ρ m)) := by
  have hρ : 0 < ρ m := by unfold ρ; have := nn_pos m; positivity
  rw [exponentialGauge_weight_ofReal u hρ]
  have hw : ((2 : ℝ≥0∞) ^ nn m)⁻¹ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-u.1 / ρ m)) := by
    rw [← ofReal_two_rpow_neg_nat]
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hn := nn_pos m
    have : -u.1 / ρ m = -u.1 * (nn m : ℝ) := by unfold ρ; field_simp
    rw [this]; nlinarith
  have hN : (2 : ℝ≥0∞) ^ nn m / 5 ≤ openBallCoveringNumber E (ρ m) := by
    apply ENNReal.div_le_of_le_mul
    rw [mul_comm]
    have := MM_le_five_mul_cover m
    simpa [MM] using this
  have h0 : (2 : ℝ≥0∞) ^ nn m ≠ 0 := by simp
  have ht : (2 : ℝ≥0∞) ^ nn m ≠ ⊤ := by simp
  have heq : (2 ^ nn m / 5) * ((2 : ℝ≥0∞) ^ nn m)⁻¹ = 1 / 5 := by
    rw [ENNReal.div_eq_inv_mul, mul_assoc, ENNReal.mul_inv_cancel h0 ht, mul_one, one_div]
  calc (1 : ℝ≥0∞) / 5 = (2 ^ nn m / 5) * ((2 : ℝ≥0∞) ^ nn m)⁻¹ := heq.symm
    _ ≤ _ := mul_le_mul' hN hw

/-- The base upper Minkowski dimension of E is at least 1. -/
theorem one_le_base : ENNReal.ofReal 1 ≤ gaugedUpperMinkowskiDimension exponentialGauge E := by
  unfold gaugedUpperMinkowskiDimension
  refine le_gaugedCoverCriticalIndex_true _ 1 fun u hu => ?_
  have hfr : ∃ᶠ r in 𝓝[>] (0 : ℝ), 1 / 5 ≤ openBallCoveringNumber E r *
      (exponentialGauge.gaugeAt u).weight (ENNReal.ofReal r) :=
    tendsto_ρ.frequently (Frequently.of_forall fun m => base_mass_ge u hu m)
  have hle := Filter.le_limsup_of_frequently_le hfr
  intro h0
  change limsup _ (𝓝[>] (0 : ℝ)) = 0 at h0
  rw [h0] at hle
  norm_num at hle

/-- Vertices of the blocks below m. -/
noncomputable def coarse (m : ℕ) : Finset H :=
  (Finset.range m).biUnion fun k => (Finset.range (MM k)).image (p k)

theorem sum_MM_le : ∀ j, ∑ k ∈ Finset.range (j + 1), MM k ≤ 2 ^ (nn j + 1)
  | 0 => by rw [Finset.sum_range_one]; exact Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
  | j + 1 => by
    rw [Finset.sum_range_succ]
    have ih := sum_MM_le j
    have h1 : nn j + 1 ≤ nn (j + 1) := by rw [nn_succ]; have := nn_ge j; omega
    have h2 : 2 ^ (nn j + 1) ≤ 2 ^ nn (j + 1) := Nat.pow_le_pow_right (by norm_num) h1
    calc ∑ k ∈ Finset.range (j + 1), MM k + MM (j + 1) ≤ 2 ^ nn (j + 1) + 2 ^ nn (j + 1) := by
          unfold MM at *; omega
      _ = 2 ^ (nn (j + 1) + 1) := by ring

theorem coarse_card (j : ℕ) : (coarse (j + 1)).card ≤ 2 ^ (nn j + 1) := by
  calc (coarse (j + 1)).card
      ≤ ∑ k ∈ Finset.range (j + 1), ((Finset.range (MM k)).image (p k)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.range (j + 1), MM k :=
        Finset.sum_le_sum fun k _ => Finset.card_image_le.trans (by simp)
    _ ≤ 2 ^ (nn j + 1) := sum_MM_le j

/-- The star of midpoints at vertex i of block m. -/
noncomputable def star (m i : ℕ) : Finset H := ((Finset.range (MM m)).erase i).image (q m i)

/-- A centre: a coarse subset, possibly a star, possibly the origin. -/
noncomputable def cen (m : ℕ) (T : Finset H) (o : Option ℕ) (b : Bool) : Finset H :=
  T ∪ (o.elim ∅ (star m)) ∪ (if b then {0} else ∅)

/-- A finite set as a point of the hyperspace (the origin if empty). -/
noncomputable def toNC (F : Finset H) : NonemptyCompacts H :=
  if h : F.Nonempty then ⟨⟨(F : Set H), F.finite_toSet.isCompact⟩, by exact_mod_cast h⟩
  else ⟨⟨{0}, isCompact_singleton⟩, Set.singleton_nonempty 0⟩

/-- Index type of the centres at block m. -/
abbrev D (m : ℕ) := ↥((coarse m).powerset) × Option (Fin (MM m)) × Bool

/-- The centre map. -/
noncomputable def Φ (m : ℕ) (z : D m) : NonemptyCompacts H :=
  toNC (cen m z.1.1 (z.2.1.map Fin.val) z.2.2)

theorem card_D (m : ℕ) : Fintype.card (D m) = 2 ^ (coarse m).card * (MM m + 1) * 2 := by
  simp [D, Fintype.card_prod, Finset.card_powerset, mul_assoc]

/-- Every K ∈ 𝒦(E) is within δ_m of some centre. -/
theorem exists_centre (m : ℕ) (K : NonemptyCompacts H) (hK : (K : Set H) ⊆ E) :
    ∃ z : D m, dist K (Φ m z) ≤ δ m := by
  classical
  let T : Finset H := (coarse m).filter (fun x => x ∈ (K : Set H))
  have hT : T ∈ (coarse m).powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  let o : Option (Fin (MM m)) :=
    if h : ∃ i < MM m, p m i ∈ (K : Set H) then
      some ⟨Classical.choose h, (Classical.choose_spec h).1⟩ else none
  let b : Bool := decide (∃ k, m < k ∧ ∃ i < MM k, p k i ∈ (K : Set H))
  let F := cen m T (o.map Fin.val) b
  have hosome : ∀ hex : ∃ i < MM m, p m i ∈ (K : Set H),
      o.map Fin.val = some (Classical.choose hex) := by
    intro hex; simp only [o, hex, dite_true]; rfl
  have H1 : ∀ x ∈ (K : Set H), ∃ y ∈ (F : Set H), dist x y ≤ δ m := by
    intro x hx
    obtain ⟨k, i, hi, rfl⟩ := hK hx
    rcases lt_trichotomy k m with hkm | rfl | hkm
    · refine ⟨p k i, ?_, by simp [δ_nonneg]⟩
      have hc : p k i ∈ coarse m := Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_range.mpr hkm, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩⟩
      have : p k i ∈ T := Finset.mem_filter.mpr ⟨hc, hx⟩
      simp only [F, cen, Finset.coe_union, Set.mem_union, Finset.mem_coe]
      exact Or.inl (Or.inl this)
    · have hex : ∃ i < MM k, p k i ∈ (K : Set H) := ⟨i, hi, hx⟩
      have ho := hosome hex
      set i₀ := Classical.choose hex with hi₀
      have hstar : ∀ j, j ≠ i₀ → j < MM k → q k i₀ j ∈ (F : Set H) := by
        intro j hj hjlt
        have hmem : q k i₀ j ∈ star k i₀ :=
          Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_range.mpr hjlt⟩, rfl⟩
        simp only [F, cen, ho, Option.elim, Finset.coe_union, Set.mem_union, Finset.mem_coe]
        exact Or.inl (Or.inr hmem)
      by_cases hii : i = i₀
      · have h2 := MM_two_le k
        by_cases h0 : i₀ = 0
        · refine ⟨q k i₀ 1, hstar 1 (by omega) (by omega), ?_⟩
          rw [hii]; exact (dist_p_q_left k i₀ 1 (by omega)).le
        · refine ⟨q k i₀ 0, hstar 0 (by omega) (by omega), ?_⟩
          rw [hii]; exact (dist_p_q_left k i₀ 0 h0).le
      · exact ⟨q k i₀ i, hstar i hii hi, (dist_p_q_right k i₀ i (Ne.symm hii)).le⟩
    · have hb : b = true := decide_eq_true ⟨k, hkm, i, hi, hx⟩
      refine ⟨0, ?_, ?_⟩
      · simp only [F, cen, hb, Finset.coe_union, Set.mem_union, Finset.mem_coe]
        right; simp
      · rw [dist_p_zero]; exact (cc_antitone hkm).trans (cc_succ_le_δ m)
  have H2 : ∀ y ∈ (F : Set H), ∃ x ∈ (K : Set H), dist y x ≤ δ m := by
    intro y hy
    simp only [F, cen, Finset.coe_union, Set.mem_union, Finset.mem_coe] at hy
    rcases hy with (hy | hy) | hy
    · exact ⟨y, (Finset.mem_filter.mp hy).2, by simp [δ_nonneg]⟩
    · by_cases hex : ∃ i < MM m, p m i ∈ (K : Set H)
      · rw [hosome hex] at hy
        simp only [Option.elim] at hy
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
        refine ⟨p m (Classical.choose hex), (Classical.choose_spec hex).2, ?_⟩
        rw [dist_comm]
        exact (dist_p_q_left _ _ _ (Ne.symm (Finset.ne_of_mem_erase hj))).le
      · have ho : o.map Fin.val = none := by simp only [o, hex, dite_false]; rfl
        rw [ho] at hy; simp at hy
    · by_cases hb : ∃ k, m < k ∧ ∃ i < MM k, p k i ∈ (K : Set H)
      · have hbt : b = true := decide_eq_true hb
        simp only [hbt, ite_true, Finset.mem_singleton] at hy
        obtain ⟨k, hkm, i, hi, hx⟩ := hb
        refine ⟨p k i, hx, ?_⟩
        rw [hy, dist_comm, dist_p_zero]
        exact (cc_antitone hkm).trans (cc_succ_le_δ m)
      · have hbf : b = false := decide_eq_false hb
        simp [hbf] at hy
  have hFne : F.Nonempty := by
    obtain ⟨x, hx⟩ := K.nonempty
    obtain ⟨y, hy, _⟩ := H1 x hx
    exact ⟨y, hy⟩
  refine ⟨(⟨T, hT⟩, o, b), ?_⟩
  have hcoe : ((Φ m (⟨T, hT⟩, o, b) : NonemptyCompacts H) : Set H) = (F : Set H) := by
    have hFne' : (cen m T (o.map Fin.val) b).Nonempty := hFne
    simp only [Φ, toNC, hFne', dite_true]; rfl
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, hcoe]
  exact Metric.hausdorffDist_le_of_mem_dist (δ_nonneg m) H1 H2

/-- The covering bound on the hyperspace at radii r with c_m² < 2r². -/
theorem cover_le (m : ℕ) {r : ℝ} (hr : 0 < r) (h : cc m ^ 2 < 2 * r ^ 2) :
    openBallCoveringNumber (hyperspaceOver E) r ≤ (Fintype.card (D m) : ℝ≥0∞) := by
  classical
  unfold openBallCoveringNumber
  refine iInf_le_of_le (↑(Finset.univ.image (Φ m)) : Set (NonemptyCompacts H))
    (iInf_le_of_le ?_ ?_)
  · intro K hK
    obtain ⟨z, hz⟩ := exists_centre m K hK
    refine Set.mem_iUnion₂.mpr ⟨Φ m z, by simp, ?_⟩
    rw [Metric.mem_ball]
    exact hz.trans_lt (δ_lt hr h)
  · rw [Set.encard_coe_eq_coe_finsetCard]
    have h1 : (Finset.univ.image (Φ m)).card ≤ Fintype.card (D m) :=
      Finset.card_image_le.trans (by simp)
    exact_mod_cast h1

theorem card_D_le (j : ℕ) :
    Fintype.card (D (j + 1)) ≤ 2 ^ (2 ^ (nn j + 1) + 2 * nn j + 2) := by
  rw [card_D]
  have h1 : 2 ^ (coarse (j + 1)).card ≤ 2 ^ (2 ^ (nn j + 1)) :=
    Nat.pow_le_pow_right (by norm_num) (coarse_card j)
  have h2 : MM (j + 1) + 1 ≤ 2 ^ (2 * nn j + 1) := by
    have : MM (j + 1) = 2 ^ (2 * nn j) := by simp [MM, nn_succ]
    rw [this, pow_succ]
    have := Nat.one_le_two_pow (n := 2 * nn j)
    omega
  calc 2 ^ (coarse (j + 1)).card * (MM (j + 1) + 1) * 2
      ≤ 2 ^ (2 ^ (nn j + 1)) * 2 ^ (2 * nn j + 1) * 2 := by gcongr
    _ = 2 ^ (2 ^ (nn j + 1) + 2 * nn j + 2) := by
      rw [← pow_add, ← pow_succ]; congr 1

theorem nat_ineq : ∀ n : ℕ, 4 ≤ n → 3 * n + 2 ≤ 2 * 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

/-- The gauge index 9/10. -/
noncomputable def s910 : PositiveGaugeIndex := ⟨9 / 10, by norm_num⟩

theorem jump_weight_eq {r : ℝ} (hr : 0 < r) :
    coverJumpWeight ((exponentialGauge.gaugeAt s910).weight (ENNReal.ofReal r)) =
      (2 : ℝ≥0∞) ^ (-((2 : ℝ) ^ ((9 / 10 : ℝ) / r))) := by
  rw [exponentialGauge_weight_ofReal s910 hr, coverJumpWeight]
  have hpos : 0 < (2 : ℝ) ^ (-s910.1 / r) := Real.rpow_pos_of_pos (by norm_num) _
  have hne : ENNReal.ofReal ((2 : ℝ) ^ (-s910.1 / r)) ≠ 0 := by
    simpa using hpos
  rw [ite_eq_right (fun h => (hne h).elim), ENNReal.toReal_ofReal hpos.le, neg_div,
    Real.rpow_neg (by norm_num), inv_inv]
  rfl

/-- The jump covering mass at index 9/10 on the level-j interval of radii. -/
theorem mass_le (j : ℕ) {r : ℝ} (hr : 0 < r) (h1 : cc (j + 1) ^ 2 < 2 * r ^ 2)
    (h2 : 2 * r ^ 2 ≤ cc j ^ 2) :
    openBallCoveringNumber (hyperspaceOver E) r *
      coverJumpWeight ((exponentialGauge.gaugeAt s910).weight (ENNReal.ofReal r)) ≤
      (2 : ℝ≥0∞) ^ (-(1 / (3 * r))) := by
  set n : ℝ := (nn j : ℝ) with hn
  have hn16 : (16 : ℝ) ≤ n := by rw [hn]; exact_mod_cast nn_ge j
  have hnpos : (0 : ℝ) < n := by linarith
  have hccj : cc j * n = 11 / 10 := by
    rw [hn, cc]; field_simp [(nn_pos j).ne']
  have hccj1 : cc (j + 1) * n = 11 / 20 := by
    rw [cc_succ]; field_simp; linarith
  have hup : 2 * (r * n) ^ 2 ≤ 121 / 100 := by
    have := mul_le_mul_of_nonneg_right h2 (sq_nonneg n)
    nlinarith
  have hlo : 121 / 400 < 2 * (r * n) ^ 2 := by
    have := mul_lt_mul_of_pos_right h1 (pow_pos hnpos 2)
    nlinarith
  have hrn : 0 < r * n := by positivity
  have hrn_up : r * n < 4 / 5 := by nlinarith
  have hrn_lo : 1 ≤ 3 * (r * n) := by nlinarith
  have hexp : (n + 2) ≤ (9 / 10 : ℝ) / r := by
    rw [le_div_iff₀ hr]
    nlinarith
  have hpow : (2 : ℝ) ^ n * 4 ≤ (2 : ℝ) ^ ((9 / 10 : ℝ) / r) := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    rwa [Real.rpow_add (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at this
  have hnat : (3 * n + 2 : ℝ) ≤ 2 * (2 : ℝ) ^ n := by
    have := nat_ineq (nn j) (by have := nn_ge j; omega)
    rw [hn, Real.rpow_natCast]; exact_mod_cast this
  have hreal : ((2 ^ (nn j + 1) + 2 * nn j + 2 : ℕ) : ℝ) + -((2 : ℝ) ^ ((9 / 10 : ℝ) / r))
      ≤ -(1 / (3 * r)) := by
    have hcast : ((2 ^ (nn j + 1) + 2 * nn j + 2 : ℕ) : ℝ) = 2 * (2 : ℝ) ^ n + 2 * n + 2 := by
      rw [hn, Real.rpow_natCast]; push_cast; ring
    have h3 : 1 / (3 * r) ≤ n := by
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [hcast]; linarith
  rw [jump_weight_eq hr]
  have hN : openBallCoveringNumber (hyperspaceOver E) r ≤
      (2 : ℝ≥0∞) ^ (((2 ^ (nn j + 1) + 2 * nn j + 2 : ℕ)) : ℝ) := by
    refine (cover_le (j + 1) hr h1).trans ?_
    rw [ENNReal.rpow_natCast]
    exact_mod_cast card_D_le j
  calc openBallCoveringNumber (hyperspaceOver E) r * (2 : ℝ≥0∞) ^ (-((2 : ℝ) ^ ((9 / 10 : ℝ) / r)))
      ≤ (2 : ℝ≥0∞) ^ (((2 ^ (nn j + 1) + 2 * nn j + 2 : ℕ)) : ℝ) *
          (2 : ℝ≥0∞) ^ (-((2 : ℝ) ^ ((9 / 10 : ℝ) / r))) := mul_le_mul_left hN _
    _ = (2 : ℝ≥0∞) ^ ((((2 ^ (nn j + 1) + 2 * nn j + 2 : ℕ)) : ℝ) +
          -((2 : ℝ) ^ ((9 / 10 : ℝ) / r))) := (ENNReal.rpow_add _ _ (by norm_num) (by norm_num)).symm
    _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hreal

theorem exists_level {r : ℝ} (hr : 0 < r) (h : 2 * r ^ 2 ≤ cc 0 ^ 2) :
    ∃ j, cc (j + 1) ^ 2 < 2 * r ^ 2 ∧ 2 * r ^ 2 ≤ cc j ^ 2 := by
  classical
  have hex : ∃ k, cc k ^ 2 < 2 * r ^ 2 := by
    have ht : Tendsto (fun k => cc k ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto ρ atTop (𝓝 0) := tendsto_ρ.mono_right nhdsWithin_le_nhds
      have h2 := h1.const_mul (11 / 10)
      rw [mul_zero] at h2
      have h3 : Tendsto cc atTop (𝓝 0) := by
        refine h2.congr fun k => ?_
        have := nn_pos k
        simp only [cc, ρ]; field_simp
      simpa using h3.pow 2
    exact (ht.eventually (gt_mem_nhds (by positivity))).exists
  have hk := Nat.find_spec hex
  have hk0 : Nat.find hex ≠ 0 := by
    intro h0; rw [h0] at hk; linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  refine ⟨j, by rw [hj] at hk; exact hk, ?_⟩
  have := Nat.find_min hex (show j < Nat.find hex by omega)
  push Not at this
  exact this

/-- The jump upper Minkowski dimension of the hyperspace is at most 9/10. -/
theorem jump_le :
    gaugedJumpUpperMinkowskiDimension exponentialGauge (hyperspaceOver E) ≤
      ENNReal.ofReal (9 / 10) := by
  unfold gaugedJumpUpperMinkowskiDimension
  apply gaugedCoverCriticalIndex_true_le _ s910
  apply Tendsto.limsup_eq
  have hg : Tendsto (fun r : ℝ => (2 : ℝ≥0∞) ^ (-(1 / (3 * r)))) (𝓝[>] 0) (𝓝 0) := by
    have hin : Tendsto (fun r : ℝ => -(1 / (3 * r))) (𝓝[>] 0) atBot := by
      have := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (show (0 : ℝ) < 1 / 3 by norm_num)
      refine (tendsto_neg_atTop_atBot.comp this).congr fun r => ?_
      simp only [Function.comp]; field_simp
    have hreal := (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp hin
    have := ENNReal.tendsto_ofReal hreal
    rw [ENNReal.ofReal_zero] at this
    refine this.congr fun r => ?_
    simp only [Function.comp]
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num)]
    simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun _ => zero_le) ?_
  have hc := cc_pos 0
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < cc 0 / 2 :=
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
  filter_upwards [self_mem_nhdsWithin, hev] with r hr hr2
  have hr' : 0 < r := hr
  obtain ⟨j, h1, h2⟩ := exists_level hr' (by nlinarith)
  exact mass_le j hr' h1 h2

/-- ℓ²(ℕ × ℕ) is separable: the closed span of a countable Hilbert basis is everything. -/
instance separableSpace_H : TopologicalSpace.SeparableSpace H := by
  let b : HilbertBasis (ℕ × ℕ) ℝ H := default
  have h1 : TopologicalSpace.IsSeparable (Set.range b) := (Set.countable_range b).isSeparable
  have h2 := (h1.span (R := ℝ)).closure
  rw [← Submodule.topologicalClosure_coe, b.dense_span] at h2
  exact TopologicalSpace.isSeparable_univ_iff.mp (by simpa using h2)

/-- On this set the jump upper dimension of the hyperspace (≤ 9/10) differs from
the base upper dimension (≥ 1). -/
theorem upper_ne :
    gaugedJumpUpperMinkowskiDimension exponentialGauge (hyperspaceOver E) ≠
      gaugedUpperMinkowskiDimension exponentialGauge E := by
  intro h
  have h1 := jump_le
  rw [h] at h1
  have h2 := one_le_base.trans h1
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h2
  norm_num at h2

/-- Lutz–Lutz–Mayordomo, arXiv:2004.07798v3, Theorem 5.1, upper half, as printed
(no condition on the gauge family): false. -/
theorem lutzLutzMayordomo_theorem51_upper_withoutGaugeCondition_false :
    ¬ ∀ (X : Type) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
      (φ : GaugeFamily) (E : Set X),
      gaugedJumpUpperMinkowskiDimension φ (hyperspaceOver E) = gaugedUpperMinkowskiDimension φ E :=
  fun h => upper_ne (h H exponentialGauge E)

/-- Lutz–Lutz–Mayordomo, arXiv:2004.07798v3, Theorem 5.1 as printed (both halves,
every gauge family, every separable metric space): false. The STACS 2022 and
journal editions add `GaugeCrossScale`; that version is
`gaugedHyperspaceMinkowskiDimensions`. -/
theorem lutzLutzMayordomo_theorem51_withoutGaugeCondition_false :
    ¬ ∀ (X : Type) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
      (φ : GaugeFamily) (E : Set X),
      gaugedJumpUpperMinkowskiDimension φ (hyperspaceOver E) =
          gaugedUpperMinkowskiDimension φ E ∧
        gaugedJumpLowerMinkowskiDimension φ (hyperspaceOver E) =
          gaugedLowerMinkowskiDimension φ E :=
  fun h => upper_ne (h H exponentialGauge E).1

end Kolmogorov.PointToSet.LutzLutzMayordomoTheorem51
