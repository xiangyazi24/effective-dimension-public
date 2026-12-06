/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RatioPluennecke
import EffectiveDimension.Geometry.SubsetMarstrand
import Mathlib.MeasureTheory.Measure.Real

/-!
# Core of the repaired O'Regan–Shmerkin–Wang Proposition 4.1

Let `μ` be a probability measure with compact support `K ⊆ [λ₀, 1]` and `μ(B(x,r)) ≤ C r^κ`,
and let `A ⊆ ℝ` be compact, thick, with `|A ∩ B(x,r)| ≤ D r^κ |A|`. If `|A + swA| ≤ γ|A|` for every
`w ∈ K`, then

`c₀ / I ≤ 6(k+1)(12kα)^k |A|`,

where `I = marstrandEnergy (m+1) κ D` (`(m+1)κ > 1`), `α = dilConst γ s λ₀ P`, and `k, P, c₀`
depend only on `κ` and `C`. Route: Theorem 1.1 (`sumProduct_expansion`) gives a set
`X = M·K^P − M·K^P` of measure `≥ c`; a piece `X ∩ [b, b + c/8]` with `b ≥ c/8` has measure
`≳ c`, and its rescaling into `[1/2, 1]` is a set of Marstrand directions
(`exists_mem_le_volume_sum`); the resulting sum of dilates is bounded above by
`vol_sum_dil_le`.
-/

open MeasureTheory Set Metric
open scoped Pointwise ENNReal

namespace Kolmogorov.PointToSet

theorem isCompact_pow_set {K : Set ℝ} (hK : IsCompact K) : ∀ P : ℕ, IsCompact (K ^ P)
  | 0 => by rw [pow_zero, ← Set.singleton_one]; exact isCompact_singleton
  | P + 1 => by rw [pow_succ]; exact (isCompact_pow_set hK P).mul hK

theorem isCompact_nsmul_set {U : Set ℝ} (hU : IsCompact U) : ∀ M : ℕ, IsCompact (M • U)
  | 0 => by simp
  | M + 1 => by rw [succ_nsmul]; exact (isCompact_nsmul_set hU M).add hU

theorem mem_Icc_of_mem_sdiff {K : Set ℝ} (hK : K ⊆ Icc 0 1) {M P : ℕ} {x : ℝ}
    (hx : x ∈ M • K ^ P - M • K ^ P) : x ∈ Icc (-(M : ℝ)) M := by
  obtain ⟨F, hF, rfl⟩ := exists_repr_of_mem_sdiff hx
  have h01 : ∀ b a, ∏ k, F b a k ∈ Icc (0 : ℝ) 1 := fun b a =>
    ⟨Finset.prod_nonneg fun k _ => (hK (hF b a k)).1,
      Finset.prod_le_one₀ (fun k _ => (hK (hF b a k)).1) fun k _ => (hK (hF b a k)).2⟩
  have hs : ∀ b, ∑ a, ∏ k, F b a k ∈ Icc (0 : ℝ) M := fun b =>
    ⟨Finset.sum_nonneg fun a _ => (h01 b a).1, by
      calc ∑ a, ∏ k, F b a k ≤ ∑ _a : Fin M, (1 : ℝ) := Finset.sum_le_sum fun a _ => (h01 b a).2
        _ = M := by simp⟩
  constructor <;> linarith [(hs 0).1, (hs 0).2, (hs 1).1, (hs 1).2]

theorem neg_mem_sdiff {U : Set ℝ} {x : ℝ} (hx : x ∈ U - U) : -x ∈ U - U := by
  obtain ⟨u, hu, u', hu', rfl⟩ := hx
  exact ⟨u', hu', u, hu, by ring⟩

/-- Lower bound for the measure of the direction set. -/
noncomputable def dirEta (c : ℝ) (M : ℕ) : ℝ :=
  3 * c / 8 / (((⌈M / (c / 8)⌉₊ + 1 : ℕ) : ℝ) * (2 * (M + 2 * (c / 8))))

/-- **Directions from a large signed product set.** If `|M·K^P − M·K^P| ≥ c` with
`K ⊆ [0,1]` compact, there are `b ≥ c/8` and a measurable `S ⊆ [1/2, 1]` with
`|S| ≥ dirEta c M` and `2b·S ⊆ M·K^P − M·K^P`. -/
theorem exists_dir_set {K : Set ℝ} (hK : IsCompact K) (hK01 : K ⊆ Icc 0 1) {M P : ℕ} {c : ℝ}
    (hc : 0 < c) (hX : ENNReal.ofReal c ≤ volume (M • K ^ P - M • K ^ P)) :
    ∃ (b : ℝ) (S : Set ℝ), c / 8 ≤ b ∧ S ⊆ Icc (1 / 2) 1 ∧ MeasurableSet S ∧
      ENNReal.ofReal (dirEta c M) ≤ volume S ∧ ∀ v ∈ S, 2 * b * v ∈ M • K ^ P - M • K ^ P := by
  set X0 := M • K ^ P - M • K ^ P
  set a := c / 8 with ha
  have ha0 : 0 < a := by positivity
  set N := ⌈M / a⌉₊ + 1
  have hX0c : IsCompact X0 :=
    isCompact_sub' (isCompact_nsmul_set (isCompact_pow_set hK P) M)
      (isCompact_nsmul_set (isCompact_pow_set hK P) M)
  have hfin : ∀ {U}, U ⊆ X0 → volume U ≠ ⊤ := fun hU =>
    ne_top_of_le_ne_top hX0c.measure_lt_top.ne (measure_mono hU)
  have hvX : c ≤ vol X0 := (ENNReal.ofReal_le_iff_le_toReal (hfin subset_rfl)).1 hX
  -- symmetry
  have hsym : vol X0 ≤ 2 * vol (X0 ∩ Ici 0) := by
    have h1 : X0 ⊆ (X0 ∩ Ici 0) ∪ -(X0 ∩ Ici 0) := by
      intro x hx
      rcases le_total 0 x with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨neg_mem_sdiff hx, by simpa using h⟩
    have hfin' : volume ((X0 ∩ Ici 0) ∪ -(X0 ∩ Ici 0)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin inter_subset_left,
        ?_⟩) (measure_union_le _ _)
      have : -(X0 ∩ Ici 0) ⊆ X0 := fun x hx => by
        simpa using neg_mem_sdiff (Set.mem_neg.1 hx).1
      exact hfin this
    calc vol X0 ≤ vol ((X0 ∩ Ici 0) ∪ -(X0 ∩ Ici 0)) := measureReal_mono h1 hfin'
      _ ≤ vol (X0 ∩ Ici 0) + vol (-(X0 ∩ Ici 0)) := measureReal_union_le _ _
      _ = 2 * vol (X0 ∩ Ici 0) := by rw [vol_neg]; ring
  -- remove `[0, a)`
  set V := vol (X0 ∩ Icc a M)
  have hV : 3 * c / 8 ≤ V := by
    have h1 : X0 ∩ Ici 0 ⊆ Ico 0 a ∪ (X0 ∩ Icc a M) := by
      rintro x ⟨hx, h0⟩
      rcases lt_or_ge x a with h | h
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr ⟨hx, h, (mem_Icc_of_mem_sdiff (hK01) hx).2⟩
    have hfin' : volume (Ico 0 a ∪ (X0 ∩ Icc a M)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨by simp, hfin inter_subset_left⟩)
        (measure_union_le _ _)
    have h2 : vol (X0 ∩ Ici 0) ≤ a + V := by
      calc vol (X0 ∩ Ici 0) ≤ vol (Ico 0 a ∪ (X0 ∩ Icc a M)) := measureReal_mono h1 hfin'
        _ ≤ vol (Ico 0 a) + V := measureReal_union_le _ _
        _ = a + V := by simp [vol, ha0.le]
    linarith
  -- pieces of length `a`
  have hcov : X0 ∩ Icc a M ⊆ ⋃ i ∈ Finset.range N, X0 ∩ Icc (a * (i + 1)) (a * (i + 1) + a) := by
    rintro y ⟨hy, hay, hyM⟩
    set j := ⌊y / a⌋₊
    have hj1 : 1 ≤ j := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ ha0]; linarith)
    have hjl : (j : ℝ) ≤ y / a := Nat.floor_le (div_nonneg (ha0.le.trans hay) ha0.le)
    have hju : y / a < j + 1 := Nat.lt_floor_add_one _
    have hjM : (j : ℝ) ≤ ⌈M / a⌉₊ :=
      hjl.trans ((div_le_div_of_nonneg_right hyM ha0.le).trans (Nat.le_ceil _))
    refine mem_biUnion (x := j - 1) ?_ ⟨hy, ?_, ?_⟩
    · refine Finset.mem_coe.2 (Finset.mem_range.2 ?_)
      have : j ≤ ⌈M / a⌉₊ := by exact_mod_cast hjM
      omega
    · rw [Nat.cast_sub hj1, Nat.cast_one, sub_add_cancel]
      rwa [le_div_iff₀ ha0, mul_comm] at hjl
    · rw [Nat.cast_sub hj1, Nat.cast_one, sub_add_cancel]
      rw [div_lt_iff₀ ha0] at hju
      linarith
  have hsum : V ≤ ∑ i ∈ Finset.range N, vol (X0 ∩ Icc (a * (i + 1)) (a * (i + 1) + a)) := by
    have hfin' : volume (⋃ i ∈ Finset.range N, X0 ∩ Icc (a * (i + 1)) (a * (i + 1) + a)) ≠ ⊤ :=
      hfin (iUnion₂_subset fun i _ => inter_subset_left)
    exact (measureReal_mono hcov hfin').trans (measureReal_biUnion_finset_le _ _)
  have hN0 : (0 : ℝ) < N := by positivity
  obtain ⟨i, hiN, hi⟩ : ∃ i ∈ Finset.range N,
      V / N ≤ vol (X0 ∩ Icc (a * (i + 1)) (a * (i + 1) + a)) := by
    refine Finset.exists_le_of_sum_le (by simp [N]) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rwa [mul_div_cancel₀ _ hN0.ne']
  set b := a * (i + 1)
  have hab : a ≤ b := by
    show a ≤ a * (i + 1); nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have hb0 : 0 < b := ha0.trans_le hab
  have hbM : b ≤ M + 2 * a := by
    have hi' : (i : ℝ) + 1 ≤ N := by
      have := Finset.mem_range.1 hiN; exact_mod_cast this
    have hc : (⌈M / a⌉₊ : ℝ) < M / a + 1 := Nat.ceil_lt_add_one (by positivity)
    have : (N : ℝ) = ⌈M / a⌉₊ + 1 := by push_cast [N]; ring
    calc b = a * (i + 1) := rfl
      _ ≤ a * N := by gcongr
      _ ≤ a * (M / a + 2) := by rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) ha0.le
      _ = M + 2 * a := by field_simp
  set S := (2 * b)⁻¹ • (X0 ∩ Icc b (b + a))
  have hSc : IsCompact S := isCompact_smul_set (hX0c.inter_right isClosed_Icc) _
  refine ⟨b, S, hab, ?_, hSc.measurableSet, ?_, ?_⟩
  · rintro _ ⟨z, ⟨-, hz1, hz2⟩, rfl⟩
    show (2 * b)⁻¹ * z ∈ _
    constructor
    · rw [le_inv_mul_iff₀ (by positivity)]; linarith
    · rw [inv_mul_le_iff₀ (by positivity)]; linarith
  · refine ENNReal.ofReal_le_of_le_toReal ?_
    show dirEta c M ≤ vol S
    rw [vol_smul, abs_of_pos (by positivity)]
    have h1 : 3 * c / 8 / N ≤ V / N := by gcongr
    have h2 : dirEta c M ≤ (2 * b)⁻¹ * (3 * c / 8 / N) := by
      rw [dirEta, ← ha]
      have : ((⌈M / a⌉₊ + 1 : ℕ) : ℝ) = N := rfl
      rw [this, inv_mul_eq_div, div_div (3 * c / 8)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
    calc dirEta c M ≤ (2 * b)⁻¹ * (3 * c / 8 / N) := h2
      _ ≤ (2 * b)⁻¹ * vol (X0 ∩ Icc b (b + a)) := by gcongr; exact h1.trans hi
  · rintro _ ⟨z, ⟨hz, -⟩, rfl⟩
    show 2 * b * ((2 * b)⁻¹ * z) ∈ _
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    exact hz

theorem dirEta_pos {c : ℝ} (hc : 0 < c) (M : ℕ) : 0 < dirEta c M := by
  unfold dirEta; positivity

theorem one_lt_floor_inv_succ_mul {κ : ℝ} (hκ : 0 < κ) : 1 < ((⌊κ⁻¹⌋₊ + 1 : ℕ) : ℝ) * κ := by
  have h1 : κ⁻¹ < (⌊κ⁻¹⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : 1 = κ⁻¹ * κ := (inv_mul_cancel₀ hκ.ne').symm
  push_cast
  nlinarith

/-- **Core of Proposition 4.1** (repaired). For `κ > 0`, `C ≥ 1` there are
`k, P ∈ ℕ` and `c₀ > 0` such that: if `μ` is a probability measure with compact support
`K ⊆ [λ₀, 1]` and `μ(B(x,r)) ≤ C r^κ` on `K`, and `A ⊆ ℝ` is compact, thick, nonempty, with
`|A ∩ B(x,r)| ≤ D r^κ |A|` for `x ∈ A`, and `|A + swA| ≤ γ|A|` for every `w ∈ K`, then
`c₀ / I ≤ 6(k+1)(12kα)^k |A|` with `I = marstrandEnergy (⌊κ⁻¹⌋+1) κ D` and
`α = dilConst γ s λ₀ P`. -/
theorem ring_expansion_ratioSet_estimate {κ C : ℝ} (hκ : 0 < κ) (hC : 1 ≤ C) :
    ∃ (k P : ℕ) (c₀ : ℝ), 0 < c₀ ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (K : Set ℝ)
      (lam : ℝ), 0 < lam → IsCompact K → K ⊆ Icc lam 1 → μ Kᶜ = 0 →
      (∀ x ∈ K, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C * r ^ κ)) →
      ∀ (ℓ D s γ : ℝ) (A : Set ℝ), 0 < ℓ → 0 ≤ D → 0 < s → IsCompact A → IsThick ℓ A →
      A.Nonempty →
      (∀ x ∈ A, ∀ r : ℝ, 0 < r →
        volume (A ∩ ball x r) ≤ ENNReal.ofReal (D * r ^ κ) * volume A) →
      (∀ w ∈ K, vol (A + (s * w) • A) ≤ γ * vol A) →
      c₀ / marstrandEnergy (⌊κ⁻¹⌋₊ + 1) κ D ≤
        6 * ((k : ℝ) + 1) * (12 * k * dilConst γ s lam P) ^ k * vol A := by
  have hC0 : 0 < C := by linarith
  obtain ⟨M, P, c, hc, hTh⟩ := sumProduct_expansion hκ hC0
  set n := ⌊κ⁻¹⌋₊
  set η := dirEta c M
  have hη : 0 < η := dirEta_pos hc M
  refine ⟨(n + 1) * (2 * M), P, c / 8 * η ^ (n + 1) / 2, by positivity, ?_⟩
  intro μ _ K lam hlam hK hKI hμK hb ℓ D s γ A hℓ hD hs hA hth hne hAb hγ
  have hKC : K ⊆ Icc (-C) C := hKI.trans (Icc_subset_Icc (by linarith) hC)
  have hK01 : K ⊆ Icc 0 1 := hKI.trans (Icc_subset_Icc hlam.le le_rfl)
  have hKne : K.Nonempty := (nonempty_and_diam_ge_of_ball_bound hK hμK hC0 hκ hb).1
  obtain ⟨b, S, hb8, hS, hSm, hSη, hSX⟩ := exists_dir_set hK hK01 hc (hTh μ K hK hKC hμK hb)
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb8
  have hApos := vol_pos_of_thick hℓ hA hth hne
  have hA0 : volume A ≠ 0 := (ENNReal.toReal_pos_iff.1 hApos).1.ne'
  obtain ⟨v, hvS, hv⟩ := exists_mem_le_volume_sum (one_lt_floor_inv_succ_mul hκ) hD hA hA0 hAb
    hSm hS hη hSη
  set J := marstrandEnergy (n + 1) κ D
  have hJ : 0 < J := marstrandEnergy_pos hD
  set x : Fin (n + 1) → ℝ := fun j => 2 * b * v j
  have hup := vol_sum_dil_le hℓ hA hth hne hlam hKI hKne hs hγ x fun j => hSX _ (hvS j)
  have hxc : IsCompact (∑ j, x j • A) := isCompact_fintype_sum fun j => isCompact_smul_set hA _
  have hvc : IsCompact (∑ j, v j • A) := isCompact_fintype_sum fun j => isCompact_smul_set hA _
  have hsub : ∑ j, v j • A ⊆ (2 * b)⁻¹ • ∑ j, x j • A := by
    intro z hz
    obtain ⟨e, he, rfl⟩ := (Set.mem_fintype_sum _ _).1 hz
    choose a ha hae using fun j => (Set.mem_smul_set).1 (he j)
    refine (Set.mem_smul_set).2 ⟨∑ j, x j * a j, (Set.mem_fintype_sum _ _).2
      ⟨fun j => x j * a j, fun j => Set.smul_mem_smul_set (ha j), rfl⟩, ?_⟩
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hae j, smul_eq_mul]
    simp only [x]
    field_simp
  have hlow : η ^ (n + 1) / (4 * J) ≤ vol (∑ j, v j • A) :=
    (ENNReal.ofReal_le_iff_le_toReal hvc.measure_lt_top.ne).1 hv
  have hvx : vol (∑ j, v j • A) ≤ (2 * b)⁻¹ * vol (∑ j, x j • A) := by
    calc vol (∑ j, v j • A) ≤ vol ((2 * b)⁻¹ • ∑ j, x j • A) :=
          ENNReal.toReal_mono (isCompact_smul_set hxc _).measure_lt_top.ne (measure_mono hsub)
      _ = (2 * b)⁻¹ * vol (∑ j, x j • A) := by rw [vol_smul, abs_of_pos (by positivity)]
  have h2b : 2 * b * vol (∑ j, v j • A) ≤ vol (∑ j, x j • A) := by
    have := mul_le_mul_of_nonneg_left hvx (by positivity : (0 : ℝ) ≤ 2 * b)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
  have hηn : 0 ≤ η ^ (n + 1) / (4 * J) := by positivity
  calc c / 8 * η ^ (n + 1) / 2 / J = 2 * (c / 8) * (η ^ (n + 1) / (4 * J)) := by
        field_simp; ring
    _ ≤ 2 * b * vol (∑ j, v j • A) := by gcongr
    _ ≤ vol (∑ j, x j • A) := h2b
    _ ≤ _ := by push_cast at hup ⊢; exact hup

end Kolmogorov.PointToSet
