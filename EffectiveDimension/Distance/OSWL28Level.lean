/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWL28Concentrated

/-! # OSW Lemma 2.8: no level carries much heavy mass

Orponen–Shmerkin–Wang, arXiv:2209.00348v1, proof of Lemma 2.8 (text l. 500–610), at one level `n` (`δ = 2⁻ⁿ`),
with the numerical conditions as hypotheses (they are checked for small `δ` in `Distance/OSWLemma28`):

* `tx_facts`: at `x ∈ X` with `ν(S_x) ≥ a`, the set `Y_x` keeps `a/2`, `|T_x| K (8δ)^σ ≥ a/2`, and `T_x` is a
  two-chart `(δ, σ, D)`-family with `D = 2 M K² 96^σ δ^σ/(b a)`;
* `heavy_level_small`: `(μ × ν)(G ∩ H̄ₙ) < 2a`. Otherwise `X₀ = {ν(S_x) ≥ a}` has `μ(X₀) ≥ a`; either half of it
  sees mostly non-concentrated tubes (contradicting OSW Theorem 2.7 via `dispersed_bound`), or half of it sees
  mostly concentrated tubes, and then `H'` is both large (`conc_section_lower`) and small (`annulus_bound`). -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal

theorem ofReal_half_le {a : ℝ} {u v : ℝ≥0∞} (ha : 0 ≤ a) (h : ENNReal.ofReal a ≤ u + v)
    (hv : v ≤ ENNReal.ofReal (a / 2)) : ENNReal.ofReal (a / 2) ≤ u := by
  have e : ENNReal.ofReal a = ENNReal.ofReal (a / 2) + ENNReal.ofReal (a / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  rw [e] at h
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (h.trans (by gcongr))

/-- **`Y_x` and `T_x` at a point of `X₀`.** -/
theorem tx_facts {μ ν : Measure PlanePoint} [IsProbabilityMeasure ν] {X Y : Set PlanePoint} {s C σ K : ℝ}
    (hS : OSWPairSetting μ ν X Y s C) {G : Set (PlanePoint × PlanePoint)} (hG : OSWGood μ ν X Y σ K G)
    (hK : 0 < K) (hσ0 : 0 ≤ σ) {n : ℕ} (hn : 32 * FrostmanDyadic.side n ≤ 1 / C) {h b a : ℝ} (hh : 0 < h)
    (hb : 0 < b) (ha : 0 < a) (hMb : (oswOverlap C : ℝ) * b ≤ h * (a / 2)) {x : PlanePoint} (hx : x ∈ X)
    (hxa : ENNReal.ofReal a ≤ ν (Prod.mk x ⁻¹' oswGH ν G n h)) :
    ENNReal.ofReal (a / 2) ≤ ν (oswYx ν G n h b x) ∧
    a / 2 ≤ (oswTx ν G n h b x).card * (K * (8 * FrostmanDyadic.side n) ^ σ) ∧
    (oswTx ν G n h b x).Nonempty ∧
    OSChartNonconc n σ (2 * oswOverlap C * K ^ 2 * 96 ^ σ * FrostmanDyadic.side n ^ σ / (b * a))
      (oswTx ν G n h b x) := by
  set δ := FrostmanDyadic.side n with hδdef
  have hδ0 : 0 < δ := FrostmanDyadic.side_pos n
  set M : ℝ := (oswOverlap C : ℝ)
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  -- (i)
  have hHc := card_heavy_le hS hG hn (h := h) hx
  have hcb : ((oswHeavyIdx ν G n h x).card : ℝ) * b ≤ a / 2 := by
    have h1 : ((oswHeavyIdx ν G n h x).card : ℝ) * b * h ≤ h * (a / 2) := by
      calc ((oswHeavyIdx ν G n h x).card : ℝ) * b * h = ((oswHeavyIdx ν G n h x).card * h) * b := by ring
        _ ≤ M * b := mul_le_mul_of_nonneg_right hHc hb.le
        _ ≤ _ := hMb
    nlinarith
  have hi : ENNReal.ofReal (a / 2) ≤ ν (oswYx ν G n h b x) := by
    refine ofReal_half_le ha.le (hxa.trans (measure_sec_le_Yx ν n h b x)) ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hcb
  -- (ii)
  have h8 : 0 ≤ K * (8 * δ) ^ σ := mul_nonneg hK.le (Real.rpow_nonneg (by positivity) σ)
  have hii : a / 2 ≤ (oswTx ν G n h b x).card * (K * (8 * δ) ^ σ) := by
    have := hi.trans (measure_Yx_le_card hG n h b x)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    exact this
  -- (iii)
  have hiii : (oswTx ν G n h b x).Nonempty := by
    rcases (oswTx ν G n h b x).eq_empty_or_nonempty with he | hne
    · rw [he, Finset.card_empty, Nat.cast_zero, zero_mul] at hii; linarith
    · exact hne
  refine ⟨hi, hii, hiii, ?_⟩
  -- (iv)
  have hδσ : 0 < δ ^ σ := Real.rpow_pos_of_pos hδ0 σ
  refine oswTx_chartNonconc hS hG hn hb hx hiii hσ0 (by positivity) ?_
  have e96 : (96 : ℝ) ^ σ = 8 ^ σ * 12 ^ σ := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have e8 : (8 * δ) ^ σ = 8 ^ σ * δ ^ σ := Real.mul_rpow (by norm_num) hδ0.le
  rw [e8] at hii
  have h8σ : 0 < (8 : ℝ) ^ σ := Real.rpow_pos_of_pos (by norm_num) σ
  have h12σ : 0 < (12 : ℝ) ^ σ := Real.rpow_pos_of_pos (by norm_num) σ
  -- `M K 12^σ ≤ D b |T_x|` with `D b = 2 M K² 96^σ δ^σ / a` and `|T_x| ≥ a/(2 K 8^σ δ^σ)`
  rw [e96]
  have hT : a ≤ 2 * ((oswTx ν G n h b x).card * (K * (8 ^ σ * δ ^ σ))) := by linarith
  calc M * K * 12 ^ σ = M * K * 12 ^ σ * (a / a) := by rw [div_self ha.ne', mul_one]
    _ ≤ M * K * 12 ^ σ * (2 * ((oswTx ν G n h b x).card * (K * (8 ^ σ * δ ^ σ))) / a) := by
        gcongr
    _ = 2 * M * K ^ 2 * (8 ^ σ * 12 ^ σ) * δ ^ σ / (b * a) * b * (oswTx ν G n h b x).card := by
        field_simp

open Classical in
/-- **No level carries much heavy mass**, under the numerical conditions of the proof. -/
theorem heavy_level_small {μ ν : Measure PlanePoint} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X Y : Set PlanePoint} {s C σ K : ℝ} (hS : OSWPairSetting μ ν X Y s C) {G : Set (PlanePoint × PlanePoint)}
    (hG : OSWGood μ ν X Y σ K G) (hK : 0 < K) (hσ0 : 0 ≤ σ) (hσs : σ ≤ s) {n Jd Jc : ℕ} {h b w a E ε : ℝ}
    (hn : 32 * FrostmanDyadic.side n ≤ 1 / C) (hh : 0 < h) (hb : 0 < b) (ha : 0 < a)
    (hw : 32 * FrostmanDyadic.side n ≤ w) (hw1 : w ≤ 1)
    (hMb : (oswOverlap C : ℝ) * b ≤ h * (a / 2))
    (hD : 2 * (2 * oswOverlap C * K ^ 2 * 96 ^ σ * FrostmanDyadic.side n ^ σ / (b * a)) ≤ E)
    (hJd : 2 * 4 ^ n ≤ a / 2 * 2 ^ Jd) (hEd : 4 * (3 ^ s * C) * Jd / (a / 2) ≤ E)
    (hthm : ∀ (P : Finset (ℤ × ℤ)) (Tf : ℤ × ℤ → Finset (Bool × (ℤ × ℤ))),
      (∀ p ∈ P, OSUnitCell n p) → IsDyadicNonconcentrated n s E P →
      (∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK n T.2 ∧ osNear n 6 (osChartPt T.1 p) T.2) →
      (∀ p ∈ P, OSChartNonconc n σ E (Tf p)) →
      FrostmanDyadic.side n ^ (-(2 * σ + ε)) ≤ ((P.biUnion Tf).card : ℝ))
    (hdisp : 18 * (64 / w + 1) < FrostmanDyadic.side n ^ (-(2 * σ + ε)) * (b / 4) ^ 2)
    (hJc : 0 < Jc) (hJcw : 8 * w ≤ 2 ^ Jc * (64 * FrostmanDyadic.side n))
    (hball : C * (64 * FrostmanDyadic.side n) ^ s ≤ b / 8)
    (hconc : Jc * (12 * 2 ^ s * 1536 ^ σ * C * K * FrostmanDyadic.side n ^ σ * (8 * w) ^ (s - σ) /
      (b / 4 / (2 * Jc))) < a * b / (16 * oswOverlap C * K * (8 * FrostmanDyadic.side n) ^ σ) * (a / 2)) :
    μ.prod ν (oswGH ν G n h) < ENNReal.ofReal (2 * a) := by
  set δ := FrostmanDyadic.side n with hδdef
  have hδ0 : 0 < δ := FrostmanDyadic.side_pos n
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hS.one_le_C
  set M : ℝ := (oswOverlap C : ℝ) with hMdef
  have hM0 : 0 < M := by
    rw [hMdef, Nat.cast_pos]; unfold oswOverlap
    exact Nat.floor_pos.2 (by nlinarith)
  by_contra hcon
  push Not at hcon
  have hGHm := measurableSet_oswGH ν hG.meas n h
  set X₀ := {x | ENNReal.ofReal a ≤ ν (Prod.mk x ⁻¹' oswGH ν G n h)}
  have hX₀ : ENNReal.ofReal a ≤ μ X₀ := by
    refine measure_section_ge hGHm ?_
    have e : (2 : ℝ≥0∞) * ENNReal.ofReal a = ENNReal.ofReal (2 * a) := by
      rw [ENNReal.ofReal_mul (by norm_num)]; simp
    rw [e]; exact hcon
  set X₁ := X₀ ∩ X
  have hX₁ : ENNReal.ofReal a ≤ μ X₁ := by
    refine hX₀.trans ((measure_le_inter_add_sdiff μ X₀ X).trans ?_)
    have : μ (X₀ \ X) = 0 := measure_mono_null (fun x hx => hx.2) hS.nullX
    rw [this, add_zero]
  have hfacts : ∀ x ∈ X₁, _ := fun x hx => tx_facts hS hG hK hσ0 hn hh hb ha hMb hx.2 hx.1
  set Nc : PlanePoint → Finset (Bool × (ℤ × ℤ)) := fun x =>
    (oswTx ν G n h b x).filter fun τ => ¬ oswConcAt ν G n h b w x τ
  set Cc : PlanePoint → Finset (Bool × (ℤ × ℤ)) := fun x =>
    (oswTx ν G n h b x).filter fun τ => oswConcAt ν G n h b w x τ
  set Xd := {x | x ∈ X₁ ∧ (oswTx ν G n h b x).card ≤ 2 * (Nc x).card}
  set Xc := {x | x ∈ X₁ ∧ ¬ (oswTx ν G n h b x).card ≤ 2 * (Nc x).card}
  have hsplit : μ X₁ ≤ μ Xd + μ Xc := by
    refine (measure_mono fun x hx => ?_).trans (measure_union_le Xd Xc)
    by_cases h' : (oswTx ν G n h b x).card ≤ 2 * (Nc x).card
    · exact Or.inl ⟨hx, h'⟩
    · exact Or.inr ⟨hx, h'⟩
  by_cases hd : ENNReal.ofReal (a / 2) ≤ μ Xd
  · -- the dispersed case
    have := dispersed_bound hS hG hb.le hw (by positivity) hJd hEd hthm (Z := Xd) (fun x hx => hx.1.2) hd Nc
      (fun x hx => by
        obtain ⟨-, -, hne, hnc⟩ := hfacts x hx.1
        refine ⟨Finset.filter_subset _ _, ?_, fun τ hτ => (Finset.mem_filter.1 hτ).2⟩
        have hNne : (Nc x).Nonempty := by
          rw [← Finset.card_pos]
          have := Finset.card_pos.2 hne
          have := hx.2
          omega
        exact (hnc.of_half (Finset.filter_subset _ _) hNne hx.2).mono_const hD)
    linarith
  -- the concentrated case
  push Not at hd
  have hc : ENNReal.ofReal (a / 2) ≤ μ Xc := ofReal_half_le ha.le (by rw [add_comm]; exact hX₁.trans hsplit) hd.le
  set H' := oswConcSet ν G n h b w
  have hH'm : MeasurableSet H' := measurableSet_oswConcSet ν hG.meas n h b w
  set lam := a * b / (16 * M * K * (8 * δ) ^ σ) with hlam
  have h8σ : 0 < (8 * δ) ^ σ := Real.rpow_pos_of_pos (by positivity) σ
  have hlam0 : 0 < lam := by positivity
  have hsec : ∀ x ∈ Xc, ENNReal.ofReal lam ≤ ν (Prod.mk x ⁻¹' H') := by
    intro x hx
    obtain ⟨-, hTc, -, -⟩ := hfacts x hx.1
    have hlow := conc_section_lower hS hG hn (h := h) (b := b) (w := w) hx.1.2
    have hcard : (Cc x).card + (Nc x).card = (oswTx ν G n h b x).card :=
      Finset.card_filter_add_card_filter_not _
    have hlt : (oswTx ν G n h b x).card < 2 * (Cc x).card := by have := hx.2; omega
    have hlt' : ((oswTx ν G n h b x).card : ℝ) ≤ 2 * (Cc x).card := by exact_mod_cast hlt.le
    set v := ν.real (Prod.mk x ⁻¹' H')
    have hv : ν (Prod.mk x ⁻¹' H') = ENNReal.ofReal v := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [hv, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlow
    rw [hv]
    refine ENNReal.ofReal_le_ofReal ?_
    have hK8 : 0 < K * (8 * δ) ^ σ := by positivity
    -- `a/2 ≤ 2 |C_x| K (8δ)^σ` and `|C_x| b/4 ≤ M v`
    have h1 : a / 2 ≤ 2 * (Cc x).card * (K * (8 * δ) ^ σ) := by nlinarith
    rw [hlam, div_le_iff₀ (by positivity)]
    nlinarith
  have hlowH : ENNReal.ofReal lam * ENNReal.ofReal (a / 2) ≤ μ.prod ν H' := by
    rw [Measure.prod_apply hH'm]
    refine le_trans ?_ (mul_meas_ge_le_lintegral (measurable_measure_prodMk_left hH'm) (ENNReal.ofReal lam))
    gcongr
    exact hc.trans (measure_mono fun x hx => hsec x hx)
  have hupH := annulus_bound hS hG hK.le hσ0 hσs hJc le_rfl hJcw (by linarith) (by positivity : 0 < b / 4)
    (fun y => (hS.frostν y _ (by positivity)).trans (ENNReal.ofReal_le_ofReal (by linarith)))
    hH'm (fun p hp => oswConcSet_pt hp)
  rw [← ENNReal.ofReal_mul hlam0.le] at hlowH
  rcases ENNReal.ofReal_le_ofReal_iff'.1 (hlowH.trans hupH) with h1 | h1
  · linarith
  · have : 0 < lam * (a / 2) := by positivity
    linarith

end Kolmogorov.PointToSet
