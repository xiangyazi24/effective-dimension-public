/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.PointToSet.Conformal.Classical.PointToSetPrinciple
import KolmogorovMathlib.PointToSet.ComputableMetric.DimensionAlongScales

/-! Optimal packing oracles, Stull, arXiv:2101.11152v2, §5. -/

namespace Kolmogorov.PointToSet

open Filter
open scoped Computability ENNReal Topology

variable {X : Type*} [MetricSpace X]

/-- Stull's positive-radius precision-retention set. -/
def PackingRetentionSet (P : Presentation X) (E : Set X) (A B : Set ℕ) (ε : ℝ) : Set X :=
  {x ∈ E | ∀ᶠ r : ℕ in atTop,
    (precisionComplexityNat P A x (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat P (oracleJoin A B) x (dyadicRadius r) : ℝ) +
        ε * (r : ℝ)}

/-- A packing-achieving oracle satisfying Stull's upper dimension and
dyadic retention clauses (Definition 32). -/
def OptimalPackingOracle (P : Presentation X) (E : Set X) (A : Set ℕ) : Prop :=
  (⨆ x ∈ E, (staticPointDimensions P A x).2) = metricPackingDimension E ∧
  ∀ (B : Set ℕ) (ε : ℝ), 0 < ε → ∃ x ∈ PackingRetentionSet P E A B ε,
    metricPackingDimension E ≤
      (staticPointDimensions P (oracleJoin A B) x).2 + ENNReal.ofReal ε

theorem packingRet_precision_bound (P : Presentation X) {A B : Set ℕ}
    (hAB : charOracle A ≤ᵀ charOracle B) :
    ∃ c : ℕ, ∀ (x : X) (δ : ℝ), 0 < δ →
      precisionComplexityNat P B x δ ≤ precisionComplexityNat P A x δ + c := by
  obtain ⟨c, hc⟩ := oracle_monotonicity A B hAB
  exact ⟨c, precisionComplexityNat_le_of_oracleNatComplexity_le P A B c
    (fun i ↦ hc (natBits i))⟩

-- The upstream pointwise monotonicity is private. Reuse its public
-- precision estimate and the same vanishing-overhead argument here.
theorem packingRet_dim_mono (P : Presentation X) {A B : Set ℕ}
    (hAB : charOracle A ≤ᵀ charOracle B) (x : X) :
    (staticPointDimensions P B x).2 ≤ (staticPointDimensions P A x).2 := by
  obtain ⟨c, hc⟩ := packingRet_precision_bound P hAB
  let F := 𝓝[>] (0 : ℝ)
  let t (δ : ℝ) := -Real.logb 2 δ
  have ht : Tendsto t F atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_logb_nhdsGT_zero (by norm_num))
  let e (δ : ℝ) := ENNReal.ofReal ((c : ℝ) / t δ)
  have he : Tendsto e F (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (Tendsto.const_div_atTop ht (c : ℝ))
  have h : ∀ᶠ δ in F, (precisionComplexityNat P B x δ : ℝ≥0∞) / ENNReal.ofReal (t δ) ≤
      (precisionComplexityNat P A x δ : ℝ≥0∞) / ENNReal.ofReal (t δ) + e δ := by
    filter_upwards [self_mem_nhdsWithin, ht.eventually (eventually_gt_atTop 0)] with δ hδ hp
    have hδ' : 0 < δ := hδ
    have h_eq : e δ = (c : ℝ≥0∞) / ENNReal.ofReal (t δ) := by
      simp only [e, ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_natCast]
    rw [h_eq, ← ENNReal.add_div]
    exact ENNReal.div_le_div_right (by exact_mod_cast hc x δ hδ') _
  calc _ ≤ limsup (fun δ ↦ (precisionComplexityNat P A x δ : ℝ≥0∞) /
        ENNReal.ofReal (t δ) + e δ) F :=
        limsup_le_limsup h (by isBoundedDefault) (by isBoundedDefault)
    _ = _ := ENNReal.limsup_add_of_right_tendsto_zero he _

theorem packingRet_eventually_cost {d : ℝ} (hd : 0 < d) (c : ℝ) :
    ∀ᶠ r : ℕ in atTop, c ≤ d * (r : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (c / d)
  filter_upwards [eventually_ge_atTop N] with r hr
  have hn : (N : ℝ) ≤ r := by exact_mod_cast hr
  have h := (div_lt_iff₀ hd).mp (hN.trans_le hn)
  simpa [mul_comm] using h.le

/-- Packing optimality persists on the whole Turing upper cone.
The join case is Stull, Lemma 34. -/
theorem optimalPackingOracle_of_turingReducible (P : Presentation X) (E : Set X)
    {A C : Set ℕ} (hA : OptimalPackingOracle P E A)
    (hAC : charOracle A ≤ᵀ charOracle C) :
    OptimalPackingOracle P E C := by
  refine ⟨le_antisymm (packingAchievingOracle_stable P E A C hA.1.le hAC)
    (packingLeSupPointDimension P E C), ?_⟩
  intro B ε hε
  let O := oracleJoin C B
  let J := oracleJoin A O
  have hOJ : charOracle O ≤ᵀ charOracle J := oracle_joins_right A O
  obtain ⟨x, ⟨hx, hret⟩, hdim⟩ := hA.2 O (ε / 2) (by positivity)
  refine ⟨x, ⟨hx, ?_⟩, ?_⟩
  · obtain ⟨c, hc⟩ := packingRet_precision_bound P hAC
    obtain ⟨d, hd⟩ := packingRet_precision_bound P hOJ
    filter_upwards [hret, packingRet_eventually_cost (d := ε / 2)
      (by positivity) ((c : ℝ) + (d : ℝ))] with r hr hs
    have hc' := hc x (dyadicRadius r) (dyadicRadius_pos r)
    have hd' := hd x (dyadicRadius r) (dyadicRadius_pos r)
    have hcR : (precisionComplexityNat P C x (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat P A x (dyadicRadius r) : ℝ) + c := by exact_mod_cast hc'
    have hdR : (precisionComplexityNat P J x (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat P O x (dyadicRadius r) : ℝ) + d := by exact_mod_cast hd'
    change (precisionComplexityNat P A x (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat P J x (dyadicRadius r) : ℝ) + ε / 2 * (r : ℝ) at hr
    change (precisionComplexityNat P C x (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat P O x (dyadicRadius r) : ℝ) + ε * (r : ℝ)
    linarith only [hcR, hdR, hr, hs]
  · exact hdim.trans (add_le_add (packingRet_dim_mono P hOJ x)
      (ENNReal.ofReal_le_ofReal (by linarith)))

/-- Joins preserve packing optimality (Stull, Lemma 34). -/
theorem optimalPackingOracle_join (P : Presentation X) (E : Set X) {A : Set ℕ}
    (hA : OptimalPackingOracle P E A) (B : Set ℕ) :
    OptimalPackingOracle P E (oracleJoin A B) :=
  optimalPackingOracle_of_turingReducible P E hA (oracle_joins A B)

theorem packingRet_set_mono (P : Presentation X) {S E : Set X} (h : S ⊆ E) :
    metricPackingDimension S ≤ metricPackingDimension E := by
  obtain ⟨B, hB⟩ := packingAchievingOracle P E
  exact (packingLeSupPointDimension P S B).trans <|
    (iSup₂_le fun x hx ↦ (le_iSup_of_le x <| le_iSup_of_le (h hx) le_rfl)).trans hB

/-- Stull, Proposition 33. The finite-dimensional hypothesis holds in
the Euclidean setting of the paper. Both directions use upper point
dimension and the packing point-to-set principle. -/
theorem optimalPackingOracle_iff_retention (P : Presentation X) (E : Set X) (A : Set ℕ)
    (hpos : 0 < metricPackingDimension E) (hfin : metricPackingDimension E ≠ ⊤) :
    OptimalPackingOracle P E A ↔
      (⨆ x ∈ E, (staticPointDimensions P A x).2) = metricPackingDimension E ∧
      ∀ (B : Set ℕ) (ε : ℝ), 0 < ε →
        metricPackingDimension (PackingRetentionSet P E A B ε) = metricPackingDimension E := by
  let p := metricPackingDimension E
  let d := p.toReal
  have hd : ENNReal.ofReal d = p := ENNReal.ofReal_toReal hfin
  have hdpos : 0 < d := ENNReal.toReal_pos hpos.ne' hfin
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro B ε hε
    let S := PackingRetentionSet P E A B ε
    let s := metricPackingDimension S
    have hsle : s ≤ p := packingRet_set_mono P (fun _ hx ↦ hx.1)
    apply le_antisymm hsle
    by_contra! hsp
    have hsfin : s ≠ ⊤ := ne_top_of_le_ne_top hfin hsle
    have hsreal := (ENNReal.toReal_lt_toReal hsfin hfin).2 hsp
    let δ := min (ε / 3) ((d - s.toReal) / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by linarith)
    have hδε : δ ≤ ε / 3 := min_le_left _ _
    have hδs : δ ≤ (d - s.toReal) / 2 := min_le_right _ _
    obtain ⟨C, hC⟩ := packingAchievingOracle P S
    let O := oracleJoin A (oracleJoin B C)
    have hBO : charOracle (oracleJoin A B) ≤ᵀ charOracle O :=
      oracle_joins_least A B O (oracle_joins A _)
        ((oracle_joins B C).trans (oracle_joins_right A _))
    have hCO : charOracle C ≤ᵀ charOracle O :=
      (oracle_joins_right B C).trans (oracle_joins_right A _)
    obtain ⟨x, ⟨hx, hret⟩, hdim⟩ := h.2 (oracleJoin B C) δ hδ
    obtain ⟨c, hc⟩ := packingRet_precision_bound P hBO
    have hxS : x ∈ S := by
      refine ⟨hx, ?_⟩
      filter_upwards [hret, packingRet_eventually_cost (d := ε - δ) (by linarith) (c : ℝ)]
        with r hr hrc
      have hcr := hc x (dyadicRadius r) (dyadicRadius_pos r)
      have hcR : (precisionComplexityNat P O x (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat P (oracleJoin A B) x (dyadicRadius r) : ℝ) + c := by
        exact_mod_cast hcr
      change (precisionComplexityNat P A x (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat P O x (dyadicRadius r) : ℝ) + δ * (r : ℝ) at hr
      linarith only [hr, hrc, hcR]
    have hdimC : (staticPointDimensions P C x).2 ≤ s :=
      (le_iSup_of_le x (le_iSup_of_le
        (f := fun _ : x ∈ S => (staticPointDimensions P C x).2) hxS le_rfl)).trans hC
    have hh : p ≤ s + ENNReal.ofReal δ :=
      hdim.trans (add_le_add ((packingRet_dim_mono P hCO x).trans hdimC) le_rfl)
    rw [← ENNReal.ofReal_toReal hsfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hδ.le,
      ← hd] at hh
    exact (not_le_of_gt (show s.toReal + δ < d by linarith))
      ((ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg hδ.le)).mp hh)
  · rintro ⟨hA, hret⟩
    refine ⟨hA, ?_⟩
    intro B ε hε
    let S := PackingRetentionSet P E A B ε
    have hs : ENNReal.ofReal (d - ε / 2) <
        ⨆ x ∈ S, (staticPointDimensions P (oracleJoin A B) x).2 := by
      apply lt_of_lt_of_le _ (packingLeSupPointDimension P S _)
      rw [hret B ε hε]
      change ENNReal.ofReal (d - ε / 2) < p
      rw [← hd]
      exact (ENNReal.ofReal_lt_ofReal_iff hdpos).2 (by linarith)
    obtain ⟨x, hx'⟩ := lt_iSup_iff.mp hs
    obtain ⟨hx, hx'⟩ := lt_iSup_iff.mp hx'
    refine ⟨x, hx, ?_⟩
    calc
      p = ENNReal.ofReal d := hd.symm
      _ ≤ ENNReal.ofReal (d - ε / 2) + ENNReal.ofReal ε :=
        (ENNReal.ofReal_le_ofReal (by linarith : d ≤ (d - ε / 2) + ε)).trans
          ENNReal.ofReal_add_le
      _ ≤ _ := add_le_add hx'.le le_rfl

/-- For every nonempty set of packing dimension zero, a packing-achieving
oracle is optimal. The empty set is excluded by the point-witness clause. -/
theorem optimalPackingOracle_of_dim_eq_zero (P : Presentation X) (E : Set X)
    (hne : E.Nonempty) (hzero : metricPackingDimension E = 0)
    (A : Set ℕ) (hA : (⨆ x ∈ E, (staticPointDimensions P A x).2) ≤ 0) :
    OptimalPackingOracle P E A := by
  refine ⟨le_antisymm (hzero ▸ hA) (packingLeSupPointDimension P E A), ?_⟩
  intro B ε hε
  obtain ⟨x, hx⟩ := hne
  have hd : (staticPointDimensions P A x).2 ≤ 0 :=
    (le_iSup_of_le x (le_iSup_of_le
      (f := fun _ : x ∈ E => (staticPointDimensions P A x).2) hx le_rfl)).trans hA
  have hlt : (staticPointDimensions P A x).2 < ENNReal.ofReal ε :=
    hd.trans_lt (ENNReal.ofReal_pos.mpr hε)
  have hz : Tendsto dyadicRadius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [dimension_along_scales_upper P A x dyadicRadius dyadicRadius_pos hz
    tendsto_log_dyadicRadius_succ_div] at hlt
  refine ⟨x, ⟨hx, ?_⟩, hzero ▸ zero_le⟩
  filter_upwards [eventually_lt_of_limsup_lt hlt (by isBoundedDefault),
    eventually_ge_atTop (1 : ℕ)] with r hr hr1
  rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div P A x r hr1] at hr
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hh : (precisionComplexityNat P A x (dyadicRadius r) : ℝ) ≤ ε * r :=
    (div_le_iff₀ hrpos).mp ((ENNReal.ofReal_lt_ofReal_iff hε).mp hr).le
  exact hh.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

/-- The nonempty zero-dimensional boundary case of Stull's analytic
packing theorem needs no analytic or geometric assumptions. -/
theorem exists_optimalPackingOracle_of_dim_eq_zero (P : Presentation X) (E : Set X)
    (hne : E.Nonempty) (hzero : metricPackingDimension E = 0) :
    ∃ A, OptimalPackingOracle P E A := by
  obtain ⟨A, hA⟩ := packingAchievingOracle P E
  exact ⟨A, optimalPackingOracle_of_dim_eq_zero P E hne hzero A (hA.trans_eq hzero)⟩

/-- If a set contains a sequence of subsets with optimal packing
oracles and packing dimensions cofinal up to real slack, then the set
has an optimal packing oracle. This covers the oracle part of Stull,
Observation 35 and Lemma 36 without a geometric core theorem. -/
theorem exists_optimalPackingOracle_of_cofinal_subsets (P : Presentation X)
    (E : Set X) (F : ℕ → Set X) (hF : ∀ n, F n ⊆ E)
    (hcof : ∀ ε : ℝ, 0 < ε → ∃ n, metricPackingDimension E ≤
      metricPackingDimension (F n) + ENNReal.ofReal ε)
    (hopt : ∀ n, ∃ A, OptimalPackingOracle P (F n) A) :
    ∃ A, OptimalPackingOracle P E A := by
  choose A hA using hopt
  obtain ⟨B, hB⟩ := packingAchievingOracle P E
  let J := oracleJoin B (oracleCountableJoin A)
  refine ⟨J, le_antisymm (packingAchievingOracle_stable P E B J hB (oracle_joins B _))
    (packingLeSupPointDimension P E J), ?_⟩
  intro C ε hε
  obtain ⟨n, hn⟩ := hcof (ε / 2) (by positivity)
  have hJ : OptimalPackingOracle P (F n) J :=
    optimalPackingOracle_of_turingReducible P (F n) (hA n)
      ((oracle_joins_countable A n).trans (oracle_joins_right B _))
  obtain ⟨x, ⟨hx, hr⟩, hd⟩ := hJ.2 C (ε / 2) (by positivity)
  refine ⟨x, ⟨hF n hx, ?_⟩, ?_⟩
  · filter_upwards [hr] with r h
    exact h.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by linarith : ε / 2 ≤ ε) (Nat.cast_nonneg r)))
  · calc
      metricPackingDimension E ≤ metricPackingDimension (F n) + ENNReal.ofReal (ε / 2) :=
        hn
      _ ≤ ((staticPointDimensions P (oracleJoin J C) x).2 + ENNReal.ofReal (ε / 2)) +
          ENNReal.ofReal (ε / 2) := add_le_add hd le_rfl
      _ = _ := by
        rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        ring

/-- A full-packing-dimensional subset with an optimal oracle transfers
existence to the ambient set. Stull, Observation 35. -/
theorem exists_optimalPackingOracle_of_subset_dim_eq (P : Presentation X)
    {F E : Set X} (hsub : F ⊆ E) (heq : metricPackingDimension F = metricPackingDimension E)
    (hopt : ∃ A, OptimalPackingOracle P F A) :
    ∃ A, OptimalPackingOracle P E A :=
  exists_optimalPackingOracle_of_cofinal_subsets P E (fun _ ↦ F)
    (fun _ ↦ hsub) (fun _ _ ↦ ⟨0, heq ▸ le_add_right le_rfl⟩) (fun _ ↦ hopt)

/-- Countable stability of packing dimension, derived here from the
packing point-to-set principle and a countable join of achieving oracles. -/
theorem packingDimension_iUnion_eq_iSup (P : Presentation X) (F : ℕ → Set X) :
    metricPackingDimension (⋃ n, F n) = ⨆ n, metricPackingDimension (F n) := by
  apply le_antisymm _ (iSup_le fun n ↦ packingRet_set_mono P (Set.subset_iUnion F n))
  choose A hA using fun n ↦ packingAchievingOracle P (F n)
  let J := oracleCountableJoin A
  apply (packingLeSupPointDimension P _ J).trans
  refine iSup₂_le fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  have hx' : (staticPointDimensions P J x).2 ≤
      ⨆ y ∈ F n, (staticPointDimensions P J y).2 :=
    le_iSup_of_le x (le_iSup_of_le
      (f := fun _ : x ∈ F n => (staticPointDimensions P J x).2) hn le_rfl)
  exact (hx'.trans (packingAchievingOracle_stable P _ (A n) J (hA n)
    (oracle_joins_countable A n))).trans (le_iSup (fun i ↦ metricPackingDimension (F i)) n)

/-- Stull, Lemma 36, corrected to use upper point dimensions. The
countably indexed components that supply witnesses are taken nonempty
implicitly via their optimal-oracle hypotheses. -/
theorem exists_optimalPackingOracle_of_iUnion (P : Presentation X) (F : ℕ → Set X)
    (hfin : metricPackingDimension (⋃ n, F n) ≠ ⊤)
    (hopt : ∀ n, ∃ A, OptimalPackingOracle P (F n) A) :
    ∃ A, OptimalPackingOracle P (⋃ n, F n) A := by
  refine exists_optimalPackingOracle_of_cofinal_subsets P _ F
    (Set.subset_iUnion F) ?_ hopt
  intro ε hε
  let p := metricPackingDimension (⋃ n, F n)
  let d := p.toReal
  by_cases hp : p = 0
  · refine ⟨0, ?_⟩
    change p ≤ _
    simpa only [hp] using (show 0 ≤ metricPackingDimension (F 0) + ENNReal.ofReal ε from zero_le)
  have hd : ENNReal.ofReal d = p := ENNReal.ofReal_toReal hfin
  have hdpos : 0 < d := ENNReal.toReal_pos hp hfin
  have ht : ENNReal.ofReal (d - ε / 2) < ⨆ n, metricPackingDimension (F n) := by
    rw [← packingDimension_iUnion_eq_iSup P F]
    change ENNReal.ofReal (d - ε / 2) < p
    rw [← hd]
    exact (ENNReal.ofReal_lt_ofReal_iff hdpos).2 (by linarith)
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp ht
  refine ⟨n, ?_⟩
  calc
    p = ENNReal.ofReal d := hd.symm
    _ ≤ ENNReal.ofReal (d - ε / 2) + ENNReal.ofReal ε :=
      (ENNReal.ofReal_le_ofReal (by linarith : d ≤ (d - ε / 2) + ε)).trans
        ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add hn.le le_rfl

/-- Oracle-theoretic final step of Stull, Lemma 40. Geometric
compact approximation and optimality of its compact pieces are
explicit hypotheses; analytic sets alone are not used as a shortcut. -/
theorem exists_optimalPackingOracle_of_full_dim_union (P : Presentation X)
    (E : Set X) (F : ℕ → Set X)
    (hsub : (⋃ n, F n) ⊆ E)
    (heq : metricPackingDimension (⋃ n, F n) = metricPackingDimension E)
    (hfin : metricPackingDimension E ≠ ⊤)
    (hopt : ∀ n, ∃ A, OptimalPackingOracle P (F n) A) :
    ∃ A, OptimalPackingOracle P E A :=
  exists_optimalPackingOracle_of_subset_dim_eq P hsub heq
    (exists_optimalPackingOracle_of_iUnion P F (heq ▸ hfin) hopt)

/-- The witness clause rules out optimal packing oracles for the empty set. -/
theorem not_optimalPackingOracle_empty (P : Presentation X) (A : Set ℕ) :
    ¬ OptimalPackingOracle P ∅ A := by
  intro h
  obtain ⟨_, hx, _⟩ := h.2 ∅ 1 zero_lt_one
  exact hx.1

end Kolmogorov.PointToSet
