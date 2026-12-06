/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OptimalHausdorffOracle

/-! # Closure and retention for optimal Hausdorff oracles

Stull, arXiv:2101.11152v2, Proposition 4, Lemma 5, and Proposition 7.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Computability ENNReal Topology

variable {X : Type*} [MetricSpace X]

/-- Stull's positive-radius precision-retention set. -/
def HausdorffRetentionSet (P : Presentation X) (E : Set X) (A B : Set ℕ) (ε : ℝ) : Set X :=
  {x ∈ E | ∀ᶠ r : ℕ in atTop,
    (precisionComplexityNat P A x (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat P (oracleJoin A B) x (dyadicRadius r) : ℝ) +
        ε * (r : ℝ)}

theorem hausdorffRet_precision_bound (P : Presentation X) {A B : Set ℕ}
    (hAB : charOracle A ≤ᵀ charOracle B) :
    ∃ c : ℕ, ∀ (x : X) (δ : ℝ), 0 < δ →
      precisionComplexityNat P B x δ ≤ precisionComplexityNat P A x δ + c := by
  obtain ⟨c, hc⟩ := oracle_monotonicity A B hAB
  exact ⟨c, precisionComplexityNat_le_of_oracleNatComplexity_le P A B c
    (fun i ↦ hc (natBits i))⟩

-- The upstream pointwise monotonicity is private. Reuse its public
-- precision estimate and the same vanishing-overhead argument here.
theorem hausdorffRet_dim_mono (P : Presentation X) {A B : Set ℕ}
    (hAB : charOracle A ≤ᵀ charOracle B) (x : X) :
    (staticPointDimensions P B x).1 ≤ (staticPointDimensions P A x).1 := by
  obtain ⟨c, hc⟩ := hausdorffRet_precision_bound P hAB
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
  calc _ ≤ liminf (fun δ ↦ (precisionComplexityNat P A x δ : ℝ≥0∞) /
        ENNReal.ofReal (t δ) + e δ) F :=
        liminf_le_liminf h (by isBoundedDefault) (by isBoundedDefault)
    _ = _ := ENNReal.liminf_add_of_right_tendsto_zero he _

theorem hausdorffRet_eventually_cost {d : ℝ} (hd : 0 < d) (c : ℝ) :
    ∀ᶠ r : ℕ in atTop, c ≤ d * (r : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (c / d)
  filter_upwards [eventually_ge_atTop N] with r hr
  have hn : (N : ℝ) ≤ r := by exact_mod_cast hr
  have h := (div_lt_iff₀ hd).mp (hN.trans_le hn)
  simpa [mul_comm] using h.le

/-- Hausdorff optimality persists on the whole Turing upper cone.
The join case is Stull, Lemma 5. -/
theorem optimalHausdorffOracle_of_turingReducible (P : Presentation X) (E : Set X)
    {A C : Set ℕ} (hA : OptimalHausdorffOracle P E A)
    (hAC : charOracle A ≤ᵀ charOracle C) :
    OptimalHausdorffOracle P E C := by
  refine ⟨le_antisymm (hausdorffAchievingOracle_stable P E A C hA.1.le hAC)
    (hausdorffLeSupPointDimension P E C), ?_⟩
  intro B ε hε
  let O := oracleJoin C B
  let J := oracleJoin A O
  have hOJ : charOracle O ≤ᵀ charOracle J := oracle_joins_right A O
  obtain ⟨x, hx, hdim, hret⟩ := hA.2 O (ε / 2) (by positivity)
  refine ⟨x, hx, ?_, ?_⟩
  · exact hdim.trans (add_le_add (hausdorffRet_dim_mono P hOJ x)
      (ENNReal.ofReal_le_ofReal (by linarith)))
  · obtain ⟨c, hc⟩ := hausdorffRet_precision_bound P hAC
    obtain ⟨d, hd⟩ := hausdorffRet_precision_bound P hOJ
    filter_upwards [hret, hausdorffRet_eventually_cost (d := ε / 2)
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

/-- Joins preserve Hausdorff optimality (Stull, Lemma 5). -/
theorem optimalHausdorffOracle_join (P : Presentation X) (E : Set X) {A : Set ℕ}
    (hA : OptimalHausdorffOracle P E A) (B : Set ℕ) :
    OptimalHausdorffOracle P E (oracleJoin A B) :=
  optimalHausdorffOracle_of_turingReducible P E hA (oracle_joins A B)

/-- Stull, Proposition 4. The finite-dimensional hypothesis holds in
the Euclidean setting of the paper. Both directions use lower point
dimension and the Hausdorff point-to-set principle. -/
theorem optimalHausdorffOracle_iff_retention (P : Presentation X) (E : Set X) (A : Set ℕ)
    (hpos : 0 < dimH E) (hfin : dimH E ≠ ⊤) :
    OptimalHausdorffOracle P E A ↔
      (⨆ x ∈ E, (staticPointDimensions P A x).1) = dimH E ∧
      ∀ (B : Set ℕ) (ε : ℝ), 0 < ε →
        dimH (HausdorffRetentionSet P E A B ε) = dimH E := by
  let p := dimH E
  let d := p.toReal
  have hd : ENNReal.ofReal d = p := ENNReal.ofReal_toReal hfin
  have hdpos : 0 < d := ENNReal.toReal_pos hpos.ne' hfin
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro B ε hε
    let S := HausdorffRetentionSet P E A B ε
    let s := dimH S
    have hsle : s ≤ p := dimH_mono (fun _ hx ↦ hx.1)
    apply le_antisymm hsle
    by_contra! hsp
    have hsfin : s ≠ ⊤ := ne_top_of_le_ne_top hfin hsle
    have hsreal := (ENNReal.toReal_lt_toReal hsfin hfin).2 hsp
    let δ := min (ε / 3) ((d - s.toReal) / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by linarith)
    have hδε : δ ≤ ε / 3 := min_le_left _ _
    have hδs : δ ≤ (d - s.toReal) / 2 := min_le_right _ _
    obtain ⟨C, hC⟩ := hausdorffAchievingOracle P S
    let O := oracleJoin A (oracleJoin B C)
    have hBO : charOracle (oracleJoin A B) ≤ᵀ charOracle O :=
      oracle_joins_least A B O (oracle_joins A _)
        ((oracle_joins B C).trans (oracle_joins_right A _))
    have hCO : charOracle C ≤ᵀ charOracle O :=
      (oracle_joins_right B C).trans (oracle_joins_right A _)
    obtain ⟨x, hx, hdim, hret⟩ := h.2 (oracleJoin B C) δ hδ
    obtain ⟨c, hc⟩ := hausdorffRet_precision_bound P hBO
    have hxS : x ∈ S := by
      refine ⟨hx, ?_⟩
      filter_upwards [hret, hausdorffRet_eventually_cost (d := ε - δ) (by linarith) (c : ℝ)]
        with r hr hrc
      have hcr := hc x (dyadicRadius r) (dyadicRadius_pos r)
      have hcR : (precisionComplexityNat P O x (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat P (oracleJoin A B) x (dyadicRadius r) : ℝ) + c := by
        exact_mod_cast hcr
      change (precisionComplexityNat P A x (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat P O x (dyadicRadius r) : ℝ) + δ * (r : ℝ) at hr
      linarith only [hr, hrc, hcR]
    have hdimC : (staticPointDimensions P C x).1 ≤ s :=
      (le_iSup_of_le x (le_iSup_of_le
        (f := fun _ : x ∈ S => (staticPointDimensions P C x).1) hxS le_rfl)).trans hC
    have hh : p ≤ s + ENNReal.ofReal δ :=
      hdim.trans (add_le_add ((hausdorffRet_dim_mono P hCO x).trans hdimC) le_rfl)
    rw [← ENNReal.ofReal_toReal hsfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hδ.le,
      ← hd] at hh
    exact (not_le_of_gt (show s.toReal + δ < d by linarith))
      ((ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg hδ.le)).mp hh)
  · rintro ⟨hA, hret⟩
    refine ⟨hA, ?_⟩
    intro B ε hε
    let S := HausdorffRetentionSet P E A B ε
    have hs : ENNReal.ofReal (d - ε / 2) <
        ⨆ x ∈ S, (staticPointDimensions P (oracleJoin A B) x).1 := by
      apply lt_of_lt_of_le _ (hausdorffLeSupPointDimension P S _)
      rw [hret B ε hε]
      change ENNReal.ofReal (d - ε / 2) < p
      rw [← hd]
      exact (ENNReal.ofReal_lt_ofReal_iff hdpos).2 (show d - ε / 2 < d by linarith)
    obtain ⟨x, hx'⟩ := lt_iSup_iff.mp hs
    obtain ⟨hx, hx'⟩ := lt_iSup_iff.mp hx'
    refine ⟨x, hx.1, ?_, hx.2⟩
    calc
      p = ENNReal.ofReal d := hd.symm
      _ ≤ ENNReal.ofReal (d - ε / 2) + ENNReal.ofReal ε :=
        (ENNReal.ofReal_le_ofReal (by linarith : d ≤ (d - ε / 2) + ε)).trans
          ENNReal.ofReal_add_le
      _ ≤ _ := add_le_add hx'.le le_rfl

/-- If a set contains a sequence of subsets with optimal Hausdorff
oracles and Hausdorff dimensions cofinal up to real slack, then the set
has an optimal Hausdorff oracle. This covers the oracle part of Stull,
Observation 6 and Proposition 7 without a geometric core theorem. -/
theorem exists_optimalHausdorffOracle_of_cofinal_subsets (P : Presentation X)
    (E : Set X) (F : ℕ → Set X) (hF : ∀ n, F n ⊆ E)
    (hcof : ∀ ε : ℝ, 0 < ε → ∃ n, dimH E ≤
      dimH (F n) + ENNReal.ofReal ε)
    (hopt : ∀ n, ∃ A, OptimalHausdorffOracle P (F n) A) :
    ∃ A, OptimalHausdorffOracle P E A := by
  choose A hA using hopt
  obtain ⟨B, hB⟩ := hausdorffAchievingOracle P E
  let J := oracleJoin B (oracleCountableJoin A)
  refine ⟨J, le_antisymm (hausdorffAchievingOracle_stable P E B J hB (oracle_joins B _))
    (hausdorffLeSupPointDimension P E J), ?_⟩
  intro C ε hε
  obtain ⟨n, hn⟩ := hcof (ε / 2) (by positivity)
  have hJ : OptimalHausdorffOracle P (F n) J :=
    optimalHausdorffOracle_of_turingReducible P (F n) (hA n)
      ((oracle_joins_countable A n).trans (oracle_joins_right B _))
  obtain ⟨x, hx, hd, hr⟩ := hJ.2 C (ε / 2) (by positivity)
  refine ⟨x, hF n hx, ?_, ?_⟩
  · calc
      dimH E ≤ dimH (F n) + ENNReal.ofReal (ε / 2) :=
        hn
      _ ≤ ((staticPointDimensions P (oracleJoin J C) x).1 + ENNReal.ofReal (ε / 2)) +
          ENNReal.ofReal (ε / 2) := add_le_add hd le_rfl
      _ = _ := by
        rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        ring

  · filter_upwards [hr] with r h
    exact h.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by linarith : ε / 2 ≤ ε) (Nat.cast_nonneg r)))

/-! Countable union closure -/

/-- A countable union of sets admitting optimal Hausdorff oracles admits an optimal Hausdorff oracle. -/
theorem exists_optimalHausdorffOracle_of_iUnion (P : Presentation X) (F : ℕ → Set X)
    (hfin : dimH (⋃ n, F n) ≠ ⊤)
    (hopt : ∀ n, ∃ A, OptimalHausdorffOracle P (F n) A) :
    ∃ A, OptimalHausdorffOracle P (⋃ n, F n) A := by
  refine exists_optimalHausdorffOracle_of_cofinal_subsets P _ F
    (Set.subset_iUnion F) ?_ hopt
  intro ε hε
  let p := dimH (⋃ n, F n)
  let d := p.toReal
  by_cases hp : p = 0
  · refine ⟨0, ?_⟩
    change p ≤ _
    simpa only [hp] using (show 0 ≤ dimH (F 0) + ENNReal.ofReal ε from zero_le)
  have hd : ENNReal.ofReal d = p := ENNReal.ofReal_toReal hfin
  have hdpos : 0 < d := ENNReal.toReal_pos hp hfin
  have ht : ENNReal.ofReal (d - ε / 2) < ⨆ n, dimH (F n) := by
    rw [← dimH_iUnion F]
    change ENNReal.ofReal (d - ε / 2) < p
    rw [← hd]
    exact (ENNReal.ofReal_lt_ofReal_iff hdpos).2 (show d - ε / 2 < d by linarith)
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp ht
  refine ⟨n, ?_⟩
  calc
    p = ENNReal.ofReal d := hd.symm
    _ ≤ ENNReal.ofReal (d - ε / 2) + ENNReal.ofReal ε :=
      (ENNReal.ofReal_le_ofReal (by linarith : d ≤ (d - ε / 2) + ε)).trans
        ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add hn.le le_rfl

private theorem dimH_euclidean_ne_top (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) :
    dimH E ≠ ⊤ := by
  have hdim : dimH E ≤ (n : ℝ≥0∞) := by
    have h := dimH_mono (Set.subset_univ E)
    simpa only [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin] using h
  exact ne_top_of_le_ne_top (by simp) hdim

/-- Stull, Proposition 4 at the printed Euclidean strength: positive
Hausdorff dimension, with no additional finiteness hypothesis. -/
theorem optimalHausdorffOracle_euclidean_iff_retention
    (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (A : Set ℕ)
    (hpos : 0 < dimH E) :
    OptimalHausdorffOracle (euclideanPresentation n) E A ↔
      (⨆ x ∈ E, (staticPointDimensions (euclideanPresentation n) A x).1) = dimH E ∧
      ∀ (B : Set ℕ) (ε : ℝ), 0 < ε →
        dimH (HausdorffRetentionSet (euclideanPresentation n) E A B ε) = dimH E :=
  optimalHausdorffOracle_iff_retention (euclideanPresentation n) E A hpos
    (dimH_euclidean_ne_top n E)

/-- Stull, Proposition 7: arbitrary countable unions in Euclidean space
preserve the existence of optimal Hausdorff oracles. -/
theorem exists_optimalHausdorffOracle_euclidean_of_iUnion (n : ℕ)
    (F : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (hopt : ∀ i, ∃ A, OptimalHausdorffOracle (euclideanPresentation n) (F i) A) :
    ∃ A, OptimalHausdorffOracle (euclideanPresentation n) (⋃ i, F i) A :=
  exists_optimalHausdorffOracle_of_iUnion (euclideanPresentation n) F
    (dimH_euclidean_ne_top n (⋃ i, F i)) hopt

end Kolmogorov.PointToSet
