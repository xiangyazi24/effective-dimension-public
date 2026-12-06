/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.CoverDonorFacts
import EffectiveDimension.Optimal.CoverScheduledLower
import EffectiveDimension.Optimal.CoverDimensionUpper
import EffectiveDimension.Optimal.CoverLoss
import EffectiveDimension.Optimal.CoverExtractionScheduled
import EffectiveDimension.Optimal.CoverEarlyOutputs
import EffectiveDimension.Optimal.CHNonoptimalSetOracle
import EffectiveDimension.Projections.OptimalHausdorffClosure
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous block covers and optimal Hausdorff oracles

Assume a full-dimensional donor family, a meager-covering principle at
its cardinality, an early-hit point-dimension estimate, and a uniform
schedule-relative extraction inequality. A family of independently
selected finite-word tables then produces a set of any prescribed
Hausdorff dimension strictly between zero and one with no optimal
Hausdorff oracle.

The theorem has additional hypotheses beyond the printed statement of
Stull, Lemma 18. It does not establish that printed statement from
the continuum hypothesis until the two analytical estimates are
obtained independently.

Reference: D. M. Stull, Optimal Oracles for Point-to-Set Principles,
Lemmas 18--20, and Definition 3.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Computability ENNReal Topology

/-- A splice whose table has arbitrarily late all-zero blocks has
infinitely many zero digits, hence a canonical binary expansion.
Stull, Lemma 18. -/
theorem coverSplice_canonical_of_zeroBlocks
    {s : ℝ} (hs : 0 < s) (hsone : s < 1) (own T : ℕ → Bool)
    (hzero : CoverTableHasZeroBlocks s T) :
    HasCanonicalBinaryExpansion (coverSplice s own T) := by
  intro N
  have hlen := coverBlockLength_tendsto_atTop hs hsone
  obtain ⟨L, hL⟩ := eventually_atTop.1
    (hlen.eventually (eventually_ge_atTop 1))
  obtain ⟨n, hn, hz⟩ := hzero (max N L)
  have hnL : L ≤ n := by omega
  have hnN : N ≤ n := by omega
  have hpos : 0 < coverBlockLength s n := by
    have h := hL n hnL
    omega
  have hstart := stullBlockStart_index_le hs hsone n
  refine ⟨stullBlockStart s n + 0, by omega, ?_⟩
  exact coverSplice_zero_hit hs hsone own T n
    (by rw [List.ofFn_const]; exact hz) 0 hpos

/-- Turing extension of an oracle cannot increase the lower static
point dimension. Stull, Definition 3, oracle monotonicity. -/
theorem coverPoint_lowerDimension_antitone
    {Z : Type*} [MetricSpace Z]
    (P : Presentation Z) {A B : Set ℕ}
    (hAB : charOracle A ≤ᵀ charOracle B) (x : Z) :
    (staticPointDimensions P B x).1 ≤
      (staticPointDimensions P A x).1 := by
  obtain ⟨c, hc⟩ := oracle_monotonicity A B hAB
  have hc' : ∀ (z : Z) (δ : ℝ), 0 < δ →
      precisionComplexityNat P B z δ ≤
        precisionComplexityNat P A z δ + c :=
    precisionComplexityNat_le_of_oracleNatComplexity_le
      P A B c (fun i => hc (natBits i))
  let F := 𝓝[>] (0 : ℝ)
  let t (δ : ℝ) := -Real.logb 2 δ
  have ht : Tendsto t F atTop :=
    tendsto_neg_atBot_atTop.comp
      (Real.tendsto_logb_nhdsGT_zero (by norm_num))
  let error (δ : ℝ) := ENNReal.ofReal ((c : ℝ) / t δ)
  have he : Tendsto error F (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal
      (Tendsto.const_div_atTop ht (c : ℝ))
  have h : ∀ᶠ δ in F,
      (precisionComplexityNat P B x δ : ℝ≥0∞) /
          ENNReal.ofReal (t δ) ≤
        (precisionComplexityNat P A x δ : ℝ≥0∞) /
          ENNReal.ofReal (t δ) + error δ := by
    filter_upwards
      [self_mem_nhdsWithin, ht.eventually (eventually_gt_atTop 0)]
      with δ hδ hp
    have hδ' : 0 < δ := hδ
    have heq : error δ =
        (c : ℝ≥0∞) / ENNReal.ofReal (t δ) := by
      simp only [error, ENNReal.ofReal_div_of_pos hp,
        ENNReal.ofReal_natCast]
    rw [heq, ← ENNReal.add_div]
    exact ENNReal.div_le_div_right
      (by exact_mod_cast hc' x δ hδ') _
  calc
    _ ≤ liminf
        (fun δ =>
          (precisionComplexityNat P A x δ : ℝ≥0∞) /
              ENNReal.ofReal (t δ) + error δ) F :=
      liminf_le_liminf h (by isBoundedDefault) (by isBoundedDefault)
    _ = _ := ENNReal.liminf_add_of_right_tendsto_zero he _

/-- The set of binary donors strictly below one ordinal-indexed
donor. Stull, Lemma 18, initial segments. -/
private def coverPredecessorStreams
    {X : CoverFullDimensionFamily}
    (e : X.donors ≃
      (Cardinal.ord (Cardinal.mk X.donors)).ToType)
    (d : X.donors) : Set (ℕ → Bool) :=
  Set.range
    (fun p : {d' : X.donors // e d' < e d} =>
      (p.1 : ℕ → Bool))

/-- The image of a proper initial donor segment has cardinality
strictly below the donor cardinal. Stull, Lemma 18. -/
private theorem coverPredecessorStreams_small
    {X : CoverFullDimensionFamily}
    (e : X.donors ≃
      (Cardinal.ord (Cardinal.mk X.donors)).ToType)
    (d : X.donors) :
    Cardinal.mk (coverPredecessorStreams e d) <
      Cardinal.mk X.donors := by
  exact lt_of_le_of_lt Cardinal.mk_range_le
    (coverFamily_predecessors_small e d)

/-- A selected spliced stream together with the spliced streams of all
its predecessors still forms a family smaller than the donor cardinal.
Stull, Lemma 18, the table of initial outputs. -/
private theorem coverInitialSplices_small
    {X : CoverFullDimensionFamily}
    (e : X.donors ≃
      (Cardinal.ord (Cardinal.mk X.donors)).ToType)
    (y : X.donors → ℕ → Bool)
    (d : X.donors)
    (hκ : Cardinal.aleph0 < Cardinal.mk X.donors) :
    Cardinal.mk
      (↥(insert (y d)
        (Set.range
          (fun p : {d' : X.donors // e d' < e d} =>
            y p.1)) : Set (ℕ → Bool))) < Cardinal.mk X.donors := by
  have hP : Cardinal.mk
      (Set.range
        (fun p : {d' : X.donors // e d' < e d} =>
          y p.1)) < Cardinal.mk X.donors :=
    lt_of_le_of_lt Cardinal.mk_range_le
      (coverFamily_predecessors_small e d)
  calc
    Cardinal.mk
        (↥(insert (y d)
          (Set.range
            (fun p : {d' : X.donors // e d' < e d} =>
              y p.1)) : Set (ℕ → Bool)))
      ≤ Cardinal.mk
          (Set.range
            (fun p : {d' : X.donors // e d' < e d} =>
              y p.1)) + 1 :=
        Cardinal.mk_insert_le
    _ < Cardinal.mk X.donors :=
      Cardinal.add_one_lt_of_lt hκ.le hP

/-- Assuming the meager-covering principle, early-hit dimension zero,
and schedule-relative splice extraction, there is a nonempty
one-dimensional Euclidean set of Hausdorff dimension s with no
optimal Hausdorff oracle. This is a conditional strengthening of the
construction method in Stull, Lemmas 18--20. -/
theorem exists_set_withoutOptimalOracle_of_meagerCovering
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (X : CoverFullDimensionFamily)
    (hcov : MeagerCoveringAtLeast (Cardinal.mk X.donors))
    (hEarly : ∀ (A : Set ℕ) (W y : ℕ → Bool),
      HasCanonicalBinaryExpansion y →
      (∀ N, ∃ n > N,
        tableBlock (coverBlockLength s) W n =
          tableInitialWord y (coverBlockLength s n)) →
      (staticPointDimensions (euclideanPresentation 1)
        (oracleJoin A (stullBitOracle W))
        (coverBinaryPoint y)).1 = 0)
    (hExtract : ∀ (S : Set ℕ), ScheduleComputes s S →
      ∀ (A : Set ℕ) (own T : ℕ → Bool),
        ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
          (oracleComplexity (oracleJoin A S)
            (binaryPrefix own r) : ℝ) ≤
          (oracleComplexity (oracleJoin A S)
            (binaryPrefix (coverSplice s own T) r) : ℝ) +
          (coverBlockCount s r : ℝ) +
          C * (Real.logb 2 ((r : ℝ) + 2) + 1) + C) :
    ∃ E : Set (EuclideanSpace ℝ (Fin 1)),
      E.Nonempty ∧ _root_.dimH E = ENNReal.ofReal s ∧
      ∀ A : Set ℕ,
        ¬ OptimalHausdorffOracle
          (euclideanPresentation 1) E A := by
  classical
  let κ : Cardinal := Cardinal.mk X.donors
  have hκ : Cardinal.aleph0 < κ :=
    coverFamily_uncountable X
  let e : X.donors ≃ (Cardinal.ord κ).ToType :=
    Classical.choice
      (Cardinal.eq.mp (Cardinal.mk_ord_toType κ).symm)
  have hpos :
      ∀ m : ℕ, ∃ n ≥ m, 0 < coverBlockLength s n := by
    intro m
    have hlength :=
      coverBlockLength_tendsto_atTop hs hsone
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((tendsto_atTop.1 hlength) 1)
    refine ⟨max m N, le_max_left _ _, ?_⟩
    have hbound : 1 ≤ coverBlockLength s (max m N) :=
      hN (max m N) (le_max_right _ _)
    omega
  have hTables :
      ∀ d : X.donors,
        ∃ T : ℕ → Bool,
          ∀ w ∈ insert (fun _ : ℕ => false)
              (coverPredecessorStreams e d),
            ∀ N : ℕ, ∃ n > N,
              tableBlock (coverBlockLength s) T n =
                tableInitialWord w (coverBlockLength s n) := by
    intro d
    exact exists_hitting_table_zero hκ hcov
      (coverBlockLength s) hpos
      (coverPredecessorStreams e d)
      (coverPredecessorStreams_small e d)
  choose T hT using hTables
  let y : X.donors → ℕ → Bool :=
    fun d => coverSplice s d.1 (T d)
  let E : Set (EuclideanSpace ℝ (Fin 1)) :=
    Set.range
      (fun d : X.donors => coverBinaryPoint (y d))
  have hzero (d : X.donors) :
      CoverTableHasZeroBlocks s (T d) := by
    intro N
    obtain ⟨n, hn, hm⟩ :=
      hT d (fun _ : ℕ => false) (Set.mem_insert _ _) N
    refine ⟨n, hn, ?_⟩
    simpa [tableInitialWord] using hm
  have hUpper : _root_.dimH E ≤ ENNReal.ofReal s := by
    refine coverSet_hausdorff_upper hs hsone E ?_
    intro x hx
    change x ∈ Set.range
      (fun d : X.donors => coverBinaryPoint (y d)) at hx
    obtain ⟨d, rfl⟩ := hx
    exact ⟨d.1, T d, hzero d, rfl⟩
  obtain ⟨S, hS⟩ := exists_scheduleOracle s
  have hLower : ENNReal.ofReal s ≤ _root_.dimH E := by
    apply coverSet_hausdorff_lower_scheduled
      hs (coverBlockDensity_holds hs hsone)
      S (hExtract S hS) X E
    · intro own hown
      exact ⟨T ⟨own, hown⟩, ⟨⟨own, hown⟩, rfl⟩⟩
    · intro A q hq
      exact coverFamily_exists_dimension_donor X A S q hq
  have hDimension : _root_.dimH E = ENNReal.ofReal s :=
    le_antisymm hUpper hLower
  obtain ⟨own, hown, _⟩ :=
    coverFamily_exists_dimension_donor X
      (∅ : Set ℕ) (∅ : Set ℕ) 0 (by norm_num)
  have hNonempty : E.Nonempty :=
    ⟨coverBinaryPoint (y ⟨own, hown⟩),
      ⟨⟨own, hown⟩, rfl⟩⟩
  refine ⟨E, hNonempty, hDimension, ?_⟩
  intro A hOptimal
  obtain ⟨donor, hdonorMem, hdonorDim⟩ :=
    coverFamily_exists_dimension_donor X
      A (∅ : Set ℕ) (1 / 2) (by norm_num)
  let dstar : X.donors := ⟨donor, hdonorMem⟩
  let firstOutputs : Set (ℕ → Bool) :=
    insert (y dstar)
      (Set.range
        (fun p : {d' : X.donors // e d' < e dstar} =>
          y p.1))
  have hfirstSmall :
      Cardinal.mk firstOutputs < κ :=
    coverInitialSplices_small e y dstar hκ
  obtain ⟨W, hW⟩ :=
    exists_hitting_table_zero hκ hcov
      (coverBlockLength s) hpos firstOutputs hfirstSmall
  let B : Set ℕ :=
    oracleJoin (stullBitOracle W) (stullBitOracle donor)
  let ε : ℝ := min s (1 - s) / 16
  have hrem : 0 < 1 - s := by linarith
  have hmin : 0 < min s (1 - s) := lt_min hs hrem
  have hε : 0 < ε := by
    dsimp only [ε]
    exact div_pos hmin (by norm_num)
  have hεs : ε < s := by
    have hminle : min s (1 - s) ≤ s :=
      min_le_left _ _
    dsimp only [ε]
    linarith only [hs, hminle]
  have htwice : min s (1 - s) / 8 = 2 * ε := by
    dsimp only [ε]
    ring
  have hRed :
      charOracle (oracleJoin A (stullBitOracle W)) ≤ᵀ
        charOracle (oracleJoin A B) := by
    apply oracle_joins_least
    · exact oracle_joins A B
    · exact
        (oracle_joins (stullBitOracle W)
          (stullBitOracle donor)).trans
          (oracle_joins_right A B)
  have hPrefix :
      ComputableIn {charOracle B}
        (fun k => binaryPrefix donor k) :=
    stullBitOracle_prefix_computableIn donor B
      (oracle_joins_right
        (stullBitOracle W) (stullBitOracle donor))
  obtain ⟨x, hx, hdim, hretain⟩ :=
    hOptimal.2 B ε hε
  change x ∈ Set.range
    (fun d : X.donors => coverBinaryPoint (y d)) at hx
  obtain ⟨d, rfl⟩ := hx
  by_cases hle : e d ≤ e dstar
  · have hFirst : y d ∈ firstOutputs := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Set.mem_insert_of_mem _
          ⟨⟨d, hlt⟩, rfl⟩
      · have hEq : d = dstar := e.injective heq
        subst d
        exact Set.mem_insert _ _
    have hhit : ∀ N : ℕ, ∃ n > N,
        tableBlock (coverBlockLength s) W n =
          tableInitialWord (y d) (coverBlockLength s n) :=
      hW (y d) (Set.mem_insert_of_mem _ hFirst)
    have hDimW :
        (staticPointDimensions (euclideanPresentation 1)
          (oracleJoin A (stullBitOracle W))
          (coverBinaryPoint (y d))).1 = 0 :=
      hEarly A W (y d)
        (coverSplice_canonical_of_zeroBlocks hs hsone d.1 (T d) (hzero d)) hhit
    have hmono :=
      coverPoint_lowerDimension_antitone
        (euclideanPresentation 1) hRed
        (coverBinaryPoint (y d))
    have hZero :
        (staticPointDimensions (euclideanPresentation 1)
          (oracleJoin A B)
          (coverBinaryPoint (y d))).1 = 0 :=
      le_antisymm (hmono.trans_eq hDimW) bot_le
    rw [hDimension, hZero, zero_add] at hdim
    exact (not_le_of_gt
      ((ENNReal.ofReal_lt_ofReal_iff hs).2 hεs)) hdim
  · have hgt : e dstar < e d :=
      lt_of_not_ge hle
    have hprior : donor ∈ coverPredecessorStreams e d :=
      ⟨⟨dstar, hgt⟩, rfl⟩
    have hhit : ∀ N : ℕ, ∃ n > N,
        tableBlock (coverBlockLength s) (T d) n =
          tableInitialWord donor (coverBlockLength s n) :=
      hT d donor (Set.mem_insert_of_mem _ hprior)
    have hloss :=
      coverSplice_precisionLoss_frequently
        hs hsone d.1 (T d) donor A B
        hPrefix hdonorDim hhit
    rw [htwice] at hloss
    have hretain' : ∀ᶠ r : ℕ in atTop,
        (precisionComplexityNat (euclideanPresentation 1) A
          (coverBinaryPoint (coverSplice s d.1 (T d)))
          (dyadicRadius r) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 1)
          (oracleJoin A B)
          (coverBinaryPoint (coverSplice s d.1 (T d)))
          (dyadicRadius r) : ℝ) + ε * (r : ℝ) := by
      simpa only [y] using hretain
    obtain ⟨r, hLoss, hRet⟩ :=
      (hloss.and_eventually hretain').exists
    have hεr : 0 ≤ ε * (r : ℝ) :=
      mul_nonneg hε.le (Nat.cast_nonneg _)
    linarith only [hLoss, hRet, hεr]

/-- The CH-free construction with only the early-output estimate assumed:
the extraction estimate is the proved decoder relative to a schedule
oracle. Stull, Lemmas 18 and 19, without the continuum hypothesis. -/
theorem exists_set_withoutOptimalOracle_of_meagerCovering_of_early
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (X : CoverFullDimensionFamily)
    (hcov : MeagerCoveringAtLeast (Cardinal.mk X.donors))
    (hEarly : ∀ (A : Set ℕ) (W y : ℕ → Bool),
      HasCanonicalBinaryExpansion y →
      (∀ N, ∃ n > N,
        tableBlock (coverBlockLength s) W n =
          tableInitialWord y (coverBlockLength s n)) →
      (staticPointDimensions (euclideanPresentation 1)
        (oracleJoin A (stullBitOracle W))
        (coverBinaryPoint y)).1 = 0) :
    ∃ E : Set (EuclideanSpace ℝ (Fin 1)),
      E.Nonempty ∧ _root_.dimH E = ENNReal.ofReal s ∧
      ∀ A : Set ℕ,
        ¬ OptimalHausdorffOracle
          (euclideanPresentation 1) E A :=
  exists_set_withoutOptimalOracle_of_meagerCovering hs hsone X hcov hEarly
    (fun S hS A own T => coverSpliceExtraction_scheduled hs hsone S hS A own T)

/-- Stull's Lemma 18 without the continuum hypothesis: if a
full-dimensional family of binary donors has cardinality at most the
covering number of the meager ideal, every s in (0,1) is the Hausdorff
dimension of a set of reals without an optimal Hausdorff oracle. -/
theorem exists_nonoptimalSet_of_meagerCovering
    {s : ℝ} (hs : 0 < s) (hsone : s < 1)
    (X : CoverFullDimensionFamily)
    (hcov : MeagerCoveringAtLeast (Cardinal.mk X.donors)) :
    ∃ E : Set (EuclideanSpace ℝ (Fin 1)),
      E.Nonempty ∧ _root_.dimH E = ENNReal.ofReal s ∧
      ∀ A : Set ℕ,
        ¬ OptimalHausdorffOracle
          (euclideanPresentation 1) E A :=
  exists_set_withoutOptimalOracle_of_meagerCovering_of_early hs hsone X hcov
    (fun A W y hy hhit =>
      coverStream_dimension_zero_of_hit s hs hsone A W y hy hhit)

end Kolmogorov.PointToSet
