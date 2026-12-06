/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.KaryPrefix
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Kolmogorov.PointToSet

open Filter
open scoped BigOperators Topology

/-- A finite iterated-function system with at least two strictly
contracting similarity ratios.
Lutz–Mayordomo (2008), Sections 3–4. -/
structure VariableRatioSystem (k : ℕ) where
  card_ge_two : 2 ≤ k
  ratio : Fin k → ℝ
  ratio_pos : ∀ i, 0 < ratio i
  ratio_lt_one : ∀ i, ratio i < 1

private theorem ratioImage_nonempty {k : ℕ}
    (S : VariableRatioSystem k) :
    (Finset.univ.image S.ratio).Nonempty := by
  classical
  refine ⟨S.ratio ⟨0, lt_of_lt_of_le (by decide) S.card_ge_two⟩, ?_⟩
  exact Finset.mem_image.mpr
    ⟨⟨0, lt_of_lt_of_le (by decide) S.card_ge_two⟩,
      Finset.mem_univ _, rfl⟩

private theorem negRatioImage_nonempty {k : ℕ}
    (S : VariableRatioSystem k) :
    (Finset.univ.image (fun i => -S.ratio i)).Nonempty := by
  classical
  refine ⟨-S.ratio ⟨0, lt_of_lt_of_le (by decide) S.card_ge_two⟩, ?_⟩
  exact Finset.mem_image.mpr
    ⟨⟨0, lt_of_lt_of_le (by decide) S.card_ge_two⟩,
      Finset.mem_univ _, rfl⟩

/-- The largest contraction ratio in a finite system.
Lutz–Mayordomo (2008), Lemma 4.5. -/
noncomputable def VariableRatioSystem.maxRatio {k : ℕ}
    (S : VariableRatioSystem k) : ℝ :=
  (Finset.univ.image S.ratio).max' (ratioImage_nonempty S)

/-- The smallest contraction ratio in a finite system.
Lutz–Mayordomo (2008), Lemma 4.5. -/
noncomputable def VariableRatioSystem.minRatio {k : ℕ}
    (S : VariableRatioSystem k) : ℝ :=
  - (Finset.univ.image (fun i => -S.ratio i)).max'
    (negRatioImage_nonempty S)

/-- The maximum contraction ratio is positive.
Lutz–Mayordomo (2008), Section 3. -/
theorem VariableRatioSystem.maxRatio_pos {k : ℕ}
    (S : VariableRatioSystem k) : 0 < S.maxRatio := by
  classical
  change 0 < (Finset.univ.image S.ratio).max'
    (ratioImage_nonempty S)
  have hm := Finset.max'_mem (Finset.univ.image S.ratio)
    (ratioImage_nonempty S)
  rcases Finset.mem_image.mp hm with ⟨i, hi, hEq⟩
  rw [← hEq]
  exact S.ratio_pos i

/-- The maximum contraction ratio is strictly below one.
Lutz–Mayordomo (2008), Section 3. -/
theorem VariableRatioSystem.maxRatio_lt_one {k : ℕ}
    (S : VariableRatioSystem k) : S.maxRatio < 1 := by
  classical
  change (Finset.univ.image S.ratio).max'
    (ratioImage_nonempty S) < 1
  have hm := Finset.max'_mem (Finset.univ.image S.ratio)
    (ratioImage_nonempty S)
  rcases Finset.mem_image.mp hm with ⟨i, hi, hEq⟩
  rw [← hEq]
  exact S.ratio_lt_one i

/-- The minimum contraction ratio is positive.
Lutz–Mayordomo (2008), Lemma 4.5. -/
theorem VariableRatioSystem.minRatio_pos {k : ℕ}
    (S : VariableRatioSystem k) : 0 < S.minRatio := by
  classical
  change 0 < - (Finset.univ.image (fun i => -S.ratio i)).max'
    (negRatioImage_nonempty S)
  have hm := Finset.max'_mem
    (Finset.univ.image (fun i => -S.ratio i))
    (negRatioImage_nonempty S)
  rcases Finset.mem_image.mp hm with ⟨i, hi, hEq⟩
  rw [← hEq]
  simpa using S.ratio_pos i

/-- Every contraction ratio is at most the maximum.
Lutz–Mayordomo (2008), Section 3. -/
theorem VariableRatioSystem.ratio_le_maxRatio {k : ℕ}
    (S : VariableRatioSystem k) (i : Fin k) :
    S.ratio i ≤ S.maxRatio := by
  classical
  change S.ratio i ≤
    (Finset.univ.image S.ratio).max' (ratioImage_nonempty S)
  exact Finset.le_max' (Finset.univ.image S.ratio) (S.ratio i)
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

/-- The minimum contraction ratio is at most every ratio.
Lutz–Mayordomo (2008), Section 3. -/
theorem VariableRatioSystem.minRatio_le_ratio {k : ℕ}
    (S : VariableRatioSystem k) (i : Fin k) :
    S.minRatio ≤ S.ratio i := by
  classical
  let t := Finset.univ.image (fun j => -S.ratio j)
  have hmem : -S.ratio i ∈ t := by
    dsimp [t]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hle : -S.ratio i ≤ t.max' (negRatioImage_nonempty S) := by
    exact Finset.le_max' t (-S.ratio i) hmem
  change -t.max' (negRatioImage_nonempty S) ≤ S.ratio i
  linarith

/-- The product of the contraction ratios along a finite word.
Lutz–Mayordomo (2008), Section 3. -/
def variableWordRatio {k : ℕ}
    (S : VariableRatioSystem k) (w : List (Fin k)) : ℝ :=
  (w.map S.ratio).prod

/-- Word contraction ratios multiply under concatenation.
Lutz–Mayordomo (2008), Section 3. -/
theorem variableWordRatio_append {k : ℕ}
    (S : VariableRatioSystem k) (u v : List (Fin k)) :
    variableWordRatio S (u ++ v) =
      variableWordRatio S u * variableWordRatio S v := by
  simp [variableWordRatio, List.map_append, List.prod_append]

/-- Every finite word has a strictly positive contraction ratio.
Lutz–Mayordomo (2008), Section 3. -/
theorem variableWordRatio_pos {k : ℕ}
    (S : VariableRatioSystem k) (w : List (Fin k)) :
    0 < variableWordRatio S w := by
  induction w with
  | nil =>
      simp [variableWordRatio]
  | cons i w ih =>
      simpa [variableWordRatio, List.map_cons, List.prod_cons] using
        (mul_pos (S.ratio_pos i) ih)

/-- A word's contraction ratio lies between the minimum and maximum
ratios raised to its length.
Lutz–Mayordomo (2008), Section 3. -/
theorem variableWordRatio_bounds {k : ℕ}
    (S : VariableRatioSystem k) (w : List (Fin k)) :
    S.minRatio ^ w.length ≤ variableWordRatio S w ∧
      variableWordRatio S w ≤ S.maxRatio ^ w.length := by
  induction w with
  | nil =>
      simp [variableWordRatio]
  | cons i w ih =>
      rcases ih with ⟨ihlo, ihhi⟩
      have hp : 0 < variableWordRatio S w :=
        variableWordRatio_pos S w
      constructor
      · calc
          S.minRatio ^ (i :: w).length =
              S.minRatio * S.minRatio ^ w.length := by
                simp [pow_succ, mul_comm]
          _ ≤ S.ratio i * variableWordRatio S w :=
            mul_le_mul (S.minRatio_le_ratio i) ihlo
              (pow_nonneg (le_of_lt S.minRatio_pos) _)
              (le_of_lt (S.ratio_pos i))
          _ = variableWordRatio S (i :: w) := by
                simp [variableWordRatio, List.map_cons, List.prod_cons]
      · calc
          variableWordRatio S (i :: w) =
              S.ratio i * variableWordRatio S w := by
                simp [variableWordRatio, List.map_cons, List.prod_cons]
          _ ≤ S.maxRatio * S.maxRatio ^ w.length :=
            mul_le_mul (S.ratio_le_maxRatio i) ihhi
              (le_of_lt hp) (le_of_lt S.maxRatio_pos)
          _ = S.maxRatio ^ (i :: w).length := by
                simp [pow_succ, mul_comm]

/-- The finite-word map associated with a family of similarities.
The first letter acts last in the composition convention of Section 3.
Lutz–Mayordomo (2008), Section 3. -/
def variableWordMap {α : Type*} {k : ℕ}
    (step : Fin k → α → α) (w : List (Fin k)) (x : α) : α :=
  w.foldr (fun i y => step i y) x

/-- A finite-word map contracts distances by the product of its
individual similarity ratios.
Lutz–Mayordomo (2008), Section 3. -/
theorem variableWordMap_dist {α : Type*} [PseudoMetricSpace α]
    {k : ℕ} (S : VariableRatioSystem k)
    (step : Fin k → α → α)
    (hstep : ∀ i x y,
      dist (step i x) (step i y) = S.ratio i * dist x y)
    (w : List (Fin k)) (x y : α) :
    dist (variableWordMap step w x) (variableWordMap step w y) =
      variableWordRatio S w * dist x y := by
  induction w with
  | nil =>
      simp [variableWordMap, variableWordRatio]
  | cons i w ih =>
      change dist (step i (variableWordMap step w x))
        (step i (variableWordMap step w y)) = _
      rw [hstep i _ _, ih]
      simp [variableWordRatio, List.map_cons, List.prod_cons]
      ring

/-- The sum of the real powers of the contraction ratios.
Lutz–Mayordomo (2008), equation (1.1). -/
noncomputable def similarityPowerSum {k : ℕ}
    (S : VariableRatioSystem k) (d : ℝ) : ℝ :=
  ∑ i : Fin k, S.ratio i ^ d

/-- A positive solution of the Moran equation defining similarity
dimension.
Lutz–Mayordomo (2008), equation (1.1). -/
noncomputable def IsSimilarityDimension {k : ℕ}
    (S : VariableRatioSystem k) (d : ℝ) : Prop :=
  0 < d ∧ similarityPowerSum S d = 1

private theorem similarityPowerSum_continuous {k : ℕ}
    (S : VariableRatioSystem k) :
    Continuous (similarityPowerSum S) := by
  unfold similarityPowerSum
  exact continuous_finsetSum _ (fun i hi =>
    Real.continuous_const_rpow (ne_of_gt (S.ratio_pos i)))

private theorem ratioPower_strict_antitone {k : ℕ}
    (S : VariableRatioSystem k) (i : Fin k)
    {x y : ℝ} (hxy : x < y) :
    S.ratio i ^ y < S.ratio i ^ x := by
  have hlog : Real.log (S.ratio i) < 0 :=
    Real.log_neg (S.ratio_pos i) (S.ratio_lt_one i)
  rw [Real.rpow_def_of_pos (S.ratio_pos i),
    Real.rpow_def_of_pos (S.ratio_pos i)]
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy hlog)

/-- The Moran power sum is strictly decreasing in its real exponent.
Lutz–Mayordomo (2008), equation (1.1). -/
theorem similarityPowerSum_lt_of_lt {k : ℕ}
    (S : VariableRatioSystem k) {x y : ℝ} (hxy : x < y) :
    similarityPowerSum S y < similarityPowerSum S x := by
  unfold similarityPowerSum
  apply Finset.sum_lt_sum
  · intro i hi
    exact (ratioPower_strict_antitone S i hxy).le
  · let i : Fin k :=
      ⟨0, lt_of_lt_of_le (by decide) S.card_ge_two⟩
    exact ⟨i, Finset.mem_univ i,
      ratioPower_strict_antitone S i hxy⟩

private theorem exists_similarityDimension {k : ℕ}
    (S : VariableRatioSystem k) :
    ∃ d : ℝ, 0 < d ∧ similarityPowerSum S d = 1 := by
  have hkNat : 1 < k :=
    lt_of_lt_of_le (by decide) S.card_ge_two
  have hkreal : (1 : ℝ) < (k : ℝ) := by
    exact_mod_cast hkNat
  have hlim : Tendsto (fun x : ℝ => S.maxRatio ^ x)
      atTop (𝓝 (0 : ℝ)) :=
    tendsto_rpow_atTop_of_base_lt_one S.maxRatio
      (by linarith [S.maxRatio_pos]) S.maxRatio_lt_one
  have hsmall : ∀ᶠ x : ℝ in atTop,
      S.maxRatio ^ x < (k : ℝ)⁻¹ :=
    hlim.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨N₀, hN₀⟩ := (eventually_atTop.1 hsmall)
  set N : ℝ := max N₀ 1 with hNdef
  have hN0 : (0 : ℝ) ≤ N := le_trans zero_le_one (le_max_right N₀ 1)
  have hN' : S.maxRatio ^ N < (k : ℝ)⁻¹ :=
    hN₀ N (le_max_left N₀ 1)
  have hterms (i : Fin k) :
      S.ratio i ^ N ≤ S.maxRatio ^ N := by
    rw [Real.rpow_def_of_pos (S.ratio_pos i),
      Real.rpow_def_of_pos S.maxRatio_pos]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right
        (Real.log_le_log (S.ratio_pos i) (S.ratio_le_maxRatio i))
        hN0)
  have hsumle :
      similarityPowerSum S N ≤
        (k : ℝ) * S.maxRatio ^ N := by
    calc
      similarityPowerSum S N ≤
          ∑ i : Fin k, S.maxRatio ^ N :=
        Finset.sum_le_sum (fun i hi => hterms i)
      _ = (k : ℝ) * S.maxRatio ^ N := by simp
  have hkpos : 0 < (k : ℝ) := lt_trans zero_lt_one hkreal
  have hprodlt : (k : ℝ) * S.maxRatio ^ N < 1 := by
    calc
      (k : ℝ) * S.maxRatio ^ N <
          (k : ℝ) * ((k : ℝ)⁻¹) :=
        mul_lt_mul_of_pos_left hN' hkpos
      _ = 1 := by field_simp
  have hNsum : similarityPowerSum S N < 1 :=
    hsumle.trans_lt hprodlt
  have hzero : similarityPowerSum S 0 = (k : ℝ) := by
    simp [similarityPowerSum]
  have hzero_gt : 1 < similarityPowerSum S 0 := by
    rw [hzero]
    exact hkreal
  have htarget :
      (1 : ℝ) ∈ Set.Icc
        (similarityPowerSum S N)
        (similarityPowerSum S 0) :=
    ⟨le_of_lt hNsum, le_of_lt hzero_gt⟩
  have himage :
      (1 : ℝ) ∈
        (similarityPowerSum S) '' Set.Icc 0 N :=
    intermediate_value_Icc'
      hN0
      (similarityPowerSum_continuous S).continuousOn
      htarget
  obtain ⟨d, hdI, hdEq⟩ := himage
  have hdne : d ≠ 0 := by
    intro hd0
    subst d
    rw [hzero] at hdEq
    linarith
  have hdpos : 0 < d := lt_of_le_of_ne hdI.1 (Ne.symm hdne)
  exact ⟨d, hdpos, hdEq⟩

/-- The Moran equation has a unique positive real solution, the
similarity dimension of the system.
Lutz–Mayordomo (2008), equation (1.1). -/
theorem existsUnique_similarityDimension {k : ℕ}
    (S : VariableRatioSystem k) :
    ∃! d : ℝ, IsSimilarityDimension S d := by
  obtain ⟨d, hdpos, hdEq⟩ := exists_similarityDimension S
  refine ⟨d, ⟨hdpos, hdEq⟩, ?_⟩
  intro y hy
  by_contra hne
  have hne' : d ≠ y := fun h => hne h.symm
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have hh := similarityPowerSum_lt_of_lt S hlt
    rw [hy.2, hdEq] at hh
    exact (lt_irrefl (1 : ℝ)) hh
  · have hh := similarityPowerSum_lt_of_lt S hgt
    rw [hdEq, hy.2] at hh
    exact (lt_irrefl (1 : ℝ)) hh

/-- The probability assigned to a symbol is its contraction ratio
raised to the similarity dimension.
Lutz–Mayordomo (2008), equation (1.8). -/
noncomputable def similarityProbability {k : ℕ}
    (S : VariableRatioSystem k) (d : ℝ) (i : Fin k) : ℝ :=
  S.ratio i ^ d

/-- Every symbol has strictly positive probability.
Lutz–Mayordomo (2008), equation (1.8). -/
theorem similarityProbability_pos {k : ℕ}
    (S : VariableRatioSystem k) (d : ℝ) (i : Fin k) :
    0 < similarityProbability S d i :=
  Real.rpow_pos_of_pos (S.ratio_pos i) d

/-- The symbol probabilities sum to one at the similarity dimension.
Lutz–Mayordomo (2008), equation (1.8). -/
theorem similarityProbability_sum {k : ℕ}
    (S : VariableRatioSystem k) (d : ℝ)
    (hd : IsSimilarityDimension S d) :
    (∑ i : Fin k, similarityProbability S d i) = 1 := by
  simpa [similarityProbability, similarityPowerSum] using hd.2

/-- The probability of a finite symbolic word is the product of
its symbol probabilities.
Lutz–Mayordomo (2008), equation (1.9). -/
noncomputable def similarityProbabilityWord {k : ℕ}
    (S : VariableRatioSystem k) (d : ℝ) (w : List (Fin k)) : ℝ :=
  (w.map (similarityProbability S d)).prod

/-- Every finite word has strictly positive symbolic probability.
Lutz–Mayordomo (2008), equation (1.9). -/
theorem similarityProbabilityWord_pos {k : ℕ}
    (S : VariableRatioSystem k) (d : ℝ) (w : List (Fin k)) :
    0 < similarityProbabilityWord S d w := by
  induction w with
  | nil =>
      simp [similarityProbabilityWord]
  | cons i w ih =>
      simp only [similarityProbabilityWord, List.map_cons, List.prod_cons]
      exact mul_pos (similarityProbability_pos S d i) ih

/-- The weighted information of a finite word, using the induced
nonuniform symbol distribution.
Lutz–Mayordomo (2008), equations (1.9)–(1.11). -/
noncomputable def variableInformation {k : ℕ}
    (S : VariableRatioSystem k) (d : ℝ) (w : List (Fin k)) : ℝ :=
  d * (w.map (fun i => Real.logb 2 (S.ratio i)⁻¹)).sum

/-- Weighted information is additive under concatenation.
Lutz–Mayordomo (2008), equation (1.9). -/
theorem variableInformation_append {k : ℕ}
    (S : VariableRatioSystem k) (d : ℝ)
    (u v : List (Fin k)) :
    variableInformation S d (u ++ v) =
      variableInformation S d u + variableInformation S d v := by
  simp [variableInformation, List.map_append, List.sum_append, mul_add]

/-- Weighted information is minus the base-two logarithm of the
word probability, and equals the sum of the individual Shannon costs.
Lutz–Mayordomo (2008), equations (1.9)–(1.11). -/
theorem variableInformation_eq_neg_logb_probabilityWord {k : ℕ}
    (S : VariableRatioSystem k) (d : ℝ) (w : List (Fin k)) :
    variableInformation S d w =
      -Real.logb 2 (similarityProbabilityWord S d w) := by
  induction w with
  | nil =>
      simp [variableInformation, similarityProbabilityWord]
  | cons i w ih =>
      have hpi : 0 < S.ratio i ^ d :=
        Real.rpow_pos_of_pos (S.ratio_pos i) d
      have hpw : 0 < similarityProbabilityWord S d w :=
        similarityProbabilityWord_pos S d w
      change d *
          (Real.logb 2 (S.ratio i)⁻¹ +
            (w.map (fun j => Real.logb 2 (S.ratio j)⁻¹)).sum) =
        -Real.logb 2
          ((S.ratio i ^ d) * similarityProbabilityWord S d w)
      rw [Real.logb_mul hpi.ne' hpw.ne']
      rw [neg_add]
      rw [Real.logb_rpow_eq_mul_logb_of_pos (S.ratio_pos i)]
      rw [Real.logb_inv]
      rw [← ih]
      simp only [variableInformation]
      ring

/-- Each symbol's Shannon information lies between the costs
determined by the largest and smallest contraction ratios.
Lutz–Mayordomo (2008), equation (1.9). -/
theorem variableInformation_symbol_bounds {k : ℕ}
    (S : VariableRatioSystem k) (d : ℝ)
    (hd : IsSimilarityDimension S d) (i : Fin k) :
    d * Real.logb 2 (S.maxRatio)⁻¹ ≤
        d * Real.logb 2 (S.ratio i)⁻¹ ∧
      d * Real.logb 2 (S.ratio i)⁻¹ ≤
        d * Real.logb 2 (S.minRatio)⁻¹ := by
  have hInvLower : S.maxRatio⁻¹ ≤ (S.ratio i)⁻¹ := by
    simpa only [one_div] using
      (one_div_le_one_div_of_le (S.ratio_pos i)
        (S.ratio_le_maxRatio i))
  have hInvUpper : (S.ratio i)⁻¹ ≤ S.minRatio⁻¹ := by
    simpa only [one_div] using
      (one_div_le_one_div_of_le S.minRatio_pos
        (S.minRatio_le_ratio i))
  have hlogLower :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (inv_pos.mpr S.maxRatio_pos) hInvLower
  have hlogUpper :=
    Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (inv_pos.mpr (S.ratio_pos i)) hInvUpper
  exact ⟨mul_le_mul_of_nonneg_left hlogLower hd.1.le,
    mul_le_mul_of_nonneg_left hlogUpper hd.1.le⟩

end Kolmogorov.PointToSet
