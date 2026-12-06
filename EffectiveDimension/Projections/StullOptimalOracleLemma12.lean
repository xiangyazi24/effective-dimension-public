/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OracleLSCCoding
import EffectiveDimension.Distance.PinnedMeasureDeficit
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Function.Floor

/-!
# Stull, *Optimal oracles for point-to-set principles*, Lemma 12

Statement of arXiv:2101.11152v2:

> Let `E ⊆ ℝⁿ` and `μ` be a metric outer measure such that `0 < μ(E) < ∞`. Let `A` be an
> oracle relative to which `p_{μ,E}` is lower semi-computable. Then, for every oracle
> `B ⊆ ℕ` and every `ε > 0`, the set
> `N = {x ∈ E | (∃^∞ r) K_r^{A,B}(x) < K_r^A(x) − εr}` has `μ`-measure zero.

Here `p_{μ,E}(d_{r,i}) = μ(E ∩ Q_{r,i}) / (r² μ(E))`, where `Q_{r,i}` runs over the dyadic
cubes of side `2^{-r}` and `d_{r,i}` is the center of `Q_{r,i}`.

Formal conventions.
* The cube `Q_{r,m}` is indexed by its integer corner `m ∈ ℤⁿ`:
  `Q_{r,m} = {y | ⌊2^r y_j⌋ = m_j for all j}` (half-open cubes). The map `(r, m) ↦ d_{r,i}`
  and its inverse are computable, so lower semicomputability of `p_{μ,E}` on the dyadic centers
  and on the pairs `(r, m)` are the same notion.
* The paper's formula is undefined at `r = 0`; the weight is set to `0` there. This does not
  change whether the weight is lower semicomputable.
* "Lower semi-computable relative to `A`" is `IsLowerSemicomputableIn A`: the strict rational
  lower cut `{(b, q) | q < p b}` is enumerable relative to `A`.
* `K_r^{A,B}` is precision complexity relative to `oracleJoin A B`.

Proof (the paper's argument, made explicit). The weights sum to at most `∑_{r ≥ 1} 1/r²`,
because the cubes of one precision are Borel and disjoint and Borel sets are Carathéodory
measurable for a metric outer measure. The relativized coding theorem gives
`K^A(Q_{r,m}) ≤ log₂ (r² μ(E) / μ(E ∩ Q_{r,m})) + O(1)`. If `x ∈ Q_{r,m}` is bad at `r`, then
`μ(E ∩ Q_{r,m}) ≤ r² μ(E) 2^{O(log r) − εr} 2^{−K^{A,B}(Q_{r,m})}`; by Kraft the bad points at
precision `r` have outer measure `O(r^{10} 2^{−εr})`, which is summable, and Borel–Cantelli for
outer measures finishes the proof.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter Set
open scoped ENNReal Computability

variable {n : ℕ}

/-- The half-open dyadic cube of side `2^{-r}` with integer corner `m`. -/
def stullCube (n r : ℕ) (m : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ j, ⌊y j * (2 : ℝ) ^ r⌋ = m j}

/-- The integer corner of the cube of precision `r` that contains `y`. -/
noncomputable def stullFloorVec (y : EuclideanSpace ℝ (Fin n)) (r : ℕ) : Fin n → ℤ :=
  fun j => ⌊y j * (2 : ℝ) ^ r⌋

theorem mem_stullCube_floorVec (y : EuclideanSpace ℝ (Fin n)) (r : ℕ) :
    y ∈ stullCube n r (stullFloorVec y r) := fun _ => rfl

/-- Stull's weight `p_{μ,E}`, as an extended real, at precision `r ≥ 1`; zero at `r = 0`. -/
noncomputable def stullCubeMass (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (E : Set (EuclideanSpace ℝ (Fin n))) (b : ℕ × (Fin n → ℤ)) : ℝ≥0∞ :=
  if b.1 = 0 then 0 else μ (E ∩ stullCube n b.1 b.2) / ((b.1 : ℝ≥0∞) ^ 2 * μ E)

/-- Stull's weight `p_{μ,E}(d_{r,i}) = μ(E ∩ Q_{r,i}) / (r² μ(E))`. -/
noncomputable def stullCubeWeight (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (E : Set (EuclideanSpace ℝ (Fin n))) (b : ℕ × (Fin n → ℤ)) : ℝ :=
  (stullCubeMass μ E b).toReal

/-- The corner of `Q_{r,m}` as a rational vector. -/
def stullCornerVec (r : ℕ) (m : Fin n → ℤ) : Fin n → ℚ :=
  fun j => (m j : ℚ) * ((2 : ℚ) ^ r)⁻¹

theorem realDyadicGrid_eq_cornerVec (y : EuclideanSpace ℝ (Fin n)) (r : ℕ) :
    realDyadicGrid y r = stullCornerVec r (stullFloorVec y r) := by
  funext j
  simp [realDyadicGrid, realDyadicFloor, stullCornerVec, stullFloorVec, div_eq_mul_inv]

theorem stullCube_measurableSet (r : ℕ) (m : Fin n → ℤ) :
    MeasurableSet (stullCube n r m) := by
  have h : stullCube n r m = ⋂ j, (fun y : EuclideanSpace ℝ (Fin n) =>
      ⌊y j * (2 : ℝ) ^ r⌋) ⁻¹' {m j} := by
    ext y
    simp [stullCube]
  rw [h]
  refine MeasurableSet.iInter fun j => ?_
  have hc : Measurable (fun y : EuclideanSpace ℝ (Fin n) => y j * (2 : ℝ) ^ r) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).measurable.mul_const _
  exact (hc.floor) (measurableSet_singleton _)

theorem stullCube_disjoint {r : ℕ} {a b : Fin n → ℤ} (hab : a ≠ b) :
    Disjoint (stullCube n r a) (stullCube n r b) := by
  rw [Set.disjoint_left]
  intro y ha hb
  apply hab
  funext j
  rw [← ha j, ← hb j]

/-- The cubes of one precision are Carathéodory measurable for a metric outer measure. -/
theorem stullCube_isCaratheodory {μ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ.IsMetric) (r : ℕ) (m : Fin n → ℤ) : μ.IsCaratheodory (stullCube n r m) := by
  have hm : MeasurableSet[borel (EuclideanSpace ℝ (Fin n))] (stullCube n r m) := by
    rw [← BorelSpace.measurable_eq]
    exact stullCube_measurableSet r m
  exact hμ.borel_le_caratheodory _ hm

theorem stullCube_finset_sum {μ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ.IsMetric) (E : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ)
    (F : Finset (Fin n → ℤ)) :
    ∑ m ∈ F, μ (E ∩ stullCube n r m) = μ (E ∩ ⋃ m ∈ F, stullCube n r m) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, ih]
    have hc := stullCube_isCaratheodory hμ r a (E ∩ ⋃ m ∈ insert a F, stullCube n r m)
    rw [hc]
    congr 1
    · congr 1
      ext y
      simp only [mem_inter_iff, mem_iUnion, Finset.mem_insert, exists_prop]
      constructor
      · rintro ⟨hy, hya⟩
        exact ⟨⟨hy, a, Or.inl rfl, hya⟩, hya⟩
      · rintro ⟨⟨hy, _⟩, hya⟩
        exact ⟨hy, hya⟩
    · congr 1
      ext y
      simp only [mem_inter_iff, mem_iUnion, Finset.mem_insert, exists_prop, Set.mem_sdiff]
      constructor
      · rintro ⟨hy, m, hm, hym⟩
        refine ⟨⟨hy, m, Or.inr hm, hym⟩, fun hya => ?_⟩
        have hne : a ≠ m := fun h => ha (h ▸ hm)
        exact Set.disjoint_left.mp (stullCube_disjoint hne) hya hym
      · rintro ⟨⟨hy, m, hm, hym⟩, hya⟩
        rcases hm with rfl | hm
        · exact absurd hym hya
        · exact ⟨hy, m, hm, hym⟩

theorem stullCube_tsum_le {μ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ.IsMetric) (E : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ) :
    ∑' m, μ (E ∩ stullCube n r m) ≤ μ E := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  rw [stullCube_finset_sum hμ E r F]
  exact measure_mono Set.inter_subset_left

theorem stullCubeMass_le_inv_sq {μ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ.IsMetric) (E : Set (EuclideanSpace ℝ (Fin n))) (hE0 : μ E ≠ 0) (hEt : μ E ≠ ⊤)
    (r : ℕ) :
    ∑' m, stullCubeMass μ E (r, m) ≤ ENNReal.ofReal (1 / (r : ℝ) ^ 2) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [stullCubeMass]
  have hr0 : r ≠ 0 := hr.ne'
  have hD0 : ((r : ℝ≥0∞) ^ 2 * μ E) ≠ 0 := mul_ne_zero (by simp [hr0]) hE0
  have hDt : ((r : ℝ≥0∞) ^ 2 * μ E) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top r)) hEt
  calc ∑' m, stullCubeMass μ E (r, m)
      = ∑' m, μ (E ∩ stullCube n r m) * ((r : ℝ≥0∞) ^ 2 * μ E)⁻¹ := by
        congr 1; funext m; simp [stullCubeMass, hr0, div_eq_mul_inv]
    _ = (∑' m, μ (E ∩ stullCube n r m)) * ((r : ℝ≥0∞) ^ 2 * μ E)⁻¹ := ENNReal.tsum_mul_right
    _ ≤ μ E * ((r : ℝ≥0∞) ^ 2 * μ E)⁻¹ := by gcongr; exact stullCube_tsum_le hμ E r
    _ = ((r : ℝ≥0∞) ^ 2)⁻¹ := by
        rw [ENNReal.mul_inv (Or.inl (by simp [hr0])) (Or.inl
          (ENNReal.pow_ne_top (ENNReal.natCast_ne_top r))), mul_comm, mul_assoc,
          ENNReal.inv_mul_cancel hE0 hEt, mul_one]
    _ = ENNReal.ofReal (1 / (r : ℝ) ^ 2) := by
        have hrpos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
        rw [one_div, ENNReal.ofReal_inv_of_pos hrpos, ENNReal.ofReal_pow (Nat.cast_nonneg r),
          ENNReal.ofReal_natCast]

/-- The weights `p_{μ,E}` have finite total mass. -/
theorem stullCubeMass_tsum_ne_top {μ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ.IsMetric) (E : Set (EuclideanSpace ℝ (Fin n))) (hE0 : μ E ≠ 0) (hEt : μ E ≠ ⊤) :
    ∑' b, stullCubeMass μ E b ≠ ⊤ := by
  have hs : Summable (fun r : ℕ => 1 / (r : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' r : ℕ, 1 / (r : ℝ) ^ 2))
    ENNReal.ofReal_ne_top ?_
  rw [ENNReal.tsum_prod' , ENNReal.ofReal_tsum_of_nonneg (fun r => by positivity) hs]
  exact ENNReal.tsum_le_tsum fun r => stullCubeMass_le_inv_sq hμ E hE0 hEt r

theorem stullCubeWeight_summable {μ : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ.IsMetric) (E : Set (EuclideanSpace ℝ (Fin n))) (hE0 : μ E ≠ 0) (hEt : μ E ≠ ⊤) :
    Summable (stullCubeWeight μ E) :=
  ENNReal.summable_toReal (stullCubeMass_tsum_ne_top hμ E hE0 hEt)

/-! ### Coding the cube corners -/

private theorem computable_intCast_rat : Computable (fun z : ℤ => (z : ℚ)) :=
  computable_of_num_den (N := fun z : ℤ => z) (D := fun _ => 1) Computable.id
    (Computable.const 1) (fun _ => one_pos) (fun z => by simp)

/-- The code of the corner of `Q_{r,m}`. -/
def stullCornerCode (n : ℕ) (b : ℕ × (Fin n → ℤ)) : BitString :=
  rationalEuclideanVectorCode n (stullCornerVec b.1 b.2)

theorem stullCornerCode_computable (n : ℕ) : Computable (stullCornerCode n) := by
  have hcoord : ∀ j : Fin n, Computable (fun b : ℕ × (Fin n → ℤ) =>
      ((b.2 j : ℤ) : ℚ) * ((2 : ℚ) ^ b.1)⁻¹) := by
    intro j
    have hm : Computable (fun b : ℕ × (Fin n → ℤ) => ((b.2 j : ℤ) : ℚ)) :=
      computable_intCast_rat.comp (Computable.fin_app.comp Computable.snd (Computable.const j))
    exact computable₂_ratMul.comp hm (computable_rational_dyadic_unit.comp Computable.fst)
  have hv := computable_rational_coordinates
    (fun b : ℕ × (Fin n → ℤ) => stullCornerVec b.1 b.2) hcoord
  exact (rationalEuclideanVectorCode_computable n).comp hv

/-- Decode a pair `(r, m)` from its binary index and output the corner code. -/
def stullCornerOfCode (n : ℕ) (s : BitString) : BitString :=
  ((@Encodable.decode (ℕ × (Fin n → ℤ)) Primcodable.toEncodable (decodeBits s)).map
    (stullCornerCode n)).getD []

theorem stullCornerOfCode_computable (n : ℕ) : Computable (stullCornerOfCode n) := by
  have hdec : Computable (fun s : BitString =>
      (@Encodable.decode (ℕ × (Fin n → ℤ)) Primcodable.toEncodable (decodeBits s))) :=
    Computable.decode.comp decodeBits_computable
  have hmap : Computable (fun s : BitString =>
      ((@Encodable.decode (ℕ × (Fin n → ℤ)) Primcodable.toEncodable (decodeBits s)).map
        (stullCornerCode n))) :=
    Computable.option_map hdec ((stullCornerCode_computable n).comp Computable.snd).to₂
  exact Computable.option_getD hmap (Computable.const [])

theorem stullCornerOfCode_natBits (b : ℕ × (Fin n → ℤ)) :
    stullCornerOfCode n (natBits (@Encodable.encode _ Primcodable.toEncodable b)) =
      stullCornerCode n b := by
  simp only [stullCornerOfCode, natBits, decodeBits_natBits]
  rw [@Encodable.encodek _ Primcodable.toEncodable b]
  rfl

private theorem oracleComplexity_word_map (A : Set ℕ) (f : BitString → BitString)
    (hf : Computable f) :
    ∃ c : ℕ, ∀ w : BitString, oracleComplexity A (f w) ≤ oracleComplexity A w + c := by
  let F : List BitString →. BitString := fun xs => Part.some (f xs.headI)
  have hF : PartrecIn {charOracle A} F := by
    have h : Computable (fun xs : List BitString => f xs.headI) :=
      hf.comp Primrec.list_headI.to_comp
    exact h.computableIn.partrecIn
  obtain ⟨c, hc⟩ := oracle_tuple_bounds_composition A 1 F hF
  refine ⟨c, fun w => ?_⟩
  have h := hc [w] (f w) (by simp) (by simp [F])
  simpa using h

theorem stullCornerCode_injective (r : ℕ) :
    Function.Injective (fun m : Fin n → ℤ => stullCornerCode n (r, m)) := by
  intro a b h
  have h' := congrArg (rationalEuclideanVectorDecode n) h
  simp only [stullCornerCode, rationalEuclideanVectorDecode_code] at h'
  funext j
  have hj := congrFun h' j
  simp only [stullCornerVec] at hj
  have hpow : ((2 : ℚ) ^ r)⁻¹ ≠ 0 := by positivity
  exact_mod_cast mul_right_cancel₀ hpow hj

/-! ### The main estimate -/

private theorem summable_poly_geometric (K : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun r : ℕ => K * ((r : ℝ) + 2) ^ 10 * q ^ r) := by
  have hbase : Summable (fun r : ℕ => (r : ℝ) ^ 10 * q ^ r) :=
    summable_pow_mul_geometric_of_norm_lt_one 10 (by rwa [Real.norm_of_nonneg hq0])
  have hshift : Summable (fun r : ℕ => ((r + 2 : ℕ) : ℝ) ^ 10 * q ^ (r + 2)) :=
    (summable_nat_add_iff 2).mpr hbase
  rcases eq_or_lt_of_le hq0 with hq | hq
  · subst hq
    refine (summable_of_ne_finset_zero (s := {0}) fun r hr => ?_)
    have : r ≠ 0 := by simpa using hr
    simp [zero_pow this]
  have h := hshift.mul_left (K * (q ^ 2)⁻¹)
  refine h.congr fun r => ?_
  push_cast
  rw [pow_add]
  field_simp

/-- **Stull, Lemma 12.** Let `μ` be a metric outer measure on `ℝⁿ` and `E ⊆ ℝⁿ` with
`0 < μ(E) < ∞`, and let `A` be an oracle relative to which `p_{μ,E}` is lower
semicomputable. Then for every oracle `B` and every `ε > 0` the set of `x ∈ E` with
`K_r^{A,B}(x) < K_r^A(x) − εr` for infinitely many `r` has `μ`-measure zero. -/
theorem stull_lemma12 (μ : OuterMeasure (EuclideanSpace ℝ (Fin n))) (hμ : μ.IsMetric)
    (E : Set (EuclideanSpace ℝ (Fin n))) (hpos : 0 < μ E) (hfin : μ E < ⊤)
    (A : Set ℕ) (hA : IsLowerSemicomputableIn A (stullCubeWeight μ E))
    (B : Set ℕ) (ε : ℝ) (hε : 0 < ε) :
    μ {x | x ∈ E ∧ ∃ᶠ r : ℕ in atTop,
      (precisionComplexityNat (euclideanPresentation n) (oracleJoin A B) x
          (dyadicRadius r) : ℝ) <
        (precisionComplexityNat (euclideanPresentation n) A x (dyadicRadius r) : ℝ) -
          ε * r} = 0 := by
  classical
  set P := euclideanPresentation n
  set J := oracleJoin A B
  have hE0 : μ E ≠ 0 := hpos.ne'
  have hEt : μ E ≠ ⊤ := hfin.ne
  have hEr : 0 < (μ E).toReal := ENNReal.toReal_pos hE0 hEt
  obtain ⟨c₀, hc₀⟩ := oracle_coding_of_lsc A (stullCubeWeight μ E)
    (fun _ => ENNReal.toReal_nonneg) hA (stullCubeWeight_summable hμ E hE0 hEt)
  obtain ⟨c₁, hc₁⟩ := oracleComplexity_word_map A (stullCornerOfCode n)
    (stullCornerOfCode_computable n)
  obtain ⟨cA, hgA⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv A n
  obtain ⟨cJ, hgJ⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv J n
  set C : ℝ := cA + cJ + c₀ + c₁ with hC
  let L : ℕ → ℝ := fun r => Real.logb 2 ((r : ℝ) + 2)
  let T : ℕ → ℝ≥0∞ := fun r =>
    ENNReal.ofReal ((r : ℝ) ^ 2 * (μ E).toReal * (2 : ℝ) ^ (8 * L r + C - ε * r))
  let bad : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun r => {x | x ∈ E ∧ 1 ≤ r ∧
      (precisionComplexityNat P J x (dyadicRadius r) : ℝ) <
        (precisionComplexityNat P A x (dyadicRadius r) : ℝ) - ε * r}
  -- the mass estimate for one cube containing a bad point
  have key : ∀ (r : ℕ) (m : Fin n → ℤ), (∃ x ∈ stullCube n r m, x ∈ bad r) →
      μ (E ∩ stullCube n r m) ≤
        T r * (2 : ℝ≥0∞)⁻¹ ^ oracleComplexity J (stullCornerCode n (r, m)) := by
    rintro r m ⟨x, hxQ, hxE, hr1, hbad⟩
    have hm : stullFloorVec x r = m := funext hxQ
    have hgrid : realDyadicGrid x r = stullCornerVec r m := by
      rw [realDyadicGrid_eq_cornerVec, hm]
    set w := stullCornerCode n (r, m) with hw
    have hgridw : rationalEuclideanVectorCode n (realDyadicGrid x r) = w := by
      rw [hgrid]; rfl
    have hr0 : r ≠ 0 := by omega
    have hrR : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr0
    have hQt : μ (E ∩ stullCube n r m) ≠ ⊤ :=
      ne_top_of_le_ne_top hEt (measure_mono Set.inter_subset_left)
    set a : ℝ := (μ (E ∩ stullCube n r m)).toReal with ha
    set D : ℝ := (r : ℝ) ^ 2 * (μ E).toReal with hD
    have hDpos : 0 < D := by positivity
    have hweight : stullCubeWeight μ E (r, m) = a / D := by
      simp only [stullCubeWeight, stullCubeMass, hr0, ite_false]
      rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast]
    have hμQ : μ (E ∩ stullCube n r m) = ENNReal.ofReal a := (ENNReal.ofReal_toReal hQt).symm
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ a) with ha0 | hapos
    · have ha0' : a = 0 := ha0.symm
      rw [hμQ, ha0', ENNReal.ofReal_zero]
      exact bot_le
    have hwpos : 0 < stullCubeWeight μ E (r, m) := by rw [hweight]; positivity
    have h0 := hc₀ (r, m) hwpos
    have h1 := hc₁ (natBits (@Encodable.encode _ Primcodable.toEncodable (r, m)))
    rw [stullCornerOfCode_natBits] at h1
    have h1R : (oracleComplexity A w : ℝ) ≤
        (oracleComplexity A (natBits (@Encodable.encode _ Primcodable.toEncodable (r, m))) : ℝ) +
          c₁ := by
      exact_mod_cast h1
    have hA1 := (hgA x r).1
    have hJ2 := (hgJ x r).2
    rw [hgridw] at hA1 hJ2
    -- t < log₂ (D / a)
    have ht : (oracleComplexity J w : ℝ) + ε * r - 8 * L r - C <
        Real.logb 2 (stullCubeWeight μ E (r, m))⁻¹ := by
      simp only [L, hC]
      linarith
    rw [hweight] at ht
    have hlt : a / D < (2 : ℝ) ^ (-((oracleComplexity J w : ℝ) + ε * r - 8 * L r - C)) := by
      have h2 := (Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mp ht
      rw [Real.rpow_neg (by norm_num)]
      exact (lt_inv_comm₀ (by positivity) (by positivity)).mp (by simpa using h2)
    have hsplit : (2 : ℝ) ^ (-((oracleComplexity J w : ℝ) + ε * r - 8 * L r - C)) =
        (2 : ℝ) ^ (8 * L r + C - ε * r) * (1 / 2 : ℝ) ^ oracleComplexity J w := by
      rw [show -((oracleComplexity J w : ℝ) + ε * r - 8 * L r - C) =
          (8 * L r + C - ε * r) + (-(oracleComplexity J w : ℝ)) by ring,
        Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast,
        one_div, inv_pow]
    have haD : a ≤ D * ((2 : ℝ) ^ (8 * L r + C - ε * r) * (1 / 2 : ℝ) ^ oracleComplexity J w) := by
      rw [← hsplit]
      have := (div_lt_iff₀ hDpos).mp hlt
      linarith
    rw [hμQ]
    calc ENNReal.ofReal a
        ≤ ENNReal.ofReal (D * (2 : ℝ) ^ (8 * L r + C - ε * r) *
            (1 / 2 : ℝ) ^ oracleComplexity J w) := by
          apply ENNReal.ofReal_le_ofReal; rw [mul_assoc]; exact haD
      _ = T r * (2 : ℝ≥0∞)⁻¹ ^ oracleComplexity J w := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
          simp [T, hD, one_div, ENNReal.ofReal_inv_of_pos]
  -- the bad set at each precision
  have mass : ∀ r, μ (bad r) ≤ T r := by
    intro r
    let cells : (Fin n → ℤ) → Set (EuclideanSpace ℝ (Fin n)) := fun m =>
      if ∃ x ∈ stullCube n r m, x ∈ bad r then E ∩ stullCube n r m else ∅
    have hcover : bad r ⊆ ⋃ m, cells m := by
      intro x hx
      refine mem_iUnion.mpr ⟨stullFloorVec x r, ?_⟩
      have hex : ∃ y ∈ stullCube n r (stullFloorVec x r), y ∈ bad r :=
        ⟨x, mem_stullCube_floorVec x r, hx⟩
      simp only [cells, hex, ite_true]
      exact ⟨hx.1, mem_stullCube_floorVec x r⟩
    have hcell : ∀ m, μ (cells m) ≤
        T r * (2 : ℝ≥0∞)⁻¹ ^ oracleComplexity J (stullCornerCode n (r, m)) := by
      intro m
      by_cases h : ∃ x ∈ stullCube n r m, x ∈ bad r
      · simp only [cells, h, ite_true]; exact key r m h
      · simp only [cells, h, ite_false, measure_empty]; exact bot_le
    calc μ (bad r) ≤ μ (⋃ m, cells m) := measure_mono hcover
      _ ≤ ∑' m, μ (cells m) := measure_iUnion_le _
      _ ≤ ∑' m, T r * (2 : ℝ≥0∞)⁻¹ ^ oracleComplexity J (stullCornerCode n (r, m)) :=
          ENNReal.tsum_le_tsum hcell
      _ = T r * ∑' m, (2 : ℝ≥0∞)⁻¹ ^ oracleComplexity J (stullCornerCode n (r, m)) :=
          ENNReal.tsum_mul_left
      _ ≤ T r * ∑' w : BitString, (2 : ℝ≥0∞)⁻¹ ^ oracleComplexity J w := by
          gcongr
          exact ENNReal.tsum_comp_le_tsum_of_injective (stullCornerCode_injective r)
            (fun w => (2 : ℝ≥0∞)⁻¹ ^ oracleComplexity J w)
      _ ≤ T r * 1 := by gcongr; exact pinnedWordKraft J
      _ = T r := mul_one _
  -- the masses are summable
  have hT : ∑' r, T r ≠ ⊤ := by
    let q : ℝ := (2 : ℝ) ^ (-ε)
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    let K : ℝ := (μ E).toReal * (2 : ℝ) ^ C
    have hs := summable_poly_geometric K hq0 hq1
    have hbound : ∀ r : ℕ, (r : ℝ) ^ 2 * (μ E).toReal * (2 : ℝ) ^ (8 * L r + C - ε * r) ≤
        K * ((r : ℝ) + 2) ^ 10 * q ^ r := by
      intro r
      have hr2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
      have h8 : (2 : ℝ) ^ (8 * L r) = ((r : ℝ) + 2) ^ 8 := by
        rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hr2]
        exact_mod_cast Real.rpow_natCast ((r : ℝ) + 2) 8
      have hq : (2 : ℝ) ^ (-(ε * r)) = q ^ r := by
        rw [show -(ε * r) = (-ε) * (r : ℝ) by ring, Real.rpow_mul (by norm_num),
          Real.rpow_natCast]
      have hsplit : (2 : ℝ) ^ (8 * L r + C - ε * r) =
          (2 : ℝ) ^ (8 * L r) * (2 : ℝ) ^ C * (2 : ℝ) ^ (-(ε * r)) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        ring_nf
      rw [hsplit, h8, hq]
      have hsq : (r : ℝ) ^ 2 ≤ ((r : ℝ) + 2) ^ 2 := by gcongr; linarith
      have hK : 0 ≤ (μ E).toReal * (2 : ℝ) ^ C := by positivity
      calc (r : ℝ) ^ 2 * (μ E).toReal * (((r : ℝ) + 2) ^ 8 * (2 : ℝ) ^ C * q ^ r)
          = (r : ℝ) ^ 2 * (((μ E).toReal * (2 : ℝ) ^ C) * ((r : ℝ) + 2) ^ 8 * q ^ r) := by ring
        _ ≤ ((r : ℝ) + 2) ^ 2 * (((μ E).toReal * (2 : ℝ) ^ C) * ((r : ℝ) + 2) ^ 8 * q ^ r) := by
          gcongr
        _ = K * ((r : ℝ) + 2) ^ 10 * q ^ r := by ring
    refine ne_top_of_le_ne_top
      (b := ENNReal.ofReal (∑' r : ℕ, K * ((r : ℝ) + 2) ^ 10 * q ^ r)) ENNReal.ofReal_ne_top ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun r => by positivity) hs]
    exact ENNReal.tsum_le_tsum fun r => ENNReal.ofReal_le_ofReal (hbound r)
  have hsum : ∑' r, μ (bad r) ≠ ⊤ :=
    ne_top_of_le_ne_top hT (ENNReal.tsum_le_tsum mass)
  have hlim := measure_limsup_atTop_eq_zero hsum
  refine measure_mono_null (fun x hx => ?_) hlim
  rw [mem_limsup_iff_frequently_mem]
  obtain ⟨hxE, hfreq⟩ := hx
  refine (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun r hr => ?_
  exact ⟨hxE, hr.2, hr.1⟩

end Kolmogorov.PointToSet
