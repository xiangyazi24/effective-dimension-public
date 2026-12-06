/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.SetComplexity
import EffectiveDimension.OuterMeasure.RationalAtomic
import KolmogorovMathlib.Solomonoff.Domination.KPNatUpper
import KolmogorovMathlib.Foundation.PrimrecExtras

/-! # Computable approximations of the prefix-complexity outer measure -/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology

/-- The prefix-complexity outer measure is strongly finite in the shared
rational atomic interface. -/
theorem prefixComplexityOuterMeasure_stronglyFinite (n : ℕ) (U : Map)
    (hU : IsPrefixDecompressor U) :
    StronglyFiniteOuterMeasure (prefixComplexityOuterMeasure (n := n) U) :=
  ⟨prefixComplexityOuterMeasure_rational_support U,
    (tsum_prefixComplexityOuterMeasure_singleton_le_one U hU).trans_lt ENNReal.one_lt_top⟩

/-- Arbitrarily little mass remains outside a finite set of rational points. -/
theorem prefixComplexityOuterMeasure_finiteRationalSupport (n : ℕ) (U : Map)
    (hU : IsPrefixDecompressor U) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ F : Finset (Fin n → ℚ), prefixComplexityOuterMeasure (n := n) U
      (rationalEuclideanPoint '' (F : Set (Fin n → ℚ)))ᶜ < ε := by
  classical
  let μ := prefixComplexityOuterMeasure (n := n) U
  let f (q : Fin n → ℚ) := μ {rationalEuclideanPoint q}
  have hμ := prefixComplexityOuterMeasure_stronglyFinite n U hU
  have ht := ENNReal.tendsto_tsum_compl_atTop_zero hμ.2.ne
  obtain ⟨F, hF⟩ := (ht.eventually_lt_const hε).exists
  refine ⟨F, ?_⟩
  have hI : {q : Fin n → ℚ | rationalEuclideanPoint q ∈
      (rationalEuclideanPoint '' (F : Set (Fin n → ℚ)))ᶜ} = (F : Set (Fin n → ℚ))ᶜ := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image]
    constructor
    · intro h hq
      exact h ⟨q, hq, rfl⟩
    · rintro h ⟨p, hp, hpq⟩
      apply h
      have e : p = q := by
        funext i
        have hi : (p i : ℝ) = (q i : ℝ) :=
          congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) hpq
        exact_mod_cast hi
      simpa only [e] using hp
  apply lt_of_le_of_lt (stronglyFiniteOuterMeasure_le_tsum_singletons μ hμ _) ?_
  let S := {q : Fin n → ℚ | rationalEuclideanPoint q ∈
    (rationalEuclideanPoint '' (F : Set (Fin n → ℚ)))ᶜ}
  have he : (∑' q : Fin n → ℚ, @ite ℝ≥0∞
      (rationalEuclideanPoint q ∈ (rationalEuclideanPoint '' (F : Set (Fin n → ℚ)))ᶜ)
      (Classical.propDecidable _) (f q) 0) =
      ∑' q : S, f q.1 := by
    rw [tsum_subtype S f]
    apply tsum_congr
    intro q
    by_cases hq : q ∈ S
    · have h : rationalEuclideanPoint q ∈
          (rationalEuclideanPoint '' (F : Set (Fin n → ℚ)))ᶜ := hq
      simp only [ite_eq_left h, Set.indicator_of_mem hq]
    · have h : rationalEuclideanPoint q ∉
          (rationalEuclideanPoint '' (F : Set (Fin n → ℚ)))ᶜ := hq
      simp only [ite_eq_right h, Set.indicator_of_notMem hq]
  apply he.le.trans_lt
  rw [show S = (F : Set (Fin n → ℚ))ᶜ from hI]
  exact hF

private theorem listMaximum_foldl {α : Type*} (v : α → ℚ) (l : List α) (b c : ℚ) :
    l.foldl (fun b a => max b (v a)) (max b c) =
      max b (l.foldl (fun b a => max b (v a)) c) := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [max_assoc b c (v a), ih]

private theorem listMaximum_cons {α : Type*} (v : α → ℚ) (l : List α) (a : α) :
    (a :: l).foldl (fun b a => max b (v a)) 0 =
      max (v a) (l.foldl (fun b a => max b (v a)) 0) := by
  rw [List.foldl_cons, max_comm (0 : ℚ), listMaximum_foldl]

private theorem listMaximum_nonneg {α : Type*} (v : α → ℚ) (l : List α) :
    0 ≤ l.foldl (fun b a => max b (v a)) 0 := by
  induction l with
  | nil => simp
  | cons a l ih => exact listMaximum_cons v l a ▸ ih.trans (le_max_right _ _)

private theorem listMaximum_mono {α : Type*} {v w : α → ℚ} (h : ∀ a, v a ≤ w a)
    (l : List α) : l.foldl (fun b a => max b (v a)) 0 ≤ l.foldl (fun b a => max b (w a)) 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [listMaximum_cons, listMaximum_cons]; exact max_le_max (h a) ih

private theorem listMaximum_congr {α : Type*} {v w : α → ℚ}
    (l : List α) (h : ∀ a ∈ l, v a = w a) :
    l.foldl (fun b a => max b (v a)) 0 = l.foldl (fun b a => max b (w a)) 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [listMaximum_cons, listMaximum_cons, h a (List.mem_cons_self)]
    rw [ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

private theorem prefixComplexity_nat_ne_top (U : Map) (hU : IsOptimalPrefixConditional U)
    (w : BitString) : KPPlain U w ≠ ⊤ := by
  obtain ⟨c, hc⟩ := KPPlain_le_two_mul_length U hU
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hc w)

private theorem finiteStage_inv_two_pow_computable :
    Computable (fun k : ℕ => ((2 : ℚ)⁻¹) ^ k) := by
  refine computable_of_num_den (N := fun _ : ℕ => (1 : ℤ)) (D := fun k : ℕ => 2 ^ k)
    (Computable.const 1) Computable.pow2 (fun k => pow_pos (by norm_num : (0 : ℕ) < 2) k)
    (fun k => ?_)
  push_cast
  rw [inv_pow, one_div]

private theorem dyadicRat_to_weight (k : ℕ) :
    ENNReal.ofReal ((((2 : ℚ)⁻¹)^k : ℚ) : ℝ) = complexityWeight (k : ENat) := by
  rw [Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, complexityWeight_coe]

private theorem prefixComplexity_list_eval {n : ℕ} (U : Map)
    (hU : IsOptimalPrefixConditional U) (l : List (Fin n → ℚ)) :
    ENNReal.ofReal ((l.foldl (fun b q => max b
      (((2 : ℚ)⁻¹)^((KPPlain U (rationalEuclideanVectorCode n q)).toNat))) 0 : ℚ) : ℝ) =
        prefixComplexityOuterMeasure (n := n) U (rationalEuclideanPoint '' {q | q ∈ l}) := by
  let v (q : Fin n → ℚ) : ℚ := ((2 : ℚ)⁻¹)^((KPPlain U (rationalEuclideanVectorCode n q)).toNat)
  have hw (q : Fin n → ℚ) : ENNReal.ofReal (v q : ℝ) =
      complexityWeight (KPPlain U (rationalEuclideanVectorCode n q)) := by
    dsimp only [v]
    rw [dyadicRat_to_weight, ENat.natCast_toNat (prefixComplexity_nat_ne_top U hU _)]
  change ENNReal.ofReal ((l.foldl (fun b q => max b (v q)) 0 : ℚ) : ℝ) = _
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [listMaximum_cons, Rat.cast_max, ENNReal.ofReal_max, ih, hw]
    have hset : rationalEuclideanPoint '' {q : Fin n → ℚ | q ∈ a :: l} =
        {rationalEuclideanPoint a} ∪ rationalEuclideanPoint '' {q | q ∈ l} := by
      have h : {q : Fin n → ℚ | q ∈ a :: l} = {a} ∪ {q | q ∈ l} := by
        ext q
        exact List.mem_cons
      rw [h, Set.image_union, Set.image_singleton]
    rw [hset]
    apply le_antisymm
    · apply max_le
      · apply prefixWeight_le_rationalSetWeight
        exact Or.inl (Set.mem_singleton _)
      · exact MeasureTheory.measure_mono Set.subset_union_right
    · apply iSup_le
      intro q
      apply iSup_le
      intro hq
      rcases hq with hq | hq
      · have H := prefixWeight_le_rationalSetWeight U hq
        change _ ≤ prefixComplexityOuterMeasure (n := n) U {rationalEuclideanPoint a} at H
        exact H.trans ((prefixComplexityOuterMeasure_singleton U a).le.trans (le_max_left _ _))
      · exact (prefixWeight_le_rationalSetWeight U hq).trans (le_max_right _ _)

/-- For a list presenting a finite set of rational points there is a single
computable rational approximator, nonnegative and increasing with the stage,
that eventually equals the prefix-complexity outer measure of that set. -/
theorem prefixComplexityOuterMeasure_finiteApproximation (n : ℕ) (U : Map)
    (hU : IsOptimalPrefixConditional U) :
    ∃ a : ℕ → List (Fin n → ℚ) → ℚ, Computable₂ a ∧
      (∀ s l, 0 ≤ a s l) ∧ (∀ s l, a s l ≤ a (s+1) l) ∧
      ∀ l, ∃ N : ℕ, ∀ s, N ≤ s →
        ENNReal.ofReal (a s l : ℝ) =
          prefixComplexityOuterMeasure (n := n) U (rationalEuclideanPoint '' {q | q ∈ l}) := by
  obtain ⟨g, hg, hmono, hlim⟩ := isUpperSemicomputableNat_KPNat_toNat U hU
  let e (q : Fin n → ℚ) := bitStringToNat (rationalEuclideanVectorCode n q)
  let w (s : ℕ) (q : Fin n → ℚ) := ((2 : ℚ)⁻¹)^(g s (e q))
  let a (s : ℕ) (l : List (Fin n → ℚ)) := l.foldl (fun b q => max b (w s q)) 0
  have he : Computable e :=
    computable_bitStringToNat.comp (rationalEuclideanVectorCode_computable n)
  have hw : Computable₂ w := (finiteStage_inv_two_pow_computable.comp
    (hg.comp Computable.fst (he.comp Computable.snd))).to₂
  have hstep : Computable₂ (fun (p : ℕ × List (Fin n → ℚ)) (u : ℚ × (Fin n → ℚ)) =>
      max u.1 (w p.1 u.2)) :=
    (ComputableReals.primrec_ratMax.to_comp.comp
      (Computable.fst.comp Computable.snd)
      (hw.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.snd))).to₂
  refine ⟨a, (Computable.list_foldl Computable.snd (Computable.const 0) hstep).to₂,
    fun s l => listMaximum_nonneg (w s) l, ?_, ?_⟩
  · intro s l
    apply listMaximum_mono _ l
    intro q
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hmono s (e q))
  · intro l
    have hall : ∃ N : ℕ, ∀ s, N ≤ s → ∀ q ∈ l,
        w s q = ((2 : ℚ)⁻¹)^((KPPlain U (rationalEuclideanVectorCode n q)).toNat) := by
      induction l with
      | nil => exact ⟨0, by simp⟩
      | cons q l ih =>
        obtain ⟨N, hN⟩ := ih
        obtain ⟨M, hM⟩ := hlim (e q)
        refine ⟨max N M, fun s hs z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · dsimp only [w]
          rw [hM s ((le_max_right _ _).trans hs)]
          simp only [KPNat, e, natToBitString_bitStringToNat]
        · exact hN s ((le_max_left _ _).trans hs) z hz
    obtain ⟨N, hN⟩ := hall
    refine ⟨N, fun s hs => ?_⟩
    have hh : a s l = l.foldl (fun b q => max b
        (((2 : ℚ)⁻¹)^((KPPlain U (rationalEuclideanVectorCode n q)).toNat))) 0 := by
      exact listMaximum_congr l (hN s hs)
    rw [hh]
    exact prefixComplexity_list_eval U hU l

/-- In the finite rational-set presentation, the computable approximations
increase from below and converge, represented by exact agreement on a tail. -/
theorem prefixComplexityOuterMeasure_lowerSemicomputable_onFiniteLists (n : ℕ) (U : Map)
    (hU : IsOptimalPrefixConditional U) :
    ∃ a : ℕ → List (Fin n → ℚ) → ℚ, Computable₂ a ∧
      (∀ s l, 0 ≤ a s l) ∧
      (∀ (l : List (Fin n → ℚ)), Monotone (fun s => a s l)) ∧
      (∀ s l, ENNReal.ofReal (a s l : ℝ) ≤
        prefixComplexityOuterMeasure (n := n) U (rationalEuclideanPoint '' {q | q ∈ l})) ∧
      ∀ l, Tendsto (fun s => ENNReal.ofReal (a s l : ℝ)) atTop
        (𝓝 (prefixComplexityOuterMeasure (n := n) U (rationalEuclideanPoint '' {q | q ∈ l}))) := by
  obtain ⟨a, ha, h0, hs, he⟩ := prefixComplexityOuterMeasure_finiteApproximation n U hU
  have hm (l : List (Fin n → ℚ)) : Monotone (fun s => a s l) :=
    monotone_nat_of_le_succ (fun s => hs s l)
  refine ⟨a, ha, h0, hm, ?_, ?_⟩
  · intro s l
    obtain ⟨N, hN⟩ := he l
    rw [← hN (max s N) (le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hm l (le_max_left s N))
  · intro l
    obtain ⟨N, hN⟩ := he l
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun s hs' => (hN s hs').symm)

end Kolmogorov.PointToSet
