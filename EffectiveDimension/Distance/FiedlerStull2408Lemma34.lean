/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedLemma31Grid
import EffectiveDimension.Distance.PinnedLemma31Elementary
import EffectiveDimension.Distance.FiedlerStull2408Yellow
import EffectiveDimension.Distance.FiedlerStull2408TealChords
import EffectiveDimension.Projections.FiedlerStull2408Theorem11
import EffectiveDimension.Projections.StullPinnedLemma4

/-!
# Fiedler–Stull (2408.00889), Lemma 34

(C1)–(C3) imply (C4): `K^A_{t,r}(e | y) ≥ σ t - O(log r)` for all large `r` and `t ≤ r`, where
`e = (y - x)/|y - x|`.

The proof is the paper's chain
`K_{t,r}(x | y) ≤ K_{t,r}(e | y) + K_t(x | p_{e⊥} x, e⊥) + O(log r)` (the condition `(y, e)` computes the
projection condition: `pinnedLemma31_grid_cover_mixed`), the projection bound
`K_t(x | p_{e⊥} x, e⊥) ≤ K_t(x) - σ t + O(1) + ε t` (Theorem 11 with a one-interval partition), and
`K_{t,r}(x | y) ≥ K_t(x) - O(log r)` (symmetry of information and (C3)).

The paper asserts the projection bound with an `O(log t)` error from (C2) at the same `σ`; the available
projection theorem (Theorem 11) only gives an `ε t` error. The lemma is therefore stated with (C2) and
`dim^A x > σ'` at some `σ' > σ`, which absorbs `ε t`; this is how it is used (Lemma 33 provides any `σ' < s`).
-/

namespace Kolmogorov.PointToSet

open scoped RealInnerProductSpace Computability

noncomputable section

private theorem logb_two_le_logb_two {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.logb 2 a ≤ Real.logb 2 b :=
  Real.logb_le_logb_of_le (by norm_num) ha hab

private theorem one_le_logb_two_add (u : ℕ) : 1 ≤ Real.logb 2 ((u : ℝ) + 2) := by
  have h2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  rw [← h2]
  exact logb_two_le_logb_two (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) u; linarith)

/-- Mixed-precision coarse-grid upper bound: for an output precision `t` at most the condition
precision `s`, conditional precision complexity is at most the conditional prefix complexity of the
grid codes plus logarithmic overhead. Lutz–Lutz (2018), Theorem 3. -/
theorem conditionalPrecisionComplexityNat_le_gridCode_mixed
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (A : Set ℕ) :
    ∃ c : ℝ, ∀ (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (t s : ℕ), t ≤ s →
      (conditionalPrecisionComplexityNat m n hm hn A x y t s : ℝ) ≤
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode m (realDyadicGrid x t))
          (rationalEuclideanVectorCode n (realDyadicGrid y s)) : ℝ) +
          8 * Real.logb 2 ((s : ℝ) + 2) + c := by
  classical
  obtain ⟨cRef, hRef⟩ := oracle_advice_cost_conditional A
    (rationalConditionalRefinementCode m)
    (rationalConditionalRefinementCode_computable m)
    (refinementAdviceBound m)
  obtain ⟨cNear, hNear⟩ := oracle_condition_advice_cost A
    (rationalConditionalNearbyCode n)
    (rationalConditionalNearbyCode_computable n)
    (nearbyAdviceBound n)
  refine ⟨|cRef| + |cNear| + 1, ?_⟩
  intro x y t s hts
  let U := rationalEuclideanVectorCode m (realDyadicGrid x t)
  let V := rationalEuclideanVectorCode n (realDyadicGrid y s)
  let L : ℝ := 8 * Real.logb 2 ((s : ℝ) + 2) + |cRef| + |cNear|
  have hlog : 0 ≤ Real.logb 2 ((s : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have := Nat.cast_nonneg (α := ℝ) s; linarith)
  have hlogt : Real.logb 2 ((t : ℝ) + 2) ≤ Real.logb 2 ((s : ℝ) + 2) :=
    logb_two_le_logb_two (by positivity) (by have : (t : ℝ) ≤ s := (by exact_mod_cast hts); linarith)
  have hL : 0 ≤ L := by
    dsimp [L]
    linarith [abs_nonneg cRef, abs_nonneg cNear]
  have hall (j : ℕ)
      (hj : dist ((euclideanPresentation n).ι j) y < dyadicRadius s) :
      ∃ i : ℕ,
        dist ((euclideanPresentation m).ι i) x < dyadicRadius t ∧
          oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i)
            (euclideanCanonicalIndex n j) ≤
            oraclePrefixComplexityNat A U V + ⌈L⌉₊ := by
    let q : Fin n → ℚ :=
      (@Encodable.decode (Fin n → ℚ)
        (@Primcodable.toEncodable _ _) j).getD 0
    have hq : rationalEuclideanPoint q ∈
        Metric.ball y (dyadicRadius s) := by
      apply Metric.mem_ball.mpr
      simpa only [q, euclideanPresentation_center_rationalVector] using hj
    obtain ⟨aNear, haNear, hbNear⟩ :=
      rationalConditionalNearbyCode_exists y q s hq
    obtain ⟨aRef, haRef, hbRef⟩ :=
      rationalConditionalRefinementCode_exists x t
    let i : ℕ := decodeBits
      (rationalEuclideanVectorCode m
        (realDyadicGrid x (t + dyadicGridShift m)))
    have hi :
        dist ((euclideanPresentation m).ι i) x < dyadicRadius t := by
      simpa only [i, euclideanPresentation_rationalVectorCode_center] using
        (Metric.mem_ball.mp (realDyadicGrid_mem_ball x t))
    refine ⟨i, hi, ?_⟩
    have hcodei :
        natBits (euclideanCanonicalIndex m i) =
          rationalEuclideanVectorCode m
            (realDyadicGrid x (t + dyadicGridShift m)) := by
      dsimp only [i]
      rw [euclideanCanonicalIndex_rationalVectorCode]
      simp [rationalEuclideanVectorCode, natBits, decodeBits_natBits]
    have hcodej :
        natBits (euclideanCanonicalIndex n j) =
          rationalEuclideanVectorCode n q := rfl
    have hcost :
        oracleConditionalIndexComplexity A
            (euclideanCanonicalIndex m i)
            (euclideanCanonicalIndex n j) =
          oraclePrefixComplexityNat A
            (rationalEuclideanVectorCode m
              (realDyadicGrid x (t + dyadicGridShift m)))
            (rationalEuclideanVectorCode n q) := by
      simp only [oracleConditionalIndexComplexity, hcodei, hcodej]
    have href := hRef U (rationalEuclideanVectorCode n q) t aRef haRef
    rw [hbRef] at href
    have hnear := hNear U (rationalEuclideanVectorCode n q) s aNear haNear
    rw [hbNear] at hnear
    have hreal :
        (oraclePrefixComplexityNat A
          (rationalEuclideanVectorCode m
            (realDyadicGrid x (t + dyadicGridShift m)))
          (rationalEuclideanVectorCode n q) : ℝ) ≤
          (oraclePrefixComplexityNat A U V : ℝ) + L := by
      dsimp only [L]
      linarith [le_abs_self cRef, le_abs_self cNear]
    have hcast :
        (oracleConditionalIndexComplexity A
          (euclideanCanonicalIndex m i)
          (euclideanCanonicalIndex n j) : ℝ) ≤
          (oraclePrefixComplexityNat A U V : ℝ) + (⌈L⌉₊ : ℝ) := by
      rw [hcost]
      linarith [hreal, Nat.le_ceil L]
    exact_mod_cast hcast
  have hupper :=
    conditionalPrecisionComplexityNat_le_of_approximants
      m n hm hn A x y t s (oraclePrefixComplexityNat A U V + ⌈L⌉₊) hall
  have hupperR :
      (conditionalPrecisionComplexityNat m n hm hn A x y t s : ℝ) ≤
        (oraclePrefixComplexityNat A U V : ℝ) + (⌈L⌉₊ : ℝ) := by
    exact_mod_cast hupper
  have hceil : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one hL
  dsimp only [L] at hceil
  linarith

/-- **Fiedler–Stull (2408.00889), Lemma 34**, with the slack described in the module docstring:
if `dim^A x > σ'`, `Dim^A x ≤ D`, (C2) holds at `σ'` and (C3) holds, then (C4) holds at every
`σ < σ'`. -/
theorem fiedlerStull2408_lemma34 (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ σ' D : ℝ} (hσ : 0 < σ) (hσσ' : σ < σ') (hσ'1 : σ' ≤ 1)
    (hdim : ENNReal.ofReal σ' < (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (hc2 : FiedlerStull2408C2 A σ' x y) (hc3 : PinnedConditionC4 A x y) :
    FiedlerStull2408C4 A σ x y := by
  classical
  have hσ' : 0 < σ' := hσ.trans hσσ'
  -- geometry
  set e : PlanePoint := pinnedRadialDirection x y with he_def
  set v : PlanePoint := planarRotation e with hv_def
  have he : ‖e‖ = 1 := pinnedRadialDirection_unit x y hxy
  have hv : ‖v‖ = 1 := by rw [hv_def, planarRotation_norm]; exact he
  have hnonzero : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hradial : y - x = ‖y - x‖ • e := by
    rw [he_def, pinnedRadialDirection, smul_smul, mul_inv_cancel₀ hnonzero, one_smul]
  have hinner : inner ℝ v (x - y) = 0 := by
    have hve : inner ℝ v e = 0 := by
      rw [hv_def, real_inner_comm]; exact planarRotation_inner_self e
    have hneg : x - y = -(y - x) := by abel
    rw [hneg, inner_neg_right, hradial, real_inner_smul_right, hve]; simp
  have hprojection : projectionScalar v x = projectionScalar v y := by
    unfold projectionScalar
    apply sub_eq_zero.mp
    rw [← inner_sub_right]
    exact hinner
  obtain ⟨H, hH⟩ := exists_nat_gt (max (|y (0 : Fin 2)|) (|y (1 : Fin 2)|))
  have hY : ∀ j : Fin 2, |y j| ≤ (H : ℝ) := by
    intro j
    fin_cases j
    · exact (le_max_left _ _).trans hH.le
    · exact (le_max_right _ _).trans hH.le
  set N : ℕ := 2 * (H + 2) with hNdef
  have : Nonempty (Fin (pinnedLemma31_gridIndexBound N)) :=
    ⟨⟨0, by unfold pinnedLemma31_gridIndexBound; exact Nat.zero_lt_succ _⟩⟩
  -- constants
  obtain ⟨C2, hC2, hc2⟩ := hc2
  obtain ⟨C3, hC3, R3, hc3⟩ := hc3
  obtain ⟨cq, hq⟩ := pinnedQuarterTurn_precision_compare (oracleJoin A (pointOracle x))
  set Cdir : ℕ := ⌈2 * C2 + 3 * (cq : ℝ)⌉₊ with hCdir
  have hdir : ∀ u : ℕ, σ' * (u : ℝ) - (Cdir : ℝ) * Real.logb 2 ((u : ℝ) + 2) ≤
      (precisionComplexityNat (euclideanPresentation 2) (oracleJoin A (pointOracle x)) v
        (dyadicRadius u) : ℝ) := by
    intro u
    have h1 := hc2 u
    have h2 := (hq e u).2
    have hL := one_le_logb_two_add u
    have hc : 2 * C2 + 3 * (cq : ℝ) ≤ Cdir := Nat.le_ceil _
    have hcq : (0 : ℝ) ≤ cq := Nat.cast_nonneg _
    rw [← hv_def] at h2
    nlinarith
  have hσD : σ' < D := fs2408_sigma_lt_D hdim hDim
  set α : ℝ := min D (1 + σ') with hαdef
  have hα : σ' ≤ α := le_min hσD.le (by linarith)
  have hαpos : 0 < α := hσ'.trans_le hα
  set ε : ℝ := (σ' - σ) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨N11, h11⟩ := fiedlerStull2408_theorem11 A x hσ' hσ'1 hdim hDim 2 Cdir hε
  set W : ℝ := α + σ' + σ' ^ 2 - σ' * α with hWdef
  obtain ⟨T0, hT0⟩ := exists_nat_ge (W / α)
  set κ : ℝ := σ' * (α - σ') / α with hκdef
  obtain ⟨Dsym, hDsym, hsym⟩ := conditionalPrecisionComplexityNat_pointOracle_symmetry A
    (oracleJoin A (pointOracle x)) (oracle_joins A _) x y (oracle_joins_right A _)
  obtain ⟨cMix, hMix⟩ := conditionalPrecisionComplexityNat_le_gridCode_mixed 2 2
    (by decide) (by decide) A
  obtain ⟨cProj, hProj⟩ := oracle_output_map_le A decodeSecond decodeSecond_computable
  obtain ⟨cChain, hChain⟩ := oracle_string_chain_in_context A
  obtain ⟨Dm, hDm, hm⟩ := conditionalPrecisionComplexityNat_mixed_grid_lower_general 2 2
    (by decide) (by decide) A
  let f : Fin (pinnedLemma31_gridIndexBound N) → BitString × ℕ → BitString := fun a sr =>
    pinnedLemma31_gridCode N a (rationalEuclideanJoinCode 2 2 sr.1, sr.2)
  have hf : ∀ a, Computable (f a) := fun a =>
    (pinnedLemma31_gridCode_computable N a).comp
      (((rationalEuclideanJoinCode_computable 2 2).comp Computable.fst).pair Computable.snd)
  obtain ⟨cG, hG⟩ := oracle_condition_precision_finite_cost A f hf
  obtain ⟨cE, hE⟩ := conditionalPrecisionComplexity_coarseGridCode_equiv 2 3
    (by decide) (by decide) A
  set Nt : ℕ := max N11 (max T0 2) with hNt
  set Cb : ℝ := Dsym + C3 + Dm + 18 + |cMix| + (cProj : ℝ) + |cChain| + |cG| + |cE| + |κ| +
    σ * Nt with hCb
  have hCb0 : 0 ≤ Cb := by
    rw [hCb]; have : (0 : ℝ) ≤ σ * Nt := by positivity
    linarith [abs_nonneg cMix, abs_nonneg cChain, abs_nonneg cG, abs_nonneg cE, abs_nonneg κ,
      Nat.cast_nonneg (α := ℝ) cProj]
  refine ⟨Cb, hCb0, R3, ?_⟩
  intro t r hr htr
  set Lr : ℝ := Real.logb 2 ((r : ℝ) + 2) with hLr
  have hLr1 : 1 ≤ Lr := one_le_logb_two_add r
  have hK0 : (0 : ℝ) ≤ (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
      A e y t r : ℝ) := Nat.cast_nonneg _
  have htr' : (t : ℝ) ≤ r := by exact_mod_cast htr
  rcases lt_or_ge t Nt with hsmall | hbig
  · -- small output precision
    have : (t : ℝ) ≤ Nt := by exact_mod_cast hsmall.le
    have h1 : σ * (t : ℝ) ≤ σ * Nt := mul_le_mul_of_nonneg_left this hσ.le
    have h2 : σ * (Nt : ℝ) ≤ Cb := by
      rw [hCb]; linarith [abs_nonneg cMix, abs_nonneg cChain, abs_nonneg cG, abs_nonneg cE,
        abs_nonneg κ, Nat.cast_nonneg (α := ℝ) cProj]
    nlinarith
  · have ht2 : 2 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hbig
    have htN11 : N11 ≤ t := le_trans (le_max_left _ _) hbig
    have htT0 : T0 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hbig
    have htsub : (((t - 1 : ℕ)) : ℝ) = (t : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hWt : W ≤ α * t := by
      have h := (div_le_iff₀ hαpos).mp (hT0.trans (by exact_mod_cast htT0 : (T0 : ℝ) ≤ t))
      linarith
    have hcond : σ' * (1 + σ' - α) * t ≤ (α + σ' + σ' ^ 2 - σ' * α) * ((t - 1 : ℕ) : ℝ) := by
      rw [htsub]
      have : (α + σ' + σ' ^ 2 - σ' * α) * ((t : ℝ) - 1) - σ' * (1 + σ' - α) * t =
          α * t - W := by rw [hWdef]; ring
      linarith
    have hthm := h11 t (t - 1) v htN11 (by omega) (by omega) hcond hv
      (fun u _ => hdir u)
    rw [htsub] at hthm
    have hκeq : σ' * (α - σ') / α * ((t : ℝ) - ((t : ℝ) - 1)) = κ := by rw [hκdef]; ring
    rw [hκeq] at hthm
    -- symmetry and (C3)
    have hs := hsym t r htr
    have h3 := hc3 r hr
    -- coding chain
    let X := rationalEuclideanVectorCode 2 (realDyadicGrid x t)
    let Y := rationalEuclideanVectorCode 2 (realDyadicGrid y r)
    let E := rationalEuclideanVectorCode 2 (realDyadicGrid e t)
    let Q := rationalEuclideanVectorCode 3 (realDyadicGrid (stullProjectionConditionPoint x v) t)
    have hmix := hMix x y t r htr
    have hproj : (oraclePrefixComplexityNat A X Y : ℝ) ≤
        (oraclePrefixComplexityNat A (pairCode E X) Y : ℝ) + cProj := by
      have := hProj (pairCode E X) Y
      rw [decodeSecond_pairCode] at this
      exact_mod_cast this
    have hchain := (hChain Y E X).1
    have hEY := hm e y t r htr
    obtain ⟨a, ha⟩ := pinnedLemma31_grid_cover_mixed y e he H hY t r htr
    have hfa : f a (pairCode Y E, t) = Q := by
      simp only [f, Y, E, Q, rationalEuclideanJoinCode_pair]
      rw [ha, stullProjectionConditionPoint, ← hv_def, hprojection]
    have hcost := hG a X (pairCode Y E) t
    rw [hfa] at hcost
    have hQ := (hE x (stullProjectionConditionPoint x v) t).2
    have hlogt : Real.logb 2 ((t : ℝ) + 2) ≤ Lr :=
      logb_two_le_logb_two (by positivity) (by linarith)
    have hlogt1 : Real.logb 2 ((t : ℝ) + 1) ≤ Lr :=
      logb_two_le_logb_two (by positivity) (by linarith)
    have hσt : σ * (t : ℝ) ≤ (σ' - ε) * t := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [hεdef]; linarith
    have hstull : stullProjectionConditionalInformation A x v t =
        (conditionalPrecisionComplexityNat 2 3 (by decide) (by decide) A x
          (stullProjectionConditionPoint x v) t t : ℝ) := rfl
    rw [hstull] at hthm
    simp only [finiteFibrePointCost] at hthm
    have hCbig : Dsym + C3 + Dm + 18 ≤ Cb := by
      rw [hCb]; have : (0 : ℝ) ≤ σ * Nt := by positivity
      linarith [abs_nonneg cMix, abs_nonneg cChain, abs_nonneg cG, abs_nonneg cE, abs_nonneg κ,
        Nat.cast_nonneg (α := ℝ) cProj]
    have hCbig2 : Dsym + C3 + Dm + |cMix| + (cProj : ℝ) + |cChain| + |cG| + |cE| + |κ| ≤ Cb := by
      rw [hCb]; have : (0 : ℝ) ≤ σ * Nt := by positivity
      linarith
    have hlin : (Dsym + C3 + Dm + 18) * Lr ≤ Cb * Lr :=
      mul_le_mul_of_nonneg_right hCbig (by linarith)
    linarith [le_abs_self cMix, le_abs_self cChain, le_abs_self cG, le_abs_self cE,
      le_abs_self κ]

end

end Kolmogorov.PointToSet
