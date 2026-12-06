/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullHalfSparse
import EffectiveDimension.Projections.FiedlerStullWeakExistence
import EffectiveDimension.Projections.OptimalHausdorffOracle

/-!
# Fiedler--Stull, Proposition 6: Bourgain universal sets for optimal-oracle sources

Fiedler--Stull, *Universal Sets for Projections* (arXiv:2411.16001v2), Proposition 6 (§1.4, with
the final remark of §6): for every `ε > 0` some set of unit directions of dimension at most `ε`
contains, for every planar set `E` with an optimal Hausdorff oracle, a direction `e` with
`dimH (p_e E) ≥ dimH E / 2`.

The paper says the proof is very similar to Theorem 26. The difference is that an optimal oracle
only retains point information up to a *linear* loss `δ r`, while Proposition 25 needs logarithmic
retention. Here the erased direction blocks have bounded length ratio `K` (from Lemma 19), so the
half-information partition (Proposition 25) needs at most `M` blocks in the short regime, and a single
block costing `8 K r / M` in the long regime. The linear retention loss then costs `(4M+9) δ r`, which
is made small by taking `M` large first and `δ` small afterwards. Theorem 10 (false as printed) is not used.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology Computability

noncomputable section

private theorem psix_allowance_one (r : ℕ) : 1 ≤ finiteFibreAllowance r := by
  unfold finiteFibreAllowance
  have h := finiteConditionedLog_one_le r
  linarith only [h]

private theorem psix_allowance_mono {a b : ℕ} (h : a ≤ b) :
    finiteFibreAllowance a ≤ finiteFibreAllowance b := by
  have h' := fiedlerStull_log_mono h
  unfold finiteFibreAllowance
  linarith only [h']

/-- Planar precision complexity drops by at most a constant along a Turing reduction. -/
theorem finiteFibrePointCost_le_of_turing (A O : Set ℕ) (hAO : charOracle A ≤ᵀ charOracle O) :
    ∃ c : ℕ, ∀ (x : PlanePoint) (r : ℕ),
      finiteFibrePointCost O x r ≤ finiteFibrePointCost A x r + c := by
  obtain ⟨c, hc⟩ := oracle_monotonicity A O hAO
  refine ⟨c, fun x r => ?_⟩
  obtain ⟨i, hi, hmin⟩ := staticPointDimensions_attained (euclideanPresentation 2) A x
    (dyadicRadius r) (dyadicRadius_pos r)
  have hcenter : precisionComplexity (euclideanPresentation 2) O x (dyadicRadius r) ≤
      (oracleNatComplexity O i : ENat) := by
    unfold precisionComplexity
    exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  have hcenterNat : precisionComplexityNat (euclideanPresentation 2) O x (dyadicRadius r) ≤
      oracleNatComplexity O i := by
    unfold precisionComplexityNat
    exact (ENat.toNat_le_toNat hcenter (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)
  have horacle : oracleNatComplexity O i ≤ oracleNatComplexity A i + c := by
    simpa only [oracleNatComplexity] using hc (natBits i)
  have hprecision : precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius r) =
      oracleNatComplexity A i := by
    simp [precisionComplexityNat, hmin]
  have h : precisionComplexityNat (euclideanPresentation 2) O x (dyadicRadius r) ≤
      precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius r) + c := by
    rw [hprecision]; exact hcenterNat.trans horacle
  unfold finiteFibrePointCost
  exact_mod_cast h

/-- Linear retention on a tail extends to every precision with an additive constant. -/
theorem fiedlerStull_linearRetention_all_scales (A O : Set ℕ) (x : PlanePoint) (δ : ℝ)
    (hδ : 0 ≤ δ)
    (h : ∀ᶠ r : ℕ in atTop,
      finiteFibrePointCost A x r ≤ finiteFibrePointCost O x r + δ * (r : ℝ)) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ u : ℕ,
      finiteFibrePointCost A x u - δ * (u : ℝ) - S ≤ finiteFibrePointCost O x u := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨finiteFibrePointCost A x N, by unfold finiteFibrePointCost; positivity, fun u => ?_⟩
  have hO : 0 ≤ finiteFibrePointCost O x u := by unfold finiteFibrePointCost; positivity
  have hFN : 0 ≤ finiteFibrePointCost A x N := by unfold finiteFibrePointCost; positivity
  have hδu : 0 ≤ δ * (u : ℝ) := by positivity
  by_cases hu : N ≤ u
  · linarith only [hN u hu, hFN]
  · have hmono : finiteFibrePointCost A x u ≤ finiteFibrePointCost A x N := by
      exact_mod_cast euclideanPrecisionComplexityNat_scale_monotone 2 A x u N (by omega)
    linarith only [hmono, hO, hδu]

/-- Half-information recovery for a sparse direction profile whose erased blocks have bounded
length ratio `K`, under linear retention. With at most `M` blocks in the short regime, the
retention loss costs `(4M+9) δ r` and the long regime costs `8 K r / M`.
Fiedler--Stull, Proposition 6 via Proposition 25. -/
theorem fiedlerStull_halfBlockScale
    (A O : Set ℕ) (hAO : charOracle A ≤ᵀ charOracle O)
    (x e : PlanePoint) (he : ‖e‖ = 1)
    (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (δ S : ℝ) (hδ : 0 ≤ δ) (hS : 0 ≤ S)
    (hRet : ∀ u : ℕ,
      finiteFibrePointCost A x u - δ * (u : ℝ) - S ≤ finiteFibrePointCost O x u)
    (a : ℕ → ℕ) (ha : StrictMono a) (K : ℕ)
    (hDir : FiedlerStullSparseDirectionProfile A e 1 a (fun n => K * a n))
    (M : ℕ) (hM : 1 ≤ M) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop,
      finiteFibrePointCost A x r / 2 -
          ((4 * (M : ℝ) + 9) * δ + 8 * (K : ℝ) / (M : ℝ) + η) * (r : ℝ) ≤
        (precisionComplexityNat realPresentation O
          (projectionScalar e x) (dyadicRadius r) : ℝ) := by
  obtain ⟨D, hD, hprof⟩ := hDir
  obtain ⟨C, hC, hHalf⟩ := fiedlerStull_halfCutoff A O hAO x e he heO
  let F := finiteFibrePointCost A x
  have hF : 0 ≤ F 1 := by dsimp only [F, finiteFibrePointCost]; positivity
  let J := 4 * (D + S) + S + C + F 1
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  obtain ⟨Nl, hNl⟩ := fiedlerStullSparseLogSmall (J * ((M : ℝ) + 3)) η hη
  have ha1 : 1 ≤ a 1 := by have := ha (show 0 < 1 by norm_num); omega
  filter_upwards [eventually_ge_atTop (a 1), eventually_ge_atTop Nl] with r hr hrl
  obtain ⟨n, hn, hnr, hrn⟩ := fiedlerStullSparseIndex a ha 1 r hr
  let t := a n
  have ht : 1 ≤ t := ha1.trans (ha.monotone hn)
  have hr1 : 1 ≤ r := ht.trans hnr
  let U := finiteFibreAllowance r
  have hU : 1 ≤ U := psix_allowance_one r
  have hU0 : 0 ≤ U := (by norm_num : (0 : ℝ) ≤ 1).trans hU
  have htR : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have hlog : J * ((M : ℝ) + 3) * U ≤ η * (r : ℝ) := hNl r hrl
  let q := δ * (r : ℝ) + S
  have hq : 0 ≤ q := by positivity
  have hRetAt : ∀ u : ℕ, 1 ≤ u → u ≤ r → F u - q ≤ finiteFibrePointCost O x u := by
    intro u _ hu
    have hur : (u : ℝ) ≤ (r : ℝ) := by exact_mod_cast hu
    have := mul_le_mul_of_nonneg_left hur hδ
    linarith only [hRet u, this]
  have hKM : 0 ≤ 8 * (K : ℝ) / (M : ℝ) * (r : ℝ) := by positivity
  have hDU := mul_nonneg hD hU0
  have hCU := mul_nonneg hC hU0
  have hFU := mul_le_mul_of_nonneg_left hU hF
  have hSU := mul_le_mul_of_nonneg_left hU hS
  have hDUM := mul_nonneg hDU (by linarith : (0 : ℝ) ≤ (M : ℝ) - 1)
  have hCUM := mul_nonneg hCU (by linarith : (0 : ℝ) ≤ (M : ℝ) - 1)
  have hFUM := mul_nonneg (mul_nonneg hF hU0) (by linarith : (0 : ℝ) ≤ (M : ℝ) - 1)
  have hSUM := mul_nonneg (mul_nonneg hS hU0) (by linarith : (0 : ℝ) ≤ (M : ℝ) - 1)
  have hJexp : J * ((M : ℝ) + 3) * U =
      (4 * D + 5 * S + C + F 1) * U * ((M : ℝ) - 1) + 4 * (4 * D + 5 * S + C + F 1) * U := by
    dsimp only [J]; ring
  by_cases hshort : r ≤ t * M
  · have hdir : ∀ u : ℕ, u ≤ t → (u : ℝ) - D * U ≤ finiteFibrePointCost A e u := by
      intro u hu
      have hh := mul_le_mul_of_nonneg_left (psix_allowance_mono hnr) hD
      have h := (hprof n).1 u hu
      linarith only [h, hh]
    have h := hHalf r t (D * U) q ht hnr hDU hq hdir hRetAt
    let m : ℝ := ((r / t : ℕ) : ℝ)
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have hmM : m ≤ (M : ℝ) := by dsimp only [m]; exact_mod_cast Nat.div_le_of_le_mul hshort
    change F r / 2 - F 1 / 2 - (4 * m + 4) * (D * U + q) - q - C * (m + 2) * U ≤ _ at h
    have e1 := mul_le_mul_of_nonneg_right (show 4 * m + 4 ≤ 4 * (M : ℝ) + 4 by linarith)
      (add_nonneg hDU hq)
    have e2 := mul_le_mul_of_nonneg_left (show m + 2 ≤ (M : ℝ) + 2 by linarith) hC
    have e3 := mul_le_mul_of_nonneg_right e2 hU0
    have hqexp : (4 * (M : ℝ) + 4) * (D * U + q) + q =
        (4 * (M : ℝ) + 5) * δ * (r : ℝ) + (4 * (M : ℝ) + 4) * (D * U) +
          (4 * (M : ℝ) + 5) * S := by dsimp only [q]; ring
    have hδr : (4 * (M : ℝ) + 5) * δ * (r : ℝ) ≤ (4 * (M : ℝ) + 9) * δ * (r : ℝ) := by
      have := mul_nonneg hδ hr0
      nlinarith only [this]
    have hcharge : F 1 / 2 + (4 * (M : ℝ) + 4) * (D * U) + (4 * (M : ℝ) + 5) * S +
        C * ((M : ℝ) + 2) * U ≤ J * ((M : ℝ) + 3) * U := by
      rw [hJexp]
      nlinarith only [hDUM, hCUM, hFUM, hSUM, hFU, hSU, hDU, hCU, hF, hS]
    nlinarith only [h, e1, e3, hqexp, hδr, hcharge, hlog, hKM]
  · push Not at hshort
    have hdir : ∀ u : ℕ, u ≤ r →
        (u : ℝ) - ((K * t : ℕ) + D * U) ≤ finiteFibrePointCost A e u := by
      intro u hu
      have h := fiedlerStullSparseLongDirection A e 1 D a (fun n => K * a n)
        le_rfl hD hprof n r hnr hrn u hu
      push_cast at h ⊢
      linarith only [h]
    have h := hHalf r r ((K * t : ℕ) + D * U) q hr1 le_rfl (by positivity) hq hdir hRetAt
    rw [Nat.div_self (by omega : 0 < r)] at h
    push_cast at h
    have hMt : (t : ℝ) * (M : ℝ) ≤ (r : ℝ) := by exact_mod_cast hshort.le
    have hKt : (K : ℝ) * (t : ℝ) ≤ (K : ℝ) / (M : ℝ) * (r : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hMt (Nat.cast_nonneg (α := ℝ) K)
      linarith only [this]
    have hδr : 9 * δ * (r : ℝ) ≤ (4 * (M : ℝ) + 9) * δ * (r : ℝ) := by
      have := mul_nonneg hδ hr0
      nlinarith only [this, hMR]
    have hcharge : F 1 / 2 + 8 * (D * U) + 9 * S + 3 * C * U ≤ J * ((M : ℝ) + 3) * U := by
      rw [hJexp]
      nlinarith only [hDUM, hCUM, hFUM, hSUM, hFU, hSU, hDU, hCU, hF, hS]
    have hexp : (4 * (1 : ℝ) + 4) * ((K : ℝ) * (t : ℝ) + D * U + q) + q + C * (1 + 2) * U =
        8 * ((K : ℝ) * (t : ℝ)) + 9 * δ * (r : ℝ) + 8 * (D * U) + 9 * S + 3 * C * U := by
      dsimp only [q]; ring
    have hKr : 8 * ((K : ℝ) * (t : ℝ)) ≤ 8 * (K : ℝ) / (M : ℝ) * (r : ℝ) := by
      have := hKt
      rw [mul_div_assoc, mul_assoc]
      linarith only [this]
    nlinarith only [h, hexp, hKr, hδr, hcharge, hlog]

/-- Pointwise half-dimension bound under linear retention, for a block profile of ratio `K`.
The loss `(4M+9) δ + 8K/M` vanishes as `M → ∞` and then `δ → 0`.
Fiedler--Stull, Proposition 6. -/
theorem fiedlerStull_halfLinearRetention
    (A O : Set ℕ) (hAO : charOracle A ≤ᵀ charOracle O)
    (x e : PlanePoint) (he : ‖e‖ = 1)
    (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (a : ℕ → ℕ) (ha : StrictMono a) (K : ℕ)
    (hDir : FiedlerStullSparseDirectionProfile A e 1 a (fun n => K * a n))
    (α δ : ℝ) (hδ : 0 ≤ δ)
    (hDim : ENNReal.ofReal α ≤ (staticPointDimensions (euclideanPresentation 2) O x).1)
    (hRet : ∀ᶠ r : ℕ in atTop,
      finiteFibrePointCost A x r ≤ finiteFibrePointCost O x r + δ * (r : ℝ))
    (M : ℕ) (hM : 1 ≤ M) :
    ENNReal.ofReal (α / 2 - ((4 * (M : ℝ) + 9) * δ + 8 * (K : ℝ) / (M : ℝ))) ≤
      (staticPointDimensions realPresentation O (projectionScalar e x)).1 := by
  by_contra! h
  obtain ⟨β, hβ0, hβ, hβα⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  set c₀ := (4 * (M : ℝ) + 9) * δ + 8 * (K : ℝ) / (M : ℝ) with hc₀
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀]; positivity
  have hβα' : β < α / 2 - c₀ := by
    by_contra hle
    push Not at hle
    exact (not_lt.mpr (ENNReal.ofReal_le_ofReal hle)) hβα
  set g := α / 2 - c₀ - β with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  have hα : 0 < α := by linarith
  set ν := α - g / 2 with hν
  have hν0 : 0 ≤ ν := by rw [hν, hg]; linarith
  have hνDim : ENNReal.ofReal ν < (staticPointDimensions (euclideanPresentation 2) O x).1 :=
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hν0).2 (by rw [hν]; linarith)).trans_le hDim
  obtain ⟨N, hN⟩ := pinnedDyadicEventually_of_dimension_gt
    (euclideanPresentation 2) O x hνDim
  obtain ⟨c, hcAO⟩ := finiteFibrePointCost_le_of_turing A O hAO
  obtain ⟨S, hS, hRet'⟩ := fiedlerStull_linearRetention_all_scales A O x δ hδ hRet
  have hscale := fiedlerStull_halfBlockScale A O hAO x e he heO δ S hδ hS hRet' a ha K hDir
    M hM (g / 4) (by positivity)
  have hEvent : ∀ᶠ r : ℕ in atTop,
      (β + g / 2) * (r : ℝ) - (0 * Real.logb 2 ((r : ℝ) + 2) + (c : ℝ) / 2) ≤
        (precisionComplexityNat realPresentation O
          (projectionScalar e x) (dyadicRadius r) : ℝ) := by
    filter_upwards [hscale, eventually_ge_atTop N] with r hr hNr
    have h1 := hN r hNr
    have h2 := hcAO x r
    have h3 : ν * (r : ℝ) ≤ finiteFibrePointCost O x r := h1
    have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    have hexp : (β + g / 2) * (r : ℝ) =
        ν * (r : ℝ) / 2 - (c₀ + g / 4) * (r : ℝ) := by rw [hν, hg]; ring
    rw [hexp]
    linarith only [hr, h2, h3]
  have hLower := projectionScale_lower_dimension realPresentation O (projectionScalar e x)
    (show β < β + g / 2 by linarith) hEvent
  exact hβ.not_ge hLower

/-- A direction family with a block profile of bounded ratio contains, for every planar set with
an optimal Hausdorff oracle, a direction whose projection has at least half the Hausdorff
dimension of the set. Fiedler--Stull, Proposition 6, conditional only on the direction family. -/
theorem fiedlerStull_optimalHalfProjection_of_blockProfile
    (D : Set PlanePoint) (K : ℕ)
    (hD : FiedlerStullProfileFamily D 1 fiedlerStullSparsePrecision
      (fun n => K * fiedlerStullSparsePrecision n))
    (E : Set PlanePoint) (A : Set ℕ)
    (hA : OptimalHausdorffOracle (euclideanPresentation 2) E A) :
    ∃ e ∈ D, ‖e‖ = 1 ∧ dimH E / 2 ≤ dimH (projectionImage e E) := by
  classical
  obtain ⟨e, he, hunit, hprof⟩ := hD A
  refine ⟨e, he, hunit, ?_⟩
  obtain ⟨B', hB'⟩ := hausdorffAchievingOracle realPresentation (projectionImage e E)
  let J := oracleJoin B' (pointOracle e)
  let O := oracleJoin A J
  have hAO : charOracle A ≤ᵀ charOracle O := oracle_joins A J
  have hB'O : charOracle B' ≤ᵀ charOracle O :=
    (oracle_joins B' (pointOracle e)).trans (oracle_joins_right A J)
  have heO : charOracle (pointOracle e) ≤ᵀ charOracle O :=
    (oracle_joins_right B' (pointOracle e)).trans (oracle_joins_right A J)
  have hstable := hausdorffAchievingOracle_stable realPresentation
    (projectionImage e E) B' O hB' hB'O
  -- every admissible pair of slacks gives a lower bound on the projection
  have key : ∀ α δ : ℝ, 0 < δ → ENNReal.ofReal (α + δ) ≤ dimH E →
      ∀ M : ℕ, 1 ≤ M →
        ENNReal.ofReal (α / 2 - ((4 * (M : ℝ) + 9) * δ + 8 * (K : ℝ) / (M : ℝ))) ≤
          dimH (projectionImage e E) := by
    intro α δ hδ hαδ M hM
    by_cases hα : α < 0
    · have : α / 2 - ((4 * (M : ℝ) + 9) * δ + 8 * (K : ℝ) / (M : ℝ)) ≤ 0 := by
        have : 0 ≤ (4 * (M : ℝ) + 9) * δ + 8 * (K : ℝ) / (M : ℝ) := by positivity
        linarith
      rw [ENNReal.ofReal_of_nonpos this]; exact bot_le
    push Not at hα
    obtain ⟨y, hyE, hyDim, hyRet⟩ := hA.2 J δ hδ
    have hDimy : ENNReal.ofReal α ≤ (staticPointDimensions (euclideanPresentation 2) O y).1 := by
      have h1 : ENNReal.ofReal α + ENNReal.ofReal δ ≤
          (staticPointDimensions (euclideanPresentation 2) O y).1 + ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add hα hδ.le]; exact hαδ.trans hyDim
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h1
    have hP := fiedlerStull_halfLinearRetention A O hAO y e hunit heO
      fiedlerStullSparsePrecision fiedlerStullSparsePrecision_strictMono K hprof
      α δ hδ.le hDimy hyRet M hM
    have hmemP : projectionScalar e y ∈ projectionImage e E := ⟨y, hyE, rfl⟩
    exact hP.trans
      ((le_iSup₂ (f := fun z _ => (staticPointDimensions realPresentation O z).1)
        (projectionScalar e y) hmemP).trans hstable)
  by_contra hlt'
  have hlt := not_le.mp hlt'
  have hdim : dimH E ≤ (2 : ℝ≥0∞) := by
    have h := dimH_mono (Set.subset_univ E)
    rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin] at h
    exact_mod_cast h
  have hfin : dimH E ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hdim
  set d := (dimH E).toReal with hd_def
  have hd : ENNReal.ofReal d = dimH E := ENNReal.ofReal_toReal hfin
  have hdiv : dimH E / 2 = ENNReal.ofReal (d / 2) := by
    rw [← hd, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [hdiv] at hlt
  have htfin : dimH (projectionImage e E) ≠ ⊤ := ne_top_of_lt hlt
  set p := (dimH (projectionImage e E)).toReal with hp_def
  have hpd : p < d / 2 := by
    have h := (ENNReal.toReal_lt_toReal htfin ENNReal.ofReal_ne_top).2 hlt
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  set g := d / 2 - p with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  let M : ℕ := ⌈32 * (K : ℝ) / g⌉₊ + 1
  have hM : 1 ≤ M := Nat.le_add_left 1 _
  have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMg : 32 * (K : ℝ) ≤ g * (M : ℝ) := by
    have h1 : 32 * (K : ℝ) / g ≤ (M : ℝ) := by
      have := Nat.le_ceil (32 * (K : ℝ) / g)
      dsimp only [M]; push_cast; linarith
    have := (div_le_iff₀ hg0).mp h1
    linarith
  have hKM : 8 * (K : ℝ) / (M : ℝ) ≤ g / 4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  set δ := g / (8 * (4 * (M : ℝ) + 10)) with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; positivity
  have hδM : (4 * (M : ℝ) + 10) * δ = g / 8 := by
    rw [hδ_def]; field_simp
  have hδd : δ ≤ d := by
    have : (4 * (M : ℝ) + 10) * δ ≤ d := by rw [hδM]; linarith
    nlinarith
  have hkey := key (d - δ) δ hδ (by rw [sub_add_cancel, hd]) M hM
  have hval : p < (d - δ) / 2 - ((4 * (M : ℝ) + 9) * δ + 8 * (K : ℝ) / (M : ℝ)) := by
    nlinarith
  have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hp0).2 hval
  rw [hp_def, ENNReal.ofReal_toReal htfin] at this
  exact (not_lt.mpr hkey) this

/-- Fiedler--Stull, Proposition 6 (upper-dimension form): for every `ε > 0` some set of unit
directions of lower box dimension at most `ε` (so Hausdorff dimension at most `ε`) is Bourgain
universal for planar sets that have an optimal Hausdorff oracle. -/
theorem fiedlerStullPropositionSix (ε : ℝ) (hε : 0 < ε) :
    ∃ D : Set PlanePoint, HasLowerBoxDimensionAtMost D ε ∧ (∀ e ∈ D, ‖e‖ = 1) ∧
      ∀ (E : Set PlanePoint) (A : Set ℕ), OptimalHausdorffOracle (euclideanPresentation 2) E A →
        ∃ e ∈ D, dimH E / 2 ≤ dimH (projectionImage e E) := by
  obtain ⟨D, hbox, hunit, K, hprof⟩ := exists_fiedlerStull_weakDirections ε hε
  refine ⟨D, hbox, hunit, fun E A hA => ?_⟩
  obtain ⟨e, he, _, h⟩ := fiedlerStull_optimalHalfProjection_of_blockProfile D K hprof E A hA
  exact ⟨e, he, h⟩

end

end Kolmogorov.PointToSet
