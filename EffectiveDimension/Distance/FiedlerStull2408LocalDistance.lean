/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStull2408Yellow
import EffectiveDimension.Distance.FiedlerStull2408Lemma22
import EffectiveDimension.Distance.PinnedDistanceConditionalChain

/-!
# Local pinned-distance reconstruction

Fiedler–Stull (arXiv:2408.00889v2), Lemmas 21 and 22, p. 19.
The direction assumption of Lemma 21 is restricted to the indicated
finite window. In Lemma 22 only the right endpoint needs to be large:
a fixed finer spatial condition can be built into the decoder.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

noncomputable section

/-- Fiedler–Stull (2408.00889), Lemma 21, with the three precisions
`(r,r,t)` from (15)–(16). On a yellow interval the reconstruction cost
is at most the mixed self-information less the direction contribution,
up to a linear error; on a teal interval only the error remains.
The direction lower bound is required only for `s ≤ r - t`. -/
theorem fiedlerStull2408_lemma21_window
    (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ C ε : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ t r : ℕ, t < r → r ≤ 2*t → R ≤ r →
      (∀ s : ℕ, s ≤ r-t →
        σ * (s : ℝ) - C * Real.logb 2 ((r : ℝ)+2) - C ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A (pinnedOppositeRadialDirection x y) y s r : ℝ)) →
      (PinnedSigmaYellow σ (pinnedDistancePrecisionProfile A y) t r →
        ∃ M : ℕ,
          stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y
            (dist x y) r r t [] ≤ (M : ENat) ∧
          (M : ℝ) ≤
            (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
              A y y r t : ℝ) - σ*((r : ℝ)-t) + ε*r) ∧
      (PinnedSigmaTeal σ (pinnedDistancePrecisionProfile A y) t r →
        stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y
          (dist x y) r r t [] ≤ (⌊ε*(r : ℝ)⌋₊ : ℕ)) := by
  obtain ⟨δ, hδ0, hδ1⟩ :=
    exists_rat_btwn (show (0 : ℝ) < ε * σ / 7 by positivity)
  have hδrat : 0 < δ := by exact_mod_cast hδ0
  have hδle : (δ : ℝ) ≤ ε := by
    have hh : ε * σ ≤ ε := mul_le_of_le_one_right hε.le hσ1
    linarith only [hh, hδ1, hε]
  have hδseven : 7 * (δ : ℝ) ≤ ε * σ := by
    linarith only [hδ1]
  obtain ⟨Rm, hm⟩ :=
    eventually_logarithmic_precision_bound |C| ((δ : ℝ) / 2) (by positivity)
  obtain ⟨R23, h23⟩ := stull_pinned_lemma23_slope A x y hxy δ hδrat
  obtain ⟨R24, h24⟩ := stull_pinned_lemma24_slope A x y hxy δ hδrat
  obtain ⟨cL, hL⟩ := precisionComplexity_le_coarse_add_conditional 2 (by norm_num) A
  obtain ⟨cU, _, hU⟩ :=
    precisionComplexity_coarse_add_selfConditional_le 2 (by norm_num) A y
  obtain ⟨RL, hRL⟩ :=
    eventually_logarithmic_precision_bound |cL| (δ : ℝ) hδ0
  obtain ⟨RU, hRU⟩ :=
    eventually_logarithmic_precision_bound cU (δ : ℝ) hδ0
  refine ⟨max (max Rm (max RL RU)) (max R23 R24), ?_⟩
  intro t r htr hrt hR hwindow
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hlog0 : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith only [hr0])
  have hmix := hm r (by omega)
  rw [abs_of_nonneg hC] at hmix
  have hLbound : cL ≤ (δ : ℝ) * r := by
    have hh := hRL r (by omega)
    have hn := mul_nonneg (abs_nonneg cL) hlog0
    linarith only [hh, hn, le_abs_self cL]
  have hUbound := hRU r (by omega)
  have hR23 : R23 ≤ r := by omega
  have hR24 : R24 ≤ r := by omega
  have hI : ∀ s : ℕ, s ≤ r - t →
      σ * (s : ℝ) - (δ : ℝ) * r / 2 ≤
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A (pinnedOppositeRadialDirection x y) y s r : ℝ) := by
    intro s hs
    have hh := hwindow s hs
    linarith only [hh, hmix]
  have hcost : 7 * (δ : ℝ) * r / σ ≤ ε * r := by
    rw [div_le_iff₀ hσ]
    have hh := mul_le_mul_of_nonneg_right hδseven hr0
    nlinarith only [hh]
  constructor
  · intro hY
    have hII : ∀ s : ℕ, t ≤ s → s ≤ r →
        σ * ((s : ℝ) - t) - (δ : ℝ) * r ≤
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A y y s t : ℝ) := by
      intro s hts hsr
      have hy := hY.2 s hts hsr
      have hc := hL y s t
      simp only [pinnedDistancePrecisionProfile] at hy
      linarith only [hy, hc, hLbound]
    have hthree := h23 σ t r hσ hσ1 htr hrt hR23 hI hII
    let budget : ℝ :=
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        A y y r t : ℝ) - σ * ((r : ℝ) - t) + ε * r
    have hbudget : 0 ≤ budget := by
      have hy := hII r htr.le le_rfl
      have hh := mul_le_mul_of_nonneg_right hδle hr0
      dsimp only [budget]
      linarith only [hy, hh]
    have hcompare :
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A y y r t : ℝ) - σ * ((r : ℝ) - t) +
          7 * (δ : ℝ) * r / σ ≤ budget := by
      dsimp only [budget]
      linarith only [hcost]
    refine ⟨⌊budget⌋₊, ?_, Nat.floor_le hbudget⟩
    exact hthree.trans (ENat.natCast_le_natCast.mpr (Nat.floor_le_floor hcompare))
  · intro hT
    have hII : ∀ s : ℕ, t ≤ s → s ≤ r →
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          A y y r s : ℝ) ≤ σ * ((r : ℝ) - s) + (δ : ℝ) * r := by
      intro s hts hsr
      have ht := hT.2 s hts hsr
      have hu := hU r s hsr
      simp only [pinnedDistancePrecisionProfile] at ht
      linarith only [ht, hu, hUbound]
    have hthree := h24 σ t r hσ hσ1 htr hrt hR24 hI hII
    exact hthree.trans (ENat.natCast_le_natCast.mpr (Nat.floor_le_floor hcost))

/-- A constant spatial word may replace an arbitrary spatial word in
a distance condition at a single additive cost, uniformly in the
output word and the scalar condition. Project out the scalar word,
then pay for the two fixed advice words (Fiedler–Stull, Lemma 22). -/
private theorem spatial_condition_replacement_cost (B : Set ℕ) (q : BitString) :
    ∃ c : ℕ, ∀ u v w : BitString,
      oraclePrefixComplexityNat B u (pairCode (pairCode v w) []) ≤
        oraclePrefixComplexityNat B u (pairCode (pairCode v q) []) + c := by
  obtain ⟨cDrop, hDrop⟩ :=
    oracle_condition_map_le B decodeFirst decodeFirst_computable
  obtain ⟨cAdvice, hAdvice⟩ := oracle_conditional_remove_short_info B
  refine ⟨cDrop + cDrop + oracleComplexity B q + cAdvice +
    oracleComplexity B [] + cAdvice, ?_⟩
  intro u v w
  have h₁ :
      oraclePrefixComplexityNat B u (pairCode (pairCode v w) []) ≤
        oraclePrefixComplexityNat B u (pairCode v w) + cDrop := by
    simpa only [decodeFirst_pairCode] using
      hDrop u (pairCode (pairCode v w) [])
  have h₂ :
      oraclePrefixComplexityNat B u (pairCode v w) ≤
        oraclePrefixComplexityNat B u v + cDrop := by
    simpa only [decodeFirst_pairCode] using hDrop u (pairCode v w)
  have h₃ :
      oraclePrefixComplexityNat B u v ≤
        oraclePrefixComplexityNat B u (pairCode v q) +
          oracleComplexity B q + cAdvice :=
    hAdvice u v q
  have h₄ :
      oraclePrefixComplexityNat B u (pairCode v q) ≤
        oraclePrefixComplexityNat B u (pairCode (pairCode v q) []) +
          oracleComplexity B [] + cAdvice :=
    hAdvice u (pairCode v q) []
  omega

/-- A fixed spatial condition centre may be supplied as finite advice,
preserving the scalar centre and paying only a constant in prefix
complexity. This is the bounded-coarse-precision case of
Fiedler–Stull (2408.00889), Lemma 22. -/
private theorem stullThreePrecisionComplexity_constant_spatial_center
    (B : Set ℕ) (y : PlanePoint) (T : ℕ) :
    ∃ c : ℕ, ∀ (d : ℝ) (b r t M : ℕ),
      stullThreePrecisionComplexity B y d b r T [] ≤ (M : ENat) →
      stullThreePrecisionComplexity B y d b r t [] ≤ ((M + c : ℕ) : ENat) := by
  let j₀ := euclideanPointIndex y T
  have hj₀ : dist ((euclideanPresentation 2).ι j₀) y < dyadicRadius T :=
    euclideanPointIndex_spec y T
  let q : BitString := natBits (euclideanCanonicalIndex 2 j₀)
  obtain ⟨c, hc⟩ := spatial_condition_replacement_cost B q
  refine ⟨c, ?_⟩
  intro d b r t M hM
  unfold stullThreePrecisionComplexity
  refine iSup₂_le fun j _ => iSup₂_le fun k hk => ?_
  obtain ⟨i, hi, hiK⟩ :=
    stullThreePrecisionComplexity_output_at_approximations
      B y d b r T M [] hM j₀ k hj₀ hk
  refine iInf₂_le_of_le i hi ?_
  let u : BitString := natBits (euclideanCanonicalIndex 2 i)
  let v : BitString := natBits (euclideanCanonicalIndex 1 k)
  let w : BitString := natBits (euclideanCanonicalIndex 2 j)
  change oraclePrefixComplexityNat B u (pairCode (pairCode v q) []) ≤ M at hiK
  have hK : oraclePrefixComplexityNat B u (pairCode (pairCode v w) []) ≤ M + c :=
    (hc u v w).trans (Nat.add_le_add_right hiK c)
  change (oraclePrefixComplexityNat B u (pairCode (pairCode v w) []) : ENat) ≤
    ((M + c : ℕ) : ENat)
  exact ENat.natCast_le_natCast.mpr hK

/-- Fiedler–Stull (2408.00889), Lemma 22, with a threshold only on the
right endpoint. Given the fine distance and any coarse spatial centre,
the pinned reconstruction costs at most `r - t + ε r` bits, including
when the coarse precision is bounded or zero. -/
theorem fiedlerStull2408_lemma22_large_right
    (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ t r : ℕ, R ≤ r → t ≤ r →
      stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y
        (dist x y) r r t [] ≤ (⌊((r : ℝ)-t)+ε*r⌋₊ : ℕ) := by
  have hεhalf : 0 < ε / 2 := by positivity
  obtain ⟨T, hT⟩ := fiedlerStull2408_lemma22 A x y hxy hεhalf
  obtain ⟨c, hc⟩ :=
    stullThreePrecisionComplexity_constant_spatial_center
      (oracleJoin A (pointOracle x)) y T
  obtain ⟨R₀, hR₀⟩ :=
    eventually_logarithmic_precision_bound (c : ℝ) (ε / 2) hεhalf
  refine ⟨max T R₀, ?_⟩
  intro t r hR htr
  have hrT : T ≤ r := (le_max_left T R₀).trans hR
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hhalf : 0 ≤ ε / 2 * (r : ℝ) := mul_nonneg hεhalf.le hr0
  by_cases ht : T ≤ t
  · have hthree := hT t r ht htr
    refine hthree.trans (ENat.natCast_le_natCast.mpr (Nat.floor_le_floor ?_))
    linarith only [hhalf]
  · have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith only [hr0])
    have hcost : (c : ℝ) ≤ ε / 2 * r := by
      have hh := hR₀ r ((le_max_right T R₀).trans hR)
      have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) c) hlog
      linarith only [hh, hn]
    have hrTreal : (T : ℝ) ≤ r := by exact_mod_cast hrT
    have htT : t ≤ T := by omega
    have htTreal : (t : ℝ) ≤ T := by exact_mod_cast htT
    let M := ⌊((r : ℝ) - T) + ε / 2 * r⌋₊
    have hMreal : (M : ℝ) ≤ ((r : ℝ) - T) + ε / 2 * r :=
      Nat.floor_le (add_nonneg (sub_nonneg.mpr hrTreal) hhalf)
    have hthree := hc (dist x y) r r t M (hT T r le_rfl hrT)
    refine hthree.trans (ENat.natCast_le_natCast.mpr (Nat.le_floor ?_))
    push_cast
    linarith only [hMreal, hcost, htTreal]

end

end Kolmogorov.PointToSet
