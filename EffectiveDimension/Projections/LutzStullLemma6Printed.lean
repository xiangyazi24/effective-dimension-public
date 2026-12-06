/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.LutzStullLemma6
import EffectiveDimension.Euclidean.SelfChainUniform
import EffectiveDimension.Projections.ConditionalOracleSimulation
import EffectiveDimension.Oracle.LiteralLength
import EffectiveDimension.Euclidean.PointChainComparison
import EffectiveDimension.Dimension.KaryCoverSearch
import EffectiveDimension.Projections.FibrePointAtScale

/-! # Lutz–Stull, Lemma 3.1: the printed coefficient `n ε / δ`

Source: Lutz–Stull, *Projection Theorems Using Effective Dimension*,
arXiv:1711.02124v2, Lemma 3.1, pp. 7–8.

The proof in `LutzStullLemma6` refines the first-hit centre to precision
`r` inside a slab, which costs `(n-1) (r-s)` bits and gives the coefficient
`2 (n-1) ε / δ`. Here the first hit is used only at the coarse precision
`s = r - ⌈W/δ⌉` when that scale is admissible, and the step from `s` to `r`
is paid by the growth of the complexity of `z` itself. That growth is bounded
by hypothesis (ii) applied at a fibre point built at scale `s`
(`fibrePoint_at_scale`).

The formal theorem obtains the exact printed linear coefficient for fixed
base oracle `B`, fixed conclusion oracle `O`, and fixed `δ > 0`. Its
logarithmic error constant may depend on `B, O, δ` as well as `z, e, n`.
The stronger uniformity in the printed lemma, whose logarithmic constant
depends only on `z, e, n`, is not established here.
-/

namespace Kolmogorov.PointToSet

open scoped Computability RealInnerProductSpace

/-! ## Coarse recovery from the first hit -/

/-- Coarse first-hit recovery for Lutz–Stull, Lemma 3.1
(arXiv:1711.02124v2, pp. 7–8).

Put `L = log₂(r+2)` and `W = (α+β)r + (J+C+D)(L+1)`, where `C`
is the uniform logarithmic cost in the first-hit fibre estimate.
Assume the stated unit-direction and rational-query approximations, the
rational search-centre and fine-radius bounds, and that `word` is a search
output relative to `B` with advice `σ`. The search budget is at most
`(η+α)r + J(L+1)`, and every stated same-fibre annular competitor at
index `k` has advised `B`-complexity at least
`ηr + δ(r-k) - βr - D(L+1)` at precision `r`.
Under these hypotheses and the stated sign restrictions, if `s ≤ r`
and `W ≤ δ(r-s)`, the advised precision-`s` complexity of `z`
relative to `A` with advice `τ` is at most the oracle prefix complexity
of `word` relative to `A` with advice `τ`, plus `E(L+1)`.
The inequality on `W` alone is not a recovery hypothesis. -/
theorem fibreSearchOutput_coarse_recovery
    (d : ℕ) (hd : 0 < d) (B A : Set ℕ)
    (c : Fin d → ℚ) (M : ℚ) (hM : 0 ≤ M) :
    ∃ C E : ℝ, 0 ≤ C ∧ 0 ≤ E ∧
      ∀ (v : Fin d → ℚ) (t : ℚ) (r s : ℕ) (σ τ word : BitString) (budget : ℕ)
        (e z : EuclideanSpace ℝ (Fin d)) (η α β δ J D : ℝ),
      let L := Real.logb 2 ((r : ℝ) + 2)
      ‖e‖ = 1 →
      dist (rationalEuclideanPoint v) e ≤ dyadicRadius r →
      |inner ℝ e z - (t : ℝ)| < dyadicRadius r →
      dist (rationalEuclideanPoint c) z < 1/8 →
      ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2) * dyadicRadius r ≤ 1/2 →
      word ∈ fibreSearchOutput d B c M σ (fibreSearchQuery v t r) budget →
      0 < δ → 0 ≤ α → 0 ≤ β → 0 ≤ J → 0 ≤ D →
      (budget : ℝ) ≤ (η + α) * (r : ℝ) + J * L + J →
      (∀ (w : EuclideanSpace ℝ (Fin d)) (k : ℕ), 1 ≤ k → k ≤ r →
        inner ℝ e w = inner ℝ e z →
        dist w z < 1 → dyadicRadius k ≤ dist z w → dist z w < dyadicRadius (k - 1) →
        η * (r : ℝ) + δ * ((r - k : ℕ) : ℝ) - β * (r : ℝ) - (D * L + D) ≤
          (advisedPrecisionComplexityNat d B w r σ : ℝ)) →
      s ≤ r →
      (α + β) * (r : ℝ) + (J + C + D) * L + (J + C + D) ≤ δ * ((r - s : ℕ) : ℝ) →
      (advisedPrecisionComplexityNat d A z s τ : ℝ) ≤
        (oraclePrefixComplexityNat A word τ : ℝ) + E * L + E := by
  have hMr : (0 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨C, hC, hcost⟩ := fibreSearchOutput_exact_cost d hd B c M hMr
  let Q : ℝ := (M : ℝ) + ‖rationalEuclideanPoint c‖ + 2
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    linarith only [hMr, norm_nonneg (rationalEuclideanPoint c)]
  obtain ⟨k, hk⟩ := advisedPrecisionComplexityNat_le_coarse_rationalCode d hd A (Q + 2)
  let f : BitString → BitString :=
    fun s => rationalEuclideanVectorCode d (rationalEuclideanVectorDecode d s)
  have hf : Computable f :=
    (rationalEuclideanVectorCode_computable d).comp (rationalEuclideanVectorDecode_computable d)
  obtain ⟨a, ha⟩ := oracle_output_map_le A f hf
  refine ⟨C, |k| + (a : ℝ), hC, by positivity, ?_⟩
  intro v t r s σ τ word budget e z η α β δ J D
  dsimp only
  intro he hv ht hc hsmall hw hδ hα hβ hJ hD hup hlo hsr hWs
  obtain ⟨w, hproj, hdist, hbudget⟩ := hcost v t r σ word budget e z he hv ht hw
  obtain ⟨hcoarse, _⟩ := (fibreSearchTest_query_iff d c v M t r word).1
    (fibreSearchOutput_sound d B c M σ (fibreSearchQuery v t r) budget word hw).1
  let p := rationalEuclideanVectorDecode d word
  have hwp : dist w (rationalEuclideanPoint p) ≤ 1/2 := by
    rw [dist_comm]
    exact hdist.trans hsmall
  have hunit : dist w z < 1 := by
    linarith only [dist_triangle w (rationalEuclideanPoint p) z,
      dist_triangle (rationalEuclideanPoint p) (rationalEuclideanPoint c) z, hwp, hcoarse, hc]
  let L := Real.logb 2 ((r : ℝ) + 2)
  let W := (α + β) * (r : ℝ) + (J + C + D) * L + (J + C + D)
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hcoef : 0 ≤ J + C + D := by linarith only [hJ, hC, hD]
  have hW : 0 ≤ W :=
    add_nonneg (add_nonneg
      (mul_nonneg (add_nonneg hα hβ) (Nat.cast_nonneg r)) (mul_nonneg hcoef hL)) hcoef
  have hann : ∀ k : ℕ, 1 ≤ k → k ≤ r → dyadicRadius k ≤ dist z w →
      dist z w < dyadicRadius (k - 1) → δ * ((r - k : ℕ) : ℝ) ≤ W := by
    intro k hk hkr hlo' hhi'
    dsimp [W, L]
    linarith only [hbudget, hup, hlo w k hk hkr hproj hunit hlo' hhi']
  obtain ⟨s₁, hs₁r, hs₁, hpz⟩ := fibreCentre_coarse_scale z w p r Q δ W hQ hW
    (by simpa only [dist_comm] using hunit) hdist hann
  -- the hit scale is at least the target scale
  have hcmp : ((r - s₁ : ℕ) : ℝ) ≤ ((r - s : ℕ) : ℝ) :=
    le_of_mul_le_mul_left (hs₁.trans hWs) hδ
  have hss₁ : s ≤ s₁ := by
    have : r - s₁ ≤ r - s := by exact_mod_cast hcmp
    omega
  have hps : dist (rationalEuclideanPoint p) z ≤ (Q + 2) * dyadicRadius s :=
    hpz.trans (mul_le_mul_of_nonneg_left (dyadicRadius_antitone hss₁) (by linarith only [hQ]))
  have hco := hk τ z p s s le_rfl hps
  have hcode : (oraclePrefixComplexityNat A (rationalEuclideanVectorCode d p) τ : ℝ) ≤
      (oraclePrefixComplexityNat A word τ : ℝ) + a := by
    exact_mod_cast ha word τ
  have hlogs : Real.logb 2 ((s : ℝ) + 2) ≤ L := by
    have : (s : ℝ) ≤ r := by exact_mod_cast hsr
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hkL : k * Real.logb 2 ((s : ℝ) + 2) ≤ |k| * L := by
    have h0 : 0 ≤ Real.logb 2 ((s : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) s])
    calc k * Real.logb 2 ((s : ℝ) + 2) ≤ |k| * Real.logb 2 ((s : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self k) h0
      _ ≤ |k| * L := mul_le_mul_of_nonneg_left hlogs (abs_nonneg k)
  change _ ≤ _ + (|k| + (a : ℝ)) * L + (|k| + (a : ℝ))
  have hsub : ((s : ℝ) - s) = 0 := sub_self _
  rw [hsub, mul_zero, add_zero] at hco
  nlinarith [le_abs_self k, mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hL]

/-- Conditional scalar coarse recovery for Lutz–Stull, Lemma 3.1
(arXiv:1711.02124v2, pp. 7–8). With `L = log₂(r+2)` and
`W = (α+β)r + (J+C+D)(L+1)`, the source upper-cost and same-fibre
annular lower-cost assumptions with common advice `σ`, the oracle and
geometric hypotheses, and `s ≤ r`, `W ≤ δ(r-s)` give an advised
precision-`s` description of `z` relative to `O`, with the supplied
condition centre `j` paired with `σ). Its cost is at most the advised
conditional precision complexity of the scalar projection at precision
`r` given `z` at precision `a`, with advice `σ`, plus `E(L+1)`. -/
theorem fibreScalar_coarse_recovery {d : ℕ} (hd : 0 < d) (B O : Set ℕ)
    (hBO : charOracle B ≤ᵀ charOracle O)
    (e z : EuclideanSpace ℝ (Fin d))
    (he : ‖e‖ = 1) (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (c : Fin d → ℚ) (M : ℚ)
    (hc : dist (rationalEuclideanPoint c) z < 1/8)
    (hM : ‖rationalEuclideanPoint c‖ + 3 ≤ (M : ℝ)) :
    ∃ C E : ℝ, 0 ≤ C ∧ 0 ≤ E ∧
      ∀ (σ : BitString) (r s a j : ℕ) (η α β δ J D : ℝ),
        let L := Real.logb 2 ((r : ℝ) + 2)
        dyadicRadius r ≤ 1/8 →
        ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2) * dyadicRadius r ≤ 1/2 →
        dist ((euclideanPresentation d).ι j) z < dyadicRadius a →
        0 < δ → 0 ≤ α → 0 ≤ β → 0 ≤ J → 0 ≤ D →
        (advisedPrecisionComplexityNat d B z r σ : ℝ) ≤
          (η + α) * (r : ℝ) + J * L + J →
        (∀ (w : EuclideanSpace ℝ (Fin d)) (k : ℕ), 1 ≤ k → k ≤ r →
          inner ℝ e w = inner ℝ e z →
          dist w z < 1 → dyadicRadius k ≤ dist z w → dist z w < dyadicRadius (k - 1) →
          η * (r : ℝ) + δ * ((r - k : ℕ) : ℝ) - β * (r : ℝ) - (D * L + D) ≤
            (advisedPrecisionComplexityNat d B w r σ : ℝ)) →
        s ≤ r →
        (α + β) * (r : ℝ) + (J + C + D) * L + (J + C + D) ≤ δ * ((r - s : ℕ) : ℝ) →
        (advisedPrecisionComplexityNat d O z s
          (pairCode (natBits (euclideanCanonicalIndex d j)) σ) : ℝ) ≤
          (advisedConditionalPrecisionComplexityNat 1 d (by decide) hd O
            (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) z r a σ : ℝ) +
          E * L + E := by
  have hM0 : (0 : ℚ) ≤ M := by
    have : (0 : ℝ) ≤ M := by linarith only [hM, norm_nonneg (rationalEuclideanPoint c)]
    exact_mod_cast this
  obtain ⟨C, E, hC, hE, href⟩ := fibreSearchOutput_coarse_recovery d hd B O c M hM0
  obtain ⟨Q, hquery⟩ := fibreQuery_from_scalar_maxMin hd B O hBO e z he heO c M hc hM
  let E' : ℝ := E + 6 + |Q|
  refine ⟨C, E', hC, by dsimp only [E']; positivity, ?_⟩
  intro σ r s a j η α β δ J D
  dsimp only
  intro hr hsmall hj hδ hα hβ hJ hD hup hlo hsr hWs
  obtain ⟨v, t, word, hv, ht, hw, hdesc⟩ := hquery σ r a j hr hj
  have h' := href v t r s σ (pairCode (natBits (euclideanCanonicalIndex d j)) σ) word _ e z
    η α β δ J D he hv.le ht hc hsmall hw hδ hα hβ hJ hD hup hlo hsr hWs
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  change _ ≤ _ + E' * Real.logb 2 ((r : ℝ) + 2) + E'
  dsimp only [E']
  linarith only [h', hdesc, le_abs_self Q, mul_nonneg (abs_nonneg Q) hlog]

/-- Scalar coarse recovery without a supplied precision-condition centre,
for Lutz–Stull, Lemma 3.1 (arXiv:1711.02124v2, pp. 7–8).

Put `L = log₂(r+2)` and `W = (α+β)r + (J+C+D)(L+1)`.
Write `K^O_s(z; σ)` for the advised precision complexity, and similarly
for the scalar projection and for the base oracle `B`. Assume the
stated oracle reductions and unit-direction hypothesis, the fixed
rational search-centre and bound `c, M`, the fine-radius restrictions
`2^(-r) ≤ 1/8` and `(M + ‖c‖ + 2) 2^(-r) ≤ 1/2` (using the
real point represented by `c`), and the stated sign restrictions.
The upper source cost is `K^B_r(z; σ) ≤ (η+α)r + J(L+1)`.
For each same-fibre competitor `w` in the stated annulus of index
`1 ≤ k ≤ r`, the lower cost is
`K^B_r(w; σ) ≥ ηr + δ(r-k) - βr - D(L+1)`.
If also `s ≤ r` and `W ≤ δ(r-s)`, then
`K^O_s(z; σ) ≤ K^O_r(e·z; σ) + E(L+1)`, uniformly over the common
advice `σ`. The fixed parameters determine the recovery constants.

Centre-free means that the externally supplied precision-condition
centre `j` is eliminated, not that the fixed rational search centre
`c` or its hypotheses are removed. -/
theorem fibreScalar_coarse_recovery_centreFree {d : ℕ}
    (hd : 0 < d) (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O)
    (e z : EuclideanSpace ℝ (Fin d))
    (he : ‖e‖ = 1) (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (c : Fin d → ℚ) (M : ℚ)
    (hc : dist (rationalEuclideanPoint c) z < 1/8)
    (hM : ‖rationalEuclideanPoint c‖ + 3 ≤ (M : ℝ)) :
    ∃ C E : ℝ, 0 ≤ C ∧ 0 ≤ E ∧
      ∀ (σ : BitString) (r s : ℕ) (η α β δ J D : ℝ),
        let L := Real.logb 2 ((r : ℝ) + 2)
        dyadicRadius r ≤ 1/8 →
        ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2) * dyadicRadius r ≤ 1/2 →
        0 < δ → 0 ≤ α → 0 ≤ β → 0 ≤ J → 0 ≤ D →
        (advisedPrecisionComplexityNat d B z r σ : ℝ) ≤
          (η + α) * (r : ℝ) + J * L + J →
        (∀ (w : EuclideanSpace ℝ (Fin d)) (k : ℕ), 1 ≤ k → k ≤ r →
          inner ℝ e w = inner ℝ e z →
          dist w z < 1 → dyadicRadius k ≤ dist z w → dist z w < dyadicRadius (k - 1) →
          η * (r : ℝ) + δ * ((r - k : ℕ) : ℝ) - β * (r : ℝ) - (D * L + D) ≤
            (advisedPrecisionComplexityNat d B w r σ : ℝ)) →
        s ≤ r →
        (α + β) * (r : ℝ) + (J + C + D) * L + (J + C + D) ≤ δ * ((r - s : ℕ) : ℝ) →
        (advisedPrecisionComplexityNat d O z s σ : ℝ) ≤
          (advisedPrecisionComplexityNat 1 O
            (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) r σ : ℝ) + E * L + E := by
  obtain ⟨C, E, hC, hE, href⟩ := fibreScalar_coarse_recovery hd B O hBO e z he heO c M hc hM
  let j := euclideanPointIndex z 0
  have hj : dist ((euclideanPresentation d).ι j) z < dyadicRadius 0 :=
    euclideanPointIndex_spec z 0
  obtain ⟨a, ha⟩ := advisedPrecisionComplexityNat_fix_condition O
    (natBits (euclideanCanonicalIndex d j))
  obtain ⟨b, hb⟩ :=
    advisedConditionalPrecisionComplexityNat_le_advisedPrecisionComplexityNat_uniform O
  let F := E + (a : ℝ) + (b : ℝ)
  refine ⟨C, F, hC, by dsimp [F]; positivity, ?_⟩
  intro σ r s η α β δ J D
  dsimp only
  intro hr hsmall hδ hα hβ hJ hD hup hlo hsr hWs
  have h := href σ r s 0 j η α β δ J D hr hsmall hj hδ hα hβ hJ hD hup hlo hsr hWs
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)
  have ha' : (advisedPrecisionComplexityNat d O z s σ : ℝ) ≤
      (advisedPrecisionComplexityNat d O z s
        (pairCode (natBits (euclideanCanonicalIndex d j)) σ) : ℝ) + a := by
    exact_mod_cast ha d z s σ
  have hb' : (advisedConditionalPrecisionComplexityNat 1 d (by decide) hd O y z r 0 σ : ℝ) ≤
      (advisedPrecisionComplexityNat 1 O y r σ : ℝ) + b := by
    exact_mod_cast hb 1 d (by decide) hd y z r 0 σ
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  change _ ≤ (advisedPrecisionComplexityNat 1 O y r σ : ℝ) + F * _ + F
  dsimp only [F]
  linarith only [h, ha', hb',
    mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hlog,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hlog]

/-- Algebra for the large-error case in the finite-scale proof of
Lutz–Stull, Lemma 3.1 (arXiv:1711.02124v2, pp. 7–8): the four
stated error, fibre and slab inequalities bound the deficit `X` by
`n ε r / δ + (1+n/δ)G` when coarse recovery is unavailable. -/
theorem ls6p_regime2_alg (n δ ε r X G : ℝ) (hn : 2 ≤ n) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hr : 0 ≤ r) (hG : 0 ≤ G)
    (h1 : δ * r ≤ 2 * ε * r + G) (h2 : X ≤ 2 * ε * r + (1 - δ) * r + G)
    (h3 : X ≤ (n - 1) * r + G) (h4 : (δ - 1) * r ≤ ε * r + G) :
    X ≤ n * ε / δ * r + (1 + n / δ) * G := by
  have hE : 0 ≤ ε * r := mul_nonneg hε hr
  suffices hs : δ * X ≤ n * (ε * r) + (δ + n) * G by
    have h : n * ε / δ * r + (1 + n / δ) * G = (n * (ε * r) + (δ + n) * G) / δ := by
      field_simp
    rw [h, le_div_iff₀ hδ]
    linarith
  have hδX2 := mul_le_mul_of_nonneg_left h2 hδ.le
  have hδX3 := mul_le_mul_of_nonneg_left h3 hδ.le
  rcases le_or_gt δ 1 with hd1 | hd1
  · have hp := mul_nonneg (sub_nonneg.mpr hd1) (show 0 ≤ 2 * ε * r + G - δ * r by linarith)
    nlinarith
  rcases le_or_gt (2 * δ) n with hd2 | hd2
  · have hp := mul_nonneg (show 0 ≤ n - 2 * δ by linarith) hE
    have hp2 := mul_nonneg (show 0 ≤ δ - 1 by linarith) (mul_nonneg hδ.le hr)
    nlinarith
  rcases le_or_gt δ n with hd3 | hd3
  · rcases le_or_gt (δ * (n - 1) * r) (n * (ε * r)) with hu | hu
    · nlinarith
    · have H1 := mul_le_mul_of_nonneg_left hu.le (show 0 ≤ 2 * δ - n by linarith)
      have H2 := mul_nonneg (mul_nonneg (show 0 ≤ n - 2 by linarith)
        (show 0 ≤ n - δ by linarith)) (mul_nonneg hδ.le hr)
      have key : n * (2 * δ * (ε * r) + δ * (1 - δ) * r - n * (ε * r)) ≤ 0 := by nlinarith
      have key2 : 2 * δ * (ε * r) + δ * (1 - δ) * r - n * (ε * r) ≤ 0 := by
        by_contra hc
        push Not at hc
        have := mul_pos (show (0 : ℝ) < n by linarith) hc
        linarith
      nlinarith
  · have H := mul_nonneg (show 0 ≤ δ - n by linarith) hr
    have H4 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ n by linarith)
    nlinarith


/-! ## Finite-scale estimates for the printed coefficient -/


private theorem fibreAnnular_advised_bound {n : ℕ} (B : Set ℕ)
    (e z : EuclideanSpace ℝ (Fin n)) (δ ε η : ℝ) (r : ℕ) (hδ : 0 < δ)
    (hii : (∀ w : EuclideanSpace ℝ (Fin n), dist w z < 1 → inner ℝ e w = inner ℝ e z →
        0 < -Real.logb 2 (dist z w) → -Real.logb 2 (dist z w) ≤ r →
        (η - ε) * r + (r - -Real.logb 2 (dist z w)) * δ ≤
          (precisionComplexityNat (euclideanPresentation n) B w (dyadicRadius r) : ℝ))) :
    (∀ (w : EuclideanSpace ℝ (Fin n)) (k : ℕ), 1 ≤ k → k ≤ r →
        inner ℝ e w = inner ℝ e z → dist w z < 1 →
        dyadicRadius k ≤ dist z w → dist z w < dyadicRadius (k - 1) →
        η * (r : ℝ) + δ * ((r - k : ℕ) : ℝ) - ε * (r : ℝ) -
          (0 * Real.logb 2 ((r : ℝ) + 2) + 0) ≤
          (advisedPrecisionComplexityNat n B w r [] : ℝ)) := by
  intro w k hk hkr heq hw hlo hhi
  obtain ⟨ht1, ht2⟩ := neg_logb_mem_of_dyadicAnnulus hk hlo hhi
  have hkr' : (k : ℝ) ≤ r := by exact_mod_cast hkr
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := hii w hw heq (by linarith only [ht1, hk1]) (ht2.trans hkr')
  have hnil : (precisionComplexityNat (euclideanPresentation n) B w (dyadicRadius r) : ℝ) ≤
      (advisedPrecisionComplexityNat n B w r [] : ℝ) := by
    exact_mod_cast precisionComplexityNat_le_advisedPrecisionComplexityNat_nil n B w r
  rw [Nat.cast_sub hkr]
  have hmul : ((r : ℝ) - k) * δ ≤ (r - -Real.logb 2 (dist z w)) * δ :=
    mul_le_mul_of_nonneg_right (by linarith only [ht2]) hδ.le
  linarith only [h, hnil, hmul]

private theorem fibrePoint_complexity_lower {n : ℕ} (hn : 2 ≤ n) (B : Set ℕ)
    (e z : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    ∃ (s₀ : ℕ) (F : ℝ), 0 ≤ F ∧
      ∀ (δ ε η : ℝ) (r s : ℕ), 0 < δ → s₀ ≤ s → s ≤ r →
        (∀ w : EuclideanSpace ℝ (Fin n), dist w z < 1 → inner ℝ e w = inner ℝ e z →
        0 < -Real.logb 2 (dist z w) → -Real.logb 2 (dist z w) ≤ r →
        (η - ε) * r + (r - -Real.logb 2 (dist z w)) * δ ≤
          (precisionComplexityNat (euclideanPresentation n) B w (dyadicRadius r) : ℝ)) →
        (η - ε) * r + ((r : ℝ) - s) * δ ≤
          (precisionComplexityNat (euclideanPresentation n) B z (dyadicRadius s) : ℝ) + ((r : ℝ) - s) +
          F * (Real.logb 2 ((r : ℝ) + 2) + 1) := by
  obtain ⟨s₀, cf, hfib⟩ := fibrePoint_at_scale hn B e z he
  refine ⟨s₀, |cf|, abs_nonneg _, ?_⟩
  intro δ ε η r s hδ hs hsr hii
  obtain ⟨w, hwe, hlow, hw1, hwc⟩ := hfib r s hs hsr
  have hdpos : 0 < dist z w := lt_of_lt_of_le (dyadicRadius_pos s) hlow
  have hd1 : dist z w < 1 := by rw [dist_comm]; exact hw1
  have ht0 : 0 < -Real.logb 2 (dist z w) := by
    have h := Real.logb_neg (by norm_num : (1 : ℝ) < 2) hdpos hd1
    linarith only [h]
  have hts : -Real.logb 2 (dist z w) ≤ s := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (dyadicRadius_pos s) hlow
    have e1 := neg_logb_dyadicRadius s
    linarith only [h, e1]
  have hsrR : (s : ℝ) ≤ r := by exact_mod_cast hsr
  have h := hii w hw1 hwe ht0 (hts.trans hsrR)
  have hmono : ((r : ℝ) - s) * δ ≤ (r - -Real.logb 2 (dist z w)) * δ :=
    mul_le_mul_of_nonneg_right (by linarith only [hts]) hδ.le
  have ha := mul_le_mul_of_nonneg_right (le_abs_self cf) (capLogScale_nonneg r)
  linarith only [h, hwc, hmono, ha, le_abs_self cf]

private theorem selfChain_oracle_growth {n : ℕ} (hn : 0 < n) (B O : Set ℕ)
    (hBO : charOracle B ≤ᵀ charOracle O) (z : EuclideanSpace ℝ (Fin n)) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ r s : ℕ, s ≤ r →
      (precisionComplexityNat (euclideanPresentation n) O z (dyadicRadius r) : ℝ) ≤ (precisionComplexityNat (euclideanPresentation n) O z (dyadicRadius s) : ℝ) + (precisionComplexityNat (euclideanPresentation n) B z (dyadicRadius r) : ℝ) - (precisionComplexityNat (euclideanPresentation n) B z (dyadicRadius s) : ℝ) +
        T * (Real.logb 2 ((r : ℝ) + 2) + 1) := by
  obtain ⟨cO, hSO⟩ := euclideanSelfChain_uniform n hn O
  obtain ⟨cB, hSB⟩ := euclideanSelfChain_uniform n hn B
  obtain ⟨cm, hcm⟩ := conditionalPrecisionComplexityNat_mono_oracle B O hBO
  obtain ⟨lz, hlz⟩ : ∃ lz : ℝ, lz = 2 * Real.logb 2 (Real.logb 2 (‖z‖ + 2) + 1) :=
    ⟨_, rfl⟩
  let T : ℝ := |cO| + |cB| + (cm : ℝ) + 2 * |lz|
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  refine ⟨T, hT, ?_⟩
  intro r s hsr
  have h1 := (hSO z r s hsr).1
  have h2 := (hSB z r s hsr).2
  rw [← hlz] at h1 h2
  have h3 : (conditionalPrecisionComplexityNat n n hn hn O z z r s : ℝ) ≤
      (conditionalPrecisionComplexityNat n n hn hn B z z r s : ℝ) + cm := by
    exact_mod_cast hcm n n hn hn r s z z
  have hL := capLogScale_nonneg r
  have a1 : cO * Real.logb 2 ((r : ℝ) + 2) ≤
      |cO| * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hL
  have a2 : cB * Real.logb 2 ((r : ℝ) + 2) ≤
      |cB| * Real.logb 2 ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hL
  dsimp only [T]
  linarith only [h1, h2, h3, a1, a2, le_abs_self cO, le_abs_self cB, le_abs_self lz,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) cm) hL,
    mul_nonneg (abs_nonneg lz) hL]

private theorem fibreScalar_printed_recovery_bounds {n : ℕ} (hn : 0 < n) (B O : Set ℕ)
    (hBO : charOracle B ≤ᵀ charOracle O)
    (e z : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1)
    (heO : charOracle (pointOracle e) ≤ᵀ charOracle O) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (R₀ : ℕ) (C E S : ℝ), 0 ≤ C ∧ 0 ≤ E ∧ 0 ≤ S ∧
      ∀ (ε η : ℝ) (r : ℕ), R₀ ≤ r → 0 ≤ ε →
        (precisionComplexityNat (euclideanPresentation n) B z (dyadicRadius r) : ℝ) ≤ (η + ε) * r →
        (∀ w : EuclideanSpace ℝ (Fin n), dist w z < 1 → inner ℝ e w = inner ℝ e z →
        0 < -Real.logb 2 (dist z w) → -Real.logb 2 (dist z w) ≤ r →
        (η - ε) * r + (r - -Real.logb 2 (dist z w)) * δ ≤
          (precisionComplexityNat (euclideanPresentation n) B w (dyadicRadius r) : ℝ)) →
        (∀ s : ℕ, s ≤ r →
          2 * ε * (r : ℝ) + C * (Real.logb 2 ((r : ℝ) + 2) + 1) ≤
            δ * ((r - s : ℕ) : ℝ) →
          (precisionComplexityNat (euclideanPresentation n) O z (dyadicRadius s) : ℝ) ≤ (precisionComplexityNat (euclideanPresentation 1) O
          (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) (dyadicRadius r) : ℝ) + E * (Real.logb 2 ((r : ℝ) + 2) + 1)) ∧
        ((precisionComplexityNat (euclideanPresentation n) O z (dyadicRadius r) : ℝ) ≤ (precisionComplexityNat (euclideanPresentation 1) O
          (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) (dyadicRadius r) : ℝ) + ((n : ℝ) - 1) * r +
          S * (Real.logb 2 ((r : ℝ) + 2) + 1)) := by
  let c₀ : Fin n → ℚ := slabDirectionCentre z 3
  have hc₀ : dist (rationalEuclideanPoint c₀) z < 1/8 := by
    have h := slabDirectionCentre_dist z 3
    have h3 : dyadicRadius 3 = 1/8 := by norm_num [dyadicRadius]
    rwa [h3] at h
  obtain ⟨M, hM⟩ := exists_rat_gt (‖rationalEuclideanPoint c₀‖ + 3)
  obtain ⟨Z, hZ⟩ := exists_rat_gt ‖z‖
  obtain ⟨Cc, Ec, hCc, hEc, hcoarse⟩ := fibreScalar_coarse_recovery_centreFree hn B O hBO
    e z he heO c₀ M hc₀ hM.le
  obtain ⟨Cs, Es, _, hEs, hslab⟩ := fibreScalar_slab_refinement_centreFree hn B O hBO
    e z he heO c₀ M Z hZ.le hc₀ hM.le
  obtain ⟨J₀, hJ₀⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat n B
  obtain ⟨J₁, hJ₁⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat 1 O
  have hMpos : 0 < (M : ℝ) + ‖rationalEuclideanPoint c₀‖ + 2 := by
    linarith only [hM, norm_nonneg (rationalEuclideanPoint c₀)]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let ρ : ℝ := min (1/8) (min (1/2 / ((M : ℝ) + ‖rationalEuclideanPoint c₀‖ + 2))
    (1 / (2 * (n : ℝ))))
  have hρ : 0 < ρ := by
    dsimp only [ρ]
    refine lt_min (by norm_num) (lt_min (div_pos (by norm_num) hMpos) (by positivity))
  obtain ⟨r₀, hr₀⟩ := exists_dyadicRadius_lt hρ
  refine ⟨r₀, (J₀ : ℝ) + Cc, Ec + (J₁ : ℝ), Es + (J₁ : ℝ),
    by positivity, by positivity, by positivity, ?_⟩
  intro ε η r hr₀r hε hi hii
  have hrad : dyadicRadius r < ρ := (dyadicRadius_antitone hr₀r).trans_lt hr₀
  have hr8 : dyadicRadius r ≤ 1/8 := hrad.le.trans (min_le_left _ _)
  have hsmall : ((M : ℝ) + ‖rationalEuclideanPoint c₀‖ + 2) * dyadicRadius r ≤ 1/2 := by
    have h := hrad.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ hMpos] at h
    linarith only [h]
  have hr2 : 2 * (n : ℝ) * dyadicRadius r ≤ 1 := by
    have h := hrad.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h]
  have hL := capLogScale_nonneg r
  have hJ₁L := mul_nonneg (Nat.cast_nonneg (α := ℝ) J₁) hL
  have hup : (advisedPrecisionComplexityNat n B z r [] : ℝ) ≤
      (η + ε) * (r : ℝ) + (J₀ : ℝ) * Real.logb 2 ((r : ℝ) + 2) + J₀ := by
    have h' : (advisedPrecisionComplexityNat n B z r [] : ℝ) ≤ (precisionComplexityNat (euclideanPresentation n) B z (dyadicRadius r) : ℝ) + J₀ := by
      exact_mod_cast hJ₀ [] z r
    linarith only [h', hi, mul_nonneg (Nat.cast_nonneg (α := ℝ) J₀) hL]
  have hann := fibreAnnular_advised_bound B e z δ ε η r hδ hii
  have hhi : (advisedPrecisionComplexityNat 1 O
      (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) r [] : ℝ) ≤ (precisionComplexityNat (euclideanPresentation 1) O
          (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) (dyadicRadius r) : ℝ) + J₁ := by
    exact_mod_cast hJ₁ [] _ r
  constructor
  · intro s hsr hW
    have hW' : (ε + ε) * (r : ℝ) + ((J₀ : ℝ) + Cc + 0) * Real.logb 2 ((r : ℝ) + 2) +
        ((J₀ : ℝ) + Cc + 0) ≤ δ * ((r - s : ℕ) : ℝ) := by
      linarith only [hW]
    have h := hcoarse [] r s η ε ε δ J₀ 0 hr8 hsmall hδ hε hε (Nat.cast_nonneg _) le_rfl
      hup hann hsr hW'
    have hlo : (precisionComplexityNat (euclideanPresentation n) O z (dyadicRadius s) : ℝ) ≤ (advisedPrecisionComplexityNat n O z s [] : ℝ) := by
      exact_mod_cast precisionComplexityNat_le_advisedPrecisionComplexityNat_nil n O z s
    linarith only [h, hlo, hhi, hJ₁L]
  · have h := hslab [] r η ε ε δ J₀ 0 hr8 hsmall hr2 hδ hε hε (Nat.cast_nonneg _) le_rfl hup hann
    have hlo : (precisionComplexityNat (euclideanPresentation n) O z (dyadicRadius r) : ℝ) ≤ (advisedPrecisionComplexityNat n O z r [] : ℝ) := by
      exact_mod_cast precisionComplexityNat_le_advisedPrecisionComplexityNat_nil n O z r
    have hmin := mul_le_mul_of_nonneg_left
      (min_le_right (((ε + ε) * (r : ℝ) + ((J₀ : ℝ) + Cs + 0) * Real.logb 2 ((r : ℝ) + 2) +
        ((J₀ : ℝ) + Cs + 0)) / δ) (r : ℝ)) (show 0 ≤ (n : ℝ) - 1 by linarith only [hnR])
    linarith only [h, hlo, hhi, hmin, hJ₁L]

private theorem printedCoefficient_ceil_error (δ W : ℝ) (N : ℕ)
    (hlo : W / δ ≤ N) (hhi : (N : ℝ) < W / δ + 1) :
    (1 - δ) * (N : ℝ) ≤ (1 - δ) * (W / δ) + |1 - δ| := by
  have h0 : 0 ≤ (N : ℝ) - W / δ := by linarith only [hlo]
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self (1 - δ)) h0
  have h2 : |1 - δ| * ((N : ℝ) - W / δ) ≤ |1 - δ| :=
    mul_le_of_le_one_right (abs_nonneg _) (by linarith only [hhi])
  linarith only [h1, h2]

private theorem printedCoefficient_coarse_algebra
    (n δ ε r H C E F T X W : ℝ) (N : ℕ)
    (hn : 2 ≤ n) (hδ : 0 < δ) (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hH : 1 ≤ H) (hC : 0 ≤ C)
    (hW : W = 2 * ε * r + C * H)
    (hlo : W / δ ≤ N) (hhi : (N : ℝ) < W / δ + 1)
    (hX : X ≤ 2 * ε * r + (1 - δ) * (N : ℝ) + (E + F + T) * H) :
    X ≤ n * ε / δ * r + (|1 - δ| / δ * C + |1 - δ| + E + F + T) * H := by
  have hfrac := printedCoefficient_ceil_error δ W N hlo hhi
  have hid : 2 * ε * r + (1 - δ) * (W / δ) =
      2 * ε * r / δ + (1 - δ) / δ * C * H := by
    rw [hW]
    field_simp [hδ.ne']
    ring
  have habs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self (1 - δ)) hδ.le) hC)
    (show 0 ≤ H by linarith only [hH])
  have hround : |1 - δ| ≤ |1 - δ| * H := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hH (abs_nonneg (1 - δ))
  have h2n : 2 * ε * r / δ ≤ n * ε / δ * r := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hn hε) hr
    calc
      2 * ε * r / δ ≤ n * ε * r / δ := div_le_div_of_nonneg_right h hδ.le
      _ = n * ε / δ * r := by ring
  linarith only [hfrac, hid, habs, hround, h2n, hX]

private theorem printedCoefficient_scale_bound
    (n δ ε η : ℝ) (r s₀ : ℕ) (Bz Oz : ℕ → ℝ)
    (P H C E S F T : ℝ)
    (hn : 2 ≤ n) (hδ : 0 < δ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hs₀r : s₀ ≤ r) (hH : 1 ≤ H)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hS : 0 ≤ S) (hF : 0 ≤ F) (hT : 0 ≤ T)
    (hB₀ : 0 ≤ Bz s₀) (hO₀ : 0 ≤ Oz s₀) (hP : 0 ≤ P)
    (hi : Bz r ≤ (η + ε) * r)
    (hfib : ∀ s : ℕ, s₀ ≤ s → s ≤ r →
      (η - ε) * r + ((r : ℝ) - s) * δ ≤ Bz s + ((r : ℝ) - s) + F * H)
    (hself : ∀ s : ℕ, s ≤ r →
      Oz r ≤ Oz s + Bz r - Bz s + T * H)
    (hcoarse : ∀ s : ℕ, s ≤ r →
      2 * ε * (r : ℝ) + C * H ≤ δ * ((r - s : ℕ) : ℝ) →
      Oz s ≤ P + E * H)
    (hslab : Oz r ≤ P + (n - 1) * r + S * H) :
    let G := C + |1 - δ| / δ * C + |1 - δ| + δ * ((s₀ : ℝ) + 1) +
      |1 - δ| * (s₀ : ℝ) + Bz s₀ + Oz s₀ + F + T + E + S
    Oz r - P ≤ n * ε / δ * r + (1 + n / δ) * G * H := by
  let G : ℝ := C + |1 - δ| / δ * C + |1 - δ| + δ * ((s₀ : ℝ) + 1) +
      |1 - δ| * (s₀ : ℝ) + Bz s₀ + Oz s₀ + F + T + E + S
  change Oz r - P ≤ n * ε / δ * r + (1 + n / δ) * G * H
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hs₀ : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg s₀
  have hH0 : 0 ≤ H := by linarith only [hH]
  have hA : 0 ≤ |1 - δ| / δ * C := by positivity
  have hD : 0 ≤ δ * ((s₀ : ℝ) + 1) := by positivity
  have hShift : 0 ≤ |1 - δ| * (s₀ : ℝ) := by positivity
  have hAbs := abs_nonneg (1 - δ)
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hGscale : G * H ≤ (1 + n / δ) * G * H := by
    have h1 : 0 ≤ n / δ := by positivity
    have h2 : (1 : ℝ) ≤ 1 + n / δ := by linarith only [h1]
    calc
      G * H = 1 * (G * H) := by ring
      _ ≤ (1 + n / δ) * (G * H) := mul_le_mul_of_nonneg_right h2 (mul_nonneg hG hH0)
      _ = (1 + n / δ) * G * H := by ring
  let W : ℝ := 2 * ε * (r : ℝ) + C * H
  have hW0 : 0 ≤ W := by dsimp only [W]; positivity
  let N : ℕ := ⌈W / δ⌉₊
  have hNge : W / δ ≤ N := Nat.le_ceil _
  have hNlt : (N : ℝ) < W / δ + 1 := Nat.ceil_lt_add_one (div_nonneg hW0 hδ.le)
  rcases le_or_gt (N + s₀) r with hcase | hcase
  · let s := r - N
    have hs₀s : s₀ ≤ s := by dsimp only [s]; omega
    have hsr : s ≤ r := by dsimp only [s]; omega
    have hrsN : r - s = N := by dsimp only [s]; omega
    have hrsR : (r : ℝ) - s = N := by
      rw [← Nat.cast_sub hsr, hrsN]
    have hWle : W ≤ δ * ((r - s : ℕ) : ℝ) := by
      rw [hrsN, mul_comm]
      exact (div_le_iff₀ hδ).mp hNge
    have hc := hcoarse s hsr hWle
    have hs := hself s hsr
    have hf := hfib s hs₀s hsr
    rw [hrsR] at hf
    have hX : Oz r - P ≤ 2 * ε * (r : ℝ) + (1 - δ) * (N : ℝ) + (E + F + T) * H := by
      linarith only [hc, hs, hf, hi]
    have hX' := printedCoefficient_coarse_algebra n δ ε r H C E F T (Oz r - P) W N
      hn hδ hε hr hH hC rfl hNge hNlt hX
    have hg : |1 - δ| / δ * C + |1 - δ| + E + F + T ≤ G := by
      dsimp only [G]
      linarith only [hC, hD, hShift, hB₀, hO₀, hS]
    have hg' := mul_le_mul_of_nonneg_right hg hH0
    linarith only [hX', hg', hGscale]
  · have hlt : (r : ℝ) < (N : ℝ) + s₀ := by exact_mod_cast hcase
    have hδr : δ * (r : ℝ) ≤ W + δ * ((s₀ : ℝ) + 1) := by
      have h := mul_lt_mul_of_pos_left
        (show (r : ℝ) < W / δ + 1 + s₀ by linarith only [hlt, hNlt]) hδ
      rw [mul_add, mul_add, mul_div_cancel₀ _ hδ.ne'] at h
      linarith only [h]
    have hCD : C + δ * ((s₀ : ℝ) + 1) ≤ G := by
      dsimp only [G]
      linarith only [hA, hAbs, hShift, hB₀, hO₀, hE, hS, hF, hT]
    have hD' : δ * ((s₀ : ℝ) + 1) ≤ δ * ((s₀ : ℝ) + 1) * H := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hH hD
    have h1 : δ * (r : ℝ) ≤ 2 * ε * (r : ℝ) + G * H := by
      dsimp only [W] at hδr
      linarith only [hδr, hD', mul_le_mul_of_nonneg_right hCD hH0]
    have hsf := hself s₀ hs₀r
    have hfw := hfib s₀ le_rfl hs₀r
    have hηr : 0 ≤ η * (r : ℝ) := mul_nonneg hη hr
    have hsh : (1 - δ) * ((r : ℝ) - s₀) ≤ (1 - δ) * r + |1 - δ| * s₀ := by
      have h := mul_le_mul_of_nonneg_right (neg_abs_le (1 - δ)) hs₀
      linarith only [h]
    have hO : Oz s₀ + |1 - δ| * (s₀ : ℝ) + F + T ≤ G := by
      dsimp only [G]
      linarith only [hC, hA, hAbs, hD, hB₀, hE, hS]
    have hO' : Oz s₀ + |1 - δ| * (s₀ : ℝ) ≤
        (Oz s₀ + |1 - δ| * (s₀ : ℝ)) * H := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hH (add_nonneg hO₀ hShift)
    have h2 : Oz r - P ≤ 2 * ε * (r : ℝ) + (1 - δ) * r + G * H := by
      linarith only [hi, hsf, hfw, hsh, hP, hO', mul_le_mul_of_nonneg_right hO hH0]
    have hSG : S ≤ G := by
      dsimp only [G]
      linarith only [hC, hA, hAbs, hD, hShift, hB₀, hO₀, hF, hT, hE]
    have h3 : Oz r - P ≤ (n - 1) * r + G * H := by
      linarith only [hslab, mul_le_mul_of_nonneg_right hSG hH0]
    have hB : Bz s₀ + |1 - δ| * (s₀ : ℝ) + F ≤ G := by
      dsimp only [G]
      linarith only [hC, hA, hAbs, hD, hO₀, hT, hE, hS]
    have hB' : Bz s₀ + |1 - δ| * (s₀ : ℝ) ≤
        (Bz s₀ + |1 - δ| * (s₀ : ℝ)) * H := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hH (add_nonneg hB₀ hShift)
    have h4 : (δ - 1) * (r : ℝ) ≤ ε * r + G * H := by
      linarith only [hfw, hηr, hsh, hB', mul_le_mul_of_nonneg_right hB hH0]
    have hfin := ls6p_regime2_alg n δ ε r (Oz r - P) (G * H) hn hδ hε hr
      (mul_nonneg hG hH0) h1 h2 h3 h4
    simpa only [mul_assoc] using hfin

/-! ## Fixed-oracle finite-scale form -/

/-- **Lutz–Stull, Lemma 3.1** (arXiv:1711.02124v2, pp. 7–8):
a fixed-oracle finite-scale form with the exact printed coefficient
`n ε / δ`, for every positive dimension `n`.

Hypotheses (i) and (ii) are relative to a base oracle `B` (the printed
hypotheses are unrelativized). The conclusion compares complexities
relative to an oracle `O` computing `B` and `e` (the printed conclusion
uses `A ⊕ e`). For fixed `B, O, δ, z, e, n` and the stated reductions,
there is a constant `c` uniform over the nonnegative real parameters
`ε, η` and all natural precisions `r`. Under (i) and (ii), the scalar
projection loses at most `n ε r / δ + c (log₂(r+2)+1)` bits relative
to the source. There are no separate `K(ε)`, `K(η)` terms or lower
side condition on `r` in this formulation.

The exact linear coefficient is established, but the printed
logarithmic-constant dependence only on `z, e, n` is not: the existential
constant in this theorem is chosen after fixing `B, O, δ`, and may
depend on them. Uniformity across oracles and positive `δ` as in the
printed assertion remains outside this contract. -/
theorem lutzStull_lemma6_printedCoefficient {n : ℕ} (hn : 0 < n) (B O : Set ℕ)
    (hBO : charOracle B ≤ᵀ charOracle O)
    (e z : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1)
    (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, ∀ (ε η : ℝ) (r : ℕ), 0 ≤ ε → 0 ≤ η →
      (precisionComplexityNat (euclideanPresentation n) B z (dyadicRadius r) : ℝ) ≤
        (η + ε) * r →
      (∀ w : EuclideanSpace ℝ (Fin n), dist w z < 1 → inner ℝ e w = inner ℝ e z →
        0 < -Real.logb 2 (dist z w) → -Real.logb 2 (dist z w) ≤ r →
        (η - ε) * r + (r - -Real.logb 2 (dist z w)) * δ ≤
          (precisionComplexityNat (euclideanPresentation n) B w (dyadicRadius r) : ℝ)) →
      (precisionComplexityNat (euclideanPresentation n) O z (dyadicRadius r) : ℝ) -
          (n : ℝ) * ε / δ * r - c * Real.logb 2 ((r : ℝ) + 2) - c ≤
        (precisionComplexityNat (euclideanPresentation 1) O
          (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) (dyadicRadius r) : ℝ) := by
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · obtain ⟨c, hc⟩ := lutzStull_lemma6 hn B O hBO e z he heO δ hδ
    refine ⟨c, fun ε η r hε _ hi hii => ?_⟩
    have h := hc ε η r hε hi hii
    have h1 : (n : ℝ) = 1 := by exact_mod_cast (by omega : n = 1)
    have h0 : 2 * ((n : ℝ) - 1) * ε / δ * r = 0 := by rw [h1]; ring
    have hpos : 0 ≤ (n : ℝ) * ε / δ * r := by positivity
    linarith only [h, h0, hpos]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  obtain ⟨s₀, F, hF, hfib⟩ := fibrePoint_complexity_lower hn2 B e z he
  obtain ⟨T, hT, hself⟩ := selfChain_oracle_growth hn B O hBO z
  obtain ⟨r₀, C, E, S, hC, hE, hS, hrec⟩ :=
    fibreScalar_printed_recovery_bounds hn B O hBO e z he heO δ hδ
  let Bz : ℕ → ℝ := fun r => (precisionComplexityNat (euclideanPresentation n) B z (dyadicRadius r) : ℝ)
  let Oz : ℕ → ℝ := fun r => (precisionComplexityNat (euclideanPresentation n) O z (dyadicRadius r) : ℝ)
  let Pz : ℕ → ℝ := fun r => (precisionComplexityNat (euclideanPresentation 1) O
          (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) (dyadicRadius r) : ℝ)
  have hB₀ : 0 ≤ Bz s₀ := Nat.cast_nonneg _
  have hO₀ : 0 ≤ Oz s₀ := Nat.cast_nonneg _
  let G : ℝ := C + |1 - δ| / δ * C + |1 - δ| + δ * ((s₀ : ℝ) + 1) +
    |1 - δ| * (s₀ : ℝ) + Bz s₀ + Oz s₀ + F + T + E + S
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  let K : ℝ := (1 + (n : ℝ) / δ) * G
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let R₀ := max r₀ s₀
  let S₀ : ℝ := ∑ j ∈ Finset.range R₀, Oz j
  let c := max K S₀
  refine ⟨c, ?_⟩
  intro ε η r hε hη hi hii
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := capLogScale_nonneg r
  have hcK : K ≤ c := le_max_left _ _
  have hcS : S₀ ≤ c := le_max_right _ _
  have hc : 0 ≤ c := hK.trans hcK
  have hcoef : 0 ≤ (n : ℝ) * ε / δ * r := by positivity
  have hP : 0 ≤ Pz r := Nat.cast_nonneg _
  change Oz r - (n : ℝ) * ε / δ * r - c * L - c ≤ Pz r
  by_cases hrr : r < R₀
  · have hle : Oz r ≤ S₀ :=
      Finset.single_le_sum (f := Oz) (fun j _ => show 0 ≤ Oz j from Nat.cast_nonneg _)
        (Finset.mem_range.mpr hrr)
    linarith only [hle, hcS, hcoef, hP, mul_nonneg hc hL]
  · have hlarge : R₀ ≤ r := le_of_not_gt hrr
    have hr₀r : r₀ ≤ r := (le_max_left _ _).trans hlarge
    have hs₀r : s₀ ≤ r := (le_max_right _ _).trans hlarge
    obtain ⟨hcoarse, hslab⟩ := hrec ε η r hr₀r hε hi hii
    have hH : 1 ≤ L + 1 := by linarith only [hL]
    have hbound : Oz r - Pz r ≤ (n : ℝ) * ε / δ * r + K * (L + 1) :=
      printedCoefficient_scale_bound n δ ε η r s₀ Bz Oz (Pz r) (L + 1)
        C E S F T hnR hδ hε hη hs₀r hH hC hE hS hF hT hB₀ hO₀ hP hi
        (fun s hs hsr => hfib δ ε η r s hδ hs hsr hii)
        (fun s hsr => hself r s hsr) hcoarse hslab
    have hmul := mul_le_mul_of_nonneg_right hcK hL
    linarith only [hbound, hcK, hmul]

end Kolmogorov.PointToSet
