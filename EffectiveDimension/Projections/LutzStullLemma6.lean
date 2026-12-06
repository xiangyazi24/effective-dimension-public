/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FibreSlabRefinement
import EffectiveDimension.Projections.FibreScalarRefinement
import EffectiveDimension.Products.IncompressibleBlocks
import EffectiveDimension.UniformOracle.CapOracleBase
import Mathlib.Tactic.Linarith

/-! # Lutz–Stull Lemma 6 with the `(n-1)`-dimensional slab refinement

The first-hit search of `FibreSearch`/`FibreQuery` is kept verbatim.
Only the last refinement step changes: instead of refining the rational
hit centre to precision `r` in all `d` coordinates (`d (r-s)` bits), the
source is recovered from the centre together with a rational direction
name, which pins the source to a slab of width `O(2^{-r})`; this costs
`(d-1)(r-s)` bits (`fibreSlab_refinement`).
-/

namespace Kolmogorov.PointToSet

open scoped Computability RealInnerProductSpace

/-! ## Rational direction names of logarithmic complexity -/

/-- The canonical rational name of `e` at precision `r`. -/
noncomputable def slabDirectionCentre {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d)) (r : ℕ) : Fin d → ℚ :=
  rationalEuclideanVectorDecode d
    (natBits (euclideanCanonicalIndex d (euclideanPointIndex e r)))

private theorem slabCanonicalCentre {d : ℕ} (i : ℕ) :
    rationalEuclideanPoint (rationalEuclideanVectorDecode d
      (natBits (euclideanCanonicalIndex d i))) = (euclideanPresentation d).ι i := by
  simp only [rationalEuclideanVectorDecode, natBits, decodeBits_natBits,
    euclideanCanonicalIndex, Encodable.encodek, Option.getD_some,
    euclideanPresentation_center_rationalVector]

private theorem slabCanonicalCode {d : ℕ} (i : ℕ) :
    rationalEuclideanVectorCode d (rationalEuclideanVectorDecode d
      (natBits (euclideanCanonicalIndex d i))) = natBits (euclideanCanonicalIndex d i) := by
  simp only [rationalEuclideanVectorDecode, natBits, decodeBits_natBits,
    euclideanCanonicalIndex, Encodable.encodek, Option.getD_some,
    rationalEuclideanVectorCode]

theorem slabDirectionCentre_dist {d : ℕ} (e : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    dist (rationalEuclideanPoint (slabDirectionCentre e r)) e < dyadicRadius r := by
  rw [slabDirectionCentre, slabCanonicalCentre]
  exact euclideanPointIndex_spec e r

theorem slabDirectionCentre_log {d : ℕ} (O : Set ℕ)
    (e : EuclideanSpace ℝ (Fin d)) (heO : charOracle (pointOracle e) ≤ᵀ charOracle O) :
    ∃ C : ℝ, ∀ r : ℕ,
      (oracleComplexity O (rationalEuclideanVectorCode d (slabDirectionCentre e r)) : ℝ) ≤
        2 * Real.logb 2 ((r : ℝ) + 2) + C := by
  let P := pointOracle e
  obtain ⟨a, ha⟩ := euclideanPointIndex_complexity_log e
  obtain ⟨b, hb⟩ := oracle_monotonicity P O heO
  let f : BitString → BitString := fun s => natBits (euclideanCanonicalIndex d (decodeBits s))
  have hf : Computable f := natBits_computable.comp
    ((euclideanCanonicalIndex_computable d).comp decodeBits_computable)
  obtain ⟨c, hc⟩ := oracle_output_map_le P f hf
  refine ⟨a + (b : ℝ) + (c : ℝ), ?_⟩
  intro r
  let i := euclideanPointIndex e r
  have hf' : f (natBits i) = rationalEuclideanVectorCode d (slabDirectionCentre e r) := by
    rw [slabDirectionCentre, slabCanonicalCode]
    simp [f, i, natBits]
  have hp : (oracleComplexity P (f (natBits i)) : ℝ) ≤
      (oracleNatComplexity P i : ℝ) + (c : ℝ) := by
    exact_mod_cast hc (natBits i) []
  have hm : (oracleComplexity O (f (natBits i)) : ℝ) ≤
      (oracleComplexity P (f (natBits i)) : ℝ) + (b : ℝ) := by
    exact_mod_cast hb (f (natBits i))
  have hlog : Real.logb 2 ((r : ℝ) + 1) ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  rw [← hf']
  linarith only [ha r, hp, hm, hlog]

/-! ## Slab refinement of the first-hit output -/

/-- `fibreSearchOutput_source_refinement` with the slab refinement:
the source is described from the hit word and a rational direction
name `u`, and the dimension factor drops from `d` to `d - 1`. -/
theorem fibreSearchOutput_slab_refinement
    (d : ℕ) (hd : 0 < d) (B A : Set ℕ)
    (c : Fin d → ℚ) (M Z : ℚ) (hM : 0 ≤ M) (hZ : 0 ≤ Z) :
    ∃ C E : ℝ, 0 ≤ C ∧ 0 ≤ E ∧
      ∀ (v u : Fin d → ℚ) (t : ℚ) (r : ℕ) (σ τ word : BitString) (budget : ℕ)
        (e z : EuclideanSpace ℝ (Fin d)) (η α β δ J D : ℝ),
      let L := Real.logb 2 ((r : ℝ) + 2)
      ‖e‖ = 1 → ‖z‖ ≤ Z → 2 * (d : ℝ) * dyadicRadius r ≤ 1 →
      dist (rationalEuclideanPoint v) e ≤ dyadicRadius r →
      dist (rationalEuclideanPoint u) e ≤ dyadicRadius r →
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
      (advisedPrecisionComplexityNat d A z r τ : ℝ) ≤
        (oraclePrefixComplexityNat A (pairCode word (rationalEuclideanVectorCode d u)) τ : ℝ) +
          ((d : ℝ) - 1) * min (((α + β) * (r : ℝ) + (J + C + D) * L + (J + C + D)) / δ) (r : ℝ) +
          E * L + E := by
  have hMr : (0 : ℝ) ≤ M := by exact_mod_cast hM
  have hZr : (0 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C, hC, hcost⟩ := fibreSearchOutput_exact_cost d hd B c M hMr
  let Ms : ℚ := M + Z + 5
  let T₀ : ℚ := M + 2 * Z + 5
  obtain ⟨F, hF, hslab⟩ := fibreSlab_refinement d hd A Ms Z T₀
    (by dsimp only [Ms]; linarith) hZ (by dsimp only [T₀]; linarith)
  let canon : BitString → BitString :=
    fun s => pairCode (rationalEuclideanVectorCode d (rationalEuclideanVectorDecode d
      (decodeFirst s))) (decodeSecond s)
  have hcanon : Computable canon := by
    have h := pairCode_computable.comp
      (((rationalEuclideanVectorCode_computable d).comp
        ((rationalEuclideanVectorDecode_computable d).comp decodeFirst_computable)).pair
        decodeSecond_computable)
    exact h
  obtain ⟨a, ha⟩ := oracle_output_map_le A canon hcanon
  refine ⟨C, F + (a : ℝ), hC, add_nonneg hF (Nat.cast_nonneg a), ?_⟩
  intro v u t r σ τ word budget e z η α β δ J D
  dsimp only
  intro he hz hr2 hv hu ht hc hsmall hw hδ hα hβ hJ hD hup hlo
  obtain ⟨w, hproj, hdist, hbudget⟩ := hcost v t r σ word budget e z he hv ht hw
  obtain ⟨hcoarse, _⟩ := (fibreSearchTest_query_iff d c v M t r word).1
    (fibreSearchOutput_sound d B c M σ (fibreSearchQuery v t r) budget word hw).1
  let p := rationalEuclideanVectorDecode d word
  let Q : ℝ := (M : ℝ) + ‖rationalEuclideanPoint c‖ + 2
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    linarith only [hMr, norm_nonneg (rationalEuclideanPoint c)]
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
  obtain ⟨s, hsr, hs, hpz⟩ := fibreCentre_coarse_scale z w p r Q δ W hQ hW
    (by simpa only [dist_comm] using hunit) hdist hann
  have hrpos : ∀ q : ℕ, 0 < dyadicRadius q := dyadicRadius_pos
  -- norms of the rational points
  have hcn : ‖rationalEuclideanPoint c‖ ≤ (Z : ℝ) + 1/8 := by
    have h1 := norm_sub_norm_le (rationalEuclideanPoint c) z
    rw [← dist_eq_norm] at h1
    linarith only [h1, hc, hz]
  have hpzd : dist (rationalEuclideanPoint p) z ≤ 3/2 := by
    have := dist_triangle (rationalEuclideanPoint p) w z
    rw [dist_comm (rationalEuclideanPoint p) w] at this
    linarith only [this, hwp, hunit]
  have hpn : ‖rationalEuclideanPoint p‖ ≤ (Z : ℝ) + 3/2 := by
    have h1 := norm_sub_norm_le (rationalEuclideanPoint p) z
    rw [← dist_eq_norm] at h1
    linarith only [h1, hpzd, hz]
  have hMs : (Ms : ℝ) = M + Z + 5 := by dsimp only [Ms]; push_cast; ring
  have hT₀ : (T₀ : ℝ) = M + 2 * Z + 5 := by dsimp only [T₀]; push_cast; ring
  have hps : dist (rationalEuclideanPoint p) z ≤ (Ms : ℝ) * dyadicRadius s := by
    refine hpz.trans (mul_le_mul_of_nonneg_right ?_ (hrpos s).le)
    rw [hMs]
    dsimp only [Q]
    linarith only [hcn]
  -- slab test value
  have hinner : |inner ℝ e z - inner ℝ (rationalEuclideanPoint u) (rationalEuclideanPoint p)|
      ≤ (T₀ : ℝ) * dyadicRadius r := by
    have hsplit : inner ℝ e z - inner ℝ (rationalEuclideanPoint u) (rationalEuclideanPoint p) =
        inner ℝ e (w - rationalEuclideanPoint p) +
          inner ℝ (e - rationalEuclideanPoint u) (rationalEuclideanPoint p) := by
      rw [inner_sub_right, inner_sub_left, hproj]
      ring
    have h1 : |inner ℝ e (w - rationalEuclideanPoint p)| ≤ Q * dyadicRadius r := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [he, one_mul, ← dist_eq_norm, dist_comm]
      exact hdist
    have h2 : |inner ℝ (e - rationalEuclideanPoint u) (rationalEuclideanPoint p)| ≤
        dyadicRadius r * ((Z : ℝ) + 3/2) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [← dist_eq_norm, dist_comm]
      exact mul_le_mul hu hpn (norm_nonneg _) (hrpos r).le
    rw [hsplit, hT₀]
    have hQb : Q ≤ (M : ℝ) + Z + 1/8 + 2 := by dsimp only [Q]; linarith only [hcn]
    have hRr := hrpos r
    calc _ ≤ |inner ℝ e (w - rationalEuclideanPoint p)| +
          |inner ℝ (e - rationalEuclideanPoint u) (rationalEuclideanPoint p)| := abs_add_le _ _
      _ ≤ Q * dyadicRadius r + dyadicRadius r * ((Z : ℝ) + 3/2) := add_le_add h1 h2
      _ ≤ ((M : ℝ) + 2 * Z + 5) * dyadicRadius r := by nlinarith
  have hsl := hslab τ z e p u r s he hz hsr hr2 hu hinner hps
  have hstep : (r : ℝ) - (s : ℝ) ≤ W / δ := by
    apply (le_div_iff₀ hδ).2
    rw [← Nat.cast_sub hsr, mul_comm]
    exact hs
  have hstep' : (r : ℝ) - (s : ℝ) ≤ min (W / δ) (r : ℝ) :=
    le_min hstep (by linarith [Nat.cast_nonneg (α := ℝ) s])
  have hdstep := mul_le_mul_of_nonneg_left hstep' (sub_nonneg.mpr hdR)
  have hcode :
      (oraclePrefixComplexityNat A (pairCode (rationalEuclideanVectorCode d p)
        (rationalEuclideanVectorCode d u)) τ : ℝ) ≤
        (oraclePrefixComplexityNat A (pairCode word (rationalEuclideanVectorCode d u)) τ : ℝ)
          + a := by
    have h := ha (pairCode word (rationalEuclideanVectorCode d u)) τ
    simp only [canon, decodeFirst_pairCode, decodeSecond_pairCode] at h
    exact_mod_cast h
  change (advisedPrecisionComplexityNat d A z r τ : ℝ) ≤
    (oraclePrefixComplexityNat A (pairCode word (rationalEuclideanVectorCode d u)) τ : ℝ) +
      ((d : ℝ) - 1) * min (W / δ) (r : ℝ) + (F + (a : ℝ)) * L + (F + (a : ℝ))
  linarith only [hsl, hcode, hdstep, mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hL]

/-! ## Scalar max–min with the slab refinement -/

/-- `fibreScalar_source_refinement` with dimension factor `d - 1`.
The direction name used by the slab costs `O(log r)` bits over `O`. -/
theorem fibreScalar_slab_refinement {d : ℕ} (hd : 0 < d) (B O : Set ℕ)
    (hBO : charOracle B ≤ᵀ charOracle O)
    (e z : EuclideanSpace ℝ (Fin d))
    (he : ‖e‖ = 1) (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (c : Fin d → ℚ) (M Z : ℚ) (hz : ‖z‖ ≤ Z)
    (hc : dist (rationalEuclideanPoint c) z < 1/8)
    (hM : ‖rationalEuclideanPoint c‖ + 3 ≤ (M : ℝ)) :
    ∃ C E : ℝ, 0 ≤ C ∧ 0 ≤ E ∧
      ∀ (σ : BitString) (r a j : ℕ) (η α β δ J D : ℝ),
        let L := Real.logb 2 ((r : ℝ) + 2)
        dyadicRadius r ≤ 1/8 →
        ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2) * dyadicRadius r ≤ 1/2 →
        2 * (d : ℝ) * dyadicRadius r ≤ 1 →
        dist ((euclideanPresentation d).ι j) z < dyadicRadius a →
        0 < δ → 0 ≤ α → 0 ≤ β → 0 ≤ J → 0 ≤ D →
        (advisedPrecisionComplexityNat d B z r σ : ℝ) ≤
          (η + α) * (r : ℝ) + J * L + J →
        (∀ (w : EuclideanSpace ℝ (Fin d)) (k : ℕ), 1 ≤ k → k ≤ r →
          inner ℝ e w = inner ℝ e z →
          dist w z < 1 → dyadicRadius k ≤ dist z w → dist z w < dyadicRadius (k - 1) →
          η * (r : ℝ) + δ * ((r - k : ℕ) : ℝ) - β * (r : ℝ) - (D * L + D) ≤
            (advisedPrecisionComplexityNat d B w r σ : ℝ)) →
        (advisedPrecisionComplexityNat d O z r
          (pairCode (natBits (euclideanCanonicalIndex d j)) σ) : ℝ) ≤
          (advisedConditionalPrecisionComplexityNat 1 d (by decide) hd O
            (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) z r a σ : ℝ) +
          ((d : ℝ) - 1) * min (((α + β) * (r : ℝ) + (J + C + D) * L + (J + C + D)) / δ) (r : ℝ) +
          E * L + E := by
  have hM0 : (0 : ℚ) ≤ M := by
    have : (0 : ℝ) ≤ M := by linarith only [hM, norm_nonneg (rationalEuclideanPoint c)]
    exact_mod_cast this
  have hZ0 : (0 : ℚ) ≤ Z := by
    have : (0 : ℝ) ≤ Z := (norm_nonneg z).trans hz
    exact_mod_cast this
  obtain ⟨C, E, hC, hE, href⟩ :=
    fibreSearchOutput_slab_refinement d hd B O c M Z hM0 hZ0
  obtain ⟨Q, hquery⟩ := fibreQuery_from_scalar_maxMin hd B O hBO e z he heO c M hc hM
  obtain ⟨G, hG⟩ := slabDirectionCentre_log (d := d) O e heO
  obtain ⟨c₁, hc₁⟩ := oraclePrefixComplexityNat_pair_chain_upper O
  obtain ⟨c₂, hc₂⟩ := oracle_condition_map_le O (fun _ => []) (Computable.const [])
  let E' : ℝ := E + 8 + |Q| + |G| + c₁ + c₂
  refine ⟨C, E', hC, by dsimp only [E']; positivity, ?_⟩
  intro σ r a j η α β δ J D
  dsimp only
  intro hr hsmall hr2 hj hδ hα hβ hJ hD hup hlo
  obtain ⟨v, t, word, hv, ht, hw, hdesc⟩ := hquery σ r a j hr hj
  let u := slabDirectionCentre e r
  let U := rationalEuclideanVectorCode d u
  let τ := pairCode (natBits (euclideanCanonicalIndex d j)) σ
  have h' :=
    href v u t r σ τ word _ e z η α β δ J D he hz hr2 hv.le
      (slabDirectionCentre_dist e r).le ht hc hsmall hw hδ hα hβ hJ hD hup hlo
  have hch : (oraclePrefixComplexityNat O (pairCode word U) τ : ℝ) ≤
      (oraclePrefixComplexityNat O word τ : ℝ) + (oracleComplexity O U : ℝ) + c₁ + c₂ := by
    have h1 := hc₁ τ word U
    have h2 := hc₂ U (Kolmogorov.prefixCondComplexityContext τ word
      (oraclePrefixComplexityNat O word τ))
    simp only [oracleComplexity]
    exact_mod_cast (h1.trans (by omega))
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  change _ ≤ _ + _ + E' * Real.logb 2 ((r : ℝ) + 2) + E'
  dsimp only [E']
  linarith only [h', hdesc, hch, hG r, le_abs_self Q, le_abs_self G,
    mul_nonneg (abs_nonneg Q) hlog, mul_nonneg (abs_nonneg G) hlog,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) c₁) hlog, mul_nonneg (Nat.cast_nonneg (α := ℝ) c₂) hlog]

/-- `fibreScalar_source_refinement_centreFree` with dimension factor `d - 1`. -/
theorem fibreScalar_slab_refinement_centreFree {d : ℕ}
    (hd : 0 < d) (B O : Set ℕ) (hBO : charOracle B ≤ᵀ charOracle O)
    (e z : EuclideanSpace ℝ (Fin d))
    (he : ‖e‖ = 1) (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (c : Fin d → ℚ) (M Z : ℚ) (hz : ‖z‖ ≤ Z)
    (hc : dist (rationalEuclideanPoint c) z < 1/8)
    (hM : ‖rationalEuclideanPoint c‖ + 3 ≤ (M : ℝ)) :
    ∃ C E : ℝ, 0 ≤ C ∧ 0 ≤ E ∧
      ∀ (σ : BitString) (r : ℕ) (η α β δ J D : ℝ),
        let L := Real.logb 2 ((r : ℝ) + 2)
        dyadicRadius r ≤ 1/8 →
        ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2) * dyadicRadius r ≤ 1/2 →
        2 * (d : ℝ) * dyadicRadius r ≤ 1 →
        0 < δ → 0 ≤ α → 0 ≤ β → 0 ≤ J → 0 ≤ D →
        (advisedPrecisionComplexityNat d B z r σ : ℝ) ≤
          (η + α) * (r : ℝ) + J * L + J →
        (∀ (w : EuclideanSpace ℝ (Fin d)) (k : ℕ), 1 ≤ k → k ≤ r →
          inner ℝ e w = inner ℝ e z →
          dist w z < 1 → dyadicRadius k ≤ dist z w → dist z w < dyadicRadius (k - 1) →
          η * (r : ℝ) + δ * ((r - k : ℕ) : ℝ) - β * (r : ℝ) - (D * L + D) ≤
            (advisedPrecisionComplexityNat d B w r σ : ℝ)) →
        (advisedPrecisionComplexityNat d O z r σ : ℝ) ≤
          (advisedPrecisionComplexityNat 1 O
            (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) r σ : ℝ) +
          ((d : ℝ) - 1) * min (((α + β) * (r : ℝ) + (J + C + D) * L + (J + C + D)) / δ) (r : ℝ) +
          E * L + E := by
  obtain ⟨C, E, hC, hE, href⟩ :=
    fibreScalar_slab_refinement hd B O hBO e z he heO c M Z hz hc hM
  let j := euclideanPointIndex z 0
  have hj : dist ((euclideanPresentation d).ι j) z < dyadicRadius 0 :=
    euclideanPointIndex_spec z 0
  obtain ⟨a, ha⟩ := advisedPrecisionComplexityNat_fix_condition O
    (natBits (euclideanCanonicalIndex d j))
  obtain ⟨b, hb⟩ := advisedConditionalPrecisionComplexityNat_le_advisedPrecisionComplexityNat_uniform O
  let F := E + (a : ℝ) + (b : ℝ)
  refine ⟨C, F, hC, by dsimp [F]; positivity, ?_⟩
  intro σ r η α β δ J D
  dsimp only
  intro hr hsmall hr2 hδ hα hβ hJ hD hup hlo
  have h := href σ r 0 j η α β δ J D hr hsmall hr2 hj hδ hα hβ hJ hD hup hlo
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)
  have ha' : (advisedPrecisionComplexityNat d O z r σ : ℝ) ≤
      (advisedPrecisionComplexityNat d O z r
        (pairCode (natBits (euclideanCanonicalIndex d j)) σ) : ℝ) + a := by
    exact_mod_cast ha d z r σ
  have hb' : (advisedConditionalPrecisionComplexityNat 1 d (by decide) hd O y z r 0 σ : ℝ) ≤
      (advisedPrecisionComplexityNat 1 O y r σ : ℝ) + b := by
    exact_mod_cast hb 1 d (by decide) hd y z r 0 σ
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  change _ ≤ (advisedPrecisionComplexityNat 1 O y r σ : ℝ) + _ + F * _ + F
  dsimp only [F]
  linarith only [h, ha', hb',
    mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hlog,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hlog]

/-! ## The printed form -/

/-- In the dyadic annulus `2^{-k} ≤ x < 2^{-(k-1)}` the exponent
`t = -log₂ x` lies in `(k-1, k]`. -/
theorem neg_logb_mem_of_dyadicAnnulus {x : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hlo : dyadicRadius k ≤ x) (hhi : x < dyadicRadius (k - 1)) :
    (k : ℝ) - 1 < -Real.logb 2 x ∧ -Real.logb 2 x ≤ k := by
  have hk0 : 0 < dyadicRadius k := dyadicRadius_pos k
  have hx : 0 < x := hk0.trans_le hlo
  have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hk0 hlo
  have h2 := Real.logb_lt_logb (b := 2) (by norm_num) hx hhi
  have e1 := neg_logb_dyadicRadius k
  have e2 := neg_logb_dyadicRadius (k - 1)
  rw [Nat.cast_sub hk, Nat.cast_one] at e2
  constructor <;> linarith

/-- **Lutz–Stull, Lemma 6** (arXiv 1711.02124v2), finite-scale form.

Hypotheses (i) and (ii) are taken relative to a base oracle `B`
(the print has `B = ∅`), and the conclusion holds for every oracle `O`
computing `B` and `e` (the print's `A ⊕ e`). Compared with the print:

* the coefficient of `ε r` is `2 (n-1) / δ`; this is the printed `n / δ`
  for `n = 2` and weaker for `n ≥ 3`;
* there are no `K(ε)`, `K(η)` terms, `ε, η` may be any reals with `ε ≥ 0`,
  and the side condition `r ≥ log(2‖z‖+5)+1` is dropped (all stronger);
* the constant `c` depends on `z, e, n, B, O, δ`. -/
theorem lutzStull_lemma6 {n : ℕ} (hn : 0 < n) (B O : Set ℕ)
    (hBO : charOracle B ≤ᵀ charOracle O)
    (e z : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1)
    (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, ∀ (ε η : ℝ) (r : ℕ), 0 ≤ ε →
      (precisionComplexityNat (euclideanPresentation n) B z (dyadicRadius r) : ℝ) ≤
        (η + ε) * r →
      (∀ w : EuclideanSpace ℝ (Fin n), dist w z < 1 → inner ℝ e w = inner ℝ e z →
        0 < -Real.logb 2 (dist z w) → -Real.logb 2 (dist z w) ≤ r →
        (η - ε) * r + (r - -Real.logb 2 (dist z w)) * δ ≤
          (precisionComplexityNat (euclideanPresentation n) B w (dyadicRadius r) : ℝ)) →
      (precisionComplexityNat (euclideanPresentation n) O z (dyadicRadius r) : ℝ) -
          2 * ((n : ℝ) - 1) * ε / δ * r - c * Real.logb 2 ((r : ℝ) + 2) - c ≤
        (precisionComplexityNat (euclideanPresentation 1) O
          (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) (dyadicRadius r) : ℝ) := by
  -- a rational centre, rational bounds
  let c₀ : Fin n → ℚ := slabDirectionCentre z 3
  have hc₀ : dist (rationalEuclideanPoint c₀) z < 1/8 := by
    have h := slabDirectionCentre_dist z 3
    have h3 : dyadicRadius 3 = 1/8 := by norm_num [dyadicRadius]
    rwa [h3] at h
  obtain ⟨M, hM⟩ := exists_rat_gt (‖rationalEuclideanPoint c₀‖ + 3)
  obtain ⟨Z, hZ⟩ := exists_rat_gt ‖z‖
  obtain ⟨C, E, hC, hE, href⟩ := fibreScalar_slab_refinement_centreFree hn B O hBO e z he heO
    c₀ M Z hZ.le hc₀ hM.le
  obtain ⟨J₀, hJ₀⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat n B
  obtain ⟨J₁, hJ₁⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat 1 O
  -- small scales
  have hMpos : 0 < (M : ℝ) + ‖rationalEuclideanPoint c₀‖ + 2 := by
    linarith [norm_nonneg (rationalEuclideanPoint c₀)]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let ρ : ℝ := min (1/8) (min (1/2 / ((M : ℝ) + ‖rationalEuclideanPoint c₀‖ + 2))
    (1 / (2 * (n : ℝ))))
  have hρ : 0 < ρ := by
    dsimp only [ρ]
    refine lt_min (by norm_num) (lt_min (div_pos (by norm_num) hMpos) (by positivity))
  obtain ⟨r₀, hr₀⟩ := exists_dyadicRadius_lt hρ
  let S : ℝ := ∑ q ∈ Finset.range r₀,
    (precisionComplexityNat (euclideanPresentation n) O z (dyadicRadius q) : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  let K : ℝ := ((n : ℝ) - 1) * ((J₀ : ℝ) + C) / δ + E + J₁
  have hK : 0 ≤ K := by
    have : 0 ≤ ((n : ℝ) - 1) * ((J₀ : ℝ) + C) / δ :=
      div_nonneg (mul_nonneg (by linarith) (by positivity)) hδ.le
    dsimp only [K]; positivity
  refine ⟨max K S, ?_⟩
  intro ε η r hε hi hii
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hcoef : 0 ≤ 2 * ((n : ℝ) - 1) * ε / δ * r :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hε) hδ.le)
      (Nat.cast_nonneg r)
  have hKS : K ≤ max K S := le_max_left _ _
  have hSS : S ≤ max K S := le_max_right _ _
  have hmL : 0 ≤ max K S * L := mul_nonneg (hK.trans hKS) hL
  by_cases hrr : r < r₀
  · -- bounded scales
    have hle : (precisionComplexityNat (euclideanPresentation n) O z (dyadicRadius r) : ℝ) ≤ S :=
      Finset.single_le_sum (f := fun q => (precisionComplexityNat (euclideanPresentation n) O z
        (dyadicRadius q) : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr hrr)
    have h0 := Nat.cast_nonneg (α := ℝ) (precisionComplexityNat (euclideanPresentation 1) O
      (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) (dyadicRadius r))
    linarith
  push Not at hrr
  have hrad : dyadicRadius r < ρ := (dyadicRadius_antitone hrr).trans_lt hr₀
  have hr8 : dyadicRadius r ≤ 1/8 := hrad.le.trans (min_le_left _ _)
  have hsmall : ((M : ℝ) + ‖rationalEuclideanPoint c₀‖ + 2) * dyadicRadius r ≤ 1/2 := by
    have h := hrad.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ hMpos] at h
    linarith
  have hr2 : 2 * (n : ℝ) * dyadicRadius r ≤ 1 := by
    have h := hrad.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  -- (i) for the advised complexity
  have hup : (advisedPrecisionComplexityNat n B z r [] : ℝ) ≤
      (η + ε) * (r : ℝ) + (J₀ : ℝ) * L + J₀ := by
    have h := hJ₀ [] z r
    have h' : (advisedPrecisionComplexityNat n B z r [] : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) B z (dyadicRadius r) : ℝ) + J₀ := by
      exact_mod_cast h
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) J₀) hL]
  -- (ii) as the annular comparison
  have hann : ∀ (w : EuclideanSpace ℝ (Fin n)) (k : ℕ), 1 ≤ k → k ≤ r →
      inner ℝ e w = inner ℝ e z →
      dist w z < 1 → dyadicRadius k ≤ dist z w → dist z w < dyadicRadius (k - 1) →
      η * (r : ℝ) + δ * ((r - k : ℕ) : ℝ) - ε * (r : ℝ) - (0 * L + 0) ≤
        (advisedPrecisionComplexityNat n B w r [] : ℝ) := by
    intro w k hk hkr heq hw hlo hhi
    obtain ⟨ht1, ht2⟩ := neg_logb_mem_of_dyadicAnnulus hk hlo hhi
    have hkr' : (k : ℝ) ≤ r := by exact_mod_cast hkr
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h := hii w hw heq (by linarith) (ht2.trans hkr')
    have hnil := precisionComplexityNat_le_advisedPrecisionComplexityNat_nil n B w r
    have hnil' : (precisionComplexityNat (euclideanPresentation n) B w (dyadicRadius r) : ℝ) ≤
        (advisedPrecisionComplexityNat n B w r [] : ℝ) := by exact_mod_cast hnil
    rw [Nat.cast_sub hkr]
    have : (r - k : ℝ) * δ ≤ (r - -Real.logb 2 (dist z w)) * δ :=
      mul_le_mul_of_nonneg_right (by linarith) hδ.le
    nlinarith
  have hmain := href [] r η ε ε δ J₀ 0 hr8 hsmall hr2 hδ hε hε (Nat.cast_nonneg _) le_rfl hup hann
  have hlo := precisionComplexityNat_le_advisedPrecisionComplexityNat_nil n O z r
  have hlo' : (precisionComplexityNat (euclideanPresentation n) O z (dyadicRadius r) : ℝ) ≤
      (advisedPrecisionComplexityNat n O z r [] : ℝ) := by exact_mod_cast hlo
  have hhi : (advisedPrecisionComplexityNat 1 O
      (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) r [] : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) O
        (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) (dyadicRadius r) : ℝ) + J₁ := by
    exact_mod_cast hJ₁ [] _ r
  -- rewrite the refinement cost
  have hcost : ((n : ℝ) - 1) * (((ε + ε) * (r : ℝ) + ((J₀ : ℝ) + C + 0) * L + ((J₀ : ℝ) + C + 0)) / δ)
      = 2 * ((n : ℝ) - 1) * ε / δ * r + (((n : ℝ) - 1) * ((J₀ : ℝ) + C) / δ) * L +
        ((n : ℝ) - 1) * ((J₀ : ℝ) + C) / δ := by
    field_simp; ring
  have hminle := mul_le_mul_of_nonneg_left
    (min_le_left (((ε + ε) * (r : ℝ) + ((J₀ : ℝ) + C + 0) * L + ((J₀ : ℝ) + C + 0)) / δ) (r : ℝ))
    (show 0 ≤ (n : ℝ) - 1 by linarith)
  have hKL : K * L ≤ max K S * L := mul_le_mul_of_nonneg_right hKS hL
  dsimp only [K] at hKL hKS
  change _ - _ - max K S * L - max K S ≤ _
  have hJ1L := mul_nonneg (Nat.cast_nonneg (α := ℝ) J₁) hL
  linarith [hmain, hcost, hminle, hE, mul_nonneg hE hL]

private theorem ls6_empty_reducible (A : Set ℕ) :
    charOracle (∅ : Set ℕ) ≤ᵀ charOracle A := by
  have h : charOracle (∅ : Set ℕ) = (fun _ : ℕ => Part.some (0 : ℕ)) := by
    funext k
    simp [charOracle]
  rw [h]
  exact (Partrec.const' (Part.some (0 : ℕ))).recursiveIn

/-- **Lutz–Stull, Lemma 6, planar case, as printed** (`n = 2`): hypotheses
(i) and (ii) unrelativized, conclusion for every oracle `O` computing `e`,
coefficient `n ε / δ = 2 ε / δ`. The `K(ε) + K(η)` loss of the print is not
needed and the side condition on `r` is dropped. -/
theorem lutzStull_lemma6_planar (O : Set ℕ)
    (e z : EuclideanSpace ℝ (Fin 2)) (he : ‖e‖ = 1)
    (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, ∀ (ε η : ℚ) (r : ℕ), 0 < ε → 0 < η →
      (precisionComplexityNat (euclideanPresentation 2) ∅ z (dyadicRadius r) : ℝ) ≤
        (η + ε) * r →
      (∀ w : EuclideanSpace ℝ (Fin 2), dist w z < 1 → inner ℝ e w = inner ℝ e z →
        0 < -Real.logb 2 (dist z w) → -Real.logb 2 (dist z w) ≤ r →
        (η - ε) * r + (r - -Real.logb 2 (dist z w)) * δ ≤
          (precisionComplexityNat (euclideanPresentation 2) ∅ w (dyadicRadius r) : ℝ)) →
      (precisionComplexityNat (euclideanPresentation 2) O z (dyadicRadius r) : ℝ) -
          (2 : ℝ) * ε / δ * r - c * Real.logb 2 ((r : ℝ) + 2) - c ≤
        (precisionComplexityNat (euclideanPresentation 1) O
          (WithLp.toLp 2 (fun _ : Fin 1 => inner ℝ e z)) (dyadicRadius r) : ℝ) := by
  obtain ⟨c, hc⟩ := lutzStull_lemma6 (n := 2) (by norm_num) ∅ O (ls6_empty_reducible O)
    e z he heO δ hδ
  refine ⟨c, fun ε η r hε _ hi hii => ?_⟩
  have h := hc ε η r (by exact_mod_cast hε.le) (by exact_mod_cast hi) (by exact_mod_cast hii)
  have h2 : 2 * (((2 : ℕ) : ℝ) - 1) * (ε : ℝ) / δ * r = (2 : ℝ) * ε / δ * r := by norm_num
  linarith

end Kolmogorov.PointToSet
