/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainComparison

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

/-- For a map f computable from the oracle A, replacing the condition y
by f y costs at most an additive constant: K^A(x | y) is at most
K^A(x | f y) + c, with c independent of x and y. -/
theorem pinnedRelConditionMap (A : Set ℕ)
    (f : BitString → BitString) (hf : ComputableIn {charOracle A} f) :
    ∃ c : ℕ, ∀ x y : BitString,
      oraclePrefixComplexityNat A x y ≤
        oraclePrefixComplexityNat A x (f y) + c := by
  let U : Map := optimalOraclePrefix A
  let D : Map := fun pr => U (pr.1, f pr.2)
  have hU := exists_optimalOraclePrefix_spec A
  have hUpart : PartrecIn {charOracle A} U :=
    (isDecompressorIn_iff_partrecIn (charOracle A) U).mp hU.1
  have hargs : ComputableIn {charOracle A} (fun pr : BitString × BitString =>
      (pr.1, f pr.2)) :=
    Computable.fst.computableIn.pair (hf.comp Computable.snd.computableIn)
  have hDpart : PartrecIn {charOracle A} D :=
    hUpart.comp hargs
  have hDdec : IsDecompressorIn (charOracle A) D :=
    (isDecompressorIn_iff_partrecIn (charOracle A) D).mpr hDpart
  have hDprefix : IsPrefixMachine D := by
    intro y p hp q hq hpre
    change (U (p, f y)).Dom at hp
    change (U (q, f y)).Dom at hq
    exact hU.2.1 (f y) hp hq hpre
  obtain ⟨c, hc⟩ := hU.2.2 D hDdec hDprefix
  refine ⟨c, fun x y => ?_⟩
  have hKP : KP U x y ≤ KP U x (f y) + (c : ENat) := by
    calc
      KP U x y ≤ KP D x y + (c : ENat) := hc x y
      _ ≤ KP U x (f y) + (c : ENat) := by
        gcongr
        apply sInf_le_sInf
        rintro n ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩
  have hNat :
      (oraclePrefixComplexityNat A x y : ENat) ≤
        (oraclePrefixComplexityNat A x (f y) : ENat) +
          (c : ENat) := by
    rw [oraclePrefixComplexity_coe A x y,
      oraclePrefixComplexity_coe A x (f y)]
    change KP U x y ≤ KP U x (f y) + (c : ENat)
    exact hKP
  exact ENat.natCast_le_natCast.mp
    (by simpa only [Nat.cast_add] using hNat)

/-- For a finite family of maps f_a computable from the oracle A,
K^A(u | s) is at most K^A(u | f_a(s, r)) + 2 log_2(r + 1) + c, with c
independent of a, u, s and r. -/
theorem pinnedRelConditionPrecisionFinite
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Set ℕ)
    (f : ι → BitString × ℕ → BitString)
    (hf : ∀ a, ComputableIn {charOracle A} (f a)) :
    ∃ c : ℝ, ∀ (a : ι) (u s : BitString) (r : ℕ),
      (oraclePrefixComplexityNat A u s : ℝ) ≤
        (oraclePrefixComplexityNat A u (f a (s, r)) : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 1) + c := by
  classical
  obtain ⟨cremove, hremove⟩ := oracle_conditional_remove_short_info A
  obtain ⟨clog, hlog⟩ := oracleNatComplexity_log_bound A
  let g : ι → BitString → BitString := fun a w =>
    f a (decodeFirst w, decodeBits (decodeSecond w))
  have hg (a : ι) : ComputableIn {charOracle A} (g a) := by
    have hargs : Computable (fun w : BitString =>
        (decodeFirst w, decodeBits (decodeSecond w))) :=
      decodeFirst_computable.pair
        (decodeBits_computable.comp decodeSecond_computable)
    exact (hf a).comp hargs.computableIn
  let C : ι → ℕ := fun a =>
    Classical.choose (pinnedRelConditionMap A (g a) (hg a))
  let S : Finset ℕ := Finset.univ.image C
  let a₀ : ι := Classical.choice inferInstance
  have hS : S.Nonempty := by
    refine ⟨C a₀, ?_⟩
    exact Finset.mem_image.mpr ⟨a₀, Finset.mem_univ _, rfl⟩
  let cmax := S.max' hS
  have hC (a : ι) : C a ≤ cmax :=
    Finset.le_max' S (C a)
      (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  refine ⟨(cremove : ℝ) + (cmax : ℝ) + clog, ?_⟩
  intro a u s r
  have heval : g a (pairCode s (natBits r)) = f a (s, r) := by
    simp [g, decodeFirst_pairCode, decodeSecond_pairCode,
      natBits, decodeBits_natBits]
  have hmap :
      oraclePrefixComplexityNat A u (pairCode s (natBits r)) ≤
        oraclePrefixComplexityNat A u (f a (s, r)) + C a := by
    simpa only [heval] using
      (Classical.choose_spec
        (pinnedRelConditionMap A (g a) (hg a)))
        u (pairCode s (natBits r))
  have hremoveNat :
      oraclePrefixComplexityNat A u s ≤
        oraclePrefixComplexityNat A u (pairCode s (natBits r)) +
          oracleNatComplexity A r + cremove := by
    simpa only [oracleNatComplexity, oracleComplexity] using
      hremove u s (natBits r)
  have hnat :
      oraclePrefixComplexityNat A u s ≤
        oraclePrefixComplexityNat A u (f a (s, r)) +
          oracleNatComplexity A r + cremove + C a := by
    omega
  have hreal :
      (oraclePrefixComplexityNat A u s : ℝ) ≤
        (oraclePrefixComplexityNat A u (f a (s, r)) : ℝ) +
          (oracleNatComplexity A r : ℝ) +
            (cremove : ℝ) + (C a : ℝ) := by
    exact_mod_cast hnat
  have hlog := hlog r
  have hcle : (C a : ℝ) ≤ (cmax : ℝ) := by exact_mod_cast hC a
  linarith


private theorem pinnedConditionBound_centers
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (e : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n))
    (b a : ℕ) (K : ℕ)
    (h : ∀ j : ℕ,
      dist ((euclideanPresentation n).ι j) z < dyadicRadius a →
        ∃ i : ℕ,
          dist ((euclideanPresentation m).ι i) e < dyadicRadius b ∧
          oraclePrefixComplexityNat A
            (natBits (euclideanCanonicalIndex m i))
            (natBits (euclideanCanonicalIndex n j)) ≤ K) :
    conditionalPrecisionComplexityNat m n hm hn A e z b a ≤ K := by
  have hBound :
      conditionalPrecisionComplexity m n hm hn A e z b a ≤
        (K : ENat) := by
    unfold conditionalPrecisionComplexity oracleConditionalIndexComplexity
    refine iSup_le fun j => iSup_le fun hj => ?_
    obtain ⟨i, hi, hcost⟩ := h j hj
    exact (iInf_le_of_le i (iInf_le_of_le hi le_rfl)).trans
      (by exact_mod_cast hcost)
  change
    (conditionalPrecisionComplexity m n hm hn A e z b a).toNat ≤ K
  apply ENat.natCast_le_natCast.mp
  rw [ENat.natCast_toNat
    (conditionalPrecisionComplexity_finite
      m n hm hn A e z b a)]
  exact hBound

private theorem conditionalPrecisionComplexityNat_ge_at_condition
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (e : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n))
    (b a : ℕ) (K j : ℕ)
    (hj : dist ((euclideanPresentation n).ι j) z < dyadicRadius a)
    (h : ∀ i : ℕ,
      dist ((euclideanPresentation m).ι i) e < dyadicRadius b →
        K ≤ oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex m i))
          (natBits (euclideanCanonicalIndex n j))) :
    K ≤ conditionalPrecisionComplexityNat m n hm hn A e z b a := by
  have hInner :
      (K : ENat) ≤
        (⨅ i : ℕ,
          ⨅ (_hi :
            dist ((euclideanPresentation m).ι i) e < dyadicRadius b),
            (oraclePrefixComplexityNat A
              (natBits (euclideanCanonicalIndex m i))
              (natBits (euclideanCanonicalIndex n j)) : ENat)) := by
    refine le_iInf fun i => le_iInf fun hi => ?_
    exact_mod_cast h i hi
  have hBound :
      (K : ENat) ≤
        conditionalPrecisionComplexity m n hm hn A e z b a := by
    unfold conditionalPrecisionComplexity oracleConditionalIndexComplexity
    exact le_iSup_of_le j (le_iSup_of_le hj hInner)
  change K ≤
    (conditionalPrecisionComplexity m n hm hn A e z b a).toNat
  apply ENat.natCast_le_natCast.mp
  rw [ENat.natCast_toNat
    (conditionalPrecisionComplexity_finite
      m n hm hn A e z b a)]
  exact hBound

/-- For every admissible rational condition centre, an advised
output centre of cost at most the global maximum-over-conditions
complexity exists. Thus the inner minimum can be used without
choosing one common output for all conditions.
Lutz–Stull (2020), Lemmas 2.6 and 3.3. -/
private theorem pinnedConditionBound_output
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Set ℕ)
    (e : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n))
    (b a : ℕ) (j : ℕ)
    (hj : dist ((euclideanPresentation n).ι j) z < dyadicRadius a) :
    ∃ i : ℕ,
      dist ((euclideanPresentation m).ι i) e < dyadicRadius b ∧
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex m i))
        (natBits (euclideanCanonicalIndex n j)) ≤
          conditionalPrecisionComplexityNat m n hm hn A e z b a := by
  let K := conditionalPrecisionComplexityNat
    m n hm hn A e z b a
  by_contra hnone
  have hEvery (i : ℕ)
      (hi : dist ((euclideanPresentation m).ι i) e < dyadicRadius b) :
      K + 1 ≤ oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex m i))
        (natBits (euclideanCanonicalIndex n j)) := by
    have hnot :
        ¬ oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex m i))
          (natBits (euclideanCanonicalIndex n j)) ≤ K := by
      intro hle
      exact hnone ⟨i, hi, hle⟩
    omega
  have hBad :=
    conditionalPrecisionComplexityNat_ge_at_condition
      m n hm hn A e z b a (K + 1) j hj hEvery
  change K + 1 ≤ K at hBad
  omega

/-- A fixed finite family of oracle-computable maps is sufficient:
at each input centre some member must output a valid new centre. -/
theorem pinnedRelConditionCenters
    (A : Set ℕ) (m n d : ℕ) (hm : 0 < m) (hn : 0 < n) (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin d))
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → BitString × ℕ → BitString)
    (hf : ∀ a, ComputableIn {charOracle A} (f a))
    (hcover : ∀ t j : ℕ, dist ((euclideanPresentation n).ι j) y < dyadicRadius t →
      ∃ (a : ι) (k : ℕ), dist ((euclideanPresentation d).ι k) z < dyadicRadius t ∧
        f a (natBits (euclideanCanonicalIndex n j), t) =
          natBits (euclideanCanonicalIndex d k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r t : ℕ, t ≤ r →
      (conditionalPrecisionComplexityNat m n hm hn A x y r t : ℝ) ≤
        (conditionalPrecisionComplexityNat m d hm hd A x z r t : ℝ) +
          (C * Real.logb 2 ((r : ℝ) + 2) + C) := by
  obtain ⟨c, hc⟩ := pinnedRelConditionPrecisionFinite A f hf
  let C := 2 + |c|
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro r t htr
  let Q := conditionalPrecisionComplexityNat m d hm hd A x z r t
  let E := C * Real.logb 2 ((r : ℝ) + 2) + C
  have hl : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hlog : Real.logb 2 ((t : ℝ) + 1) ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (by
        have hh : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast htr
        linarith only [hh])
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hlocal : conditionalPrecisionComplexityNat m n hm hn A x y r t ≤ Q + ⌊E⌋₊ := by
    apply pinnedConditionBound_centers
    intro j hj
    obtain ⟨a, k, hk, hcode⟩ := hcover t j hj
    obtain ⟨i, hi, hcost⟩ := pinnedConditionBound_output m d hm hd A x z r t k hk
    refine ⟨i, hi, ?_⟩
    have h := hc a (natBits (euclideanCanonicalIndex m i))
      (natBits (euclideanCanonicalIndex n j)) t
    rw [hcode] at h
    have hbound : 2 * Real.logb 2 ((t : ℝ) + 1) + c ≤ E := by
      dsimp only [E, C]
      rw [add_mul]
      have hh := mul_nonneg (abs_nonneg c) hl
      linarith only [hh, hlog, le_abs_self c, abs_nonneg c]
    have hcostR : (oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex m i))
        (natBits (euclideanCanonicalIndex d k)) : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast hcost
    have hh : (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex m i))
        (natBits (euclideanCanonicalIndex n j)) : ℝ) ≤ (Q : ℝ) + E := by
      linarith only [h, hcostR, hbound]
    have hfloor := Nat.le_floor hh
    rw [add_comm (Q : ℝ) E, Nat.floor_add_natCast hE] at hfloor
    simpa only [add_comm] using hfloor
  have hlocalR : (conditionalPrecisionComplexityNat m n hm hn A x y r t : ℝ) ≤
      (Q : ℝ) + (⌊E⌋₊ : ℝ) := by exact_mod_cast hlocal
  exact hlocalR.trans (add_le_add (le_refl _) (Nat.floor_le hE))

end Kolmogorov.PointToSet
