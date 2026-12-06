/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.SingletonStoppingCounterexample
import EffectiveDimension.SelfSimilar.VariableRatioOverlap
import EffectiveDimension.SelfSimilar.VariableRatioCandidateComputability
import EffectiveDimension.SelfSimilar.VariableRatioApproximationRelative
import EffectiveDimension.SelfSimilar.VariableRatioExample

/-!
# Existence of the canonical stopping family

Lutz–Mayordomo, Lemma 6.5 (short version Lemma 4.5).  With the contraction
ratios computable, or determined by two separated points of the computable
domain, there is one decidable family of precision-indexed words with the
three printed clauses: no word of one level is a proper prefix of a word of a
coarser level, each address has a unique prefix at each level, and the
information band `r·d < I(w) < r·d + α` holds.  Without such a hypothesis the
statement fails on a singleton domain
(`lutzMayordomo_lemma65_printed_false`).

The family is the rational crossing test of the minimal stopping word, with the
safety margin `m₀` fixed from the information hypothesis.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability

noncomputable section

/-- Every finite word is the initial segment of some infinite address. -/
private theorem exists_address_with_prefix {k : ℕ} (hk : 0 < k) (w : List (Fin k)) :
    ∃ T : KarySequence k, VariablePrefixOf w T := by
  refine ⟨fun j => if h : j < w.length then w[j] else ⟨0, hk⟩, ?_⟩
  unfold VariablePrefixOf kAryPrefix
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [h1]

private theorem kAryPrefix_take_prefix {k : ℕ} (T : KarySequence k) {m n : ℕ} (hmn : m ≤ n) :
    (kAryPrefix T n).take m = kAryPrefix T m := by
  simp only [kAryPrefix]
  rw [← List.map_take]
  simp [List.take_range, Nat.min_eq_left hmn]

/-- **Lutz–Mayordomo, Lemma 6.5 (Lemma 4.5), computable ratios.**  If the contraction
ratios are computable, then for every similarity dimension `d` and every
`α > d log₂(1 / c_min)` there is a computable Boolean family of words with the
three clauses of the lemma. -/
theorem exists_canonicalStoppingFamily_of_computable_ratios {k : ℕ}
    (R : VariableRatioSystem k) (hR : IsComputableRealFamilyIn (∅ : Set ℕ) R.ratio)
    (d α : ℝ) (hd : IsSimilarityDimension R d)
    (hα : d * Real.logb 2 R.minRatio⁻¹ < α) :
    ∃ A, CanonicalStoppingFamily R d α A := by
  obtain ⟨A, hAin⟩ := exists_variableRatioApproximation_of_computable_ratios ∅ R hR
  have hEmptyOracle : Partrec (charOracle (∅ : Set ℕ)) := by
    have h : Computable (fun _ : ℕ => (0 : ℕ)) := Computable.const 0
    have hfun : charOracle (∅ : Set ℕ) = ((fun _ : ℕ => (0 : ℕ)) : ℕ →. ℕ) := by
      funext n
      simp [charOracle]
    rw [hfun]
    exact h.partrec
  have hA : VariableRatioApproximationComputable R A := by
    have hAin' : ComputableIn {charOracle (∅ : Set ℕ)}
        (fun p : Fin k × ℕ => A.approx p.1 p.2) := hAin
    apply hAin'.partrec_of_oracle
    intro g hg
    have heq : g = charOracle (∅ : Set ℕ) := Set.mem_singleton_iff.mp hg
    rw [heq]
    exact hEmptyOracle
  obtain ⟨m₀, hm₀⟩ := exists_stoppingSafetyMargin R d α hd hα
  have hm2 : 2 ≤ m₀ := hm₀.1
  have hk : 0 < k := lt_of_lt_of_le (by decide) R.card_ge_two
  have hiff := variableRatioCrossingTest_iff R A m₀
  refine ⟨fun z => variableRatioCrossingTest R A m₀ z.1 z.2, ?_, ?_, ?_, ?_⟩
  · exact variableRatioCrossingTest_computable R A hA m₀
  · intro r s hsr u v hu hv hpp
    have hu' := (hiff r u).1 hu
    have hv' := (hiff s v).1 hv
    rcases hsr.eq_or_lt with hsr' | hlt
    · subst hsr'
      have hpre : u <+: v := List.prefix_iff_eq_take.mpr hpp.1
      have huv := variableStoppingCrossing_eq_of_prefix R A m₀ s u v hu' hv' hpre
      exact lt_irrefl _ (huv ▸ hpp.2)
    · obtain ⟨T, hT⟩ := exists_address_with_prefix hk v
      have huT : VariablePrefixOf u T := by
        unfold VariablePrefixOf at hT ⊢
        have h1 : u.length ≤ v.length := hpp.2.le
        calc u = v.take u.length := hpp.1
          _ = (kAryPrefix T v.length).take u.length := by rw [← hT]
          _ = kAryPrefix T u.length := kAryPrefix_take_prefix T h1
      exact variableCanonicalPrefix_cross_level R A m₀ s r hm2 hlt T v u
        ⟨hv', hT⟩ ⟨hu', huT⟩ hpp
  · intro r T
    obtain ⟨w, hw, huniq⟩ := existsUnique_variableCanonicalPrefix R A m₀ hm2 r T
    refine ⟨w, ⟨(hiff r w).2 hw.1, hw.2⟩, ?_⟩
    rintro w' ⟨h1, h2⟩
    exact huniq w' ⟨(hiff r w').1 h1, h2⟩
  · intro r w hw
    obtain ⟨T, hT⟩ := exists_address_with_prefix hk w
    exact variableCanonicalPrefix_information_band R A d α hd m₀ hm₀ r T w
      ⟨(hiff r w).1 hw, hT⟩

/-- **Lutz–Mayordomo, Lemma 6.5 (Lemma 4.5), separated domain.**  For a represented
closed-domain IFS whose presentation has two distinct ideal points, the stopping
family of the printed lemma exists.  The singleton domain, where the ratios are
not determined by the maps, is excluded by the separation hypothesis. -/
theorem exists_canonicalStoppingFamily_of_separated {n k : ℕ} (S : ClosedDomainIFS n k)
    (hS : ClosedDomainRepresentedIFSIn (∅ : Set ℕ) S) (a b : ℕ)
    (hsep : 0 < dist (hS.presentation.ι a) (hS.presentation.ι b))
    (d α : ℝ) (hd : IsSimilarityDimension S.ratios d)
    (hα : d * Real.logb 2 S.ratios.minRatio⁻¹ < α) :
    ∃ A, CanonicalStoppingFamily S.ratios d α A :=
  exists_canonicalStoppingFamily_of_computable_ratios S.ratios
    (hS.ratios_computableIn_of_separated a b hsep) d α hd hα

/-- The printed Lemma 6.5 with the repaired hypothesis: the represented domain has two
distinct ideal points. -/
def LutzMayordomoLemma65Separated : Prop :=
  ∀ (n k : ℕ) (S : ClosedDomainIFS n k),
    ComputableEuclideanClosedSet n S.domain →
    ∀ hS : ClosedDomainRepresentedIFSIn (∅ : Set ℕ) S,
    (∃ a b : ℕ, 0 < dist (hS.presentation.ι a) (hS.presentation.ι b)) →
    ∀ d : ℝ, IsSimilarityDimension S.ratios d →
    ∀ α : ℝ, d * Real.logb 2 S.ratios.minRatio⁻¹ < α →
      ∃ A, CanonicalStoppingFamily S.ratios d α A

/-- Lutz–Mayordomo, Lemma 6.5 (Lemma 4.5), with two separated ideal points. -/
theorem lutzMayordomo_lemma65_separated : LutzMayordomoLemma65Separated :=
  fun _ _ S _ hS ⟨a, b, hab⟩ d hd α hα =>
    exists_canonicalStoppingFamily_of_separated S hS a b hab d α hd hα

/-- The hypotheses are met by the two half-ratio similarities `x ↦ x / 2`,
`x ↦ (x + 1) / 2`, with similarity dimension `1`. -/
theorem exists_canonicalStoppingFamily_dyadicHalf :
    ∃ A, CanonicalStoppingFamily dyadicHalfRatios 1
      (1 * Real.logb 2 dyadicHalfRatios.minRatio⁻¹ + 1) A := by
  have hR : IsComputableRealFamilyIn (∅ : Set ℕ) dyadicHalfRatios.ratio := by
    refine ⟨fun _ => (1 / 2 : ℚ), (Computable.const (1 / 2 : ℚ)).computableIn, fun i p => ?_⟩
    simp [dyadicHalfRatios]
  have hd : IsSimilarityDimension dyadicHalfRatios 1 := by
    refine ⟨one_pos, ?_⟩
    simp [similarityPowerSum, dyadicHalfRatios]
  exact exists_canonicalStoppingFamily_of_computable_ratios dyadicHalfRatios hR 1 _ hd
    (lt_add_one _)

end

end Kolmogorov.PointToSet
