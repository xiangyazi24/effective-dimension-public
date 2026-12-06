/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.ComputableDomain
import EffectiveDimension.SelfSimilar.VariableRatioStoppingBounds
import EffectiveDimension.SelfSimilar.ClosedDomainComputable
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Computability.PartrecCode

/-!
# The singleton-domain obstruction to canonical stopping families

Lutz–Mayordomo, Lemma 6.5 (short version Lemma 4.5). On a one-point
domain the distance equation does not determine the contraction ratios.
For equal ratios the information of a word is its length, so one
computable stopping family determines at most one similarity dimension.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Metric Set
open scoped Computability

noncomputable section

/-- The three clauses of Lutz–Mayordomo, Lemma 6.5, for a single
decidable family of precision-indexed words. -/
def CanonicalStoppingFamily {k : ℕ} (S : VariableRatioSystem k)
    (d α : ℝ) (A : ℕ × List (Fin k) → Bool) : Prop :=
  Computable A ∧
    (∀ r s : ℕ, s ≤ r → ∀ u v : List (Fin k),
      A (r, u) = true → A (s, v) = true → ¬ VariableProperPrefix u v) ∧
    (∀ r : ℕ, ∀ T : KarySequence k,
      ∃! w : List (Fin k), A (r, w) = true ∧ VariablePrefixOf w T) ∧
    (∀ r : ℕ, ∀ w : List (Fin k), A (r, w) = true →
      (r : ℝ) * d < variableInformation S d w ∧
        variableInformation S d w < (r : ℝ) * d + α)

/-- Lutz–Mayordomo, Lemma 6.5 (short version Lemma 4.5), read with
recorded contraction ratios as in the distance equation, and without a
separate computability assumption on those ratios. -/
def LutzMayordomoLemma65Printed : Prop :=
  ∀ (n k : ℕ) (S : ClosedDomainIFS n k),
    ComputableEuclideanClosedSet n S.domain →
    Nonempty (ClosedDomainRepresentedIFSIn (∅ : Set ℕ) S) →
    ∀ d : ℝ, IsSimilarityDimension S.ratios d →
    ∀ α : ℝ, d * Real.logb 2 S.ratios.minRatio⁻¹ < α →
      ∃ A, CanonicalStoppingFamily S.ratios d α A

private def singletonRatios (d : ℝ) (hd : 0 < d) : VariableRatioSystem 2 where
  card_ge_two := le_rfl
  ratio := fun _ => (2 : ℝ) ^ (-d⁻¹)
  ratio_pos := fun _ => Real.rpow_pos_of_pos (by norm_num) _
  ratio_lt_one := fun _ =>
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (inv_pos.mpr hd))

private def singletonSystem (d : ℝ) (hd : 0 < d) : ClosedDomainIFS 1 2 where
  dimension_pos := by omega
  ratios := singletonRatios d hd
  domain := {0}
  domain_closed := isClosed_singleton
  domain_nonempty := ⟨0, by simp⟩
  step := fun _ x => x
  step_dist := by
    intro i x y
    have he : x = y := Subtype.ext (by
      have hx : x.val = 0 := x.property
      have hy : y.val = 0 := y.property
      exact hx.trans hy.symm)
    rw [he, dist_self, mul_zero]

private theorem singletonDomain_computable :
    ComputableEuclideanClosedSet 1 ({0} : Set (VariableRatioSpace 1)) := by
  let j := @Encodable.encode (Fin 1 → ℚ) (@Primcodable.toEncodable _ _) 0
  have hj : (euclideanPresentation 1).ι j = 0 := by
    rw [euclideanIdealVector_center]
    simp [j, euclideanIdealVector, rationalEuclideanPoint]
    rfl
  let M := euclideanMetricName 1
  refine ⟨isClosed_singleton, ?_⟩
  refine ⟨fun z => M.approx ((z.1, j), z.2), ?_, ?_⟩
  · exact (M.approx_computable.comp
      ((Computable.fst.pair (Computable.const j)).pair Computable.snd)).computableIn
  · intro i r
    have h := M.approx_spec (i, j) r
    simpa only [hj, Metric.infDist_singleton, dyadicRadius] using h

private theorem singletonSystem_domain_computable (d : ℝ) (hd : 0 < d) :
    ComputableEuclideanClosedSet 1 (singletonSystem d hd).domain :=
  singletonDomain_computable

private theorem singletonSystem_represented (d : ℝ) (hd : 0 < d) :
    Nonempty (ClosedDomainRepresentedIFSIn (∅ : Set ℕ) (singletonSystem d hd)) := by
  let S := singletonSystem d hd
  obtain ⟨H⟩ := computableEuclideanClosedSet_euclideanNamedDomain S
    (singletonSystem_domain_computable d hd)
  have he : ∀ x y : S.domain, x = y := by
    intro x y
    apply Subtype.ext
    have hx : x.val = 0 := x.property
    have hy : y.val = 0 := y.property
    exact hx.trans hy.symm
  refine ⟨⟨H.presentation, H.presentation_computable, H.inclusion_represented, ?_⟩⟩
  intro i
  let R : (ℕ × ℚ) × (ℕ × ℚ) → Prop :=
    fun z => 0 < z.1.2 ∧ 0 < z.2.2
  have hR : IsREIn (∅ : Set ℕ) R := by
    have hlt := ComputableReals.primrec_ratLt.decide.to_comp
    have hb : Computable (fun z : (ℕ × ℚ) × (ℕ × ℚ) => decide (0 < z.1.2)) :=
      hlt.comp (Computable.const (0 : ℚ)) (Computable.snd.comp Computable.fst)
    have hc : Computable (fun z : (ℕ × ℚ) × (ℕ × ℚ) => decide (0 < z.2.2)) :=
      hlt.comp (Computable.const (0 : ℚ)) (Computable.snd.comp Computable.snd)
    apply isREIn_of_computable_decide
    exact ((Primrec.dom_bool₂ (fun a b : Bool => a && b)).to_comp.comp hb hc).of_eq
      (fun z => by simp [R])
  refine ⟨R, hR, ?_, ?_⟩
  · intro b c hbc
    refine ⟨hbc.1, hbc.2, ?_⟩
    intro y hy
    change dist y (H.presentation.ι c.1) < (c.2 : ℝ)
    rw [he y (H.presentation.ι c.1), dist_self]
    exact_mod_cast hbc.2
  · intro x c hx
    have hc : 0 < c.2 := by
      have h : dist (S.step i x) (H.presentation.ι c.1) < (c.2 : ℝ) := hx
      exact_mod_cast dist_nonneg.trans_lt h
    refine ⟨(0, 1), ⟨by norm_num, hc⟩, ?_⟩
    change dist x (H.presentation.ι 0) < ((1 : ℚ) : ℝ)
    rw [he x (H.presentation.ι 0), dist_self]
    norm_num

private theorem singletonSystem_dimension (d : ℝ) (hd : 0 < d) :
    IsSimilarityDimension (singletonSystem d hd).ratios d := by
  refine ⟨hd, ?_⟩
  have h : ((2 : ℝ) ^ (-d⁻¹)) ^ d = 1 / 2 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have he : -d⁻¹ * d = -1 := by field_simp
    rw [he, Real.rpow_neg_one]
    norm_num
  simp [similarityPowerSum, singletonSystem, singletonRatios, h]

private theorem singletonSystem_information (d : ℝ) (hd : 0 < d)
    (w : List (Fin 2)) :
    variableInformation (singletonSystem d hd).ratios d w = w.length := by
  have hlog : Real.logb 2 (((2 : ℝ) ^ (-d⁻¹))⁻¹) = d⁻¹ := by
    rw [Real.logb_inv, Real.logb_rpow (by norm_num) (by norm_num)]
    ring
  have hunit : d * d⁻¹ = 1 := mul_inv_cancel₀ hd.ne'
  induction w with
  | nil => simp [variableInformation]
  | cons i w ih =>
    rw [show i :: w = [i] ++ w from rfl, variableInformation_append, ih]
    simp [variableInformation, singletonSystem, singletonRatios, hlog, hunit, add_comm]

private theorem same_family_same_slope (d e : ℝ) (hd : 0 < d) (he : 0 < e)
    (α β : ℝ) (A : ℕ × List (Fin 2) → Bool)
    (hA : CanonicalStoppingFamily (singletonSystem d hd).ratios d α A)
    (hB : CanonicalStoppingFamily (singletonSystem e he).ratios e β A) :
    d = e := by
  have hband : ∀ r : ℕ, ∃ L : ℝ,
      (r : ℝ) * d < L ∧ L < (r : ℝ) * d + α ∧
      (r : ℝ) * e < L ∧ L < (r : ℝ) * e + β := by
    intro r
    obtain ⟨w, hw, _⟩ := hA.2.2.1 r (fun _ => 0)
    have h₁ := hA.2.2.2 r w hw.1
    have h₂ := hB.2.2.2 r w hw.1
    rw [singletonSystem_information] at h₁ h₂
    exact ⟨w.length, h₁.1, h₁.2, h₂.1, h₂.2⟩
  rcases lt_trichotomy d e with h | h | h
  · obtain ⟨r, hr⟩ := exists_nat_gt (α / (e - d))
    have hmul := (div_lt_iff₀ (sub_pos.mpr h)).mp hr
    obtain ⟨L, h₁, h₂, h₃, h₄⟩ := hband r
    exfalso
    nlinarith
  · exact h
  · obtain ⟨r, hr⟩ := exists_nat_gt (β / (d - e))
    have hmul := (div_lt_iff₀ (sub_pos.mpr h)).mp hr
    obtain ⟨L, h₁, h₂, h₃, h₄⟩ := hband r
    exfalso
    nlinarith

private theorem computable_bool_has_code {Z : Type} [Primcodable Z]
    (f : Z → Bool) (hf : Computable f) :
    ∃ c : Nat.Partrec.Code, ∀ z,
      c.eval (Encodable.encode z) = Part.some (Encodable.encode (f z)) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1
    (Partrec.bind_decode₂_iff.1 hf.partrec)
  refine ⟨c, fun z => ?_⟩
  rw [hc]
  simp

/-- Lutz–Mayordomo, Lemma 6.5 fails on some computable one-point
binary IFS when the contraction ratios are recorded independently of
the maps. The failure already occurs for equal ratios. -/
theorem lutzMayordomo_lemma65_singleton_counterexample :
    ∃ (S : ClosedDomainIFS 1 2) (d α : ℝ),
      S.domain = {0} ∧
      ComputableEuclideanClosedSet 1 S.domain ∧
      Nonempty (ClosedDomainRepresentedIFSIn (∅ : Set ℕ) S) ∧
      IsSimilarityDimension S.ratios d ∧
      d * Real.logb 2 S.ratios.minRatio⁻¹ < α ∧
      ¬ ∃ A, CanonicalStoppingFamily S.ratios d α A := by
  classical
  by_contra hn
  let S (x : ℝ) := singletonSystem (Real.exp x) (Real.exp_pos x)
  let α (x : ℝ) := Real.exp x * Real.logb 2 (S x).ratios.minRatio⁻¹ + 1
  have hα (x : ℝ) : Real.exp x * Real.logb 2 (S x).ratios.minRatio⁻¹ < α x := by
    dsimp [α]
    linarith
  have h (x : ℝ) : ∃ A, CanonicalStoppingFamily (S x).ratios (Real.exp x) (α x) A := by
    by_contra hbad
    exact hn ⟨S x, Real.exp x, α x, rfl,
      singletonSystem_domain_computable _ _, singletonSystem_represented _ _,
      singletonSystem_dimension _ _, hα x, hbad⟩
  choose A hA using h
  choose c hc using fun x => computable_bool_has_code (A x) (hA x).1
  have hinj : Function.Injective c := by
    intro x y hxy
    have hEq : A x = A y := by
      funext z
      have hz := hc x z
      rw [hxy, hc y z] at hz
      exact Encodable.encode_injective (Part.some_injective hz.symm)
    have he := hA y
    rw [← hEq] at he
    exact Real.exp_injective (same_family_same_slope _ _ (Real.exp_pos x)
      (Real.exp_pos y) _ _ _ (hA x) he)
  have : Countable ℝ := hinj.countable
  exact Cardinal.not_countable_real (Set.to_countable (Set.univ : Set ℝ))

/-- Lutz–Mayordomo, Lemma 6.5 (short version Lemma 4.5) is false
under the literal singleton-inclusive distance-equation definition. -/
theorem lutzMayordomo_lemma65_printed_false : ¬ LutzMayordomoLemma65Printed := by
  intro h
  obtain ⟨S, d, α, _, hD, hS, hd, hα, hn⟩ :=
    lutzMayordomo_lemma65_singleton_counterexample
  exact hn (h 1 2 S hD hS d hd α hα)

end

end Kolmogorov.PointToSet
