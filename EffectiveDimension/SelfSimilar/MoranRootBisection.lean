/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.VariableRatioPointDimension
import EffectiveDimension.SelfSimilar.SimilarityProbabilityRealPower

/-!
# Computable Moran roots and point dimensions

Rational power sums and certified brackets give a dyadic name for the
Moran root. This supplies the similarity-dimension computability used in
the point-dimension identities. Lutz–Mayordomo (2008), Lemma 6.5,
equation (6.4), and Theorem 6.6.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability BigOperators ENNReal

private theorem moranFamily_add {α : Type*} [Primcodable α]
    (O : Set ℕ) (f g : α → ℝ)
    (hf : IsComputableRealFamilyIn O f)
    (hg : IsComputableRealFamilyIn O g) :
    IsComputableRealFamilyIn O (fun a => f a + g a) := by
  obtain ⟨u, hu, hue⟩ := hf
  obtain ⟨v, hv, hve⟩ := hg
  have hp := Computable.succ.comp
    (Computable.snd : Computable (Prod.snd : α × ℕ → ℕ))
  have hargs :=
    (Computable.fst : Computable (Prod.fst : α × ℕ → α)).pair hp
  have hu' := hu.comp hargs.computableIn
  have hv' := hv.comp hargs.computableIn
  have h := computable₂_ratAdd.computableIn₂.comp hu' hv'
  refine ⟨fun z => u (z.1, z.2 + 1) + v (z.1, z.2 + 1), ?_, ?_⟩
  · exact h.of_eq fun z => rfl
  · intro a p
    rw [Rat.cast_add]
    calc
      |(u (a, p + 1) : ℝ) + (v (a, p + 1) : ℝ) -
          (f a + g a)| =
          |((u (a, p + 1) : ℝ) - f a) +
            ((v (a, p + 1) : ℝ) - g a)| := by
        congr 1
        ring
      _ ≤ |(u (a, p + 1) : ℝ) - f a| +
          |(v (a, p + 1) : ℝ) - g a| := abs_add_le _ _
      _ < (2 : ℝ)⁻¹ ^ (p + 1) + (2 : ℝ)⁻¹ ^ (p + 1) :=
        add_lt_add (hue a (p + 1)) (hve a (p + 1))
      _ = (2 : ℝ)⁻¹ ^ p := by
        simp only [pow_succ]
        ring

private theorem similarityPowerSum_rational_computableIn
    {k : ℕ} (O : Set ℕ) (S : VariableRatioSystem k)
    (hc : IsComputableRealFamilyIn O S.ratio) :
    IsComputableRealFamilyIn O
      (fun q : ℚ => similarityPowerSum S (q : ℝ)) := by
  classical
  obtain ⟨v, hv, herr⟩ := hc
  have hcoord (i : Fin k) : IsComputableRealIn O (S.ratio i) := by
    refine ⟨fun z : Unit × ℕ => v (i, z.2), ?_, ?_⟩
    · have hargs := (Computable.const i).pair
        (Computable.snd : Computable (Prod.snd : Unit × ℕ → ℕ))
      have h := hv.comp hargs.computableIn
      exact h.of_eq fun z => rfl
    · intro a p
      exact herr i p
  have hpower (i : Fin k) :
      IsComputableRealFamilyIn O
        (fun q : ℚ => S.ratio i ^ (q : ℝ)) :=
    computableRealFamilyIn_rpow_rat O (hcoord i) (S.ratio_pos i)
  have hsum (s : Finset (Fin k)) :
      IsComputableRealFamilyIn O
        (fun q : ℚ => ∑ i ∈ s, S.ratio i ^ (q : ℝ)) := by
    induction s using Finset.induction_on with
    | empty =>
        have hzero := (Computable.const (0 : ℚ) :
          Computable (fun _ : ℚ × ℕ => (0 : ℚ))).computableIn
          (O := {charOracle O})
        refine ⟨fun _ => (0 : ℚ), ?_, ?_⟩
        · exact hzero.of_eq fun z => rfl
        · intro q p
          simp only [Finset.sum_empty, Rat.cast_zero, sub_self, abs_zero]
          exact pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) p
    | @insert i s hi ih =>
        simpa only [Finset.sum_insert hi] using
          moranFamily_add O
            (fun q : ℚ => S.ratio i ^ (q : ℝ))
            (fun q : ℚ => ∑ j ∈ s, S.ratio j ^ (q : ℝ))
            (hpower i) ih
  simpa only [similarityPowerSum] using hsum Finset.univ

private theorem moranBracketSearch {α β : Type*} [Primcodable α] [Primcodable β]
    (O : Set ℕ) (e : ℕ → β) (he : Computable e)
    (heonto : Function.Surjective e) (test : α × β → Bool)
    (ht : ComputableIn {charOracle O} test)
    (hex : ∀ a, ∃ b, test (a, b) = true) :
    ∃ f : α → β, ComputableIn {charOracle O} f ∧
      ∀ a, test (a, f a) = true := by
  let p : α → ℕ → Bool := fun a n => test (a, e n)
  have hf := (Computable.fst : Computable (Prod.fst : α × ℕ → α))
  have hs := he.comp (Computable.snd : Computable (Prod.snd : α × ℕ → ℕ))
  have harg := (hf.pair hs).computableIn (O := {charOracle O})
  have hp := ht.comp harg
  have hdom (a : α) : (Nat.rfind (fun n => Part.some (p a n))).Dom := by
    refine (Nat.rfind_dom (p := fun n => Part.some (p a n))).2 ?_
    obtain ⟨b, hb⟩ := hex a
    obtain ⟨n, rfl⟩ := heonto b
    exact ⟨n, by simpa only [Part.mem_some_iff] using hb.symm,
      fun {_} _ => trivial⟩
  have hsearch := PartrecIn.rfind hp.to₂.partrecIn₂
  have hk := hsearch.of_eq_tot (fun a => Part.get_mem (hdom a))
  have heO := he.computableIn (O := {charOracle O})
  have hout := heO.comp hk
  refine ⟨fun a => e ((Nat.rfind (fun n => Part.some (p a n))).get (hdom a)), ?_, ?_⟩
  · exact hout.of_eq fun a => rfl
  · intro a
    exact (Part.mem_some_iff.mp (Nat.rfind_spec (Part.get_mem (hdom a)))).symm

private theorem moranDyadicPrecision_computable :
    Computable (fun n : ℕ => (2 : ℚ)⁻¹ ^ n) := by
  have hs := (Computable.snd :
    Computable (Prod.snd : ℕ × (ℕ × ℚ) → ℕ × ℚ))
  have hv := (Computable.snd :
    Computable (Prod.snd : ℕ × ℚ → ℚ)).comp hs
  have hstep := computable₂_ratMul.comp hv (Computable.const ((2 : ℚ)⁻¹))
  have h := Computable.nat_rec Computable.id (Computable.const (1 : ℚ)) hstep.to₂
  exact h.of_eq fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ]
        exact congrArg (fun a : ℚ => a * (2 : ℚ)⁻¹) ih

private theorem strictAntiRoot_computable
    (O : Set ℕ) (F : ℝ → ℝ) (hF : StrictAnti F)
    (hf : IsComputableRealFamilyIn O (fun q : ℚ => F (q : ℝ)))
    (d : ℝ) (hd : F d = 1) :
    IsComputableRealIn O d := by
  obtain ⟨v, hv, hve⟩ := hf
  let ε : ℕ → ℚ := fun p => (2 : ℚ)⁻¹ ^ p
  have hεcast (p : ℕ) : (ε p : ℝ) = (2 : ℝ)⁻¹ ^ p := by simp [ε]
  let test : ℕ × (ℚ × ℕ) → Bool := fun z =>
    decide (1 + ε z.2.2 < v (z.2.1 - ε z.1, z.2.2)) &&
    decide (v (z.2.1 + ε z.1, z.2.2) + ε z.2.2 < 1)
  have htest_spec (z : ℕ × (ℚ × ℕ)) :
      test z = true ↔
        1 + ε z.2.2 < v (z.2.1 - ε z.1, z.2.2) ∧
        v (z.2.1 + ε z.1, z.2.2) + ε z.2.2 < 1 := by
    simp [test]
  have htest : ComputableIn {charOracle O} test := by
    have hp := (Computable.fst :
      Computable (Prod.fst : ℕ × (ℚ × ℕ) → ℕ))
    have hw := (Computable.snd :
      Computable (Prod.snd : ℕ × (ℚ × ℕ) → ℚ × ℕ))
    have ht := (Computable.fst : Computable (Prod.fst : ℚ × ℕ → ℚ)).comp hw
    have hs := (Computable.snd : Computable (Prod.snd : ℚ × ℕ → ℕ)).comp hw
    have he := moranDyadicPrecision_computable.comp hp
    have hb := moranDyadicPrecision_computable.comp hs
    have hlarg := ((computable₂_ratSub.comp ht he).pair hs).computableIn
      (O := {charOracle O})
    have hl := hv.comp hlarg
    have hrarg := ((computable₂_ratAdd.comp ht he).pair hs).computableIn
      (O := {charOracle O})
    have hr := hv.comp hrarg
    have hbO := hb.computableIn (O := {charOracle O})
    have hlt : Computable₂ (fun a b : ℚ => decide (a < b)) :=
      ComputableReals.primrec_ratLt.decide.to_comp
    have hleft := hlt.computableIn₂.comp
      (computable₂_ratAdd.computableIn₂.comp (ComputableIn.const (1 : ℚ)) hbO) hl
    have hright := hlt.computableIn₂.comp
      (computable₂_ratAdd.computableIn₂.comp hr hbO) (ComputableIn.const (1 : ℚ))
    have hand := (Primrec.dom_finite (fun z : Bool × Bool => z.1 && z.2)).to_comp
    have h := (hand.computableIn (O := {charOracle O})).comp
      (hleft.pair hright)
    exact h.of_eq fun z => by simp only [test, ε]
  have hex : ∀ p : ℕ, ∃ w : ℚ × ℕ, test (p, w) = true := by
    intro p
    have he : 0 < (ε p : ℝ) := by rw [hεcast]; positivity
    obtain ⟨t, ht₁, ht₂⟩ := exists_rat_btwn
      (show d - (ε p : ℝ) / 2 < d + (ε p : ℝ) / 2 by
        linarith only [he])
    have htlo : ((t - ε p : ℚ) : ℝ) < d := by
      rw [Rat.cast_sub]
      linarith only [ht₂, he]
    have hthi : d < ((t + ε p : ℚ) : ℝ) := by
      rw [Rat.cast_add]
      linarith only [ht₁, he]
    have hlo : 1 < F ((t - ε p : ℚ) : ℝ) := by
      simpa only [hd] using hF htlo
    have hhi : F ((t + ε p : ℚ) : ℝ) < 1 := by
      simpa only [hd] using hF hthi
    have hg : 0 < min
        ((F ((t - ε p : ℚ) : ℝ) - 1) / 2)
        ((1 - F ((t + ε p : ℚ) : ℝ)) / 2) :=
      lt_min (by linarith only [hlo]) (by linarith only [hhi])
    obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one hg
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    have hs₁ : 2 * (ε s : ℝ) <
        F ((t - ε p : ℚ) : ℝ) - 1 := by
      have h := (lt_min_iff.mp hs).1
      rw [hεcast s]
      linarith only [h]
    have hs₂ : 2 * (ε s : ℝ) <
        1 - F ((t + ε p : ℚ) : ℝ) := by
      have h := (lt_min_iff.mp hs).2
      rw [hεcast s]
      linarith only [h]
    have hl' := hve (t - ε p) s
    have hr' := hve (t + ε p) s
    rw [← hεcast s] at hl' hr'
    obtain ⟨hl₁, hl₂⟩ := abs_lt.mp hl'
    obtain ⟨hr₁, hr₂⟩ := abs_lt.mp hr'
    refine ⟨(t, s), ?_⟩
    apply (htest_spec (p, (t, s))).2
    constructor
    · have h : (1 : ℝ) + (ε s : ℝ) <
          (v (t - ε p, s) : ℝ) := by
        linarith only [hs₁, hl₁]
      exact_mod_cast h
    · have h : (v (t + ε p, s) : ℝ) + (ε s : ℝ) < 1 := by
        linarith only [hs₂, hr₂]
      exact_mod_cast h
  let e : ℕ → ℚ × ℕ := Denumerable.ofNat (ℚ × ℕ)
  have he : Computable e := Computable.ofNat (ℚ × ℕ)
  have heonto : Function.Surjective e := by
    intro b
    let : Encodable (ℚ × ℕ) :=
      (inferInstance : Denumerable (ℚ × ℕ)).toEncodable
    refine ⟨Encodable.encode b, ?_⟩
    exact Denumerable.ofNat_encode b
  obtain ⟨f, hfcomp, hfs⟩ :=
    moranBracketSearch O e he heonto test htest hex
  have hout := (Computable.fst :
    Computable (Prod.fst : ℚ × ℕ → ℚ)).computableIn.comp hfcomp
  have hname := hout.comp (Computable.snd :
    Computable (Prod.snd : Unit × ℕ → ℕ)).computableIn
  refine ⟨fun z : Unit × ℕ => (f z.2).1, ?_, ?_⟩
  · exact hname.of_eq fun z => rfl
  · intro i p
    have hh := (htest_spec (p, f p)).1 (hfs p)
    have hl' := hve ((f p).1 - ε p) (f p).2
    have hr' := hve ((f p).1 + ε p) (f p).2
    rw [← hεcast (f p).2] at hl' hr'
    obtain ⟨hl₁, hl₂⟩ := abs_lt.mp hl'
    obtain ⟨hr₁, hr₂⟩ := abs_lt.mp hr'
    have hlo : 1 < F (((f p).1 - ε p : ℚ) : ℝ) := by
      have h : (1 : ℝ) + (ε (f p).2 : ℝ) <
          (v ((f p).1 - ε p, (f p).2) : ℝ) := by
        exact_mod_cast hh.1
      linarith only [h, hl₂]
    have hhi : F (((f p).1 + ε p : ℚ) : ℝ) < 1 := by
      have h : (v ((f p).1 + ε p, (f p).2) : ℝ) +
          (ε (f p).2 : ℝ) < 1 := by
        exact_mod_cast hh.2
      linarith only [h, hr₁]
    have hdlo : (((f p).1 - ε p : ℚ) : ℝ) < d := by
      by_contra hn
      have hle := hF.antitone (le_of_not_gt hn)
      rw [hd] at hle
      exact (not_lt_of_ge hle) hlo
    have hdhi : d < (((f p).1 + ε p : ℚ) : ℝ) := by
      by_contra hn
      have hle := hF.antitone (le_of_not_gt hn)
      rw [hd] at hle
      exact (not_lt_of_ge hle) hhi
    simp only [Rat.cast_sub, Rat.cast_add, hεcast] at hdlo hdhi
    apply abs_lt.mpr
    constructor <;> linarith only [hdlo, hdhi]

/-- The Moran root is relatively computable from its contraction ratios.
Lutz–Mayordomo (2008), Lemma 6.5 and equation (6.4). -/
theorem similarityDimension_computableIn {k : ℕ} (O : Set ℕ)
    (S : VariableRatioSystem k)
    (hc : IsComputableRealFamilyIn O S.ratio)
    (d : ℝ) (hd : IsSimilarityDimension S d) :
    IsComputableRealIn O d := by
  exact strictAntiRoot_computable O (similarityPowerSum S)
    (fun _ _ h => similarityPowerSum_lt_of_lt S h)
    (similarityPowerSum_rational_computableIn O S hc) d hd.2

/-- The lower point dimension identity with similarity-dimension
computability derived from the represented contractions.
Lutz–Mayordomo (2008), Lemma 6.5 and Theorem 6.6, equation (6.10). -/
theorem variableRatioCoding_pointDimension_eq_of_similarityDimension
    {n k : ℕ} (hn : 0 < n)
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (hA : VariableRatioApproximationComputable S.ratios A)
    (hS : VariableRatioRepresentedIFSIn O S)
    (d α : ℝ) (hd : IsSimilarityDimension S.ratios d)
    (m₀ : ℕ) (hm₀ : StoppingSafetyMargin S.ratios d α m₀)
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hOSC : VariableRatioOSC S G)
    (T : KarySequence k) :
    (staticPointDimensions (euclideanPresentation n) O
        (variableCodingMap S T)).1 =
      ENNReal.ofReal d * billingsleyDimension
        (similarityBillingsleyProbability S.ratios d hd) O T := by
  have hd' : IsComputableRealIn O d :=
    similarityDimension_computableIn O S.ratios
      (variableRatio_ratios_computableIn hn O S hS) d hd
  have hπc : IsComputableRealFamilyIn O
      (fun i => similarityProbability S.ratios d i) :=
    variableRatio_similarityProbability_computableIn
      hn O S hS d hd' hd.1
  exact variableRatioCoding_pointDimension_eq
    hn O S A hA hS d α hd m₀ hm₀ g scale hOSC hπc T

/-- The upper point dimension identity with similarity-dimension
computability derived from the represented contractions.
Lutz–Mayordomo (2008), Lemma 6.5 and Theorem 6.6, equation (6.11). -/
theorem variableRatioCoding_strongPointDimension_eq_of_similarityDimension
    {n k : ℕ} (hn : 0 < n)
    (O : Set ℕ) (S : VariableRatioIFS n k)
    (A : VariableRatioApproximation S.ratios)
    (hA : VariableRatioApproximationComputable S.ratios A)
    (hS : VariableRatioRepresentedIFSIn O S)
    (d α : ℝ) (hd : IsSimilarityDimension S.ratios d)
    (m₀ : ℕ) (hm₀ : StoppingSafetyMargin S.ratios d α m₀)
    {G : Set (VariableRatioSpace n)}
    (g : VariableRatioOSCGeometry S G)
    (scale : VariableRatioOSCScaleGeometry S G g)
    (hOSC : VariableRatioOSC S G)
    (T : KarySequence k) :
    (staticPointDimensions (euclideanPresentation n) O
        (variableCodingMap S T)).2 =
      ENNReal.ofReal d * billingsleyStrongDimension
        (similarityBillingsleyProbability S.ratios d hd) O T := by
  have hd' : IsComputableRealIn O d :=
    similarityDimension_computableIn O S.ratios
      (variableRatio_ratios_computableIn hn O S hS) d hd
  have hπc : IsComputableRealFamilyIn O
      (fun i => similarityProbability S.ratios d i) :=
    variableRatio_similarityProbability_computableIn
      hn O S hS d hd' hd.1
  exact variableRatioCoding_strongPointDimension_eq
    hn O S A hA hS d α hd m₀ hm₀ g scale hOSC hπc T

end Kolmogorov.PointToSet
