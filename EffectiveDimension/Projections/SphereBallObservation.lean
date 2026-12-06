/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.SphereCapCertificate

/-! # Finite ball observations for the fair direction sampler

A rational ball in the least-index Cauchy-name presentation is
recognized from finite interleaved binary information.
Lutz--Stull, Theorem 4.4. -/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter Set Metric MeasureTheory
open scoped ENNReal Topology Computability BigOperators

/-- The actual rational center used by the Euclidean presentation. -/
def sphereBallCenter (d i : ℕ) : Fin (d+1) → ℚ :=
  (@Encodable.decode (Fin (d+1) → ℚ) (@Primcodable.toEncodable _ _) i).getD 0

/-- The center enumeration is computable, with the same default as
the given Euclidean presentation. -/
theorem sphereBallCenter_computable (d : ℕ) :
    Computable (sphereBallCenter d) :=
  Computable.option_getD Computable.decode (Computable.const 0)

/-- The rational center agrees coordinatewise with the presentation. -/
theorem sphereBallCenter_cast (d i : ℕ) (j : Fin (d+1)) :
    (sphereBallCenter d i j : ℝ) = ((euclideanPresentation (d+1)).ι i) j :=
  rfl

/-- The rational dyadic radius. -/
def sphereBallRadius (r : ℕ) : ℚ := ((2 : ℚ)^r)⁻¹

/-- The dyadic radius in the two scalar fields is the same. -/
theorem sphereBallRadius_cast (r : ℕ) :
    (sphereBallRadius r : ℝ) = dyadicRadius r := by
  simp [sphereBallRadius, dyadicRadius, inv_pow]

/-- Coefficients of the pullback of a presentation ball. -/
def sphereBallCoefficients (d r i : ℕ) : ℚ × (Fin d → ℚ) × ℚ :=
  (sphereCapSquare (sphereBallCenter d i) (sphereBallRadius r),
   sphereCapLinear (sphereBallCenter d i),
   sphereCapConstant (sphereBallCenter d i) (sphereBallRadius r))

/-- The finite coefficient tuple is computable uniformly in the ball
radius index and center index. -/
theorem sphereBallCoefficients_computable (d : ℕ) :
    Computable (fun p : ℕ × ℕ => sphereBallCoefficients d p.1 p.2) := by
  let q (p : ℕ × ℕ) := sphereBallCenter d p.2
  let ρ (p : ℕ × ℕ) := sphereBallRadius p.1
  have hq : Computable q := (sphereBallCenter_computable d).comp Computable.snd
  have hρ : Computable ρ := computable_rational_dyadic_unit.comp Computable.fst
  have hqi (i : Fin (d+1)) : Computable (fun p : ℕ × ℕ => q p i) :=
    Computable.fin_app.comp hq (Computable.const i)
  have hsum := sphereQuadratic_computable
    (fun _ : ℕ × ℕ => (1 : ℚ)) (fun _ => (1 : ℚ))
    (fun _ _ => (0 : ℚ)) q
    (Computable.const 1) (Computable.const 1) (fun _ => Computable.const 0) hqi
  have hρsq := (computable₂_ratMul.comp hρ hρ).of_eq
    (fun p => (pow_two (ρ p)).symm)
  have hbase : Computable (fun p : ℕ × ℕ => sphereCapBase (q p) (ρ p)) :=
    (computable₂_ratSub.comp hsum hρsq).of_eq
      (fun p => by simp [sphereChartQuadratic, sphereCapBase, add_comm])
  have htwo := computable₂_ratMul.comp (Computable.const 2) (hqi 0)
  have hA := computable₂_ratSub.comp hbase htwo
  have hC := computable₂_ratAdd.comp hbase htwo
  have hB : Computable (fun p : ℕ × ℕ => sphereCapLinear (q p)) := by
    apply computable_rational_coordinates
    intro i
    exact computable₂_ratMul.comp (Computable.const (-4)) (hqi i.succ)
  exact (hA.pair (hB.pair hC)).of_eq (fun _ => rfl)

/-- Coefficients commute with casting the rational presentation to
the real Euclidean space. -/
theorem sphereBallCoefficients_cast (d r i : ℕ) :
    ((sphereBallCoefficients d r i).1 : ℝ) =
      sphereCapSquare (fun k => ((euclideanPresentation (d+1)).ι i) k) (dyadicRadius r) ∧
    (fun k => ((sphereBallCoefficients d r i).2.1 k : ℝ)) =
      sphereCapLinear (fun k => ((euclideanPresentation (d+1)).ι i) k) ∧
    ((sphereBallCoefficients d r i).2.2 : ℝ) =
      sphereCapConstant (fun k => ((euclideanPresentation (d+1)).ι i) k) (dyadicRadius r) := by
  dsimp only [sphereBallCoefficients]
  constructor
  · simp [sphereCapSquare, sphereCapBase, sphereBallCenter_cast, sphereBallRadius_cast]
  constructor
  · funext k
    simp [sphereCapLinear, sphereBallCenter_cast]
  · simp [sphereCapConstant, sphereCapBase, sphereBallCenter_cast, sphereBallRadius_cast]

/-- The finite observation of a presentation ball on an interleaved word. -/
def sphereBallObservation (d : ℕ) (a : Fin d → ℤ)
    (p : BitString) (r i : ℕ) : Option Bool :=
  let c := sphereBallCoefficients d r i
  sphereQuadraticSign c.1 c.2.1 c.2.2 (fun k => (a k : ℚ))
    (sphereSamplerCorner d p) (sphereBallRadius (sphereSamplerPrecision d p))

/-- Ball observation is computable uniformly in the word and both
indices of the ball. The translation is an integer constant. -/
theorem sphereBallObservation_computable (d : ℕ) (a : Fin d → ℤ) :
    Computable (fun p : BitString × ℕ × ℕ =>
      sphereBallObservation d a p.1 p.2.1 p.2.2) := by
  let c (p : BitString × ℕ × ℕ) := sphereBallCoefficients d p.2.1 p.2.2
  have hc : Computable c := (sphereBallCoefficients_computable d).comp Computable.snd
  have hA := Computable.fst.comp hc
  have hC := Computable.snd.comp (Computable.snd.comp hc)
  have hB := Computable.fst.comp (Computable.snd.comp hc)
  have hfst : Computable (fun p : BitString × ℕ × ℕ => p.1) := Computable.fst
  have hε : Computable (fun p : BitString × ℕ × ℕ =>
      sphereBallRadius (sphereSamplerPrecision d p.1)) :=
    computable_rational_dyadic_unit.comp ((sphereSamplerPrecision_computable d).comp hfst)
  have hcorner : Computable (fun p : BitString × ℕ × ℕ => sphereSamplerCorner d p.1) :=
    (sphereSamplerCorner_computable d).comp hfst
  have h := sphereQuadraticSign_computable
    (fun p => (c p).1) (fun p => (c p).2.2)
    (fun p => sphereBallRadius (sphereSamplerPrecision d p.1))
    (fun p => (c p).2.1) (fun _ k => (a k : ℚ))
    (fun p => sphereSamplerCorner d p.1) hA hC hε
    (fun k => Computable.fin_app.comp hB (Computable.const k))
    (fun k => Computable.const (a k : ℚ))
    (fun k => Computable.fin_app.comp hcorner (Computable.const k))
  exact h.of_eq (fun _ => rfl)

/-- A resolved observation gives the correct strict-ball answer on
every stream extending the finite word. -/
theorem sphereBallObservation_sound (d : ℕ) (a : Fin d → ℤ)
    (p : BitString) (b : CantorSeq) (r i : ℕ) (v : Bool)
    (hp : b ∈ cantorCylinder p)
    (h : sphereBallObservation d a p r i = some v) :
    v = true ↔ (sphereChartSampler d a b).1 ∈
      Metric.ball ((euclideanPresentation (d+1)).ι i) (dyadicRadius r) := by
  let c := sphereBallCoefficients d r i
  let x (k : Fin d) := Kolmogorov.cantorReal (sphereStreamSplit d b k.succ)
  let y := sphereSamplerCorner d p
  let ε := sphereBallRadius (sphereSamplerPrecision d p)
  have hs := fun k => sphereSamplerCorner_spec d p b hp k
  have herr : ∀ k, |x k-(y k : ℝ)| ≤ (ε : ℝ) := by
    intro k
    rw [sphereBallRadius_cast]
    exact (hs k).2.2
  have hsign := sphereQuadraticSign_sound c.1 c.2.1 c.2.2
    (fun k => (a k : ℚ)) y ε x v
    (fun k => (hs k).1) (fun k => (hs k).2.1) herr h
  obtain ⟨hA,hB,hC⟩ := sphereBallCoefficients_cast d r i
  simp only [c] at hsign
  change v = true ↔ sphereRationalChart d (fun k => x k+(a k : ℝ)) ∈ _
  rw [sphereCap_ball_iff d _ _ _ (dyadicRadius_pos r)]
  simpa only [Rat.cast_intCast, hA,hB,hC] using hsign

private theorem sphereSamplerPrecision_tendsto (d : ℕ) (b : CantorSeq) :
    Tendsto (fun s : ℕ => sphereSamplerPrecision d (cantorPrefix b s)) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop ((d+1)*m)] with s hs
  simp only [sphereSamplerPrecision, cantorPrefix_length]
  apply (Nat.le_div_iff_mul_le (by omega : 0 < d+1)).mpr
  simpa only [Nat.mul_comm] using hs

private theorem sphereSamplerWidth_tendsto (d : ℕ) (b : CantorSeq) :
    Tendsto (fun s : ℕ => ((2 : ℝ)⁻¹)^(sphereSamplerPrecision d (cantorPrefix b s)))
      atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ < 1)).comp (sphereSamplerPrecision_tendsto d b)

private theorem spherePrefix_mem (b : CantorSeq) (s : ℕ) :
    b ∈ cantorCylinder (cantorPrefix b s) :=
  (isCantorPrefix_iff_cantorPrefix_eq _ _).mpr (by rw [cantorPrefix_length])

/-- Away from a nontrivial cap boundary, every sufficiently long
word resolves the ball. Identically zero cap polynomials are
resolved even at precision zero. -/
theorem sphereBallObservation_eventually_resolved (d : ℕ) (a : Fin d → ℤ)
    (b : CantorSeq) (r i : ℕ)
    (hgood : sphereBallCoefficients d r i = (0,0,0) ∨
      dist (sphereChartSampler d a b).1 ((euclideanPresentation (d+1)).ι i) ≠
        dyadicRadius r) :
    ∀ᶠ s : ℕ in atTop,
      (sphereBallObservation d a (cantorPrefix b s) r i).isSome = true := by
  let c := sphereBallCoefficients d r i
  let x (k : Fin d) := Kolmogorov.cantorReal (sphereStreamSplit d b k.succ)
  let P := sphereChartQuadratic (c.1 : ℝ) (fun k => (c.2.1 k : ℝ))
    (c.2.2 : ℝ) (fun k => x k+(a k : ℝ))
  let M : ℝ := ((sphereQuadraticSlope c.1 c.2.1 (fun k => (a k : ℚ)) : ℚ) : ℝ)
  have htest (s : ℕ) (hsep : c = (0,0,0) ∨
      2*M*((2 : ℝ)⁻¹)^(sphereSamplerPrecision d (cantorPrefix b s)) < |P|) :
      (sphereBallObservation d a (cantorPrefix b s) r i).isSome = true := by
    let p := cantorPrefix b s
    have hs := fun k => sphereSamplerCorner_spec d p b (spherePrefix_mem b s) k
    apply sphereQuadraticSign_resolved c.1 c.2.1 c.2.2
      (fun k => (a k : ℚ)) (sphereSamplerCorner d p)
      (sphereBallRadius (sphereSamplerPrecision d p)) x
      (fun k => (hs k).1) (fun k => (hs k).2.1)
    · intro k
      rw [sphereBallRadius_cast]
      exact (hs k).2.2
    · rw [sphereBallRadius_cast]
      unfold dyadicRadius
      rcases hsep with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa only [c, M, P, p, Rat.cast_intCast] using h)
  rcases hgood with hz | hdist
  · exact Eventually.of_forall (fun s => htest s (Or.inl hz))
  have hp : P ≠ 0 := by
    obtain ⟨hA,hB,hC⟩ := sphereBallCoefficients_cast d r i
    have he : P =
        (1+sphereChartSquare d (fun k => x k+(a k : ℝ))) *
        (dist (sphereChartSampler d a b).1
          ((euclideanPresentation (d+1)).ι i)^2-(dyadicRadius r)^2) := by
      dsimp only [P, c]
      rw [hA,hB,hC]
      exact (sphereCap_polynomial_identity d _ _ _).symm
    rw [he]
    apply mul_ne_zero (sphereChartDen_pos d _).ne'
    intro h
    apply hdist
    have hρ := dyadicRadius_pos r
    have hd₀ : 0 ≤ dist (sphereChartSampler d a b).1
        ((euclideanPresentation (d+1)).ι i) := dist_nonneg
    nlinarith only [h,hρ,hd₀]
  have ht : Tendsto (fun s : ℕ => 2*M*((2 : ℝ)⁻¹)^
      (sphereSamplerPrecision d (cantorPrefix b s))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (sphereSamplerWidth_tendsto d b).const_mul (2*M)
  filter_upwards [ht.eventually (gt_mem_nhds (abs_pos.mpr hp))] with s hs
  exact htest s (Or.inr hs)

/-- All presentation balls are eventually observed for almost
every input of the fair chart sampler. -/
theorem sphereBallObservation_ae_resolved (d : ℕ) (hd : 0 < d) (a : Fin d → ℤ) :
    ∀ᵐ b ∂uniformMeasure, ∀ r i : ℕ,
      ∀ᶠ s : ℕ in atTop,
        (sphereBallObservation d a (cantorPrefix b s) r i).isSome = true := by
  rw [ae_all_iff]
  intro r
  rw [ae_all_iff]
  intro i
  by_cases hz : sphereBallCoefficients d r i = (0,0,0)
  · exact Eventually.of_forall fun b =>
      sphereBallObservation_eventually_resolved d a b r i (Or.inl hz)
  let q := (euclideanPresentation (d+1)).ι i
  let ρ := dyadicRadius r
  have hnon : sphereCapSquare (fun k => q k) ρ ≠ 0 ∨
      (∃ k, sphereCapLinear (fun j => q j) k ≠ 0) ∨
      sphereCapConstant (fun k => q k) ρ ≠ 0 := by
    obtain ⟨hA,hB,hC⟩ := sphereBallCoefficients_cast d r i
    by_contra! he
    apply hz
    have hA' : (sphereBallCoefficients d r i).1 = 0 := by exact_mod_cast hA.trans he.1
    have hB' : (sphereBallCoefficients d r i).2.1 = 0 := by
      funext k
      have hh := congrFun hB k
      exact_mod_cast hh.trans (he.2.1 k)
    have hC' : (sphereBallCoefficients d r i).2.2 = 0 := by exact_mod_cast hC.trans he.2.2
    exact Prod.ext hA' (Prod.ext hB' hC')
  let E := {e : EuclideanSpace ℝ (Fin (d+1)) | dist e q = ρ}
  have hE : sphereChartLaw d a E = 0 :=
    sphereChartLaw_capBoundary_null d hd a q ρ hnon
  have hprod : ((sphereChartLaw d a).prod uniformMeasure) (E ×ˢ (univ : Set CantorSeq)) = 0 := by
    rw [Measure.prod_prod,hE,zero_mul]
  have hF := sphereChartSampler_measurePreserving d a
  have hnull : uniformMeasure ((sphereChartSampler d a) ⁻¹'
      (E ×ˢ (univ : Set CantorSeq))) = 0 := by
    apply Measure.preimage_null_of_map_null hF.measurable.aemeasurable
    rw [hF.map_eq]
    exact hprod
  have hne : ∀ᵐ b ∂uniformMeasure,
      dist (sphereChartSampler d a b).1 q ≠ ρ := by
    have hset : {b | ¬ (dist (sphereChartSampler d a b).1 q ≠ ρ)} =
        (sphereChartSampler d a) ⁻¹' (E ×ˢ (univ : Set CantorSeq)) := by
      ext b
      simp [E]
    rw [ae_iff, hset]
    exact hnull
  filter_upwards [hne] with b hb
  exact sphereBallObservation_eventually_resolved d a b r i (Or.inr hb)

end Kolmogorov.PointToSet
