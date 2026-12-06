/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Analysis.SpecificLimits.Basic
import EffectiveDimension.Distance.PinnedFirstHitStage
import EffectiveDimension.Distance.PinnedLemma12Geometry

/-! Strict radial tests from rational approximations in Stull's Lemma 12. -/

namespace EffectiveDimension.StullLemma12

open Filter
open scoped Topology

/-- A shrinking rational-error enclosure detects exactly the open radial interval. -/
theorem radial_enclosure_eventually
    {X : Type*} [MetricSpace X] (x p : X) (v ρ : ℝ)
    (a : ℕ → X) (err : ℕ → ℝ) (he : Tendsto err atTop (𝓝 0))
    (ha : ∀ t, dist (a t) x < err t) :
    |dist x p - v| < ρ ↔ ∃ t, |dist (a t) p - v| + err t < ρ := by
  have close (t : ℕ) : |dist (a t) p - dist x p| ≤ dist (a t) x := by
    apply abs_le.mpr
    have h₁ := dist_triangle (a t) x p
    have h₂ := dist_triangle x (a t) p
    rw [dist_comm x (a t)] at h₂
    constructor <;> linarith
  constructor
  · intro h
    have hε : 0 < (ρ - |dist x p - v|) / 2 := by linarith
    obtain ⟨t, ht⟩ := (he.eventually (eventually_lt_nhds hε)).exists
    refine ⟨t, ?_⟩
    have hs := abs_add_le (dist (a t) p - dist x p) (dist x p - v)
    have hh : dist (a t) p - dist x p + (dist x p - v) = dist (a t) p - v := by ring
    rw [hh] at hs
    linarith [ha t, close t]
  · rintro ⟨t, ht⟩
    have hs := abs_add_le (dist x p - dist (a t) p) (dist (a t) p - v)
    have hh : dist x p - dist (a t) p + (dist (a t) p - v) = dist x p - v := by ring
    rw [hh, abs_sub_comm (dist x p) (dist (a t) p)] at hs
    linarith [ha t, close t]

/-- Rational comparison for a nonnegative square root lying strictly between
two bounds. The lower bound may be negative. -/
theorem sqrt_interval_rational
    (sq lo hi : ℚ) (x : ℝ) (hx : 0 ≤ x) (h : x ^ 2 = (sq : ℝ)) :
    ((lo : ℝ) < x ∧ x < (hi : ℝ)) ↔
      (lo < 0 ∨ 0 ≤ lo ∧ lo ^ 2 < sq) ∧ (0 < hi ∧ sq < hi ^ 2) := by
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor
    · by_cases hl : lo < 0
      · exact Or.inl hl
      · apply Or.inr
        have hl' : 0 ≤ lo := le_of_not_gt hl
        refine ⟨hl', ?_⟩
        have he := (sq_lt_sq₀ (by exact_mod_cast hl' : (0 : ℝ) ≤ (lo : ℝ)) hx).mpr hlo
        rw [h] at he
        exact_mod_cast he
    · have hup : (0 : ℝ) < (hi : ℝ) := hx.trans_lt hhi
      have he := (sq_lt_sq₀ hx hup.le).mpr hhi
      rw [h] at he
      exact ⟨by exact_mod_cast hup, by exact_mod_cast he⟩
  · rintro ⟨hlo, hhi, hupper⟩
    have hhi' : (0 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi.le
    have hu : (sq : ℝ) < (hi : ℝ) ^ 2 := by exact_mod_cast hupper
    refine ⟨?_, (sq_lt_sq₀ hx hhi').mp ?_⟩
    swap
    · rwa [h]
    rcases hlo with hl | ⟨hl, hlo⟩
    · have hl' : (lo : ℝ) < 0 := by exact_mod_cast hl
      exact hl'.trans_le hx
    · have hl' : (0 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hl
      have hc : (lo : ℝ) ^ 2 < (sq : ℝ) := by exact_mod_cast hlo
      apply (sq_lt_sq₀ hl' hx).mp
      rwa [h]

end EffectiveDimension.StullLemma12

/-! Rational enumeration of the strict Stull Lemma 12 search predicate. -/

namespace Kolmogorov.PointToSet


open Kolmogorov.ComputableReals Filter
open scoped Computability Topology
open EffectiveDimension.StullLemma12 (Plane rationalPoint radial_enclosure_eventually
  sqrt_interval_rational radial_witness witness_in_search_cell dyadic_scale_ratio)

abbrev StullRatPoint := Fin 2 → ℚ
abbrev StullSearchInput := StullRatPoint × ℚ × ℕ × ℕ

def stullDyadic (r : ℕ) : ℚ := ((2 : ℚ) ^ r)⁻¹

private theorem radialDyadic_computable : Computable stullDyadic := by
  have h : Computable (fun r : ℕ => (1 : ℚ) / ((2 ^ r : ℕ) : ℚ)) :=
    computable_of_num_den (N := fun _ : ℕ => (1 : ℤ)) (D := fun r : ℕ => 2 ^ r)
      (Computable.const 1) comp_pow
      (fun r => pow_pos (by norm_num : 0 < (2 : ℕ)) r) (fun _ => rfl)
  exact h.of_eq (fun r => by simp [stullDyadic, one_div, Nat.cast_pow])

def stullSq (q p : StullRatPoint) : ℚ :=
  let a := q 0 - p 0
  let b := q 1 - p 1
  a*a + b*b

def stullAccept (x : Plane) (a : StullSearchInput) (p : StullRatPoint) : Prop :=
  dist (rationalPoint p) (rationalPoint a.1) < (stullDyadic a.2.2.2 : ℝ) / 8 ∧
  |dist x (rationalPoint p) - (a.2.1 : ℝ)| < 3 * (stullDyadic (a.2.2.1 + 12) : ℝ)

private theorem stullSq_spec (q p : StullRatPoint) :
    dist (rationalPoint q) (rationalPoint p) ^ 2 = (stullSq q p : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [stullSq, rationalPoint, Real.dist_eq, pow_two]

private theorem stullSq_comp : Computable₂ stullSq := by
  let X := StullRatPoint × StullRatPoint
  have hL : Computable (fun z : X => z.1) := Computable.fst
  have hR : Computable (fun z : X => z.2) := Computable.snd
  have hc (i : Fin 2) : Computable (fun z : X => z.1 i - z.2 i) :=
    computable_ratSub.comp (Computable.fin_app.comp hL (Computable.const i))
      (Computable.fin_app.comp hR (Computable.const i))
  have hs (i : Fin 2) : Computable (fun z : X => (z.1 i - z.2 i)*(z.1 i-z.2 i)) :=
    computable₂_ratMul.comp (hc i) (hc i)
  exact (computable₂_ratAdd.comp (hs 0) (hs 1)).to₂

private theorem stullRat_lt :
    Computable₂ (fun p q : ℚ => decide (p < q)) :=
  primrec_ratLt.decide.to_comp.to₂

private theorem stullRat_le :
    Computable₂ (fun p q : ℚ => decide (p ≤ q)) :=
  primrec_ratLe.decide.to_comp.to₂

private theorem comp_and {D : Type*} [Primcodable D] {P Q : D → Prop}
    [DecidablePred P] [DecidablePred Q]
    (hP : Computable (fun x => decide (P x))) (hQ : Computable (fun x => decide (Q x))) :
    Computable (fun x => decide (P x ∧ Q x)) := by
  apply (Computable.cond hP hQ (Computable.const false)).of_eq
  intro x
  by_cases h : P x <;> simp [h]

private theorem comp_or {D : Type*} [Primcodable D] {P Q : D → Prop}
    [DecidablePred P] [DecidablePred Q]
    (hP : Computable (fun x => decide (P x))) (hQ : Computable (fun x => decide (Q x))) :
    Computable (fun x => decide (P x ∨ Q x)) := by
  apply (Computable.cond hP (Computable.const true) hQ).of_eq
  intro x
  by_cases h : P x <;> simp [h]

private def stullBetween (s l u : ℚ) : Prop :=
  (l < 0 ∨ 0 ≤ l ∧ l^2 < s) ∧ (0 < u ∧ s < u^2)

private instance (s l u : ℚ) : Decidable (stullBetween s l u) :=
  inferInstanceAs (Decidable ((l < 0 ∨ 0 ≤ l ∧ l^2 < s) ∧ (0 < u ∧ s < u^2)))

private theorem stullBetween_computable :
    Computable (fun z : ℚ × ℚ × ℚ => decide (stullBetween z.1 z.2.1 z.2.2)) := by
  have hl : Computable (fun z : ℚ × ℚ × ℚ => z.2.1) := Computable.fst.comp Computable.snd
  have hu : Computable (fun z : ℚ × ℚ × ℚ => z.2.2) := Computable.snd.comp Computable.snd
  have hs : Computable (fun z : ℚ × ℚ × ℚ => z.1) := Computable.fst
  have h0 : Computable (fun _ : ℚ × ℚ × ℚ => (0 : ℚ)) := Computable.const 0
  have hls : Computable (fun z : ℚ × ℚ × ℚ => z.2.1 ^ 2) :=
    (computable₂_ratMul.comp hl hl).of_eq (fun z => by rw [pow_two])
  have hus : Computable (fun z : ℚ × ℚ × ℚ => z.2.2 ^ 2) :=
    (computable₂_ratMul.comp hu hu).of_eq (fun z => by rw [pow_two])
  exact comp_and (comp_or (stullRat_lt.comp hl h0)
    (comp_and (stullRat_le.comp h0 hl) (stullRat_lt.comp hls hs)))
    (comp_and (stullRat_lt.comp h0 hu) (stullRat_lt.comp hs hus))

private def stullH (r : ℕ) : ℚ := 3 * stullDyadic (r + 12)
private def stullEighthRadius (t : ℕ) : ℚ := stullDyadic t / 8

private theorem stullH_comp : Computable stullH := by
  exact computable₂_ratMul.comp (Computable.const 3)
    (radialDyadic_computable.comp
      (Computable₂.comp Primrec.nat_add.to_comp Computable.id (Computable.const 12)))

private theorem stullEighthRadius_comp : Computable stullEighthRadius := by
  exact (computable₂_ratMul.comp radialDyadic_computable
    (Computable.const (8⁻¹ : ℚ))).of_eq
    (fun z => by simp [stullEighthRadius, stullDyadic, div_eq_mul_inv])

private theorem stullDyadic_pos (t : ℕ) : 0 < stullDyadic t := by
  unfold stullDyadic
  positivity

private theorem stullDyadic_lim :
    Tendsto (fun t : ℕ => (stullDyadic t : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  simpa [stullDyadic, inv_pow] using h

private theorem spatial_iff (c p : StullRatPoint) (t : ℕ) :
    dist (rationalPoint p) (rationalPoint c) < (stullDyadic t : ℝ) / 8 ↔
      stullSq p c < stullEighthRadius t ^ 2 := by
  have hR : 0 ≤ (stullEighthRadius t : ℝ) := by
    exact_mod_cast (div_nonneg (stullDyadic_pos t).le (by norm_num : (0:ℚ) ≤ 8))
  rw [show (stullDyadic t : ℝ) / 8 = (stullEighthRadius t : ℝ) by simp [stullEighthRadius]]
  rw [← sq_lt_sq₀ dist_nonneg hR, stullSq_spec]
  exact_mod_cast (Iff.rfl : stullSq p c < stullEighthRadius t ^ 2 ↔ _)

private def stageCheck
    (z : (((StullSearchInput × StullRatPoint) × ℕ) × StullRatPoint)) : Prop :=
  let a := z.1.1.1
  let p := z.1.1.2
  let e := stullDyadic z.1.2
  stullSq p a.1 < stullEighthRadius a.2.2.2 ^ 2 ∧
    stullBetween (stullSq z.2 p) (a.2.1 - stullH a.2.2.1 + e)
      (a.2.1 + stullH a.2.2.1 - e)

private instance (z : (((StullSearchInput × StullRatPoint) × ℕ) × StullRatPoint)) :
    Decidable (stageCheck z) := by unfold stageCheck; infer_instance

private theorem stageCheck_comp :
    Computable (fun z => decide (stageCheck z)) := by
  let D := (((StullSearchInput × StullRatPoint) × ℕ) × StullRatPoint)
  have ha : Computable (fun z : D => z.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hp : Computable (fun z : D => z.1.1.2) := Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hc : Computable (fun z : D => z.1.1.1.1) := Computable.fst.comp ha
  have hv : Computable (fun z : D => z.1.1.1.2.1) := Computable.fst.comp (Computable.snd.comp ha)
  have ht : Computable (fun z : D => z.1.1.1.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp ha))
  have hr : Computable (fun z : D => z.1.1.1.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp ha))
  have he := radialDyadic_computable.comp (Computable.snd.comp Computable.fst :
    Computable (fun z : D => z.1.2))
  have hrad := stullH_comp.comp hr
  have hsp := stullEighthRadius_comp.comp ht
  have hsq : Computable (fun z : D => stullEighthRadius z.1.1.1.2.2.2 ^ 2) :=
    (computable₂_ratMul.comp hsp hsp).of_eq (fun z => by rw [pow_two])
  have h1 := stullRat_lt.comp (stullSq_comp.comp hp hc) hsq
  have hlo := computable₂_ratAdd.comp (computable_ratSub.comp hv hrad) he
  have hhi := computable_ratSub.comp (computable₂_ratAdd.comp hv hrad) he
  have h2 := stullBetween_computable.comp
    ((stullSq_comp.comp Computable.snd hp).pair (hlo.pair hhi))
  exact comp_and h1 h2

/-- Strict dyadic search with rational comparisons from an observer-computable
dyadic Cauchy name. No decision at the open annulus boundary is needed. -/
theorem stullAccept_isREIn (observer : Set ℕ) (x : Plane)
    (q : ℕ → StullRatPoint) (hq : ComputableIn {charOracle observer} q)
    (hclose : ∀ t, dist (rationalPoint (q t)) x < (stullDyadic t : ℝ)) :
    IsREIn observer (fun ap : StullSearchInput × StullRatPoint => stullAccept x ap.1 ap.2) := by
  let D := (StullSearchInput × StullRatPoint) × ℕ
  have hmap : ComputableIn {charOracle observer} (fun z : D => (z, q z.2)) :=
    ComputableIn.id.pair (hq.comp ComputableIn.snd)
  have hstage := (isREIn_of_computable_decide (A := observer) stageCheck_comp).comp hmap
  obtain ⟨f,hf,hdom⟩ := hstage.exists
  refine ⟨f,hf,?_⟩
  intro ap
  rw [← hdom]
  rcases ap with ⟨⟨c,v,r,t⟩,p⟩
  change (_ ∧ _) ↔ ∃ s, stageCheck ((((c,v,r,t), p),s), q s)
  -- rewrite the rational stage using the shrinking metric enclosure.
  have he (s : ℕ) :
      ((stullDyadic s : ℝ)) = (stullDyadic s : ℝ) := rfl
  have hr (s : ℕ) :
      |dist (rationalPoint (q s)) (rationalPoint p) - (v : ℝ)| +
        (stullDyadic s : ℝ) < 3 * (stullDyadic (r+12) : ℝ) ↔
      stullBetween (stullSq (q s) p) (v-stullH r+stullDyadic s)
        (v+stullH r-stullDyadic s) := by
    unfold stullBetween
    rw [← sqrt_interval_rational _ _ _
        (dist (rationalPoint (q s)) (rationalPoint p)) dist_nonneg (stullSq_spec _ _)]
    unfold stullH
    push_cast
    constructor
    · intro hh
      obtain ⟨h1,h2⟩ := abs_lt.mp (show |dist (rationalPoint (q s)) (rationalPoint p) - (v : ℝ)| <
          3 * (stullDyadic (r+12) : ℝ) - (stullDyadic s : ℝ) by linarith)
      constructor <;> linarith
    · rintro ⟨h1,h2⟩
      have hh : |dist (rationalPoint (q s)) (rationalPoint p) - (v : ℝ)| <
          3 * (stullDyadic (r+12) : ℝ) - (stullDyadic s : ℝ) :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
  change (dist (rationalPoint p) (rationalPoint c) < (stullDyadic t : ℝ) / 8 ∧
      |dist x (rationalPoint p) - (v : ℝ)| < 3 * (stullDyadic (r+12) : ℝ)) ↔ _
  rw [spatial_iff c p t,
    radial_enclosure_eventually x (rationalPoint p) (v:ℝ) (3 * (stullDyadic (r+12) : ℝ))
      (fun s => rationalPoint (q s)) (fun s => (stullDyadic s : ℝ)) stullDyadic_lim hclose]
  constructor
  · intro ⟨hs,s,h⟩
    exact ⟨s, hs, (hr s).mp h⟩
  · rintro ⟨s,hs,h⟩
    exact ⟨hs,s,(hr s).mpr h⟩

/-- The bounded-program search now has the concrete rational spatial/radial
predicate as its effective acceptance test. -/
theorem stull_radialShortOutput (source observer : Set ℕ)
    (red : TuringReducible (charOracle source) (charOracle observer))
    (x : Plane) (q : ℕ → StullRatPoint) (hq : ComputableIn {charOracle observer} q)
    (hclose : ∀ t, dist (rationalPoint (q t)) x < (stullDyadic t : ℝ))
    (U : List Bool × List Bool →. StullRatPoint)
    (hU : PartrecIn {charOracle source} U)
    (cap : StullSearchInput → ℕ) (advice : StullSearchInput → List Bool)
    (hc : Computable cap) (ha : Computable advice) :
    ∃ f : StullSearchInput →. StullRatPoint, PartrecIn {charOracle observer} f ∧
      (∀ a p, p ∈ f a → ∃ τ : List Bool, τ.length ≤ cap a ∧
        p ∈ U (τ, advice a) ∧ stullAccept x a p) ∧
      (∀ a, (f a).Dom ↔ ∃ (p : StullRatPoint) (τ : List Bool), τ.length ≤ cap a ∧
        p ∈ U (τ, advice a) ∧ stullAccept x a p) := by
  exact pinned_shortOutput_of_isREIn source observer red U hU cap advice hc ha
    (fun z => stullAccept x z.1 z.2) (stullAccept_isREIn observer x q hq hclose)

theorem stullDyadic_cast (r : ℕ) : (stullDyadic r : ℝ) = (2 : ℝ)⁻¹ ^ r := by
  simp [stullDyadic, inv_pow]

theorem stullAccept_of_witness (x y : Plane) (p c : StullRatPoint) (v : ℚ)
    (r t : ℕ) (htr : t < r)
    (hp : dist (rationalPoint p) y < (stullDyadic (r+12) : ℝ))
    (hc : dist (rationalPoint c) y < (stullDyadic t : ℝ)/64)
    (hv : |(v : ℝ) - dist x y| ≤ (stullDyadic (r+12) : ℝ)/4) :
    stullAccept x (c,v,r,t) p := by
  have hh : 0 < (stullDyadic (r+12) : ℝ) := by unfold stullDyadic; positivity
  have hR : 0 < (stullDyadic t : ℝ) := by unfold stullDyadic; positivity
  have hr : (stullDyadic (r+12) : ℝ) ≤ (stullDyadic t : ℝ)/8192 := by
    simpa [stullDyadic] using dyadic_scale_ratio htr
  exact ⟨witness_in_search_cell hR hr hp hc, radial_witness hh hp hv⟩


end Kolmogorov.PointToSet
