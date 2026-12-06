/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.DecoratedTreeMass

/-! # Packing with actual metric diameters on binary ends -/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Filter
open scoped ENNReal Topology BigOperators

variable {X : Type*} [MetricSpace X]

/-- A countable disjoint family of open balls centered on a set, with
the cut-off imposed on actual metric diameters. Lutz–Lutz–Mayordomo (2023), §2. -/
def ActualGaugePackingFamily (E : Set X) (δ : ℝ≥0∞)
    (F : Set (X × ℝ)) : Prop :=
  F.Countable ∧
  (∀ p ∈ F, p.1 ∈ E ∧ 0 < p.2 ∧ ediam (ball p.1 p.2) ≤ δ) ∧
  F.Pairwise (fun p q => Disjoint (ball p.1 p.2) (ball q.1 q.2))

/-- The actual-diameter packing content at a given cut-off;
Lutz–Lutz–Mayordomo (2023), §2. -/
noncomputable def actualGaugePackingContent (g : Gauge) (E : Set X) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (F : Set (X × ℝ)) (_ : ActualGaugePackingFamily E δ F),
    ∑' p : F, g.weight (ediam (ball p.1.1 p.1.2))

/-- The small-scale actual-diameter packing premeasure;
Lutz–Lutz–Mayordomo (2023), §2. -/
noncomputable def actualGaugePackingPremeasure (g : Gauge) (E : Set X) : ℝ≥0∞ :=
  ⨅ (δ : ℝ≥0∞) (_ : 0 < δ), actualGaugePackingContent g E δ

/-- The countable-cover actual-diameter packing outer measure;
Lutz–Lutz–Mayordomo (2023), §2. -/
noncomputable def actualGaugePackingOuterMeasure (g : Gauge) (E : Set X) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set X) (_ : E ⊆ ⋃ n, U n),
    ∑' n : ℕ, actualGaugePackingPremeasure g (U n)

/-- The critical index of actual-diameter packing measure;
Lutz–Lutz–Mayordomo (2023), §2. -/
noncomputable def actualGaugePackingDimension (φ : GaugeFamily) (E : Set X) : ℝ≥0∞ :=
  ⨅ (s : PositiveGaugeIndex) (_ : actualGaugePackingOuterMeasure (φ.gaugeAt s) E = 0),
    ENNReal.ofReal s.1

private theorem binaryEnd_separation_of_prefix_ne
    (f : CantorSeq → X)
    (hsep : ∀ a b : CantorSeq, ∀ n : ℕ,
      (∀ i < n, a i = b i) → a n ≠ b n →
        2 / ((n : ℝ) + 1) ≤ dist (f a) (f b))
    (a b : CantorSeq) (n : ℕ) (h : ∃ i < n, a i ≠ b i) :
    2 / (n : ℝ) ≤ dist (f a) (f b) := by
  classical
  obtain ⟨i,hi,hne⟩ := h
  let m := Nat.find (show ∃ j, a j ≠ b j from ⟨i,hne⟩)
  have hm : m ≤ i := Nat.find_min' _ hne
  have hd : a m ≠ b m := Nat.find_spec (show ∃ j, a j ≠ b j from ⟨i,hne⟩)
  have hp (j : ℕ) (hj : j < m) : a j = b j := by
    by_contra hx
    exact Nat.find_min (show ∃ j, a j ≠ b j from ⟨i,hne⟩) hj hx
  have hreal : (m : ℝ) + 1 ≤ (n : ℝ) := by
    exact_mod_cast (show m + 1 ≤ n by omega)
  have hpos : 0 < (m : ℝ) + 1 := by positivity
  exact (div_le_div_of_nonneg_left (by norm_num) hpos hreal).trans (hsep a b m hp hd)

private theorem binaryEnd_ball_disjoint
    {a b : X} {r : ℝ} (h : 2 * r ≤ dist a b) :
    Disjoint (ball a r) (ball b r) := by
  rw [Set.disjoint_left]
  intro z hz hw
  have hz' : dist z a < r := mem_ball.mp hz
  have hw' : dist z b < r := mem_ball.mp hw
  linarith [dist_triangle a z b, dist_comm a z]

private theorem binaryEnd_packingContent_le_converse
    (f : CantorSeq → X) (U : Set X) (g : Gauge) (δ : ℝ≥0∞)
    (hsep : ∀ a b : CantorSeq, ∀ n : ℕ,
      (∀ i < n, a i = b i) → a n ≠ b n →
        2 / ((n : ℝ) + 1) ≤ dist (f a) (f b))
    (hdiam : ∀ a : CantorSeq, ∀ r : ℝ, 0 < r → r < 1 →
      ediam (ball (f a) r) = ENNReal.ofReal (2*r))
    (n : ℕ) (hn : 1 < n) (hδ : ENNReal.ofReal (2/(n : ℝ)) ≤ δ) :
    uniformMeasure (f ⁻¹' U) * (2 : ℝ≥0∞)^n *
      g.weight (ENNReal.ofReal (2/(n : ℝ))) ≤ actualGaugePackingContent g U δ := by
  classical
  let code : CantorSeq → (Fin n → Bool) := fun a i => a i
  let S : Finset (Fin n → Bool) := Finset.univ.filter
    (fun c => ∃ a : CantorSeq, f a ∈ U ∧ code a = c)
  have hex (c : S) : ∃ a : CantorSeq, f a ∈ U ∧ code a = c.1 :=
    (Finset.mem_filter.mp c.2).2
  choose pick hpU hpCode using hex
  let r : ℝ := 1 / (n : ℝ)
  let ctr : S → X × ℝ := fun c => (f (pick c), r)
  have hctr (c d : S) (hcd : c ≠ d) :
      2/(n : ℝ) ≤ dist (ctr c).1 (ctr d).1 := by
    have hn : (c.1 : Fin n → Bool) ≠ d.1 := fun he => hcd (Subtype.ext he)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have hab : ∃ i < n, pick c i ≠ pick d i := by
      refine ⟨i.1,i.2,?_⟩
      change code (pick c) i ≠ code (pick d) i
      rw [hpCode c, hpCode d]
      exact hi
    exact binaryEnd_separation_of_prefix_ne f hsep (pick c) (pick d) n hab
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    apply (div_lt_one (by positivity : 0 < (n : ℝ))).2
    exact_mod_cast hn
  have hdiv : 2*r = 2/(n : ℝ) := by dsimp [r]; ring
  have hinj : Function.Injective ctr := by
    intro c d he
    by_contra hcd
    have h := hctr c d hcd
    rw [he, dist_self] at h
    exact (not_le_of_gt (by positivity : 0 < (2 : ℝ)/(n : ℝ))) h
  let F := Set.range ctr
  have hF : ActualGaugePackingFamily U δ F := by
    refine ⟨Set.countable_range _, ?_, ?_⟩
    · rintro _ ⟨c,rfl⟩
      refine ⟨hpU c, hr, ?_⟩
      rw [show (ctr c).2 = r from rfl, hdiam (pick c) r hr hr1, hdiv]
      exact hδ
    · rintro _ ⟨c,rfl⟩ _ ⟨d,rfl⟩ hcd
      apply binaryEnd_ball_disjoint
      rw [hdiv]
      exact hctr c d (fun he => hcd (congrArg ctr he))
  have hcovered : f ⁻¹' U ⊆ ⋃ c : S, cantorCylinder (cantorPrefix (pick c) n) := by
    intro a ha
    have hS : code a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, rfl⟩
    let c : S := ⟨code a,hS⟩
    apply Set.mem_iUnion.mpr
    refine ⟨c, ?_⟩
    intro i hi
    have hil : i < n := by simpa using hi
    rw [cantorPrefix_getElem _ _ _ hi]
    exact (congrFun (hpCode c) ⟨i,hil⟩).symm
  have hcount : uniformMeasure (f ⁻¹' U) ≤
      (Fintype.card S : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n := calc
    _ ≤ uniformMeasure (⋃ c : S, cantorCylinder (cantorPrefix (pick c) n)) :=
      measure_mono hcovered
    _ ≤ ∑' c : S, uniformMeasure (cantorCylinder (cantorPrefix (pick c) n)) :=
      measure_iUnion_le _
    _ = _ := by simp only [uniformMeasure_cantorCylinder, cantorPrefix_length,
       tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcount' : uniformMeasure (f ⁻¹' U) * (2:ℝ≥0∞)^n ≤ (Fintype.card S : ℝ≥0∞) := by
    have hh := mul_le_mul_left hcount ((2:ℝ≥0∞)^n)
    rwa [mul_assoc, ← ENNReal.inv_pow, ENNReal.inv_mul_cancel
      (by simp) (by simp), mul_one] at hh
  let e : S ≃ F := Equiv.ofInjective _ hinj
  have hsum : (∑' p : F, g.weight (ediam (ball p.1.1 p.1.2))) =
      (Fintype.card S : ℝ≥0∞) * g.weight (ENNReal.ofReal (2/(n : ℝ))) := by
    rw [← e.tsum_eq]
    have he (c : S) : (e c : X × ℝ) = ctr c := rfl
    simp only [he, ctr, hdiam _ r hr hr1, hdiv, tsum_fintype, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  refine (mul_le_mul_left hcount' _).trans ?_
  rw [← hsum]
  exact le_iSup_of_le F (le_iSup (fun _ : ActualGaugePackingFamily U δ F => ∑' p : F, g.weight (ediam (ball p.1.1 p.1.2))) hF)

private theorem binaryEnd_packingPremeasure_top
    (f : CantorSeq → X) (g : Gauge) (U : Set X)
    (hsep : ∀ a b : CantorSeq, ∀ n : ℕ,
      (∀ i < n, a i = b i) → a n ≠ b n →
        2 / ((n : ℝ) + 1) ≤ dist (f a) (f b))
    (hdiam : ∀ a : CantorSeq, ∀ r : ℝ, 0 < r → r < 1 →
      ediam (ball (f a) r) = ENNReal.ofReal (2*r))
    (hgrow : Tendsto (fun n : ℕ => (2:ℝ≥0∞)^n *
      g.weight (ENNReal.ofReal (2/(n:ℝ)))) atTop (𝓝 ⊤))
    (hpos : uniformMeasure (f ⁻¹' U) ≠ 0) :
    actualGaugePackingPremeasure g U = ⊤ := by
  apply top_unique
  refine le_iInf (fun δ => le_iInf (fun hδ => ?_))
  have ht : Tendsto (fun n : ℕ => uniformMeasure (f ⁻¹' U) *
    ((2:ℝ≥0∞)^n * g.weight (ENNReal.ofReal (2/(n:ℝ))))) atTop (𝓝 ⊤) := by
    simpa [ENNReal.mul_top, hpos] using ENNReal.Tendsto.const_mul
      (a := uniformMeasure (f ⁻¹' U)) hgrow (Or.inl ENNReal.top_ne_zero)
  apply le_of_tendsto ht
  obtain ⟨D, hD⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hδ
  obtain ⟨N,hN⟩ := exists_nat_gt (2/(D:ℝ))
  filter_upwards [eventually_ge_atTop (max N 2)] with n hn
  have hn1 : 1 < n := by omega
  have hn' : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show N ≤ n by omega)
  have hDpos : 0 < (D:ℝ) := by exact_mod_cast hD.1
  have hh : 2/(n:ℝ) ≤ D := by
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ))).2
    have hl := (div_lt_iff₀ hDpos).1 (lt_of_lt_of_le hN hn')
    linarith
  have hδn : ENNReal.ofReal (2/(n:ℝ)) ≤ δ := by
    exact (ENNReal.ofReal_le_ofReal hh).trans (by simpa using hD.2.le)
  rw [← mul_assoc]
  exact binaryEnd_packingContent_le_converse f U g δ hsep hdiam n hn1 hδn

/-- Any set of binary ends with the first-split separation and full open-ball
diameters has infinite packing outer measure at gauges for which the
total weight of the length-`n` cylinders tends to infinity. -/
theorem binaryEnds_actualGaugePackingOuterMeasure_top
    (f : CantorSeq → X) (g : Gauge)
    (hsep : ∀ a b : CantorSeq, ∀ n : ℕ,
      (∀ i < n, a i = b i) → a n ≠ b n →
        2 / ((n : ℝ) + 1) ≤ dist (f a) (f b))
    (hdiam : ∀ a : CantorSeq, ∀ r : ℝ, 0 < r → r < 1 →
      ediam (ball (f a) r) = ENNReal.ofReal (2*r))
    (hgrow : Tendsto (fun n : ℕ => (2:ℝ≥0∞)^n *
      g.weight (ENNReal.ofReal (2/(n:ℝ)))) atTop (𝓝 ⊤)) :
    actualGaugePackingOuterMeasure g (Set.range f) = ⊤ := by
  apply top_unique
  refine le_iInf (fun U => le_iInf (fun hU => ?_))
  have hc : ∃ n, uniformMeasure (f ⁻¹' U n) ≠ 0 := by
    by_contra! hn
    have hu : (⋃ n, f ⁻¹' U n) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro a
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hU ⟨a,rfl⟩)
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
    have hb := measure_iUnion_le (μ := uniformMeasure) (fun n => f ⁻¹' U n)
    rw [hu] at hb
    simp [hn] at hb
  obtain ⟨n,hn⟩ := hc
  rw [← binaryEnd_packingPremeasure_top f g (U n) hsep hdiam hgrow hn]
  exact ENNReal.le_tsum (f := fun i => actualGaugePackingPremeasure g (U i)) n

/-- Growth of the prefix packing weights below index two gives an
actual-diameter packing dimension of at least two for the set of ends. -/
theorem binaryEnds_le_actualGaugePackingDimension
    (φ : GaugeFamily) (f : CantorSeq → X)
    (hsep : ∀ a b : CantorSeq, ∀ n : ℕ,
      (∀ i < n, a i = b i) → a n ≠ b n →
        2 / ((n : ℝ) + 1) ≤ dist (f a) (f b))
    (hdiam : ∀ a : CantorSeq, ∀ r : ℝ, 0 < r → r < 1 →
      ediam (ball (f a) r) = ENNReal.ofReal (2*r))
    (hgrow : ∀ s : PositiveGaugeIndex, s.1 < 2 →
      Tendsto (fun n : ℕ => (2:ℝ≥0∞)^n *
        (φ.gaugeAt s).weight (ENNReal.ofReal (2/(n:ℝ)))) atTop (𝓝 ⊤)) :
    (2:ℝ≥0∞) ≤ actualGaugePackingDimension φ (Set.range f) := by
  refine le_iInf (fun s => le_iInf (fun hs => ?_))
  have hs' : 2 ≤ s.1 := by
    by_contra! h
    exact ENNReal.top_ne_zero ((binaryEnds_actualGaugePackingOuterMeasure_top
      f (φ.gaugeAt s) hsep hdiam (hgrow s h)).symm.trans hs)
  simpa using ENNReal.ofReal_le_ofReal hs'

end Kolmogorov.PointToSet
