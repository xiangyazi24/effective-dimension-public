/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWHeavySections
import EffectiveDimension.Distance.OSWDyadicSlopeGrid
import EffectiveDimension.Distance.OSWStripOverlap
import EffectiveDimension.Distance.OSWStripTubeCover
import EffectiveDimension.Distance.OSWStripSpectral

/-! # One-chart heavy strips on the dyadic slope grid -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set Classical EffectiveDimension
open scoped ENNReal BigOperators

/-- The slope `i 2⁻ᵏ` of the `i`-th point of the dyadic slope grid of level `k`. -/
noncomputable def oswGridSlope (k : ℕ) (i : ℤ) : ℝ := (i:ℝ)*(1/2:ℝ)^k

/-- A strip at a grid center, clipped to the surviving relation, bounded
horizontal chart, and uniformly separated pins and targets. -/
def oswGridStrip (G : Set (PlanePoint × (ℝ×ℝ))) (R A g W : ℝ) (k : ℕ) (i : ℤ) :
    Set (PlanePoint × (ℝ×ℝ)) :=
  G ∩ {z | |z.1.ofLp 0| ≤ R ∧ |z.2.1| ≤ R ∧ |z.2.1| ≤ A ∧
    g ≤ max |z.2.1-z.1.ofLp 0| |z.2.2-z.1.ofLp 1| ∧
    |(z.2.2 + oswGridSlope k i*z.2.1) - (z.1.ofLp 1 + oswGridSlope k i*z.1.ofLp 0)|
      ≤ W*(1/2:ℝ)^k}

/-- A grid strip of a measurable relation is measurable. -/
theorem measurableSet_oswGridStrip {G : Set (PlanePoint × (ℝ×ℝ))} (hG : MeasurableSet G)
    (R A g W : ℝ) (k : ℕ) (i : ℤ) :
    MeasurableSet (oswGridStrip G R A g W k i) := by
  unfold oswGridStrip
  apply hG.inter
  have h0 : Continuous (fun z : PlanePoint × (ℝ×ℝ) => |z.1.ofLp 0|) := by fun_prop
  have h1 : Continuous (fun z : PlanePoint × (ℝ×ℝ) => |z.2.1|) := by fun_prop
  have hg : Continuous (fun z : PlanePoint × (ℝ×ℝ) =>
      max |z.2.1-z.1.ofLp 0| |z.2.2-z.1.ofLp 1|) := by fun_prop
  have hw : Continuous (fun z : PlanePoint × (ℝ×ℝ) =>
      |(z.2.2 + oswGridSlope k i*z.2.1) - (z.1.ofLp 1 + oswGridSlope k i*z.1.ofLp 0)|) := by
    fun_prop
  exact (measurableSet_le h0.measurable measurable_const).inter
    ((measurableSet_le h1.measurable measurable_const).inter
    ((measurableSet_le h1.measurable measurable_const).inter
    ((measurableSet_le measurable_const hg.measurable).inter
      (measurableSet_le hw.measurable measurable_const))))

/-- Select exactly the sections whose actual target mass meets the threshold. -/
def oswHeavyGridStrip (ν : Measure (ℝ×ℝ)) (G : Set (PlanePoint × (ℝ×ℝ)))
    (R A g W : ℝ) (k : ℕ) (h : ℝ≥0∞) (i : ℤ) : Set (PlanePoint × (ℝ×ℝ)) :=
  heavyStripSection ν (oswGridStrip G R A g W k i) h

/-- The heavy part of a grid strip of a measurable relation is measurable. -/
theorem measurableSet_oswHeavyGridStrip (ν : Measure (ℝ×ℝ)) [SFinite ν]
    {G : Set (PlanePoint × (ℝ×ℝ))} (hG : MeasurableSet G)
    (R A g W : ℝ) (k : ℕ) (h : ℝ≥0∞) (i : ℤ) :
    MeasurableSet (oswHeavyGridStrip ν G R A g W k h i) :=
  measurableSet_heavyStripSection ν (measurableSet_oswGridStrip hG R A g W k i) h

/-- Every admitted strip pair is incident to its actual pin axis. -/
theorem mem_lineTubeEvent_of_mem_oswHeavyGridStrip
    (ν : Measure (ℝ×ℝ)) {G : Set (PlanePoint × (ℝ×ℝ))}
    {R A g W : ℝ} {k : ℕ} {h : ℝ≥0∞} {i : ℤ} {x : PlanePoint} {y : ℝ×ℝ}
    (hxy : (x,y) ∈ oswHeavyGridStrip ν G R A g W k h i) :
    (y,stripAxisCoordinates (oswGridSlope k) i x) ∈ lineTubeEvent A (W*(1/2:ℝ)^k) := by
  have hz : (x,y) ∈ oswGridStrip G R A g W k i := hxy.1
  refine ⟨hz.2.2.2.1, ?_⟩
  change |y.2+y.1*oswGridSlope k i-(x.ofLp 1+oswGridSlope k i*x.ofLp 0)| ≤ _
  rw [mul_comm y.1]
  exact hz.2.2.2.2.2

/-- A separated pair belongs to a bounded number of heavy grid strips,
independently of the mesh, threshold, and surviving relation. -/
theorem oswHeavyGridStrip_overlap_le
    (ν : Measure (ℝ×ℝ)) (G : Set (PlanePoint × (ℝ×ℝ)))
    {R A g W : ℝ} {k : ℕ} {h : ℝ≥0∞} (I : Finset ℤ)
    (hI : I ⊆ oswDyadicSlopeIndices k) (hg : 0 < g)
    (hscale : 2*(W*(1/2:ℝ)^k) ≤ g) (x : PlanePoint) (y : ℝ×ℝ) :
    (I.filter fun i => (x,y) ∈ oswHeavyGridStrip ν G R A g W k h i).card ≤
      ⌈4*((1:ℝ)+1)*W/g⌉₊ + 1 := by
  let u := x.ofLp 0-y.1
  let v := y.2-x.ofLp 1
  let r := (1/2:ℝ)^k
  by_cases hsep : g ≤ max |u| |v|
  · refine (Finset.card_le_card (show
        I.filter (fun i => (x,y) ∈ oswHeavyGridStrip ν G R A g W k h i) ⊆
        I.filter (fun i => |0+(i:ℝ)*r| ≤ 1 ∧ |v-(0+(i:ℝ)*r)*u| ≤ W*r) from ?_)).trans ?_
    · intro i hi
      obtain ⟨hiI,hiE⟩ := Finset.mem_filter.mp hi
      have hz : (x,y) ∈ oswGridStrip G R A g W k i := hiE.1
      apply Finset.mem_filter.mpr
      refine ⟨hiI, ?_, ?_⟩
      · simpa only [zero_add, r] using abs_oswDyadicSlope_le_one k i (hI hiI)
      · have he : v-(0+(i:ℝ)*r)*u =
            (y.2 + oswGridSlope k i*y.1)-(x.ofLp 1+oswGridSlope k i*x.ofLp 0) := by
          dsimp [v,u,r,oswGridSlope]
          ring
        rw [he]
        exact hz.2.2.2.2.2
    · exact slopeGrid_strip_card_le (a := 0) I hg (by dsimp [r]; positivity)
        (by norm_num : (0:ℝ) ≤ 1) hscale hsep
  · have hz : I.filter (fun i => (x,y) ∈ oswHeavyGridStrip ν G R A g W k h i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hz : (x,y) ∈ oswGridStrip G R A g W k i := (Finset.mem_filter.mp hi).2.1
      apply hsep
      dsimp [u,v]
      rw [abs_sub_comm (x.ofLp 0)]
      exact hz.2.2.2.2.1
    rw [hz, Finset.card_empty]
    exact Nat.zero_le _

/-- The actual heavy section weights in any reference slope window are
charged to the single wider tube through the same pin. -/
theorem sum_oswHeavyGridStrip_near_le
    (ν : Measure (ℝ×ℝ)) [SFinite ν] {G : Set (PlanePoint × (ℝ×ℝ))}
    (hG : MeasurableSet G) {R A g W : ℝ} {k : ℕ} {h : ℝ≥0∞} (I : Finset ℤ)
    (hI : I ⊆ oswDyadicSlopeIndices k) (hg : 0 < g) (hW : 0 ≤ W)
    (hscale : 2*(W*(1/2:ℝ)^k) ≤ g) (x : PlanePoint) (c ρ : ℝ)
    (hr : (1/2:ℝ)^k ≤ ρ) (hnear : ∀ i ∈ I, |oswGridSlope k i-c| ≤ ρ) :
    (∑ i ∈ I, stripSectionWeight ν (oswHeavyGridStrip ν G R A g W k h i) x) ≤
      ((⌈4*((1:ℝ)+1)*W/g⌉₊ + 1 : ℕ) : ℝ≥0∞) *
        ν (oswThroughPinTube (x.ofLp 0,x.ofLp 1) c ((W+4*R)*ρ)) := by
  refine sum_stripSectionWeight_le_of_near_slopes ν _ I x (x.ofLp 0,x.ofLp 1) id measurable_id
    c W R ((1/2:ℝ)^k) ρ (oswGridSlope k) _ _ hW hr
    (fun i _ => measurableSet_oswHeavyGridStrip ν hG R A g W k h i) hnear ?_ ?_ le_rfl
  · intro i _ y hxy
    have hz : (x,y) ∈ oswGridStrip G R A g W k i := hxy.1
    refine ⟨?_, oswGridSlope k i, ?_, hz.2.2.2.2.2⟩
    · change |y.1-x.ofLp 0| ≤ 2*R
      exact (abs_sub _ _).trans (by rw [two_mul]; exact add_le_add hz.2.2.1 hz.2.1)
    · rw [sub_self, abs_zero]
      positivity
  · exact oswHeavyGridStrip_overlap_le ν G I hI hg hscale x

end Kolmogorov.PointToSet
