/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWHeavyGridDirectional
import EffectiveDimension.Distance.OSWHeavyContradiction
import EffectiveDimension.Distance.OSWFourierPairBound

/-! # One-chart mass estimate for the actual heavy dyadic strips -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set Classical EffectiveDimension
open scoped ENNReal NNReal BigOperators

/-- Finite subtype of the dyadic slope grid. -/
abbrev OSWGridIndex (k : ℕ) := ↥(oswDyadicSlopeIndices k)

private def gridEmbedding (k : ℕ) : OSWGridIndex k ↪ ℤ :=
  ⟨Subtype.val, Subtype.val_injective⟩

private theorem map_grid_subset (k : ℕ) (I : Finset (OSWGridIndex k)) :
    I.map (gridEmbedding k) ⊆ oswDyadicSlopeIndices k := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  exact j.property

private theorem sum_grid_total_le
    (ν : Measure (ℝ×ℝ)) [SFinite ν] {G : Set (PlanePoint × (ℝ×ℝ))}
    (hG : MeasurableSet G) {R A g W : ℝ} {k : ℕ} {h : ℝ≥0∞} (hg : 0 < g)
    (hscale : 2*(W*(1/2:ℝ)^k) ≤ g) (x : PlanePoint) :
    (∑ i : OSWGridIndex k, stripSectionWeight ν (oswHeavyGridStrip ν G R A g W k h i.val) x) ≤
      ((⌈4*((1:ℝ)+1)*W/g⌉₊ + 1 : ℕ) : ℝ≥0∞) * ν univ := by
  let I := (Finset.univ : Finset (OSWGridIndex k)).map (gridEmbedding k)
  have hsum := sum_stripSectionWeight_le_of_overlap ν (oswHeavyGridStrip ν G R A g W k h)
    I x univ (⌈4*((1:ℝ)+1)*W/g⌉₊ + 1)
    (fun i _ => measurableSet_oswHeavyGridStrip ν hG R A g W k h i)
    MeasurableSet.univ (fun _ _ => subset_univ _)
    (oswHeavyGridStrip_overlap_le ν G I (map_grid_subset _ _) hg hscale x)
  rw [show I = Finset.univ.map (gridEmbedding k) from rfl, Finset.sum_map] at hsum
  exact hsum

private theorem sum_grid_interval_le
    (ν : Measure (ℝ×ℝ)) [SFinite ν] {G : Set (PlanePoint × (ℝ×ℝ))}
    (hG : MeasurableSet G) {R A g W : ℝ} {k : ℕ} {h : ℝ≥0∞}
    (hg : 0 < g) (hW : 0 ≤ W) (hscale : 2*(W*(1/2:ℝ)^k) ≤ g)
    (x : PlanePoint) (c ρ : ℝ) (hr : (1/2:ℝ)^k ≤ ρ)
    (b : ℝ≥0∞)
    (hmass : (ν.restrict (Prod.mk x ⁻¹' G))
      (oswThroughPinTube (x.ofLp 0,x.ofLp 1) c ((W+4*R)*ρ)) ≤ b) :
    (∑ i ∈ (Finset.univ : Finset (OSWGridIndex k)).filter
        (fun i => |oswGridSlope k i.val-c| ≤ ρ),
      stripSectionWeight ν (oswHeavyGridStrip ν G R A g W k h i.val) x) ≤
      ((⌈4*((1:ℝ)+1)*W/g⌉₊ + 1 : ℕ) : ℝ≥0∞) * b := by
  let J := (Finset.univ : Finset (OSWGridIndex k)).filter
    (fun i => |oswGridSlope k i.val-c| ≤ ρ)
  have hnear : ∀ i ∈ J.map (gridEmbedding k), |oswGridSlope k i-c| ≤ ρ := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact (Finset.mem_filter.mp hj).2
  have hsum := sum_oswHeavyGridStrip_near_le_of_restrict ν hG
    (A := A) (h := h) (J.map (gridEmbedding k)) (map_grid_subset _ _) hg hW hscale
    x c ρ hr hnear b hmass
  rw [Finset.sum_map] at hsum
  exact hsum

/-- With fixed pin and target Frostman measures and two directional bounds on
the surviving sections, the actual heavy-grid mass is strictly below the
declared dyadic power for every sufficiently small scale. The threshold is
uniform in the Borel surviving relation. The spectral incidence width may
exceed the strip width; this makes the frequency cutoff compatible with the
mesh without changing which strips are heavy. -/
theorem exists_oswHeavyGridMass_lt
    (μ : Measure PlanePoint) (ν : Measure (ℝ×ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p q : ℝ≥0} {Cp Cq R A g W D M a σ η : ℝ} {Ka Ks : ℝ≥0∞}
    (hpin : FrostmanBallBound μ q Cq) (htarget : FrostmanBallBound (ν.map oswBandPlane) p Cp)
    (hp₂ : (p:ℝ) ≤ 2) (ha : 0 ≤ a) (haq : a < (q:ℝ))
    (hKa : Ka < ⊤) (hKs : Ks < ⊤)
    (hg : 0 < g) (hW : 0 < W) (hσa₀ : 0 ≤ σ+a) (hσa₂ : σ+a ≤ 2)
    (hb : 0 < 3/2-(p:ℝ)/2-(σ+a)/2)
    (he : σ+2*η < ((p:ℝ)+(σ+a)-1)/2)
    (hpinBound : ∀ᵐ xy ∂(μ.prod μ), dist xy.1 xy.2 ≤ D ∧ |xy.2.ofLp 0| ≤ M) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ (k : ℕ) (G : Set (PlanePoint × (ℝ×ℝ))),
      (1/2:ℝ)^k < r₀ → MeasurableSet G →
      (∀ (x : PlanePoint) (c ρ : ℝ), (1/2:ℝ)^k ≤ ρ →
        (ν.restrict (Prod.mk x ⁻¹' G))
          (oswThroughPinTube (x.ofLp 0,x.ofLp 1) c ((W+4*R)*ρ)) ≤ Ka * ENNReal.ofReal (ρ^a)) →
      (∀ (x : PlanePoint) (c ρ : ℝ), (1/2:ℝ)^k ≤ ρ →
        (ν.restrict (Prod.mk x ⁻¹' G))
          (oswThroughPinTube (x.ofLp 0,x.ofLp 1) c ((W+4*R)*ρ)) ≤ Ks * ENNReal.ofReal (ρ^σ)) →
      (∑ i : OSWGridIndex k, (μ.prod ν)
        (oswHeavyGridStrip ν G R A g W k (ENNReal.ofReal (((1/2:ℝ)^k)^(σ+η))) i.val)) <
          ENNReal.ofReal (((1/2:ℝ)^k)^η) := by
  let N : ℝ≥0∞ := ((⌈4*((1:ℝ)+1)*W/g⌉₊ + 1 : ℕ) : ℝ≥0∞)
  let CA := max (N * ν univ) (N * Ka)
  let CB := N * Ks
  let CD := ENNReal.ofReal (Cp*(2:ℝ)^(p:ℝ)) * (ν.map oswBandPlane) univ
  have hN : N < ⊤ := ENNReal.natCast_lt_top _
  have hCA : CA < ⊤ := max_lt (ENNReal.mul_lt_top hN (measure_lt_top _ _))
    (ENNReal.mul_lt_top hN hKa)
  have hCB : CB < ⊤ := ENNReal.mul_lt_top hN hKs
  have hCD : CD < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  obtain ⟨T,hT,hcomp⟩ := exists_stripAxis_spectral_comparison μ ν
    (A := CA) (B := CB) (Dtarget := CD) (Xwin := A)
    hpin ha haq hCA hCB hCD p.coe_nonneg hp₂ hσa₀ hσa₂ hb hpinBound
  let L : ℝ := max W T
  have hL : 0 < L := hW.trans_le (le_max_left _ _)
  obtain ⟨C,hC,hspec⟩ := hcomp 1 (by norm_num)
  obtain ⟨r₁,hr₁,hsmall⟩ := exists_scale_stripMass_lt hC hL he
  let r₀ := min r₁ (min (g/(2*W)) L⁻¹)
  have hr₀ : 0 < r₀ := lt_min hr₁ (lt_min (div_pos hg (by positivity)) (inv_pos.mpr hL))
  refine ⟨r₀,hr₀,?_⟩
  intro k G hk hG haDir hsDir
  let r : ℝ := (1/2:ℝ)^k
  let δ := L*r
  let h := ENNReal.ofReal (r^(σ+η))
  let E (i : OSWGridIndex k) := oswHeavyGridStrip ν G R A g W k h i.val
  let s (i : OSWGridIndex k) := oswGridSlope k i.val
  have hr : 0 < r := by dsimp [r]; positivity
  have hδ : 0 < δ := mul_pos hL hr
  have hδ₁ : δ ≤ 1 := by
    have hl : r ≤ L⁻¹ := hk.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_left hl hL.le).trans_eq (mul_inv_cancel₀ hL.ne')
  have hscale : 2*(W*r) ≤ g := by
    have hh : r ≤ g/(2*W) := hk.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hm := (le_div_iff₀ (show 0 < 2*W by positivity)).mp hh
    nlinarith only [hm]
  have hfloor : r ≤ (T/δ)⁻¹ := by
    rw [inv_div, le_div_iff₀ hT]
    exact (mul_comm r T).le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le)
  have hE (i : OSWGridIndex k) : MeasurableSet (E i) :=
    measurableSet_oswHeavyGridStrip ν hG R A g W k h i.val
  have hs (i : OSWGridIndex k) : |s i| ≤ 1 := abs_oswDyadicSlope_le_one k i.val i.property
  have hadmit : ∀ i x y, (x,y) ∈ E i → (y,stripAxisCoordinates s i x) ∈ lineTubeEvent A δ := by
    intro i x y hxy
    have hm := mem_lineTubeEvent_of_mem_oswHeavyGridStrip ν hxy
    exact ⟨hm.1, hm.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)⟩
  have htot (x : PlanePoint) : (∑ i, stripSectionWeight ν (E i) x) ≤ CA :=
    (sum_grid_total_le ν hG hg hscale x).trans (le_max_left _ _)
  have haSum (x : PlanePoint) (c ρ : ℝ) (hρ : r ≤ ρ) :
      (∑ i ∈ Finset.univ.filter (fun i => |s i-c| ≤ ρ), stripSectionWeight ν (E i) x) ≤
        CA * ENNReal.ofReal (ρ^a) := by
    refine (sum_grid_interval_le ν hG hg hW.le hscale x c ρ hρ _ (haDir x c ρ hρ)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul' (le_max_right _ _) le_rfl
  have hsSum (x : PlanePoint) (c ρ : ℝ) (hρ : r ≤ ρ) :
      (∑ i ∈ Finset.univ.filter (fun i => |s i-c| ≤ ρ), stripSectionWeight ν (E i) x) ≤
        CB * ENNReal.ofReal (ρ^σ) := by
    refine (sum_grid_interval_le ν hG hg hW.le hscale x c ρ hρ _ (hsDir x c ρ hρ)).trans_eq ?_
    exact (mul_assoc _ _ _).symm
  obtain ⟨hl,hu⟩ := hspec E s hE hs hr hδ hδ₁ hfloor hfloor
    (fun ρ hρ => htarget.pairDistance_le (hr.trans_le hρ)) htot haSum hsSum h hadmit
    (fun i => ae_of_all _ fun x => stripSectionWeight_heavy_zero_or_ge ν _ h x)
  exact hsmall r hr (hk.trans_le (min_le_left _ _)) 1 _ _ le_rfl
    (by simpa only [one_mul] using hl) hu

end Kolmogorov.PointToSet
