/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWHeavyGridMass
import EffectiveDimension.Distance.OSWGeometricTail
import EffectiveDimension.Distance.OSWGridRecovery

/-! # A Borel one-chart bootstrap improvement -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

private theorem dyadicMesh_pow_antitone {m n : ℕ} (h : m ≤ n) :
    (1/2:ℝ)^n ≤ (1/2:ℝ)^m := by
  calc
    _ = (1/2:ℝ)^(n-m)*(1/2:ℝ)^m := by rw [← pow_add, Nat.sub_add_cancel h]
    _ ≤ 1*(1/2:ℝ)^m := mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num))
      (by positivity)
    _ = _ := one_mul _

private theorem dyadicMesh_rpow (k : ℕ) (η : ℝ) :
    ENNReal.ofReal (((1/2:ℝ)^k)^η) = (ENNReal.ofReal ((1/2:ℝ)^η))^k := by
  rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),
    show (k:ℝ)*η = η*(k:ℝ) by ring, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]

/-- One actual one-chart improvement. A restricted directional power σ
and a≤σ yield the two spectral window bounds, with total target mass
used to downgrade the exponent at large radii. Delete the measurable
tail of heavy strips, losing arbitrarily little product mass, and recover
the improved exponent σ+η throughout the signed slope chart. -/
theorem exists_oswOneChartImprovement
    (μ : Measure PlanePoint) (ν : Measure (ℝ×ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p q : ℝ≥0} {Cp Cq R A g W D M a σ η : ℝ} {Ks ε : ℝ≥0∞}
    (hpin : FrostmanBallBound μ q Cq) (htarget : FrostmanBallBound (ν.map oswBandPlane) p Cp)
    (hp₂ : (p:ℝ) ≤ 2) (ha : 0 ≤ a) (haq : a < (q:ℝ))
    (haσ : a ≤ σ) (hKs : Ks < ⊤) (hε : 0 < ε) (hη : 0 < η)
    (hg : 0 < g) (hW : 0 < W) (hWgeom : 1+2*R ≤ W) (hσa₂ : σ+a ≤ 2)
    (hb : 0 < 3/2-(p:ℝ)/2-(σ+a)/2)
    (he : σ+2*η < ((p:ℝ)+(σ+a)-1)/2)
    (hpinBound : ∀ᵐ xy ∂(μ.prod μ), dist xy.1 xy.2 ≤ D ∧ |xy.2.ofLp 0| ≤ M) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ G : Set (PlanePoint × (ℝ×ℝ)), MeasurableSet G →
        (∀ x y, (x,y) ∈ G → |x.ofLp 0| ≤ R ∧ |y.1| ≤ R ∧ |y.1| ≤ A ∧
          g ≤ max |y.1-x.ofLp 0| |y.2-x.ofLp 1|) →
        (∀ (x : PlanePoint) (c ρ : ℝ), 0 < ρ →
          (ν.restrict (Prod.mk x ⁻¹' G))
            (oswThroughPinTube (x.ofLp 0,x.ofLp 1) c ((W+4*R)*ρ)) ≤ Ks * ENNReal.ofReal (ρ^σ)) →
        ∃ G' ⊆ G, MeasurableSet G' ∧ (μ.prod ν) (G \ G') < ε ∧
          ∀ (x : PlanePoint) (c r : ℝ), |c| ≤ 1 → 0 < r →
            (ν.restrict (Prod.mk x ⁻¹' G'))
              (oswThroughPinTube (x.ofLp 0,x.ofLp 1) c r) ≤ C * ENNReal.ofReal (r^(σ+η)) := by
  let Ka := max Ks (ν univ)
  have hKa : Ka < ⊤ := max_lt hKs (measure_lt_top _ _)
  have hσ : 0 ≤ σ := ha.trans haσ
  obtain ⟨r₀,hr₀,hsmall⟩ := exists_oswHeavyGridMass_lt μ ν
    (Ka := Ka) (Ks := Ks) (R := R) (A := A) hpin htarget hp₂ ha haq hKa hKs hg hW
    (add_nonneg hσ ha) hσa₂ hb he hpinBound
  obtain ⟨N₀,hN₀⟩ := exists_pow_lt_of_lt_one hr₀ (by norm_num : (1/2:ℝ)<1)
  let Q := ENNReal.ofReal ((1/2:ℝ)^η)
  have hQ : Q < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).2
      (Real.rpow_lt_one (by norm_num) (by norm_num) hη)
  -- A uniform tail cutoff follows from the same geometric majorant,
  -- independently of the sequence of Borel bad sets chosen later.
  have hseries : (∑' n : ℕ, Q^n) < ⊤ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hQ)
  let S := ∑' n : ℕ, Q^n
  have ht : Filter.Tendsto (fun k : ℕ => S*Q^k) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hQ) (Or.inr hseries.ne)
  obtain ⟨N₁,hN₁⟩ := ((tendsto_order.1 ht).2 ε hε).exists_forall_of_atTop
  let N := max N₀ N₁
  obtain ⟨C,hC,hrecover⟩ := exists_oswThroughPinTube_le_after_heavyGrid ν
    (A := A) (g := g) hWgeom (add_nonneg hσ hη.le) N
  refine ⟨C,hC,?_⟩
  intro G hG hgeom hdir
  let H (k : ℕ) (i : OSWGridIndex k) :=
    oswHeavyGridStrip ν G R A g W k (ENNReal.ofReal (((1/2:ℝ)^k)^(σ+η))) i.val
  let E (k : ℕ) := ⋃ i : OSWGridIndex k, H k i
  have hE (k : ℕ) : MeasurableSet (E k) := MeasurableSet.iUnion
    (fun i => measurableSet_oswHeavyGridStrip ν hG R A g W k _ i.val)
  have hdirA (k : ℕ) (x : PlanePoint) (c ρ : ℝ) (hρ : (1/2:ℝ)^k ≤ ρ) :
      (ν.restrict (Prod.mk x ⁻¹' G))
        (oswThroughPinTube (x.ofLp 0,x.ofLp 1) c ((W+4*R)*ρ)) ≤ Ka * ENNReal.ofReal (ρ^a) := by
    have hr : 0 < ρ := (show 0 < (1/2:ℝ)^k by positivity).trans_le hρ
    by_cases hr₁ : ρ ≤ 1
    · exact (hdir x c ρ hr).trans (mul_le_mul' (le_max_left _ _) (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_ge hr hr₁ haσ)))
    · calc
        _ ≤ ν univ := (Measure.restrict_le_self (s := Prod.mk x ⁻¹' G) (μ := ν) _).trans
          (measure_mono (subset_univ _))
        _ = ν univ * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul' (le_max_right _ _) (by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (le_of_not_ge hr₁) ha))
  have hmass (k : ℕ) (hk : N₀ ≤ k) : (μ.prod ν) (E k) ≤ Q^k := by
    have hM := hsmall k G ((dyadicMesh_pow_antitone hk).trans_lt hN₀) hG (hdirA k)
      (fun x c ρ hρ => hdir x c ρ ((show 0 < (1/2:ℝ)^k by positivity).trans_le hρ))
    calc
      _ ≤ ∑' i : OSWGridIndex k, (μ.prod ν) (H k i) := measure_iUnion_le _
      _ ≤ ENNReal.ofReal (((1/2:ℝ)^k)^η) := by rw [tsum_fintype]; exact hM.le
      _ = Q^k := dyadicMesh_rpow k η
  let U := ⋃ n : ℕ, E (n+N)
  have hU : MeasurableSet U := MeasurableSet.iUnion (fun n => hE (n+N))
  have hUε : (μ.prod ν) U < ε := by
    calc
      _ ≤ ∑' n : ℕ, (μ.prod ν) (E (n+N)) := measure_iUnion_le _
      _ ≤ ∑' n : ℕ, Q^(n+N) := ENNReal.tsum_le_tsum (fun n =>
        hmass _ ((le_max_left _ _).trans (Nat.le_add_left _ _)))
      _ = S*Q^N := by simp only [pow_add, ENNReal.tsum_mul_right, S]
      _ < ε := hN₁ _ (le_max_right _ _)
  let G' := G \ U
  refine ⟨G',sdiff_subset,hG.diff hU,?_ ,?_⟩
  · apply lt_of_le_of_lt (measure_mono ?_) hUε
    intro xy hxy
    by_contra! hn
    exact hxy.2 ⟨hxy.1,hn⟩
  · intro x c r hc hr
    refine hrecover G G' sdiff_subset (fun x y hxy => hgeom x y hxy.1) ?_ x c hc r hr
    intro k hk i hi
    apply Set.disjoint_left.mpr
    intro xy hxy hheavy
    apply hxy.2
    apply mem_iUnion.mpr
    refine ⟨k-N, ?_⟩
    rw [Nat.sub_add_cancel hk]
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hheavy⟩

end Kolmogorov.PointToSet
