/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.CutlerGeometricNetMass
import KolmogorovMathlib.PointToSet.Conformal.Classical.PackingPointDimension

/-!
# The packing upper inequality of Cutler weak duality

Finite centered nets on countably many box-cover pieces give the single
closure-supported probability needed for the reverse infimum inequality.
-/

namespace Kolmogorov.PointToSet

open Set MeasureTheory Metric Filter TopologicalSpace
open scoped ENNReal NNReal Topology

private theorem cutler_halfWeights_sum :
    (∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1)) = 1 := by
  rw [ENNReal.tsum_geometric_add_one]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private theorem cutler_dyadic_external_bound {X : Type*} [MetricSpace X]
    {F : Set X} {t : ℝ≥0} (hbox : upperBoxDimension F < (t : ℝ≥0∞)) :
    ∃ N : ℕ, ∀ k ≥ N,
      (externalCoveringNumber (dyadicRadius k).toNNReal F : ℝ≥0∞) ≤
        ENNReal.ofReal (2 ^ ((t : ℝ) * k)) := by
  rw [packingEqModifiedUpperBox_coveringNumber] at hbox
  obtain ⟨K,hK⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hbox)
  refine ⟨max K 1, fun k hk => ?_⟩
  let z := (externalCoveringNumber (dyadicRadius k).toNNReal F : ℝ≥0∞)
  have hk₀ : k ≠ 0 := by omega
  have hreal : pressureRate
      (fun j => (externalCoveringNumber (dyadicRadius j).toNNReal F : ℝ≥0∞)) k
      ≤ ((t : ℝ) : EReal) := by
    by_contra! hcont
    exact not_le_of_gt (hK k ((le_max_left _ _).trans hk))
      (by simpa using EReal.toENNReal_le_toENNReal hcont.le)
  have hr : ENNReal.log z * (((Real.log 2)⁻¹ * (k : ℝ)⁻¹ : ℝ) : EReal) ≤ ((t : ℝ) : EReal) := by
    simpa only [z, pressureRate, ite_eq_right hk₀, pressureLog, mul_assoc,
      ← EReal.coe_mul] using hreal
  apply ENNReal.log_strictMono.le_iff_le.mp
  change ENNReal.log z ≤ _
  calc
    ENNReal.log z =
        (ENNReal.log z * (((Real.log 2)⁻¹ * (k : ℝ)⁻¹ : ℝ) : EReal)) *
          (((k : ℝ) * Real.log 2 : ℝ) : EReal) := by
      rw [mul_assoc, ← EReal.coe_mul]
      have he : (Real.log 2)⁻¹ * (k : ℝ)⁻¹ * ((k : ℝ) * Real.log 2) = 1 := by
        have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
        have hn : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₀
        field_simp
      rw [he, EReal.coe_one, mul_one]
    _ ≤ ((t : ℝ) : EReal) * (((k : ℝ) * Real.log 2 : ℝ) : EReal) :=
      mul_le_mul_of_nonneg_right hr (EReal.coe_nonneg.mpr (by positivity))
    _ = ENNReal.log (ENNReal.ofReal (2 ^ ((t : ℝ) * k))) := by
      rw [ENNReal.log_ofReal, ite_eq_right (not_le.mpr (Real.rpow_pos_of_pos two_pos _)),
        ← EReal.coe_mul]
      congr 1
      rw [Real.log_rpow two_pos]
      ring

private theorem cutler_netWeight_lower {t a : ℝ≥0} {M : ℕ} (hM : 0 < M)
    (ha : (a : ℝ) = (t : ℝ) + (M : ℝ)⁻¹) (i k B n : ℕ) (hn : 0 < n)
    (hcard : (n : ℝ≥0∞) ≤ ENNReal.ofReal (2 ^ ((t : ℝ) * (M*k+B : ℕ)))) :
    ENNReal.ofReal
        ((2⁻¹ : ℝ) ^ (i+2) / 2 ^ ((t : ℝ) * B) *
          ((((2⁻¹ : ℝ) ^ M) ^ k) ^ (a : ℝ))) ≤
      ((2⁻¹ : ℝ≥0∞) ^ (i+1) * (2⁻¹ : ℝ≥0∞) ^ (k+1)) / (n : ℝ≥0∞) := by
  have hnr : (n : ℝ) ≤ 2 ^ ((t : ℝ) * (M*k+B : ℕ)) := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcard
    have hpos : 0 ≤ (2 : ℝ) ^ ((t : ℝ) * (M*k+B : ℕ)) := Real.rpow_nonneg two_pos.le _
    rw [ENNReal.toReal_ofReal hpos] at hh
    simpa using hh
  have hp : (0 : ℝ) < 2 ^ ((t : ℝ) * B) := Real.rpow_pos_of_pos two_pos _
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have he : (-((M : ℝ) * k) * (a : ℝ) + (t : ℝ) * (((M*k+B : ℕ) : ℝ)))
      = (t : ℝ)*B - k := by
    rw [ha]
    push_cast
    field_simp
    ring
  let A := (2⁻¹ : ℝ) ^ (i+2) / 2 ^ ((t : ℝ) * B) *
    ((((2⁻¹ : ℝ) ^ M) ^ k) ^ (a : ℝ))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hqpow : ((((2⁻¹ : ℝ) ^ M) ^ k) ^ (a : ℝ)) =
      (2 : ℝ) ^ (-((M : ℝ) * k) * (a : ℝ)) := by
    rw [← pow_mul]
    rw [← Real.rpow_natCast (2⁻¹ : ℝ) (M*k)]
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2⁻¹), Real.inv_rpow two_pos.le,
      ← Real.rpow_neg two_pos.le]
    push_cast
    congr 1
    ring
  have hmulD :
      ((((2⁻¹ : ℝ) ^ M) ^ k) ^ (a : ℝ)) * (2 : ℝ) ^ ((t : ℝ) * (M*k+B : ℕ)) =
        2 ^ ((t : ℝ)*B) * (2⁻¹ : ℝ) ^ k := by
    rw [hqpow, ← Real.rpow_add two_pos, he, Real.rpow_sub two_pos, Real.rpow_natCast,
      inv_pow, div_eq_mul_inv]
  have hcalc : A * (n : ℝ) ≤ (2⁻¹ : ℝ) ^ (i+1) * (2⁻¹ : ℝ) ^ (k+1) := by
    refine (mul_le_mul_of_nonneg_left hnr hA).trans_eq ?_
    dsimp [A]
    rw [mul_assoc, hmulD, ← mul_assoc, div_mul_cancel₀ _ hp.ne',
      ← pow_add, ← pow_add]
    congr 1
    omega
  have hn₀ : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  apply (ENNReal.le_div_iff_mul_le (Or.inl hn₀) (Or.inl (ENNReal.natCast_ne_top _))).2
  have h := ENNReal.ofReal_le_ofReal hcalc
  rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (pow_nonneg (by norm_num) _),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos two_pos] at h
  norm_cast at h

/-- The upper half of Cutler's packing weak duality for arbitrary nonempty
sets. The tested set need not be measurable; the probability gives full mass
to its closure, and the supremum only runs over the original set. -/
theorem iInf_iSup_cutlerUpperLocalDimension_le_metricPackingDimension {X : Type*}
    [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : Set X) (hE : E.Nonempty) :
    (⨅ μ : {μ : Measure X // IsProbabilityMeasure μ ∧ μ (closure E) = 1},
      ⨆ x : E, cutlerUpperLocalDimension μ.1 x) ≤ metricPackingDimension E := by
  classical
  by_contra! h
  obtain ⟨s, hs₁, hs₂⟩ := exists_between h
  have hst : s ≠ ⊤ := ne_top_of_lt hs₂
  lift s to ℝ≥0 using hst
  obtain ⟨t, ht₁, ht₂⟩ := exists_between hs₁
  have htt : t ≠ ⊤ := ne_top_of_lt ht₂
  lift t to ℝ≥0 using htt
  have hts : t < s := by exact_mod_cast ht₂
  have hpos : 0 < (s : ℝ) - (t : ℝ) := sub_pos.mpr hts
  obtain ⟨M, hM⟩ := exists_nat_gt (((s : ℝ) - (t : ℝ))⁻¹)
  have hMR : 0 < (M : ℝ) := (inv_pos.mpr hpos).trans hM
  have hMnat : 0 < M := by exact_mod_cast hMR
  let a : ℝ≥0 := t + (M : ℝ≥0)⁻¹
  have ha : (a : ℝ) = (t : ℝ) + (M : ℝ)⁻¹ := rfl
  have has : a < s := by
    change (a : ℝ) < (s : ℝ)
    rw [ha]
    have he := (inv_lt_comm₀ hMR hpos).mpr hM
    linarith
  rw [packingEqModifiedUpperBox E, modifiedUpperBoxDimension] at ht₁
  obtain ⟨Y,hY⟩ := iInf_lt_iff.mp ht₁
  obtain ⟨hc,hd⟩ := iInf_lt_iff.mp hY
  let F (i : ℕ) := E ∩ Y i
  have hF : E ⊆ ⋃ i, F i := by
    intro y hy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hc hy)
    exact Set.mem_iUnion.mpr ⟨i,hy,hi⟩
  choose N hN using fun i => cutler_dyadic_external_bound
    ((le_iSup (fun j => upperBoxDimension (Y j)) i).trans_lt hd)
  let q : ℝ := (2⁻¹ : ℝ) ^ M
  have hq : 0 < q := by dsimp [q]; positivity
  have hq₁ : q < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hMnat.ne'
  obtain ⟨y₀, hy₀⟩ := hE
  have hnets (j : ℕ × ℕ) :
      ∃ n : ℕ, 0 < n ∧
        (n : ℝ≥0∞) ≤ ENNReal.ofReal
          (2 ^ ((t : ℝ) * (M * j.2 + (N j.1+2) : ℕ))) ∧
        ∃ x : Fin n → X, (∀ k, x k ∈ E) ∧
          ∀ y ∈ F j.1, ∃ k, y ∈ ball (x k) (q^j.2) := by
    let m := M * j.2 + (N j.1+2)
    by_cases hf : (F j.1).Nonempty
    · have hbound : (externalCoveringNumber (dyadicRadius m).toNNReal (F j.1) : ℝ≥0∞) ≤
          ENNReal.ofReal (2 ^ ((t : ℝ) * m)) :=
        (ENat.toENNReal_le.mpr (externalCoveringNumber_mono_set Set.inter_subset_right)).trans
          (hN j.1 m (by dsimp [m]; omega))
      have htop : externalCoveringNumber (dyadicRadius m).toNNReal (F j.1) ≠ ⊤ := by
        intro hz
        rw [hz, ENat.toENNReal_top, top_le_iff] at hbound
        exact ENNReal.ofReal_ne_top hbound
      have hrad : 2 * ((dyadicRadius m).toNNReal : ℝ) < q^j.2 := by
        rw [Real.coe_toNNReal _ (dyadicRadius_pos _).le, dyadicRadius]
        dsimp [m, q]
        rw [← pow_mul, pow_add, pow_add]
        have hdN : (2⁻¹ : ℝ) ^ N j.1 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc
          2 * ((2⁻¹ : ℝ) ^ (M*j.2) * ((2⁻¹ : ℝ)^N j.1 * (2⁻¹ : ℝ)^2)) =
              (2⁻¹ : ℝ) ^ (M*j.2) * ((2⁻¹ : ℝ)^N j.1 / 2) := by ring
          _ < (2⁻¹ : ℝ) ^ (M*j.2) := by
            exact mul_lt_of_lt_one_right (by positivity) (by linarith)
      obtain ⟨n,hp,hle,x,hx,hxc⟩ :=
        exists_cutlerFiniteNet_of_externalCoveringNumber hf _ htop hrad
      have hnle := (ENat.toENNReal_le.mpr hle).trans hbound
      exact ⟨n,hp,by simpa [m] using hnle,x,fun k => (hx k).1,hxc⟩
    · refine ⟨1,by norm_num,?_,fun _ => y₀,fun _ => hy₀,?_⟩
      · have hp : (1 : ℝ) ≤ 2 ^ ((t : ℝ) * (M*j.2+(N j.1+2) : ℕ)) :=
          Real.one_le_rpow (by norm_num) (by positivity)
        exact_mod_cast ENNReal.ofReal_le_ofReal hp
      · intro y hy
        exact (hf ⟨y,hy⟩).elim
  choose n hn hncard x hx hcov using hnets
  let v (j : ℕ × ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ (j.1+1) * (2⁻¹ : ℝ≥0∞) ^ (j.2+1)
  have hv : (∑' j, v j) = 1 := by
    rw [ENNReal.tsum_prod']
    simp only [v, ENNReal.tsum_mul_left, cutler_halfWeights_sum, mul_one]
  have hw (i : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ,
      ENNReal.ofReal (c * (q^k) ^ (a : ℝ)) ≤ v (i,k) / (n (i,k) : ℝ≥0∞) := by
    refine ⟨(2⁻¹ : ℝ)^(i+2) / 2 ^ ((t : ℝ) * (N i+2 : ℕ)), by positivity, fun k => ?_⟩
    exact cutler_netWeight_lower hMnat ha i k (N i+2) _ (hn (i,k)) (hncard (i,k))
  obtain ⟨μ,hμ,hμE,hup⟩ := exists_cutlerUpperLocalDimension_le_of_weighted_nets
    E F hF has hq hq₁ n hn x hx (fun i k y h => hcov (i,k) y h) v
      (hv.trans_ne one_ne_zero) hv.le hw
  exact (not_le_of_gt hs₂)
    (iInf_le_of_le ⟨μ,hμ,hμE⟩ (iSup_le fun y => hup y y.2))

end Kolmogorov.PointToSet
