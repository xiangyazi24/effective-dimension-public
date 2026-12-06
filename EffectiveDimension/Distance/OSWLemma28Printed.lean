/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWCor221Paper

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped ENNReal

private theorem thin_of_hasThin {μ ν : Measure PlanePoint} {σ K c : ℝ}
    (h : OSWHasThinTubes μ ν σ K c) :
    OSWThin μ ν σ K c := by
  obtain ⟨G, hG, hsub, hm, hb⟩ := h
  refine ⟨G, hG, hm, fun x e he r hr => ?_⟩
  by_cases hx : x ∈ μ.support
  · have he0 : e ≠ 0 := by intro h; simp [h] at he
    have hline : IsPlaneAffineLine (lineCarrier x e) := ⟨x, e, he0, rfl⟩
    have hxL : x ∈ lineCarrier x e := ⟨0, by simp⟩
    have hsubT : pinLineTube x e r ⊆ cthickening r (lineCarrier x e) := by
      rintro y ⟨t, ht⟩
      exact thickening_subset_cthickening _ _ (mem_thickening_iff.2 ⟨_, ⟨t, rfl⟩, ht⟩)
    exact (measure_mono (inter_subset_inter_left _ hsubT)).trans
      (hb x hx r hr _ hline (hsubT ⟨0, by simpa using hr⟩))
  · have hemp : pinLineTube x e r ∩ Prod.mk x ⁻¹' G = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hx (hsub hy.2).1
    rw [hemp, measure_empty]
    exact bot_le

private theorem hasThin_of_thin {μ ν : Measure PlanePoint} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {σ K c : ℝ} (h : OSWThin μ ν σ K c) :
    OSWHasThinTubes μ ν σ (K * 4 ^ σ) c := by
  obtain ⟨G, hG, hm, hb⟩ := h
  let S := μ.support ×ˢ ν.support
  have hSm : MeasurableSet S := Measure.isClosed_support.measurableSet.prod
    Measure.isClosed_support.measurableSet
  have hSc : μ.prod ν Sᶜ = 0 := by
    dsimp [S]
    rw [compl_prod_eq_union]
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, Measure.measure_compl_support, zero_mul]
    · rw [Measure.prod_prod, Measure.measure_compl_support, mul_zero]
  refine ⟨G ∩ S, hG.inter hSm, inter_subset_right, ?_, ?_⟩
  · rwa [measure_inter_conull hSc]
  · rintro x - r hr L ⟨p, u, hu, rfl⟩ hx
    have hu1 : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]
    have hT := cthickening_lineCarrier_subset_pinLineTube hu hr hx
    have hsub : cthickening r (lineCarrier p u) ∩ Prod.mk x ⁻¹' (G ∩ S) ⊆
        pinLineTube x (‖u‖⁻¹ • u) (4 * r) ∩ Prod.mk x ⁻¹' G :=
      fun _ hy => ⟨hT hy.1, hy.2.1⟩
    refine (measure_mono hsub).trans ((hb x _ hu1 _ (by positivity)).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
    rw [Real.mul_rpow (by norm_num) hr.le]; ring

private theorem mapThin_box3 {μ ν : Measure PlanePoint} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {σ K c : ℝ} (h : OSWThin μ ν σ K c) :
    OSWThin (μ.map box3Hom) (ν.map box3Hom) σ (K * 7 ^ σ) c := by
  obtain ⟨G, hG, hm, hb⟩ := h
  let F := Prod.map box3Inv box3Inv
  have hF : Measurable F := measurable_box3Inv.prodMap measurable_box3Inv
  refine ⟨F ⁻¹' G, hF hG, ?_, fun x e he r hr => ?_⟩
  · rw [Measure.map_prod_map _ _ measurable_box3Hom measurable_box3Hom,
      Measure.map_apply (measurable_box3Hom.prodMap measurable_box3Hom) (hF hG)]
    have hp : Prod.map box3Hom box3Hom ⁻¹' (F ⁻¹' G) = G := by
      ext p
      rcases p with ⟨x, y⟩
      change (box3Inv (box3Hom x), box3Inv (box3Hom y)) ∈ G ↔ (x,y) ∈ G
      rw [box3Inv_box3Hom, box3Inv_box3Hom]
    rwa [hp]
  · rw [Measure.map_apply measurable_box3Hom
      ((measurableSet_pinLineTube' _ _ _).inter (measurable_prodMk_left (hF hG))),
      preimage_inter, box3Hom, preimage_oswHom_pinLineTube (by norm_num) he]
    have hsec : (oswHom box3Corner 7) ⁻¹' (Prod.mk x ⁻¹' (F ⁻¹' G)) =
        Prod.mk (box3Inv x) ⁻¹' G := by
      ext y
      change (box3Inv x, box3Inv (box3Hom y)) ∈ G ↔ (box3Inv x, y) ∈ G
      rw [box3Inv_box3Hom]
    rw [hsec]
    refine (hb (box3Inv x) e he _ (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) hr.le, mul_assoc]

private theorem frost_down {μ : Measure PlanePoint} [IsProbabilityMeasure μ] {s t C : ℝ}
    (ht : 0 ≤ t) (hts : t ≤ s)
    (h : ∀ z r, 0 < r → μ (ball z r) ≤ ENNReal.ofReal (C * r ^ s)) :
    ∀ z r, 0 < r → μ (ball z r) ≤ ENNReal.ofReal (max 1 C * r ^ t) := by
  intro z r hr
  by_cases h1 : r ≤ 1
  · refine (h z r hr).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr h1 hts)
        (zero_le_one.trans (le_max_left _ _)))
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (Real.one_le_rpow (le_of_not_ge h1) ht))

private theorem printed_constant {A D K ε η : ℝ} (hD : 1 ≤ D)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hηK : 3 * A ≤ 1 / η) (hηε : 3 * A ≤ Real.log 2 / η) :
    D * (max 1 K) ^ A * (1 / ε) ^ A ≤
      max (K ^ (1 / η)) (max (2 ^ ((2 - Real.log (η * ε)) / η)) (D ^ 3)) := by
  let M := max D (max ((max 1 K) ^ A) ((1 / ε) ^ A))
  have hM : 1 ≤ M := hD.trans (le_max_left _ _)
  have hK1 : 1 ≤ max (1 : ℝ) K := le_max_left _ _
  have hεi : 1 ≤ 1 / ε := (le_div_iff₀ hε).2 (by simpa using hε1)
  have hM1 : D * (max 1 K) ^ A * (1 / ε) ^ A ≤ M ^ 3 := by
    calc
      _ ≤ M * M * M := by
        gcongr
        · exact le_max_left _ _
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
      _ = _ := by ring
  have hE : (1 / ε) ^ (3 * A) ≤ (2 : ℝ) ^ ((2 - Real.log (η * ε)) / η) := by
    rw [Real.rpow_def_of_pos (by positivity : 0 < 1 / ε), Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
      Real.log_mul hη.ne' hε.ne', one_div, Real.log_inv]
    apply Real.exp_le_exp.mpr
    have hlη : Real.log η ≤ 0 := Real.log_nonpos hη.le hη1
    have hlε : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε1
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc
      _ ≤ (-Real.log ε) * (Real.log 2 / η) := mul_le_mul_of_nonneg_left hηε (by linarith)
      _ ≤ _ := by
        have hh : -Real.log ε ≤ 2 - (Real.log η + Real.log ε) := by linarith
        have := mul_le_mul_of_nonneg_right hh (div_nonneg hl2.le hη.le)
        convert this using 1; ring
  have hkpow : (max 1 K) ^ (3 * A) ≤ max (K ^ (1 / η)) (D ^ 3) := by
    rcases le_total 1 K with hk | hk
    · rw [max_eq_right hk]
      exact (Real.rpow_le_rpow_of_exponent_le hk hηK).trans (le_max_left _ _)
    · rw [max_eq_left hk, Real.one_rpow]
      exact (one_le_pow₀ hD).trans (le_max_right _ _)
  refine hM1.trans ?_
  dsimp [M]
  have heq (x : ℝ) (hx : 0 ≤ x) : (x ^ A) ^ 3 = x ^ (3 * A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1
    push_cast
    ring
  have hD' : D ^ 3 ≤ max (K ^ (1 / η)) (max (2 ^ ((2 - Real.log (η * ε)) / η)) (D ^ 3)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hK' := hkpow.trans (max_le (le_max_left _ _) hD')
  have hE' : (1 / ε) ^ (3 * A) ≤
      max (K ^ (1 / η)) (max (2 ^ ((2 - Real.log (η * ε)) / η)) (D ^ 3)) :=
    hE.trans ((le_max_left _ _).trans (le_max_right _ _))
  rcases le_total D (max ((max 1 K) ^ A) ((1 / ε) ^ A)) with h | h
  · rw [max_eq_right h]
    rcases le_total ((max 1 K) ^ A) ((1 / ε) ^ A) with h' | h'
    · rw [max_eq_right h', heq _ (by positivity)]
      exact hE'
    · rw [max_eq_left h', heq _ (by positivity)]
      exact hK'
  · rw [max_eq_left h]
    exact hD'

private def ValidGain (σ s η : ℝ) : Prop :=
  0 < η ∧ η ≤ 1 ∧ ∃ K₀ : ℝ → ℝ, (∀ C, 1 ≤ K₀ C) ∧
    ∀ (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (C K ε : ℝ), 0 < C → 0 ≤ K → 0 < ε → ε < 1 / 10 →
      μ.support ⊆ closedBall 0 1 → ν.support ⊆ closedBall 0 1 →
      (∀ z r, 0 < r → μ (ball z r) ≤ ENNReal.ofReal (C * r ^ s)) →
      (∀ z r, 0 < r → ν (ball z r) ≤ ENNReal.ofReal (C * r ^ s)) →
      (∀ x ∈ μ.support, ∀ y ∈ ν.support, 1 / C ≤ dist x y) →
      OSWHasThinTubes μ ν σ K (1 - ε) → OSWHasThinTubes ν μ σ K (1 - ε) →
      let K' := max (K ^ (1 / η)) (max (2 ^ ((2 - Real.log (η * ε)) / η)) (K₀ C))
      OSWHasThinTubes μ ν (σ + η) K' (1 - 5 * ε) ∧
        OSWHasThinTubes ν μ (σ + η) K' (1 - 5 * ε)

private theorem validGain_rectangle {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbt : b < t) (ht : t ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ σ s : ℝ, a ≤ σ → σ ≤ b → t ≤ s → s ≤ 1 → ValidGain σ s η := by
  obtain ⟨g, hg, A, B, hA, hB, hquant⟩ := osw_lemma_28_quant ha hab hbt ht
  let η := min g (min 1 (min (1 / (3 * A + 1)) (Real.log 2 / (3 * A + 1))))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hη : 0 < η := by dsimp [η]; positivity
  have hηg : η ≤ g := min_le_left _ _
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hηK : 3 * A ≤ 1 / η := by
    have hh : η ≤ 1 / (3 * A + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity : 0 < 3 * A + 1)] at hh
    rw [le_div_iff₀ hη]
    nlinarith
  have hηε : 3 * A ≤ Real.log 2 / η := by
    have hh : η ≤ Real.log 2 / (3 * A + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity : 0 < 3 * A + 1)] at hh
    rw [le_div_iff₀ hη]
    nlinarith
  refine ⟨η, hη, fun σ s hσa hσb hts hs => ?_⟩
  let Q (C : ℝ) := max (max 1 (max 1 C * 7 ^ t)) (7 / (1 / C))
  let D (C : ℝ) := 16 * B * (7 * Q C) ^ A
  have hQ (C : ℝ) : 1 ≤ Q C := (le_max_left _ _).trans (le_max_left _ _)
  have hD (C : ℝ) : 1 ≤ D C := by
    have hh : 1 ≤ (7 * Q C) ^ A := Real.one_le_rpow (by linarith [hQ C]) hA
    exact one_le_mul_of_one_le_of_one_le (by linarith) hh
  refine ⟨hη, hη1, fun C => D C ^ 3, fun C => one_le_pow₀ (hD C), ?_⟩
  intro μ ν _ _ C K ε hC hK hε hε1 hμS hνS hμ hν hsep h₁ h₂
  have hσ0 : 0 < σ := ha.trans_le hσa
  have hσ1 : σ ≤ 1 := by linarith
  have ht0 : 0 < t := by linarith
  have hbbox : closedBall (0 : PlanePoint) 1 ⊆ box3 := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    exact ⟨(abs_ofLp_zero_le_norm z).trans (by linarith),
      (abs_ofLp_one_le_norm z).trans (by linarith)⟩
  have hsep' : ∀ x ∈ μ.support, ∀ y ∈ ν.support, 1 / C ≤ ‖y - x‖ := by
    intro x hx y hy
    rw [← dist_eq_norm, dist_comm]
    exact hsep x hx y hy
  have hS : OSWPairSetting (μ.map box3Hom) (ν.map box3Hom)
      (box3Set μ.support) (box3Set ν.support) t (Q C) :=
    oswPairSetting_box3 Measure.isClosed_support.measurableSet Measure.isClosed_support.measurableSet
      (hμS.trans hbbox) (hνS.trans hbbox) Measure.measure_compl_support Measure.measure_compl_support
      (by positivity) hsep' ht0 (frost_down ht0.le hts hμ) (frost_down ht0.le hts hν)
  have : IsProbabilityMeasure (μ.map box3Hom) :=
    (Measure.isProbabilityMeasure_map_iff measurable_box3Hom.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ν.map box3Hom) :=
    (Measure.isProbabilityMeasure_map_iff measurable_box3Hom.aemeasurable).2 inferInstance
  let J := 7 * max 1 K
  have hJ : 1 ≤ J := by dsimp [J]; linarith [le_max_left (1:ℝ) K]
  have h7 : (7 : ℝ) ^ σ ≤ 7 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 7) hσ1
  have hKJ : K * 7 ^ σ ≤ J := by
    calc
      _ ≤ K * 7 := mul_le_mul_of_nonneg_left h7 hK
      _ ≤ _ := by dsimp [J]; linarith [le_max_right (1:ℝ) K]
  have h₁' := (mapThin_box3 (thin_of_hasThin h₁)).mono_K hKJ
  have h₂' := (mapThin_box3 (thin_of_hasThin h₂)).mono_K hKJ
  let P := B * (Q C * J / ε) ^ A
  have hbase : 1 ≤ Q C * J / ε := by
    rw [le_div_iff₀ hε]
    have := one_le_mul_of_one_le_of_one_le (hQ C) hJ
    linarith
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le hB (Real.one_le_rpow hbase hA)
  have g₁ : OSWThin (μ.map box3Hom) (ν.map box3Hom) (σ + g) P (1 - 5 * ε) :=
    hquant σ hσa hσb _ _ _ _ _ _ _ hS hJ hε hε1.le h₁' h₂'
  have g₂ : OSWThin (ν.map box3Hom) (μ.map box3Hom) (σ + g) P (1 - 5 * ε) :=
    hquant σ hσa hσb _ _ _ _ _ _ _ hS.symm hJ hε hε1.le h₂' h₁'
  have h4 : (4 : ℝ) ^ (σ + η) ≤ 16 := by
    calc
      _ ≤ (4 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by norm_num
  have hconst : P * 4 ^ (σ + η) ≤
      max (K ^ (1 / η)) (max (2 ^ ((2 - Real.log (η * ε)) / η)) (D C ^ 3)) := by
    calc
      _ ≤ P * 16 := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = D C * (max 1 K) ^ A * (1 / ε) ^ A := by
        dsimp [P, D, J]
        rw [show Q C * (7 * max 1 K) / ε = (7 * Q C * max 1 K) * (1 / ε) by ring,
          Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
        ring
      _ ≤ _ := printed_constant (hD C) hε (by linarith) hη hη1 hηK hηε
  have lift (ρ τ : Measure PlanePoint) [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ]
      [IsProbabilityMeasure (ρ.map box3Hom)] [IsProbabilityMeasure (τ.map box3Hom)]
      (h : OSWThin (ρ.map box3Hom) (τ.map box3Hom) (σ + g) P (1 - 5 * ε)) :
      OSWHasThinTubes ρ τ (σ + η)
        (max (K ^ (1 / η)) (max (2 ^ ((2 - Real.log (η * ε)) / η)) (D C ^ 3))) (1 - 5 * ε) := by
    have h' := hasThin_of_thin ((h.mono_t hP (by linarith) (by linarith)).of_map_box3Hom
      (by linarith : 0 ≤ σ + η) (by linarith : 0 ≤ P))
    obtain ⟨G, hG, hGS, hm, hb⟩ := h'
    exact ⟨G, hG, hGS, hm, fun x hx r hr L hL hxL => (hb x hx r hr L hL hxL).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hconst (by positivity)))⟩
  exact ⟨lift μ ν g₁, lift ν μ g₂⟩

private def gainDomain : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1}

private theorem local_gain (p : gainDomain) :
    ∃ (U : Set (ℝ × ℝ)) (η : ℝ), IsOpen U ∧ p.val ∈ U ∧ 0 < η ∧
      ∀ q ∈ U ∩ gainDomain, ValidGain q.1 q.2 η := by
  have hp := p.property
  change 0 < p.val.1 ∧ p.val.1 < p.val.2 ∧ p.val.2 ≤ 1 at hp
  let a := p.val.1 / 2
  let b := (p.val.1 + p.val.2) / 2
  let t := (b + p.val.2) / 2
  obtain ⟨η, hη, h⟩ := validGain_rectangle (a := a) (b := b) (t := t)
    (by dsimp [a]; linarith [hp.1]) (by dsimp [a,b]; linarith [hp.1,hp.2.1])
    (by dsimp [t,b]; linarith [hp.2.1]) (by dsimp [t,b]; linarith [hp.2.1,hp.2.2])
  refine ⟨Ioo a b ×ˢ Ioi t, η, isOpen_Ioo.prod isOpen_Ioi, ?_, hη, ?_⟩
  · exact ⟨⟨by dsimp [a]; linarith [hp.1], by dsimp [b]; linarith [hp.2.1]⟩,
      by change t < p.val.2; dsimp [t,b]; linarith [hp.2.1]⟩
  · intro q hq
    exact h q.1 q.2 hq.1.1.1.le hq.1.1.2.le hq.1.2.le hq.2.2.2

/-- **Orponen–Shmerkin–Wang, Lemma 2.8.** The gain depends only on the two exponents,
is uniformly positive on compact subsets of the entire range `0 < σ < s ≤ 1`, and
the two orders of the measures have the improved thin tubes with the printed maximum
of the three constants. The lower threshold from Proposition 2.4 is not required. -/
theorem osw_lemma_28_printed :
    ∃ (η : ℝ × ℝ → ℝ) (K₀ : ℝ × ℝ → ℝ → ℝ),
      (∀ p : ℝ × ℝ, 0 < p.1 → p.1 < p.2 → p.2 ≤ 1 → 0 < η p) ∧
      (∀ T : Set (ℝ × ℝ), IsCompact T →
        (∀ p ∈ T, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) →
        ∃ d : ℝ, 0 < d ∧ ∀ p ∈ T, d ≤ η p) ∧
      ∀ σ s : ℝ, 0 < σ → σ < s → s ≤ 1 →
      (∀ C, 1 ≤ K₀ (σ,s) C) ∧
      ∀ (μ ν : Measure PlanePoint) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        (C K ε : ℝ), 0 < C → 0 ≤ K → 0 < ε → ε < 1 / 10 →
        μ.support ⊆ closedBall 0 1 → ν.support ⊆ closedBall 0 1 →
        (∀ z r, 0 < r → μ (ball z r) ≤ ENNReal.ofReal (C * r ^ s)) →
        (∀ z r, 0 < r → ν (ball z r) ≤ ENNReal.ofReal (C * r ^ s)) →
        (∀ x ∈ μ.support, ∀ y ∈ ν.support, 1 / C ≤ dist x y) →
        OSWHasThinTubes μ ν σ K (1 - ε) → OSWHasThinTubes ν μ σ K (1 - ε) →
        let K' := max (K ^ (1 / η (σ,s)))
          (max (2 ^ ((2 - Real.log (η (σ,s) * ε)) / η (σ,s))) (K₀ (σ,s) C))
        OSWHasThinTubes μ ν (σ + η (σ,s)) K' (1 - 5 * ε) ∧
          OSWHasThinTubes ν μ (σ + η (σ,s)) K' (1 - 5 * ε) := by
  classical
  choose U g hU hpU hg hgval using local_gain
  let S (p : gainDomain) : Set ℝ := {z | ValidGain p.val.1 p.val.2 z}
  have hmem (p : gainDomain) : g p ∈ S p := hgval p p.val ⟨hpU p, p.property⟩
  have hbdd (p : gainDomain) : BddAbove (S p) := ⟨1, fun _ hx => hx.2.1⟩
  have hsup (p : gainDomain) : 0 < sSup (S p) := (hg p).trans_le (le_csSup (hbdd p) (hmem p))
  have he (p : gainDomain) : ∃ z ∈ S p, sSup (S p) / 2 < z := by
    by_contra! hn
    have hh := csSup_le ⟨g p, hmem p⟩ hn
    linarith [hsup p]
  choose f hf hhalf using he
  have hvalid (p : gainDomain) : ValidGain p.val.1 p.val.2 (f p) := hf p
  choose K₀ hK₀ hmain using fun p : gainDomain => (hvalid p).2.2
  let η (p : ℝ × ℝ) := if h : p ∈ gainDomain then f ⟨p,h⟩ else 1
  let L (p : ℝ × ℝ) := if h : p ∈ gainDomain then K₀ ⟨p,h⟩ else fun _ => 1
  refine ⟨η, L, ?_, ?_, ?_⟩
  · intro p h1 h2 h3
    have hp : p ∈ gainDomain := ⟨h1,h2,h3⟩
    simpa [η,hp] using (hvalid ⟨p,hp⟩).1
  · intro T hT hsub
    have hc : T ⊆ ⋃ i : gainDomain, U i := fun p hp =>
      mem_iUnion.2 ⟨⟨p,hsub p hp⟩, hpU ⟨p,hsub p hp⟩⟩
    obtain ⟨u, hu⟩ := hT.elim_finite_subcover U hU hc
    by_cases hne : u.Nonempty
    · let d := u.inf' hne (fun i => g i / 2)
      have hd : 0 < d := by
        dsimp [d]
        rw [Finset.lt_inf'_iff]
        intro i _
        exact half_pos (hg i)
      refine ⟨d, hd, fun p hp => ?_⟩
      have hpd : p ∈ gainDomain := hsub p hp
      obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp (hu hp)
      have hv : g i ∈ S ⟨p,hpd⟩ := hgval i p ⟨hpi,hpd⟩
      have hle : g i ≤ sSup (S ⟨p,hpd⟩) := le_csSup (hbdd _) hv
      have hdi : d ≤ g i / 2 := Finset.inf'_le _ hi
      have hh := hhalf ⟨p,hpd⟩
      rw [show η p = f ⟨p,hpd⟩ by simp [η,hpd]]
      linarith
    · refine ⟨1, one_pos, fun p hp => ?_⟩
      obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (hu hp)
      exact (hne ⟨i,hi⟩).elim
  · intro σ s hσ hσs hs
    have hp : (σ,s) ∈ gainDomain := ⟨hσ,hσs,hs⟩
    simpa [η,L,hp] using And.intro (hK₀ ⟨(σ,s),hp⟩) (hmain ⟨(σ,s),hp⟩)

end Kolmogorov.PointToSet
