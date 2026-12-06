/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.StullDiamPackingMeasure

/-! # Packing premeasure equals packing measure on compact sets of finite premeasure

A Feng–Hua–Wen type result: if `P₀(K) < ∞` and `S ⊆ K`, then `P₀(K ∩ U_e(S)) ≤ P₀(S) + η` for some `e > 0`;
consequently `𝓟ˢ(K) = 𝓟ˢ₀(K)` for compact `K` with `𝓟ˢ₀(K) < ∞`.
-/

set_option linter.unusedSectionVars false

namespace Kolmogorov.PointToSet

open Set Metric MeasureTheory
open scoped ENNReal NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem pw_smul_radius {s : ℝ} (hs : 0 ≤ s) {c : ℝ} (hc : 0 ≤ c) (x y : V) (r : ℝ) :
    pw s (y, c * r) = ENNReal.ofReal c ^ s * pw s (x, r) := by
  simp only [pw]
  rw [show 2 * (c * r) = c * (2 * r) by ring, ENNReal.ofReal_mul hc,
    ENNReal.mul_rpow_of_nonneg _ _ hs]

theorem ppre_empty (s : ℝ) : ppre s (∅ : Set V) = 0 := by
  refine le_antisymm ((ppre_le_pc one_pos).trans (iSup₂_le fun F hF => ?_)) zero_le
  have : F = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => (hF.1 p hp).1
  simp [this]

/-- One chunk of weight `≥ (λ/2)ˢη`, inside `U_d(S)` and away from `S`. -/
theorem exists_chunk {s : ℝ} (hs : 0 < s) {K S : Set V} {a η : ℝ≥0∞}
    (ha : a ≠ ⊤) (hηtop : η ≠ ⊤)
    {δS : ℝ} (hδS : 0 < δS) (hcS : pc s S δS ≤ a + η)
    {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    (hq : a + η ≤ ENNReal.ofReal (1 - lam) ^ s * (a + 2 * η))
    (H : ∀ e > 0, a + 4 * η < ppre s (K ∩ thickening e S))
    {d : ℝ} (hd : 0 < d) :
    ∃ F : Finset (V × ℝ), PairPack K δS F ∧
      ENNReal.ofReal (lam / 2) ^ s * η ≤ ∑ p ∈ F, pw s p ∧
      (∀ p ∈ F, closedBall p.1 p.2 ⊆ thickening d S) ∧
      ∃ e > 0, ∀ p ∈ F, Disjoint (closedBall p.1 p.2) (thickening e S) := by
  classical
  have hSne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have := H 1 one_pos
    simp only [h, thickening_empty, inter_empty, ppre_empty] at this
    exact not_lt_zero this
  set δ'' := min δS (d / 2) with hδ''
  have hδ''pos : 0 < δ'' := lt_min hδS (by positivity)
  have hlt : a + 3 * η < pc s (K ∩ thickening (d / 2) S) δ'' := by
    refine lt_of_le_of_lt ?_ ((H (d / 2) (by positivity)).trans_le (ppre_le_pc hδ''pos))
    gcongr; norm_num
  obtain ⟨F0, hF0, hsum0⟩ : ∃ F0 : Finset (V × ℝ), PairPack (K ∩ thickening (d / 2) S) δ'' F0 ∧
      a + 3 * η < ∑ p ∈ F0, pw s p := by
    unfold pc at hlt
    simpa only [lt_iSup_iff, exists_prop] using hlt
  set near := F0.filter fun p => infDist p.1 S < lam * p.2 with hnear
  set far := F0.filter fun p => ¬ infDist p.1 S < lam * p.2 with hfar
  have hsplit : ∑ p ∈ F0, pw s p = ∑ p ∈ near, pw s p + ∑ p ∈ far, pw s p :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- shrink the near balls onto `S`
  have hex : ∀ p ∈ near, ∃ x' ∈ S, dist p.1 x' < lam * p.2 := fun p hp =>
    (infDist_lt_iff hSne).1 (Finset.mem_filter.1 hp).2
  choose! c hcS' hcd using hex
  set g : V × ℝ → V × ℝ := fun p => (c p, (1 - lam) * p.2) with hg
  have hgsub : ∀ p ∈ near, closedBall (g p).1 (g p).2 ⊆ closedBall p.1 p.2 := by
    intro p hp z hz
    rw [mem_closedBall] at hz ⊢
    have := hcd p hp
    rw [dist_comm] at this
    calc dist z p.1 ≤ dist z (c p) + dist (c p) p.1 := dist_triangle _ _ _
      _ ≤ (1 - lam) * p.2 + lam * p.2 := by
          simp only [hg] at hz; exact add_le_add hz this.le
      _ = p.2 := by ring
  have hF0pos : ∀ p ∈ F0, 0 < p.2 := fun p hp => (hF0.1 p hp).2.1
  have hgpos : ∀ p ∈ near, 0 < (g p).2 := fun p hp =>
    mul_pos (by linarith) (hF0pos p (Finset.mem_filter.1 hp).1)
  have hgdisj : ∀ p ∈ near, ∀ q ∈ near, p ≠ q →
      Disjoint (closedBall (g p).1 (g p).2) (closedBall (g q).1 (g q).2) := by
    intro p hp q hq hne
    exact (hF0.2 (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hq).1 hne).mono
      (hgsub p hp) (hgsub q hq)
  have hginj : Set.InjOn g (near : Set (V × ℝ)) := by
    intro p hp q hq h
    by_contra hne
    have := hgdisj p hp q hq hne
    rw [h] at this
    exact Set.disjoint_left.1 this (mem_closedBall_self (hgpos q hq).le)
      (mem_closedBall_self (hgpos q hq).le)
  have hnear_pack : PairPack S δS (near.image g) := by
    refine ⟨fun p hp => ?_, fun p hp q hq hne => ?_⟩
    · obtain ⟨p, hp', rfl⟩ := Finset.mem_image.1 hp
      refine ⟨hcS' p hp', hgpos p hp', ?_⟩
      have h1 := (hF0.1 p (Finset.mem_filter.1 hp').1).2.2
      have h2 := hF0pos p (Finset.mem_filter.1 hp').1
      have : 2 * ((1 - lam) * p.2) ≤ 2 * p.2 := by nlinarith
      exact this.trans (h1.trans (min_le_left _ _))
    · obtain ⟨p, hp', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
      obtain ⟨q, hq', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
      exact hgdisj p hp' q hq' (fun h => hne (by rw [h]))
  have hnear_le : ENNReal.ofReal (1 - lam) ^ s * ∑ p ∈ near, pw s p ≤ a + η := by
    refine le_trans ?_ ((le_pc hnear_pack).trans hcS)
    rw [Finset.sum_image (fun p hp q hq h => hginj hp hq h), Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun p _ => ?_)
    simp only [hg]
    rw [pw_smul_radius hs.le (by linarith) p.1 (c p) p.2]
  have hcpos : ENNReal.ofReal (1 - lam) ^ s ≠ 0 := by
    apply ne_of_gt
    exact ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (by linarith)) ENNReal.ofReal_ne_top
  have hctop : ENNReal.ofReal (1 - lam) ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top
  have hnear_le' : ∑ p ∈ near, pw s p ≤ a + 2 * η :=
    (ENNReal.mul_le_mul_iff_right hcpos hctop).1 (hnear_le.trans hq)
  have hfar_gt : η < ∑ p ∈ far, pw s p := by
    have h3 : a + 3 * η = (a + 2 * η) + η := by ring
    have hfin : a + 2 * η ≠ ⊤ := by
      exact ENNReal.add_ne_top.2 ⟨ha, ENNReal.mul_ne_top (by norm_num) hηtop⟩
    have : (a + 2 * η) + η < (a + 2 * η) + ∑ p ∈ far, pw s p := by
      calc (a + 2 * η) + η = a + 3 * η := h3.symm
        _ < ∑ p ∈ F0, pw s p := hsum0
        _ = ∑ p ∈ near, pw s p + ∑ p ∈ far, pw s p := hsplit
        _ ≤ (a + 2 * η) + ∑ p ∈ far, pw s p := add_le_add hnear_le' le_rfl
    exact (ENNReal.add_lt_add_iff_left hfin).1 this
  have hfarne : far.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hfar_gt
    exact not_lt_zero hfar_gt
  -- shrink the far balls around their centres
  set h : V × ℝ → V × ℝ := fun p => (p.1, lam / 2 * p.2) with hh
  have hhsub : ∀ p ∈ far, closedBall (h p).1 (h p).2 ⊆ closedBall p.1 p.2 := by
    intro p hp
    apply closedBall_subset_closedBall
    have := hF0pos p (Finset.mem_filter.1 hp).1
    simp only [hh]; nlinarith
  have hhpos : ∀ p ∈ far, 0 < (h p).2 := fun p hp =>
    mul_pos (by positivity) (hF0pos p (Finset.mem_filter.1 hp).1)
  have hhdisj : ∀ p ∈ far, ∀ q ∈ far, p ≠ q →
      Disjoint (closedBall (h p).1 (h p).2) (closedBall (h q).1 (h q).2) := by
    intro p hp q hq hne
    exact (hF0.2 (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hq).1 hne).mono
      (hhsub p hp) (hhsub q hq)
  have hhinj : Set.InjOn h (far : Set (V × ℝ)) := by
    intro p hp q hq hpq
    by_contra hne
    have := hhdisj p hp q hq hne
    rw [hpq] at this
    exact Set.disjoint_left.1 this (mem_closedBall_self (hhpos q hq).le)
      (mem_closedBall_self (hhpos q hq).le)
  refine ⟨far.image h, ⟨fun p hp => ?_, fun p hp q hq hne => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨p, hp', rfl⟩ := Finset.mem_image.1 hp
    have hmem := Finset.mem_filter.1 hp'
    refine ⟨(hF0.1 p hmem.1).1.1, hhpos p hp', ?_⟩
    have h1 := (hF0.1 p hmem.1).2.2
    have h2 := hF0pos p hmem.1
    have : 2 * (lam / 2 * p.2) ≤ 2 * p.2 := by nlinarith
    exact this.trans (h1.trans (min_le_left _ _))
  · obtain ⟨p, hp', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
    obtain ⟨q, hq', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
    exact hhdisj p hp' q hq' (fun h => hne (by rw [h]))
  · rw [Finset.sum_image (fun p hp q hq hpq => hhinj hp hq hpq)]
    have hsumh : ∑ p ∈ far, pw s (h p) = ENNReal.ofReal (lam / 2) ^ s * ∑ p ∈ far, pw s p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [hh]
      rw [pw_smul_radius hs.le (by positivity) p.1 p.1 p.2]
    rw [hsumh]
    gcongr
  · intro p hp z hz
    obtain ⟨p, hp', rfl⟩ := Finset.mem_image.1 hp
    have hmem := Finset.mem_filter.1 hp'
    have hc := (hF0.1 p hmem.1).1.2
    rw [mem_thickening_iff_infDist_lt hSne] at hc ⊢
    have h1 := (hF0.1 p hmem.1).2.2
    have h2 := hF0pos p hmem.1
    have hz' : dist z p.1 ≤ lam / 2 * p.2 := by simpa [hh] using hz
    have hδd : δ'' ≤ d / 2 := min_le_right _ _
    calc infDist z S ≤ infDist p.1 S + dist z p.1 := infDist_le_infDist_add_dist
      _ < d / 2 + lam / 2 * p.2 := by linarith
      _ ≤ d := by nlinarith
  · obtain ⟨p0, hp0, hmin⟩ := Finset.exists_min_image far (fun p => lam / 2 * p.2) hfarne
    refine ⟨lam / 2 * p0.2, hhpos p0 hp0, fun q hq => ?_⟩
    obtain ⟨p, hp', rfl⟩ := Finset.mem_image.1 hq
    rw [Set.disjoint_left]
    intro z hz hzt
    rw [mem_thickening_iff_infDist_lt hSne] at hzt
    have hfarp : ¬ infDist p.1 S < lam * p.2 := (Finset.mem_filter.1 hp').2
    have hz' : dist z p.1 ≤ lam / 2 * p.2 := by simpa [hh] using hz
    have := hmin p hp'
    have := infDist_le_infDist_add_dist (x := p.1) (y := z) (s := S)
    rw [dist_comm] at this
    linarith

/-- Iterating chunks: `k` disjoint chunks inside `U_d(S)`. -/
theorem exists_chunks {s : ℝ} (hs : 0 < s) {K S : Set V} {a η : ℝ≥0∞}
    (ha : a ≠ ⊤) (hηtop : η ≠ ⊤)
    {δS : ℝ} (hδS : 0 < δS) (hcS : pc s S δS ≤ a + η)
    {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    (hq : a + η ≤ ENNReal.ofReal (1 - lam) ^ s * (a + 2 * η))
    (H : ∀ e > 0, a + 4 * η < ppre s (K ∩ thickening e S)) (k : ℕ) :
    ∀ d > 0, ∃ F : Finset (V × ℝ), PairPack K δS F ∧
      k * (ENNReal.ofReal (lam / 2) ^ s * η) ≤ ∑ p ∈ F, pw s p ∧
      (∀ p ∈ F, closedBall p.1 p.2 ⊆ thickening d S) ∧
      ∃ e > 0, ∀ p ∈ F, Disjoint (closedBall p.1 p.2) (thickening e S) := by
  classical
  induction k with
  | zero =>
      intro d hd
      refine ⟨∅, ⟨by simp, by simp⟩, by simp, by simp, 1, one_pos, by simp⟩
  | succ k ih =>
      intro d hd
      obtain ⟨A, hA, hAw, hAin, eA, heA, hAout⟩ :=
        exists_chunk hs ha hηtop hδS hcS hl0 hl1 hq H hd
      obtain ⟨F, hF, hFw, hFin, eF, heF, hFout⟩ := ih (min eA d) (lt_min heA hd)
      have hAF : Disjoint A F := by
        rw [Finset.disjoint_left]
        intro p hpA hpF
        have h1 := hAout p hpA
        have h2 := hFin p hpF
        have hp0 := (hA.1 p hpA).2.1
        exact Set.disjoint_left.1 h1 (mem_closedBall_self hp0.le)
          (thickening_mono (min_le_left _ _) S (h2 (mem_closedBall_self hp0.le)))
      refine ⟨A ∪ F, ⟨fun p hp => ?_, fun p hp q hq hne => ?_⟩, ?_, fun p hp => ?_,
        min eA eF, lt_min heA heF, fun p hp => ?_⟩
      · rcases Finset.mem_union.1 hp with hp | hp
        · exact hA.1 p hp
        · exact hF.1 p hp
      · have cross : ∀ p ∈ A, ∀ q ∈ F, Disjoint (closedBall p.1 p.2) (closedBall q.1 q.2) :=
          fun p hp q hq => (hAout p hp).mono_right
            ((hFin q hq).trans (thickening_mono (min_le_left _ _) S))
        rcases Finset.mem_union.1 (Finset.mem_coe.1 hp) with hp | hp <;>
          rcases Finset.mem_union.1 (Finset.mem_coe.1 hq) with hq | hq
        · exact hA.2 hp hq hne
        · exact cross p hp q hq
        · exact (cross q hq p hp).symm
        · exact hF.2 hp hq hne
      · rw [Finset.sum_union hAF, Nat.cast_succ, add_mul, one_mul, add_comm]
        exact add_le_add hAw hFw
      · rcases Finset.mem_union.1 hp with hp | hp
        · exact hAin p hp
        · exact (hFin p hp).trans (thickening_mono (min_le_right _ _) S)
      · rcases Finset.mem_union.1 hp with hp | hp
        · exact (hAout p hp).mono_right (thickening_mono (min_le_left _ _) S)
        · exact (hFout p hp).mono_right (thickening_mono (min_le_right _ _) S)

/-- **Step 1.** Continuity from above of the premeasure inside a set of finite premeasure. -/
theorem exists_ppre_thickening_le {s : ℝ} (hs : 0 < s) {K S : Set V} (hK : ppre s K ≠ ⊤)
    (hSK : S ⊆ K) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ e > 0, ppre s (K ∩ thickening e S) ≤ ppre s S + η := by
  classical
  by_contra hcon
  push Not at hcon
  set a := ppre s S with ha_def
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top hK (ppre_mono hSK)
  set η' : ℝ≥0∞ := min η 1 / 4 with hη'
  have hη'pos : 0 < η' := by
    simp only [hη']
    exact ENNReal.div_pos (lt_min hη one_pos).ne' (by norm_num)
  have hη'top : η' ≠ ⊤ := by
    simp only [hη']
    exact ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
      (by norm_num)
  have h4 : 4 * η' ≤ η := by
    simp only [hη']
    rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    exact min_le_left _ _
  have H : ∀ e > 0, a + 4 * η' < ppre s (K ∩ thickening e S) := fun e he =>
    lt_of_le_of_lt (add_le_add le_rfl h4) (hcon e he)
  -- the scale for `S`
  obtain ⟨δ0, hδ0, hδ0lt⟩ := exists_pc_lt (ENNReal.lt_add_right ha hη'pos.ne' :
    ppre s S < a + η')
  -- the shrinking factor
  set q : ℝ≥0∞ := (a + η') / (a + 2 * η') with hqdef
  have hden0 : a + 2 * η' ≠ 0 := by
    apply ne_of_gt; exact lt_of_lt_of_le (by simpa using hη'pos) le_add_self
  have hdentop : a + 2 * η' ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ha, ENNReal.mul_ne_top (by norm_num) hη'top⟩
  have hqpos : 0 < q.toReal := by
    apply ENNReal.toReal_pos
    · exact (ENNReal.div_pos (ne_of_gt (lt_of_lt_of_le hη'pos le_add_self)) hdentop).ne'
    · exact ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨ha, hη'top⟩) hden0
  have hqlt : q.toReal < 1 := by
    have : q < 1 := by
      rw [hqdef, ENNReal.div_lt_iff (Or.inl hden0) (Or.inl hdentop), one_mul]
      exact ENNReal.add_lt_add_left ha (by
        have h2 : (2 : ℝ≥0∞) * η' = η' + η' := two_mul η'
        rw [h2]; exact ENNReal.lt_add_right hη'top hη'pos.ne')
    have h' : q ≠ ⊤ := ne_top_of_lt this
    have := (ENNReal.toReal_lt_toReal h' ENNReal.one_ne_top).2 this
    simpa using this
  set lam : ℝ := 1 - q.toReal ^ (1 / s) with hlam
  have hroot_lt : q.toReal ^ (1 / s) < 1 := Real.rpow_lt_one hqpos.le hqlt (by positivity)
  have hroot_pos : 0 < q.toReal ^ (1 / s) := Real.rpow_pos_of_pos hqpos _
  have hl0 : 0 < lam := by linarith
  have hl1 : lam < 1 := by linarith
  have hqeq : ENNReal.ofReal (1 - lam) ^ s = q := by
    rw [show 1 - lam = q.toReal ^ (1 / s) by ring, ENNReal.ofReal_rpow_of_nonneg hroot_pos.le hs.le,
      ← Real.rpow_mul hqpos.le, one_div_mul_cancel hs.ne', Real.rpow_one, ENNReal.ofReal_toReal]
    exact ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨ha, hη'top⟩) hden0
  have hq : a + η' ≤ ENNReal.ofReal (1 - lam) ^ s * (a + 2 * η') := by
    rw [hqeq, hqdef, ENNReal.div_mul_cancel hden0 hdentop]
  -- every positive scale has infinite content
  have htop : ∀ δ > 0, pc s K δ = ⊤ := by
    intro δ hδ
    set δS := min δ0 δ
    have hδS : 0 < δS := lt_min hδ0 hδ
    have hcS : pc s S δS ≤ a + η' := (pc_mono le_rfl (min_le_left _ _)).trans hδ0lt.le
    by_contra hne
    have hw : ENNReal.ofReal (lam / 2) ^ s * η' ≠ 0 :=
      (ENNReal.mul_pos (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (by positivity))
        ENNReal.ofReal_ne_top).ne' hη'pos.ne').ne'
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt hw hne
    obtain ⟨F, hF, hFw, -⟩ := exists_chunks hs ha hη'top hδS hcS hl0 hl1 hq H k 1 one_pos
    exact absurd (hk.trans_le (hFw.trans ((le_pc hF).trans (pc_mono le_rfl (min_le_right _ _)))))
      (lt_irrefl _)
  apply hK
  unfold ppre
  simp only [iInf_eq_top]
  exact fun δ hδ => htop δ hδ

/-- **Step 2.** For compact `K` with finite premeasure, every countable cover has total
premeasure at least `P₀(K)`. -/
theorem ppre_le_tsum_of_isCompact {s : ℝ} (hs : 0 < s) {K : Set V} (hK : IsCompact K)
    (hfin : ppre s K ≠ ⊤) (U : ℕ → Set V) (hU : K ⊆ ⋃ n, U n) :
    ppre s K ≤ ∑' n, ppre s (U n) := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨ε', hε'pos, hε'sum⟩ :=
    ENNReal.exists_pos_sum_of_countable' (ENNReal.coe_ne_zero.2 hε.ne') ℕ
  have hthick : ∀ n, ∃ e > 0, ppre s (K ∩ thickening e (K ∩ U n)) ≤ ppre s (K ∩ U n) + ε' n :=
    fun n => exists_ppre_thickening_le hs hfin inter_subset_left (hε'pos n)
  choose e he hle using hthick
  have hcover : K ⊆ ⋃ n, thickening (e n) (K ∩ U n) := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hU hx)
    exact mem_iUnion.2 ⟨n, self_subset_thickening (he n) _ ⟨hx, hn⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun n => thickening (e n) (K ∩ U n))
    (fun n => isOpen_thickening) hcover
  have hKsub : K ⊆ ⋃ n ∈ t, K ∩ thickening (e n) (K ∩ U n) := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion₂.2 ⟨n, hn.1, hx, hn.2⟩
  calc ppre s K ≤ ppre s (⋃ n ∈ t, K ∩ thickening (e n) (K ∩ U n)) := ppre_mono hKsub
    _ ≤ ∑ n ∈ t, ppre s (K ∩ thickening (e n) (K ∩ U n)) := ppre_biUnion_le s t _
    _ ≤ ∑ n ∈ t, (ppre s (U n) + ε' n) :=
        Finset.sum_le_sum fun n _ => (hle n).trans (add_le_add (ppre_mono inter_subset_right) le_rfl)
    _ ≤ ∑' n, (ppre s (U n) + ε' n) := ENNReal.sum_le_tsum t
    _ = ∑' n, ppre s (U n) + ∑' n, ε' n := ENNReal.tsum_add
    _ ≤ ∑' n, ppre s (U n) + ε := add_le_add le_rfl hε'sum.le

/-- **Feng–Hua–Wen type equality.** In a nontrivial real normed space, for `s > 0` and compact
`K` with finite premeasure, Stull's packing measure equals the packing premeasure. -/
theorem stullDiamPackingMeasure_eq_premeasure_of_isCompact [Nontrivial V] {s : ℝ} (hs : 0 < s)
    {K : Set V} (hK : IsCompact K) (hfin : stullPackingPremeasure s K ≠ ⊤) :
    stullDiamPackingMeasure s K = stullPackingPremeasure s K := by
  refine le_antisymm (stullDiamPackingMeasure_le_premeasure s K) ?_
  rw [stullPackingPremeasure_eq_ppre hs] at hfin ⊢
  unfold stullDiamPackingMeasure
  refine le_iInf₂ fun U hU => ?_
  simp only [stullPackingPremeasure_eq_ppre hs]
  exact ppre_le_tsum_of_isCompact hs hK hfin U hU

end Kolmogorov.PointToSet
