/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.StullPackingCompact

/-! # Finite clusters with prescribed nearest-neighbour content

For a finite set `C` and `y ∈ C`,
`jpGap y C` is the distance from `y` to the rest of `C` (`⊤` if there is none) and
`jpSum s C = Σ_{y ∈ C} gap(y, C)ˢ`. Inside a closed set all of whose relative balls have infinite
premeasure, every ball `B(x, θr)` contains a cluster `C` with `jpSum ≥ (1-ε) rˢ` all of whose
subsets of size at least two have `jpSum ≤ rˢ`.
-/

set_option linter.unusedSectionVars false

namespace Kolmogorov.PointToSet

open Set Metric
open scoped ENNReal NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Distance from `y` to the rest of `C`. -/
noncomputable def jpGap (y : V) (C : Finset V) : ℝ≥0∞ := ⨅ z ∈ C, ⨅ (_ : z ≠ y), edist y z

/-- Nearest-neighbour content `Σ gap(y, C)ˢ`. -/
noncomputable def jpSum (s : ℝ) (C : Finset V) : ℝ≥0∞ := ∑ y ∈ C, jpGap y C ^ s

/-- Nearest-neighbour content with gaps capped at `1`. -/
noncomputable def jpCap (s : ℝ) (C : Finset V) : ℝ≥0∞ := ∑ y ∈ C, min (jpGap y C) 1 ^ s

/-- Largest nearest-neighbour content of a subset with at least two points. -/
noncomputable def jpBest (s : ℝ) (C : Finset V) : ℝ≥0∞ :=
  (C.powerset.filter fun U => 2 ≤ U.card).sup (jpSum s)

theorem jpGap_le {y z : V} {C : Finset V} (hz : z ∈ C) (hne : z ≠ y) : jpGap y C ≤ edist y z :=
  (iInf₂_le z hz).trans (iInf_le _ hne)

theorem le_jpGap {a : ℝ≥0∞} {y : V} {C : Finset V} (h : ∀ z ∈ C, z ≠ y → a ≤ edist y z) :
    a ≤ jpGap y C :=
  le_iInf₂ fun z hz => le_iInf fun hne => h z hz hne

theorem jpGap_anti {y : V} {C C' : Finset V} (h : C ⊆ C') : jpGap y C' ≤ jpGap y C :=
  le_jpGap fun _ hz hne => jpGap_le (h hz) hne

theorem jpGap_singleton (y : V) : jpGap y {y} = ⊤ :=
  top_le_iff.1 (le_jpGap fun _ hz hne => absurd (Finset.mem_singleton.1 hz) hne)

theorem jpGap_le_of_two_le {y : V} {C : Finset V} (_hy : y ∈ C) (hC : 2 ≤ C.card) {D : ℝ≥0∞}
    (hD : ∀ z ∈ C, edist y z ≤ D) : jpGap y C ≤ D := by
  obtain ⟨z, hz, hne⟩ := Finset.exists_mem_ne (by omega : 1 < C.card) y
  exact (jpGap_le hz hne).trans (hD z hz)

theorem jpSum_le_of_diam {s : ℝ} (hs : 0 < s) {C : Finset V} (hC : 2 ≤ C.card) {D : ℝ≥0∞}
    (hD : ∀ y ∈ C, ∀ z ∈ C, edist y z ≤ D) : jpSum s C ≤ C.card * D ^ s := by
  unfold jpSum
  calc ∑ y ∈ C, jpGap y C ^ s ≤ ∑ _y ∈ C, D ^ s :=
        Finset.sum_le_sum fun y hy => ENNReal.rpow_le_rpow (jpGap_le_of_two_le hy hC (hD y hy)) hs.le
    _ = C.card * D ^ s := by rw [Finset.sum_const, nsmul_eq_mul]

theorem le_jpBest {s : ℝ} {C U : Finset V} (hU : U ⊆ C) (h2 : 2 ≤ U.card) :
    jpSum s U ≤ jpBest s C :=
  Finset.le_sup (f := jpSum s) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hU, h2⟩)

theorem jpBest_le_of_card_le {s : ℝ} (hs : 0 < s) {C : Finset V} (hC : C.card ≤ 2) {D : ℝ≥0∞}
    (hD : ∀ y ∈ C, ∀ z ∈ C, edist y z ≤ D) : jpBest s C ≤ 2 * D ^ s := by
  refine Finset.sup_le fun U hU => ?_
  obtain ⟨hUC, h2⟩ := Finset.mem_filter.1 hU
  have hUC := Finset.mem_powerset.1 hUC
  refine (jpSum_le_of_diam hs h2 fun y hy z hz => hD y (hUC hy) z (hUC hz)).trans ?_
  gcongr
  exact_mod_cast (Finset.card_le_card hUC).trans hC

/-- Removing a point lowers `jpBest` by at most `2Dˢ`. -/
theorem jpBest_le_erase {s : ℝ} (hs : 0 < s) [DecidableEq V] {C : Finset V} {D : ℝ≥0∞}
    (hD : ∀ y ∈ C, ∀ z ∈ C, edist y z ≤ D) (q : V) :
    jpBest s C ≤ jpBest s (C.erase q) + 2 * D ^ s := by
  by_cases hne : (C.powerset.filter fun U => 2 ≤ U.card).Nonempty
  · obtain ⟨U, hU, hUeq⟩ := Finset.exists_mem_eq_sup _ hne (jpSum s)
    rw [jpBest, hUeq]
    obtain ⟨hUC, h2⟩ := Finset.mem_filter.1 hU
    have hUC := Finset.mem_powerset.1 hUC
    have hDU : ∀ y ∈ U, ∀ z ∈ U, edist y z ≤ D := fun y hy z hz => hD y (hUC hy) z (hUC hz)
    by_cases hq : q ∈ U
    · by_cases h3 : 3 ≤ U.card
      · have hcard : 2 ≤ (U.erase q).card := by
          rw [Finset.card_erase_of_mem hq]; omega
        have hsub : U.erase q ⊆ C.erase q := Finset.erase_subset_erase q hUC
        have hsplit : jpSum s U = jpGap q U ^ s + ∑ y ∈ U.erase q, jpGap y U ^ s := by
          rw [jpSum]; exact (Finset.add_sum_erase _ _ hq).symm
        rw [hsplit]
        have h1 : jpGap q U ^ s ≤ D ^ s :=
          ENNReal.rpow_le_rpow (jpGap_le_of_two_le hq h2 (hDU q hq)) hs.le
        have h2' : ∑ y ∈ U.erase q, jpGap y U ^ s ≤ jpSum s (U.erase q) :=
          Finset.sum_le_sum fun y _ =>
            ENNReal.rpow_le_rpow (jpGap_anti (Finset.erase_subset q U)) hs.le
        calc jpGap q U ^ s + ∑ y ∈ U.erase q, jpGap y U ^ s ≤ D ^ s + jpBest s (C.erase q) :=
              add_le_add h1 (h2'.trans (le_jpBest hsub hcard))
          _ ≤ jpBest s (C.erase q) + 2 * D ^ s := by
              rw [add_comm]; gcongr; exact le_mul_of_one_le_left zero_le (by norm_num)
      · have hc : U.card ≤ 2 := by omega
        refine le_trans ?_ le_add_self
        refine (jpSum_le_of_diam hs h2 hDU).trans ?_
        gcongr; exact_mod_cast hc
    · have hsub : U ⊆ C.erase q := fun y hy => Finset.mem_erase.2 ⟨fun h => hq (h ▸ hy), hUC hy⟩
      exact le_trans (le_jpBest hsub h2) le_self_add
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [jpBest, hne, Finset.sup_empty]
    exact zero_le

/-- Descent to a subset whose `jpBest` lies in `[a, a + 2Dˢ]`. -/
theorem exists_jpBest_window {s : ℝ} (hs : 0 < s) [DecidableEq V] {D a : ℝ≥0∞} :
    ∀ C : Finset V, (∀ y ∈ C, ∀ z ∈ C, edist y z ≤ D) → a ≤ jpBest s C →
      ∃ W ⊆ C, a ≤ jpBest s W ∧ jpBest s W ≤ a + 2 * D ^ s := by
  intro C
  induction C using Finset.strongInduction with
  | H C ih =>
    intro hD ha
    by_cases hle : jpBest s C ≤ a + 2 * D ^ s
    · exact ⟨C, subset_rfl, ha, hle⟩
    · push Not at hle
      have hcard : 2 < C.card := by
        by_contra hc
        exact absurd ((jpBest_le_of_card_le hs (by omega) hD).trans le_add_self) (not_le.2 hle)
      obtain ⟨q, hq⟩ : C.Nonempty := Finset.card_pos.1 (by omega)
      have hrem := jpBest_le_erase hs hD q
      have hD' : ∀ y ∈ C.erase q, ∀ z ∈ C.erase q, edist y z ≤ D := fun y hy z hz =>
        hD y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz)
      have ha' : a ≤ jpBest s (C.erase q) := by
        by_contra h
        push Not at h
        exact absurd (hrem.trans (add_le_add h.le le_rfl)) (not_le.2 hle)
      obtain ⟨W, hW, h1, h2⟩ := ih (C.erase q) (Finset.erase_ssubset hq) hD' ha'
      exact ⟨W, hW.trans (Finset.erase_subset q C), h1, h2⟩

/-- **Step 3.** A cluster with prescribed nearest-neighbour content. -/
theorem exists_jpCluster {s : ℝ} (hs : 0 < s) {A : Set V}
    (hA : ∀ x ∈ A, ∀ ρ > 0, ppre s (A ∩ ball x ρ) = ⊤) {x : V} (hx : x ∈ A)
    {r θ ε : ℝ} (hr : 0 < r) (hθ : 0 < θ) (hε1 : ε < 1) (hθε : 2 * (2 * θ) ^ s ≤ ε) :
    ∃ C : Finset V, (C : Set V) ⊆ A ∩ ball x (θ * r) ∧ 2 ≤ C.card ∧
      ENNReal.ofReal (1 - ε) * ENNReal.ofReal r ^ s ≤ jpSum s C ∧
      ∀ U ⊆ C, 2 ≤ U.card → jpSum s U ≤ ENNReal.ofReal r ^ s := by
  classical
  set w := ENNReal.ofReal r ^ s with hw
  have hwpos : 0 < w := ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hr) ENNReal.ofReal_ne_top
  have hwtop : w ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top
  have h2s : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 ^ s :=
    ENNReal.one_le_rpow (by simp) hs
  have h2stop : ENNReal.ofReal 2 ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top
  have h2s0 : ENNReal.ofReal 2 ^ s ≠ 0 := (lt_of_lt_of_le one_pos h2s).ne'
  -- a packing with large weight
  have hpc : pc s (A ∩ ball x (θ * r)) r = ⊤ :=
    top_le_iff.1 ((hA x hx (θ * r) (by positivity)).symm.le.trans (ppre_le_pc hr))
  obtain ⟨F, hF, hFsum⟩ : ∃ F : Finset (V × ℝ), PairPack (A ∩ ball x (θ * r)) r F ∧
      ENNReal.ofReal 2 ^ s * w < ∑ p ∈ F, pw s p := by
    have : ENNReal.ofReal 2 ^ s * w < pc s (A ∩ ball x (θ * r)) r := by
      rw [hpc]; exact ENNReal.mul_lt_top h2stop.lt_top hwtop.lt_top
    unfold pc at this
    simpa only [lt_iSup_iff, exists_prop] using this
  set Q := F.image Prod.fst with hQ
  have hinj := hF.fst_injOn
  have hpw : ∀ p ∈ F, pw s p = ENNReal.ofReal 2 ^ s * ENNReal.ofReal p.2 ^ s := by
    intro p _
    simp only [pw]
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ hs.le]
  have hgap : ∀ p ∈ F, ENNReal.ofReal p.2 ≤ jpGap p.1 Q := by
    intro p hp
    refine le_jpGap fun z hz hne => ?_
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
    have hpq : p ≠ q := fun h => hne (h ▸ rfl)
    have hd : Disjoint (closedBall p.1 p.2) (closedBall q.1 q.2) := hF.2 hp hq hpq
    rw [disjoint_closedBall_closedBall_iff (hF.1 p hp).2.1.le (hF.1 q hq).2.1.le] at hd
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (by linarith [(hF.1 q hq).2.1])
  have hsumQ : w < jpSum s Q := by
    have h1 : ∑ p ∈ F, pw s p ≤ ENNReal.ofReal 2 ^ s * jpSum s Q := by
      rw [jpSum, hQ, Finset.sum_image (fun p hp q hq h => hinj hp hq h), Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp => by
        rw [hpw p hp]; gcongr; exact hgap p hp
    exact (ENNReal.mul_lt_mul_iff_right h2s0 h2stop).1 (hFsum.trans_le h1)
  have hQcard : 2 ≤ Q.card := by
    by_contra hc
    push Not at hc
    have hFc : F.card ≤ 1 := by
      rw [hQ, Finset.card_image_of_injOn hinj] at hc; omega
    have hle : ∑ p ∈ F, pw s p ≤ w := by
      calc ∑ p ∈ F, pw s p ≤ ∑ _p ∈ F, w := Finset.sum_le_sum fun p hp => by
            simp only [pw, hw]
            exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hF.1 p hp).2.2) hs.le
        _ = F.card * w := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * w := by gcongr; exact_mod_cast hFc
        _ = w := one_mul w
    exact absurd (hFsum.trans_le hle) (not_lt.2 (le_mul_of_one_le_left zero_le h2s))
  have hQsub : (Q : Set V) ⊆ A ∩ ball x (θ * r) := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact (hF.1 p hp).1
  -- diameter bound
  set D := ENNReal.ofReal (2 * θ * r) with hD
  have hdiam : ∀ y ∈ Q, ∀ z ∈ Q, edist y z ≤ D := by
    intro y hy z hz
    have hy' := (hQsub hy).2
    have hz' := (hQsub hz).2
    rw [mem_ball] at hy' hz'
    rw [edist_dist, hD]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [dist_triangle_right y z x]
  -- window
  set a := ENNReal.ofReal (1 - ε) * w with ha
  have hεpos : 0 < ε := lt_of_lt_of_le (by positivity) hθε
  have haw : a ≤ w := by
    rw [ha]; exact mul_le_of_le_one_left zero_le (by simp [ENNReal.ofReal_le_one]; linarith)
  have haQ : a ≤ jpBest s Q := haw.trans (hsumQ.le.trans (le_jpBest subset_rfl hQcard))
  obtain ⟨W, hWQ, hWa, hWb⟩ := exists_jpBest_window hs Q hdiam haQ
  have hapos : 0 < a := ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by linarith)).ne' hwpos.ne'
  have hWne : (W.powerset.filter fun U => 2 ≤ U.card).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [jpBest, h, Finset.sup_empty] at hWa
    exact absurd hapos (not_lt.2 hWa)
  obtain ⟨C, hC, hCeq⟩ := Finset.exists_mem_eq_sup _ hWne (jpSum s)
  obtain ⟨hCW, hC2⟩ := Finset.mem_filter.1 hC
  have hCW := Finset.mem_powerset.1 hCW
  have hβ : a + 2 * D ^ s ≤ w := by
    have hDs : D ^ s = ENNReal.ofReal ((2 * θ) ^ s) * w := by
      rw [hD, hw, show 2 * θ * r = (2 * θ) * r by ring, ENNReal.ofReal_mul (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ hs.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le]
    rw [ha, hDs, ← mul_assoc, ← add_mul]
    refine mul_le_of_le_one_left zero_le ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by linarith) (by positivity), ENNReal.ofReal_le_one]
    linarith
  refine ⟨C, (Finset.coe_subset.2 (hCW.trans hWQ)).trans hQsub, hC2, ?_, fun U hU hU2 => ?_⟩
  · have : jpBest s W = jpSum s C := hCeq
    rw [← this]; exact hWa
  · have := le_jpBest (s := s) (hU.trans hCW) hU2
    exact this.trans (hWb.trans hβ)

end Kolmogorov.PointToSet
