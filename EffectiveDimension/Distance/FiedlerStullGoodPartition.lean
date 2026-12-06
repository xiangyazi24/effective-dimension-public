/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionShort
import EffectiveDimension.Distance.PinnedGoodPartition

/-!
# Fiedler–Stull (arXiv:2309.11701), Lemma 21

Good partitions with real endpoints of the affine precision profile.
-/

namespace Kolmogorov.PointToSet

open Set
open EffectiveDimension.Distance.ProfilePartitionInteger

noncomputable section

private def Coloured (f : ℝ → ℝ) (a b : ℝ) : Prop := Yellow f a b ∨ Teal f a b

private def goodLeftCandidates (f : ℝ → ℝ) (b : ℝ) : Set ℝ :=
  {a ∈ Icc (max 1 (b / 2)) b | Coloured f a b}

private theorem goodLeftCandidates_compact {f : ℝ → ℝ} (hf : Continuous f) (b : ℝ) :
    IsCompact (goodLeftCandidates f b) := by
  let g : ℝ → ℝ := fun s => f s - s
  have hg : Continuous g := hf.sub continuous_id
  let w (u a : ℝ) := a + u * (b - a)
  have hw (u : ℝ) : Continuous (w u) := by dsimp only [w]; fun_prop
  let Y := ⋂ u ∈ Icc (0 : ℝ) 1, {a | g a ≤ g (w u a)}
  let T := ⋂ u ∈ Icc (0 : ℝ) 1, {a | g b ≤ g (w u a)}
  have hY : IsClosed Y :=
    isClosed_iInter (fun u => isClosed_iInter (fun _ => isClosed_le hg (hg.comp (hw u))))
  have hT : IsClosed T :=
    isClosed_iInter (fun u => isClosed_iInter (fun _ =>
      isClosed_le continuous_const (hg.comp (hw u))))
  suffices hs : goodLeftCandidates f b = Icc (max 1 (b / 2)) b ∩ (Y ∪ T) by
    rw [hs]
    exact isCompact_Icc.inter_right (hY.union hT)
  ext a
  change (a ∈ Icc (max 1 (b / 2)) b ∧ Coloured f a b) ↔ _
  simp only [mem_inter_iff, mem_union]
  apply and_congr_right
  intro ha
  have hw_mem (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : w u a ∈ Icc a b := by
    have h₀ := mul_nonneg hu.1 (sub_nonneg.mpr ha.2)
    have h₁ := mul_le_mul_of_nonneg_right hu.2 (sub_nonneg.mpr ha.2)
    dsimp only [w]
    constructor <;> linarith
  have hparam (s : ℝ) (hs : s ∈ Icc a b) : ∃ u ∈ Icc (0 : ℝ) 1, w u a = s := by
    rcases lt_or_eq_of_le ha.2 with h | h
    · have hba : 0 < b - a := sub_pos.mpr h
      refine ⟨(s - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hs.1) hba.le,
        (div_le_one₀ hba).mpr (by linarith [hs.2])⟩, ?_⟩
      dsimp only [w]
      field_simp
      ring
    · have hsa : s = a := le_antisymm (hs.2.trans h.ge) hs.1
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [w, hsa]⟩
  change (Yellow f a b ∨ Teal f a b) ↔ a ∈ Y ∨ a ∈ T
  simp only [Y, T, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro (hy | ht)
    · exact Or.inl fun u hu => hy (hw_mem u hu)
    · exact Or.inr fun u hu => ht (hw_mem u hu)
  · rintro (hy | ht)
    · exact Or.inl fun s hs => by
        obtain ⟨u, hu, rfl⟩ := hparam s hs
        exact hy u hu
    · exact Or.inr fun s hs => by
        obtain ⟨u, hu, rfl⟩ := hparam s hs
        exact ht u hu

private theorem goodLeft_mem_self (f : ℝ → ℝ) {b : ℝ} (hb : 1 ≤ b) :
    b ∈ goodLeftCandidates f b := by
  refine ⟨⟨max_le hb (by linarith), le_rfl⟩, Or.inl ?_⟩
  intro s hs
  rw [le_antisymm hs.2 hs.1]

private def goodLeft {f : ℝ → ℝ} (hf : Continuous f) (b : ℝ) : ℝ :=
  if hb : 1 ≤ b then
    ((goodLeftCandidates_compact hf b).exists_isMinOn
      ⟨b, goodLeft_mem_self f hb⟩ continuous_id.continuousOn).choose
  else 1

private theorem goodLeft_spec {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ} (hb : 1 ≤ b) :
    goodLeft hf b ∈ goodLeftCandidates f b ∧
      ∀ a ∈ goodLeftCandidates f b, goodLeft hf b ≤ a := by
  rw [goodLeft, dite_eq_left hb]
  exact ((goodLeftCandidates_compact hf b).exists_isMinOn
    ⟨b, goodLeft_mem_self f hb⟩ continuous_id.continuousOn).choose_spec

private theorem goodLeft_ge_one {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ} (hb : 1 ≤ b) :
    1 ≤ goodLeft hf b := (le_max_left _ _).trans (goodLeft_spec hf hb).1.1.1

private theorem goodLeft_lt {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ} (hb : 1 < b) :
    goodLeft hf b < b := by
  let l := max 1 (b / 2)
  have hl : l < b := max_lt hb (by linarith)
  obtain ⟨m, hm, hmmin⟩ := isCompact_Icc.exists_isMinOn ⟨l, le_rfl, hl.le⟩
    (hf.sub continuous_id).continuousOn
  rcases lt_or_eq_of_le hm.2 with hm_lt | hm_eq
  · exact lt_of_le_of_lt ((goodLeft_spec hf hb.le).2 m ⟨hm, Or.inl fun _ hs =>
      hmmin ⟨hm.1.trans hs.1, hs.2⟩⟩) hm_lt
  · subst m
    exact lt_of_le_of_lt ((goodLeft_spec hf hb.le).2 l
      ⟨⟨le_rfl, hl.le⟩, Or.inr fun _ hs => hmmin hs⟩) hl

private theorem affine_start_coloured (F : ℕ → ℝ) {b : ℝ} (hb : 1 ≤ b) (hb₂ : b ≤ 2) :
    Coloured (rinterpolate F) 1 b := by
  let q := F 2 - F 1
  have hformula (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 2) :
      rinterpolate F s = F 1 + (s - 1) * q := by
    simpa [q] using rinterpolate_cell_nat F 1 (x := s) (by norm_num; exact hs)
  rcases le_total 1 q with hq | hq
  · left
    intro s hs
    rw [hformula 1 (by norm_num), hformula s ⟨hs.1, hs.2.trans hb₂⟩]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hs.1)]
  · right
    intro s hs
    rw [hformula b ⟨hb, hb₂⟩, hformula s ⟨hs.1, hs.2.trans hb₂⟩]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hs.2)]

private theorem goodLeft_eq_one {F : ℕ → ℝ} {b : ℝ} (hb : 1 ≤ b) (hb₂ : b ≤ 2) :
    goodLeft (continuous_rinterpolate F) b = 1 := by
  have hcap : max 1 (b / 2) ≤ 1 := max_le le_rfl (by linarith)
  have hs := goodLeft_spec (continuous_rinterpolate F) hb
  exact le_antisymm (hs.2 1 ⟨⟨hcap, hb⟩, affine_start_coloured F hb hb₂⟩)
    (goodLeft_ge_one _ hb)

private theorem goodLeft_two_steps (F : ℕ → ℝ) {b : ℝ} (hb : 1 ≤ b)
    (hnext : 1 < goodLeft (continuous_rinterpolate F) b) :
    goodLeft (continuous_rinterpolate F) (goodLeft (continuous_rinterpolate F) b) < b / 2 := by
  let f := rinterpolate F
  let hf := continuous_rinterpolate F
  let a := goodLeft hf b
  let l := b / 2
  have hb₂ : 2 < b := by
    by_contra! hn
    rw [goodLeft_eq_one hb hn] at hnext
    exact (lt_irrefl 1) hnext
  have hl : 1 < l := by dsimp only [l]; linarith
  have hab : a < b := goodLeft_lt hf (by linarith)
  change 1 < a at hnext
  change goodLeft hf a < l
  by_cases hal : a ≤ l
  · exact (goodLeft_lt hf hnext).trans_le hal
  have hal' : l < a := lt_of_not_ge hal
  have hcolour : ¬ Coloured f l b := by
    intro h
    exact hal ((goodLeft_spec hf hb).2 l ⟨⟨max_le hl.le le_rfl, by dsimp [l]; linarith⟩, h⟩)
  have hlb : l ≤ b := by dsimp only [l]; linarith
  obtain ⟨m, hm, hmmin⟩ := isCompact_Icc.exists_isMinOn ⟨l, le_rfl, hlb⟩
    (hf.sub continuous_id).continuousOn
  have hml : f m - m < f l - l := by
    by_contra! h
    exact hcolour (Or.inl fun _ hs => h.trans (hmmin hs))
  have hmb : f m - m < f b - b := by
    by_contra! h
    exact hcolour (Or.inr fun _ hs => h.trans (hmmin hs))
  have ham : a ≤ m := (goodLeft_spec hf hb).2 m
    ⟨⟨(max_le hl.le le_rfl).trans hm.1, hm.2⟩,
      Or.inl fun _ hs => hmmin ⟨hm.1.trans hs.1, hs.2⟩⟩
  have haMin : f a - a = f m - m := by
    refine le_antisymm ?_ (hmmin ⟨hal'.le, hab.le⟩)
    rcases (goodLeft_spec hf hb).1.2 with hy | ht
    · exact hy ⟨ham, hm.2⟩
    · exact False.elim (hmb.not_ge (ht ⟨ham, hm.2⟩))
  have hopen : IsOpen {u : ℝ | f a - a < f u - u} :=
    isOpen_lt continuous_const (hf.sub continuous_id)
  have hlMem : l ∈ {u : ℝ | f a - a < f u - u} := by
    change f a - a < f l - l
    rw [haMin]
    exact hml
  obtain ⟨δ, hδ, hδBall⟩ := Metric.isOpen_iff.mp hopen l hlMem
  obtain ⟨c, hc, hcl⟩ := exists_between
    (show max 1 (max (a / 2) (l - δ)) < l from max_lt hl
      (max_lt (by dsimp only [l]; linarith) (by linarith)))
  have hca : c ≤ a := (hcl.trans hal').le
  have hc₁ : max 1 (a / 2) ≤ c :=
    max_le ((le_max_left _ _).trans hc.le)
      ((le_max_left _ _).trans ((le_max_right _ _).trans hc.le))
  have ht : Teal f c a := by
    intro u hu
    rcases le_total l u with hlu | hul
    · rw [haMin]
      exact hmmin ⟨hlu, hu.2.trans hab.le⟩
    · have hul' : l - δ < u :=
        lt_of_lt_of_le (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hc) hu.1
      have hbBall : u ∈ Metric.ball l δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hul)]
        linarith
      exact (show f a - a < f u - u from hδBall hbBall).le
  exact ((goodLeft_spec hf hnext.le).2 c ⟨⟨hc₁, hca⟩, Or.inr ht⟩).trans_lt hcl

/-- Lemma 21 for any affine interpolation of an integer-indexed profile. The
endpoints are listed from right to left. Every two successive pieces strictly
more than double when read in the increasing direction. -/
theorem fiedlerStull2309_lemma21 (F : ℕ → ℝ) {r : ℝ} (hr : 1 ≤ r) :
    ∃ k : ℕ, ∃ a : ℕ → ℝ, a 0 = r ∧ a k = 1 ∧
      (∀ i < k, a (i + 1) < a i ∧ a i ≤ 2 * a (i + 1) ∧
        (Yellow (rinterpolate F) (a (i + 1)) (a i) ∨
          Teal (rinterpolate F) (a (i + 1)) (a i))) ∧
      (∀ i, i + 2 ≤ k → 2 * a (i + 2) < a i) := by
  let hf := continuous_rinterpolate F
  let next := goodLeft hf
  have hbound (b : ℝ) (hb : 1 ≤ b) : 1 ≤ next b := goodLeft_ge_one hf hb
  have heq_step (b : ℝ) (k : ℕ) : (next^[k + 1]) b = next ((next^[k]) b) :=
    Function.iterate_succ_apply' next k b
  have hreach_pow (n : ℕ) : ∀ b : ℝ, 1 ≤ b → b ≤ (2 : ℝ) ^ n →
      ∃ k : ℕ, (next^[k]) b = 1 := by
    induction n with
    | zero =>
      intro b hb hbn
      exact ⟨0, le_antisymm (hbn.trans_eq (pow_zero _)) hb⟩
    | succ n ih =>
      intro b hb hbn
      by_cases h : next b = 1
      · exact ⟨1, h⟩
      have hn : 1 < next b := lt_of_le_of_ne (hbound b hb) (Ne.symm h)
      have htwo : next (next b) < b / 2 := goodLeft_two_steps F hb hn
      have hb' : next (next b) ≤ (2 : ℝ) ^ n := by rw [pow_succ] at hbn; linarith
      obtain ⟨k, hk⟩ := ih _ (hbound _ hn.le) hb'
      refine ⟨k + 2, ?_⟩
      rw [Function.iterate_add_apply]
      exact hk
  have hn : (⌈r⌉₊ : ℝ) < (2 : ℝ) ^ pinnedBinaryLogCeil ⌈r⌉₊ := by
    exact_mod_cast pinnedBinaryLogCeil_spec ⌈r⌉₊
  obtain ⟨k, hk⟩ := hreach_pow _ r hr ((Nat.le_ceil r).trans hn.le)
  let a (i : ℕ) := (next^[i]) r
  have hE : ∃ i, a i = 1 := ⟨k, hk⟩
  have hge (i : ℕ) : 1 ≤ a i := by
    induction i with
    | zero => exact hr
    | succ i ih =>
      change (1 : ℝ) ≤ (next^[i + 1]) r
      rw [heq_step]
      exact hbound _ ih
  have hstrict (i : ℕ) (hi : i < Nat.find hE) : 1 < a i :=
    lt_of_le_of_ne (hge i) (Ne.symm (Nat.find_min hE hi))
  refine ⟨Nat.find hE, a, rfl, Nat.find_spec hE, ?_, ?_⟩
  · intro i hi
    have hstep : a (i + 1) = next (a i) := heq_step r i
    rw [hstep]
    have hs := (goodLeft_spec hf (hge i)).1
    exact ⟨goodLeft_lt hf (hstrict i hi),
      by linarith [(le_max_right 1 (a i / 2)).trans hs.1.1], hs.2⟩
  · intro i hi
    have hstep : a (i + 2) = next (next (a i)) := by
      change (next^[i + 1 + 1]) r = _
      rw [heq_step, heq_step]
    have hfirst : 1 < next (a i) := (heq_step r i) ▸ hstrict (i + 1) (by omega)
    rw [hstep]
    linarith only [goodLeft_two_steps F (hge i) hfirst]

/-- Lemma 21 specialized to the precision-complexity profile of a point. -/
theorem fiedlerStull2309_lemma21_point (A : Set ℕ) (y : PlanePoint) {r : ℝ} (hr : 1 ≤ r) :
    ∃ k : ℕ, ∃ a : ℕ → ℝ, a 0 = r ∧ a k = 1 ∧
      (∀ i < k, a (i + 1) < a i ∧ a i ≤ 2 * a (i + 1) ∧
        (Yellow (rinterpolate (pinnedDistancePrecisionProfile A y)) (a (i + 1)) (a i) ∨
          Teal (rinterpolate (pinnedDistancePrecisionProfile A y)) (a (i + 1)) (a i))) ∧
      (∀ i, i + 2 ≤ k → 2 * a (i + 2) < a i) :=
  fiedlerStull2309_lemma21 (pinnedDistancePrecisionProfile A y) hr

end

end Kolmogorov.PointToSet
