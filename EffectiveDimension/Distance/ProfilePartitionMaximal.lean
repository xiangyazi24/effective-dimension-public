/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionRank

open Set

namespace EffectiveDimension.Distance.ProfilePartitionInteger

private def choices (f : ℝ → ℝ) (t a b : ℝ) : Set (ℝ × ℝ) :=
  {p | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b ∧ Green f t p.1 p.2}

private def affineYellow (f : ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  ∀ u : ℝ, u ∈ Icc (0 : ℝ) 1 →
    f p.1 - p.1 ≤ f (p.1 + u * (p.2 - p.1)) - (p.1 + u * (p.2 - p.1))

private theorem affineYellow_iff {f : ℝ → ℝ} {p : ℝ × ℝ} (h : p.1 ≤ p.2) :
    affineYellow f p ↔ Yellow f p.1 p.2 := by
  constructor
  · intro H x hx
    by_cases hp : p.1 = p.2
    · have xeq : x = p.1 := le_antisymm (hx.2.trans hp.ge) hx.1
      subst x
      exact le_rfl
    have hg : 0 < p.2 - p.1 := sub_pos.mpr (lt_of_le_of_ne h hp)
    let u := (x - p.1) / (p.2 - p.1)
    have hu : u ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx.1) hg.le, (div_le_one₀ hg).mpr (by linarith [hx.2])⟩
    have he : p.1 + u * (p.2 - p.1) = x := by
      dsimp only [u]
      field_simp
      ring
    simpa only [he] using H u hu
  · intro Y u hu
    apply Y
    have h₁ := mul_nonneg hu.1 (sub_nonneg.mpr h)
    have h₂ := mul_le_mul_of_nonneg_right hu.2 (sub_nonneg.mpr h)
    constructor <;> linarith

private theorem affineYellow_closed {f : ℝ → ℝ} (hf : Continuous f) :
    IsClosed {p : ℝ × ℝ | affineYellow f p} := by
  let Y (u : ℝ) : Set (ℝ × ℝ) :=
    {p | f p.1 - p.1 ≤ f (p.1 + u * (p.2 - p.1)) - (p.1 + u * (p.2 - p.1))}
  have hY (u : ℝ) : IsClosed (Y u) := by
    have hArg : Continuous (fun p : ℝ × ℝ => p.1 + u * (p.2 - p.1)) :=
      continuous_fst.add (continuous_const.mul (continuous_snd.sub continuous_fst))
    exact isClosed_le ((hf.comp continuous_fst).sub continuous_fst) ((hf.comp hArg).sub hArg)
  have hs : {p : ℝ × ℝ | affineYellow f p} =
      ⋂ u : ℝ, ⋂ (_ : u ∈ Icc (0 : ℝ) 1), Y u := by ext p; simp [affineYellow, Y]
  rw [hs]
  exact isClosed_iInter (fun _ => isClosed_iInter (fun _ => hY _))

private theorem choices_closed {f : ℝ → ℝ} (hf : Continuous f) (t a b : ℝ) :
    IsClosed (choices f t a b) := by
  have hA : IsClosed {p : ℝ × ℝ | a ≤ p.1} := isClosed_le continuous_const continuous_fst
  have hB : IsClosed {p : ℝ × ℝ | p.2 ≤ b} := isClosed_le continuous_snd continuous_const
  have hO : IsClosed {p : ℝ × ℝ | p.1 ≤ p.2} := isClosed_le continuous_fst continuous_snd
  have hT : IsClosed {p : ℝ × ℝ | p.2 - p.1 ≤ t} :=
    isClosed_le (continuous_snd.sub continuous_fst) continuous_const
  have hE : IsClosed {p : ℝ × ℝ | f p.2 - p.2 = f p.1 - p.1} :=
    isClosed_eq ((hf.comp continuous_snd).sub continuous_snd)
      ((hf.comp continuous_fst).sub continuous_fst)
  have hset : choices f t a b =
      {p : ℝ × ℝ | a ≤ p.1} ∩ {p | p.1 ≤ p.2} ∩ {p | p.2 ≤ b} ∩
        {p | affineYellow f p} ∩ {p | p.2 - p.1 ≤ t} ∩ {p | f p.2 - p.2 = f p.1 - p.1} := by
    ext p
    change (a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b ∧ Green f t p.1 p.2) ↔ _
    simp only [mem_inter_iff, mem_ofPred_eq, Green]
    constructor
    · rintro ⟨ha, ho, hb, hy, ht, he⟩
      exact ⟨⟨⟨⟨⟨ha, ho⟩, hb⟩, (affineYellow_iff ho).mpr hy⟩, ht⟩, he⟩
    · rintro ⟨⟨⟨⟨⟨ha, ho⟩, hb⟩, hy⟩, ht⟩, he⟩
      exact ⟨ha, ho, hb, (affineYellow_iff ho).mp hy, ht, he⟩
  rw [hset]
  exact ((((hA.inter hO).inter hB).inter (affineYellow_closed hf)).inter hT).inter hE

/-- The maximum-length green choice in a gap exists even for arbitrary
continuous profiles. If any positive green exists, a maximizer is positive. -/
theorem longestGreen_exists {f : ℝ → ℝ} (hf : Continuous f) {t a b : ℝ}
    (hab : a ≤ b) (ht : 0 ≤ t) :
    ∃ c d, a ≤ c ∧ c ≤ d ∧ d ≤ b ∧ Green f t c d ∧
      (∀ x y, a ≤ x → x ≤ y → y ≤ b → Green f t x y → y-x ≤ d-c) := by
  have hc : IsCompact (choices f t a b) := by
    apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (choices_closed hf t a b)
    intro p hp
    rcases hp with ⟨h₁,h₂,h₃,_⟩
    exact ⟨⟨h₁,h₂.trans h₃⟩,⟨h₁.trans h₂,h₃⟩⟩
  have hn : (choices f t a b).Nonempty := by
    refine ⟨(a,a), le_rfl, le_rfl, hab, ?_⟩
    refine ⟨?_, by simpa, rfl⟩
    intro x hx
    have he : x = a := le_antisymm hx.2 hx.1
    subst x
    exact le_rfl
  obtain ⟨⟨c,d⟩, hcd, hm⟩ := hc.exists_isMaxOn hn
    (continuous_snd.sub continuous_fst).continuousOn
  exact ⟨c, d, hcd.1, hcd.2.1, hcd.2.2.1, hcd.2.2.2,
    fun x y hx hxy hy hg => hm (show (x,y) ∈ choices f t a b from ⟨hx,hxy,hy,hg⟩)⟩

private theorem green_cell_constant (F : ℕ → ℝ) {t c d : ℝ} {k : ℤ}
    (hc : c ∈ Icc (k : ℝ) ((k : ℝ)+1)) (hd : d ∈ Icc (k : ℝ) ((k : ℝ)+1))
    (hlt : c < d) (hg : Green (rinterpolate F) t c d) :
    ∀ x ∈ Icc (k : ℝ) ((k : ℝ)+1), rinterpolate F x - x = rinterpolate F c - c := by
  have he := hg.2.2
  rw [rinterpolate_cell F k hc, rinterpolate_cell F k hd] at he
  have he' : (d-c) * (F (k+1).toNat - F k.toNat - 1) = 0 := by
    nlinarith only [he]
  have hstep : F (k+1).toNat - F k.toNat = 1 := by
    rcases mul_eq_zero.mp he' with h | h
    · linarith
    · linarith
  intro x hx
  rw [rinterpolate_cell F k hx, rinterpolate_cell F k hc, hstep]
  ring

private theorem extend_green_flat {f : ℝ → ℝ} {t a b c d : ℝ} (k : ℤ)
    (hA : a ≤ c) (hB : d ≤ b)
    (hc : (k : ℝ) ≤ c) (hd : d ≤ (k : ℝ) + 1)
    (hshort : d - c < t)
    (hconst : ∀ x ∈ Icc (k : ℝ) ((k : ℝ)+1), f x - x = f c - c)
    (hm : ∀ x y, a ≤ x → x ≤ y → y ≤ b → Green f t x y → y-x ≤ d-c)
    (hlt : c < d) :
    c = max a (k : ℝ) ∧ d = min b ((k : ℝ) + 1) := by
  constructor
  · apply le_antisymm _ (max_le hA hc)
    by_contra! hgap
    let u := max (max a (k : ℝ)) (d-t)
    have hu : u < c := max_lt hgap (by linarith)
    have hau : a ≤ u := (le_max_left _ _).trans (le_max_left _ _)
    have hku : (k : ℝ) ≤ u := (le_max_right _ _).trans (le_max_left _ _)
    have hut : d-u ≤ t := by have h := le_max_right (max a (k:ℝ)) (d-t); linarith
    have hgreen : Green f t u d := by
      have H₁ := hconst u ⟨hku,hu.le.trans (hlt.le.trans hd)⟩
      have H₂ := hconst d ⟨hc.trans hlt.le, hd⟩
      exact ⟨fun x hx => by
        rw [H₁, hconst x ⟨hku.trans hx.1,hx.2.trans hd⟩], hut, H₂.trans H₁.symm⟩
    have h := hm u d hau (hu.trans hlt).le hB hgreen
    linarith
  · apply le_antisymm (le_min hB hd)
    by_contra! hgap
    let v := min (min b ((k:ℝ)+1)) (c+t)
    have hv : d < v := lt_min hgap (by linarith)
    have hvb : v ≤ b := (min_le_left _ _).trans (min_le_left _ _)
    have hvk : v ≤ (k:ℝ)+1 := (min_le_left _ _).trans (min_le_right _ _)
    have hvt : v-c ≤ t := by have h := min_le_right (min b ((k:ℝ)+1)) (c+t); linarith
    have hgreen : Green f t c v :=
      ⟨fun x hx => (hconst x ⟨hc.trans hx.1,hx.2.trans hvk⟩).ge, hvt,
        hconst v ⟨hc.trans (hlt.trans hv).le,hvk⟩⟩
    have h := hm c v hA (hlt.trans hv).le hvb hgreen
    linarith

/-- Each proper recursive child of a longest positive green choice
has strictly smaller rank. -/
theorem longestGreen_childrenRank (F : ℕ → ℝ) {t a b c d : ℝ}
    (ht : 0 < t) (ha : a ≤ c) (hb : d ≤ b) (hcd : c < d)
    (hG : Green (rinterpolate F) t c d)
    (hm : ∀ x y, a ≤ x → x ≤ y → y ≤ b → Green (rinterpolate F) t x y → y-x ≤ d-c) :
    (a < c → GapLt (gapRank t a c) (gapRank t a b)) ∧
    (d < b → GapLt (gapRank t d b) (gapRank t a b)) := by
  by_cases hfull : d-c = t
  · exact ⟨fun _ => gapRank_of_full_length ht ha (by linarith),
      fun _ => gapRank_of_full_length ht hb (by linarith)⟩
  have hshort : d-c < t := lt_of_le_of_ne hG.2.1 hfull
  by_cases hcross : ∃ k : ℤ, c < (k : ℝ) ∧ (k : ℝ) < d
  · obtain ⟨k,h₁,h₂⟩ := hcross
    obtain ⟨L,R⟩ := gapRank_crossing ht ha hb k h₁ h₂
    exact ⟨fun _ => L, fun _ => R⟩
  let k : ℤ := ⌊c⌋
  have hc₁ : (k : ℝ) ≤ c := Int.floor_le c
  have hc₂ : c < (k : ℝ) + 1 := Int.lt_floor_add_one c
  have hd : d ≤ (k : ℝ) + 1 := by
    by_contra! hd
    exact hcross ⟨k+1, by simpa using hc₂, by simpa using hd⟩
  have H := green_cell_constant F ⟨hc₁,hc₂.le⟩ ⟨hc₁.trans hcd.le,hd⟩ hcd hG
  obtain ⟨hc',hd'⟩ := extend_green_flat k ha hb hc₁ hd hshort H hm hcd
  exact gapRank_full_cell ht k hc' hd' hcd


end EffectiveDimension.Distance.ProfilePartitionInteger
