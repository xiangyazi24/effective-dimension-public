/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionExtraction
import EffectiveDimension.Distance.StullPinnedLemma21

/-!
# Fiedler–Stull (arXiv:2408.00889v2), Lemma 19 with red compared against the slope σ

Section 3.2 colours the profile `f` of `s ↦ K_s^A(x)` with `σ`-teal, `σ`-yellow, `σ`-green
(slope `σ`), red (`f(d) - f(c) > d - c`, slope compared with `1`) and blue (constant).
For `σ < 1` a unit cell of slope exactly `1` has none of the colours red, `σ`-green, blue.
The slope-`σ` reading of red, `f(d) - f(c) > σ (d - c)`, covers every cell, and a red
interval is `σ`-yellow, which is all the later arguments use of red.

Written for the profile divided by `σ` (so green has slope `1`), red is `Red`, blue is `Blue`,
green is `Green` of `ProfilePartitionInteger`; `red_div_iff`, `green_div_iff` and
`blue_div_iff` translate back to `f`. `fiedlerStull2408_lemma19_slope_colours` gives the
partition of Lemma 19 with its four properties: colours, maximal green, no red piece followed
by a blue piece, and a green block of length at least `t` in every red–green–blue sequence.
-/

open Set

namespace EffectiveDimension.Distance.ProfilePartitionInteger

namespace ColoredPartition

variable {f : ℝ → ℝ} {t : ℝ}

/-- Concatenation of coloured partitions. -/
def append {a b c : ℝ} (p : ColoredPartition f t a b) (q : ColoredPartition f t b c) :
    ColoredPartition f t a c :=
  match p with
  | .nil _ => q
  | .red h col p => .red h col (p.append q)
  | .green h col p => .green h col (p.append q)
  | .blue h col p => .blue h col (p.append q)

/-- The point `s` lies in a green piece. -/
def InGreen (s : ℝ) {a b : ℝ} : ColoredPartition f t a b → Prop
  | .nil _ => False
  | .red _ _ p => p.InGreen s
  | .green (a := u) (b := v) _ _ p => (u ≤ s ∧ s ≤ v) ∨ p.InGreen s
  | .blue _ _ p => p.InGreen s

/-- Every piece is green. -/
def allGreen {a b : ℝ} : ColoredPartition f t a b → Prop
  | .nil _ => True
  | .red _ _ _ => False
  | .green _ _ p => p.allGreen
  | .blue _ _ _ => False

/-- After green pieces of total length `acc`, the partition does not meet a blue piece
before a red piece, or `acc` is at least `t`. -/
def GBTail {a b : ℝ} (acc : ℝ) : ColoredPartition f t a b → Prop
  | .nil _ => True
  | .red _ _ _ => True
  | .green (a := u) (b := v) _ _ p => p.GBTail (acc + (v - u))
  | .blue _ _ _ => t ≤ acc

/-- Every red–green–blue sequence (a red piece, consecutive green pieces, possibly none,
then a blue piece) has green pieces of total length at least `t`. -/
def LongRGB {a b : ℝ} : ColoredPartition f t a b → Prop
  | .nil _ => True
  | .red _ _ p => p.GBTail 0 ∧ p.LongRGB
  | .green _ _ p => p.LongRGB
  | .blue _ _ p => p.LongRGB

/-- `x` is the right end of a red piece followed only by green pieces. -/
def OpenStart (x : ℝ) {a b : ℝ} : ColoredPartition f t a b → Prop
  | .nil _ => False
  | .red (b := e) _ _ p => (p.allGreen ∧ x = e) ∨ p.OpenStart x
  | .green _ _ p => p.OpenStart x
  | .blue _ _ p => p.OpenStart x

/-- The first piece is blue. -/
def startsBlue {a b : ℝ} : ColoredPartition f t a b → Prop
  | .nil _ => False
  | .red _ _ _ => False
  | .green _ _ _ => False
  | .blue _ _ _ => True

/-- A red piece is immediately followed by a blue piece. -/
def HasRedBlue {a b : ℝ} : ColoredPartition f t a b → Prop
  | .nil _ => False
  | .red _ _ p => p.startsBlue ∨ p.HasRedBlue
  | .green _ _ p => p.HasRedBlue
  | .blue _ _ p => p.HasRedBlue

theorem le_end {a b : ℝ} (p : ColoredPartition f t a b) : a ≤ b := by
  induction p with
  | nil => exact le_rfl
  | red h _ _ ih | green h _ _ ih | blue h _ _ ih => exact h.le.trans ih

theorem inGreen_append {a b c : ℝ} (p : ColoredPartition f t a b) (s : ℝ) :
    ∀ q : ColoredPartition f t b c, (p.append q).InGreen s ↔ p.InGreen s ∨ q.InGreen s := by
  induction p with
  | nil =>
    intro q
    exact Iff.intro (fun h => Or.inr h) (fun h => h.elim (fun h => (h : False).elim) id)
  | red h col p ih => exact fun q => ih q
  | @green u v e h col p ih =>
    intro q
    show ((u ≤ s ∧ s ≤ v) ∨ (p.append q).InGreen s) ↔
      (((u ≤ s ∧ s ≤ v) ∨ p.InGreen s) ∨ q.InGreen s)
    rw [ih q]
    exact or_assoc.symm
  | blue h col p ih => exact fun q => ih q

theorem allGreen_spec {a b : ℝ} (p : ColoredPartition f t a b) :
    p.allGreen → Yellow f a b ∧ f b - b = f a - a := by
  induction p with
  | nil a =>
    intro _
    refine ⟨fun x hx => ?_, rfl⟩
    have he : x = a := le_antisymm hx.2 hx.1
    rw [he]
  | red => exact fun h => (h : False).elim
  | green hab col p ih =>
    intro h
    obtain ⟨hY, hE⟩ := ih h
    exact ⟨yellow_join hab.le col.1 hY, hE.trans col.2.2⟩
  | blue => exact fun h => (h : False).elim

theorem gbTail_of_le {a b : ℝ} (p : ColoredPartition f t a b) :
    ∀ acc : ℝ, t ≤ acc → p.GBTail acc := by
  induction p with
  | nil => exact fun _ _ => True.intro
  | red => exact fun _ _ => True.intro
  | green hab col p ih =>
    intro acc h
    exact ih _ (by linarith [sub_pos.mpr hab])
  | blue => exact fun _ h => h

theorem gbTail_append_of_allGreen {a b c : ℝ} (p : ColoredPartition f t a b) :
    ∀ (q : ColoredPartition f t b c) (acc : ℝ), p.allGreen →
      q.GBTail (acc + (b - a)) → (p.append q).GBTail acc := by
  induction p with
  | nil a =>
    intro q acc _ hq
    have e : acc + (a - a) = acc := by ring
    rw [e] at hq
    exact hq
  | red => exact fun _ _ hp _ => (hp : False).elim
  | @green u v e hab col p ih =>
    intro q acc hp hq
    refine ih q (acc + (v - u)) hp ?_
    have e' : acc + (v - u) + (e - v) = acc + (e - u) := by ring
    rw [e']
    exact hq
  | blue => exact fun _ _ hp _ => (hp : False).elim

theorem gbTail_append_of_not {a b c : ℝ} (p : ColoredPartition f t a b) :
    ∀ (q : ColoredPartition f t b c) (acc : ℝ), ¬ p.allGreen →
      p.GBTail acc → (p.append q).GBTail acc := by
  induction p with
  | nil => exact fun _ _ hp _ => (hp True.intro).elim
  | red => exact fun _ _ _ _ => True.intro
  | green hab col p ih => exact fun q acc hp h => ih q _ hp h
  | blue => exact fun _ _ _ h => h

theorem longRGB_append {a b c : ℝ} (p : ColoredPartition f t a b) :
    ∀ q : ColoredPartition f t b c, p.LongRGB → q.LongRGB →
      (∀ x, p.OpenStart x → q.GBTail (b - x)) → (p.append q).LongRGB := by
  induction p with
  | nil => exact fun q _ hq _ => hq
  | @red u v e hab col p ih =>
    intro q hp hq hc
    refine ⟨?_, ih q hp.2 hq (fun x hx => hc x (Or.inr hx))⟩
    by_cases hg : p.allGreen
    · refine gbTail_append_of_allGreen p q 0 hg ?_
      have h := hc v (Or.inl ⟨hg, rfl⟩)
      rwa [zero_add]
    · exact gbTail_append_of_not p q 0 hg hp.1
  | green hab col p ih => exact fun q hp hq hc => ih q hp hq hc
  | blue hab col p ih => exact fun q hp hq hc => ih q hp hq hc

/-- Spec of the right end of the last red piece when only greens follow it. -/
theorem openStart_spec {a b x : ℝ} (p : ColoredPartition f t a b) :
    p.OpenStart x → x ≤ b ∧ a ≤ x ∧ (∃ w, a ≤ w ∧ w < x ∧ Red f w x) ∧ Yellow f x b ∧
      f b - b = f x - x := by
  induction p with
  | nil => exact fun h => (h : False).elim
  | @red s e c hab col p ih =>
    intro h
    rcases h with ⟨hg, hx⟩ | h
    · rw [hx]
      obtain ⟨hY, hE⟩ := allGreen_spec p hg
      exact ⟨p.le_end, hab.le, ⟨s, le_rfl, hab, col⟩, hY, hE⟩
    · obtain ⟨h1, h2, ⟨w, hw1, hw2, hw3⟩, h4, h5⟩ := ih h
      exact ⟨h1, hab.le.trans h2, ⟨w, hab.le.trans hw1, hw2, hw3⟩, h4, h5⟩
  | green hab col p ih =>
    intro h
    obtain ⟨h1, h2, ⟨w, hw1, hw2, hw3⟩, h4, h5⟩ := ih h
    exact ⟨h1, hab.le.trans h2, ⟨w, hab.le.trans hw1, hw2, hw3⟩, h4, h5⟩
  | blue hab col p ih =>
    intro h
    obtain ⟨h1, h2, ⟨w, hw1, hw2, hw3⟩, h4, h5⟩ := ih h
    exact ⟨h1, hab.le.trans h2, ⟨w, hab.le.trans hw1, hw2, hw3⟩, h4, h5⟩

theorem not_hasRedBlue_of_longRGB (ht : 0 < t) {a b : ℝ} (p : ColoredPartition f t a b) :
    p.LongRGB → ¬ p.HasRedBlue := by
  induction p with
  | nil => exact fun _ h => (h : False).elim
  | @red u v e hab col p ih =>
    intro h
    rintro (hb | hr)
    · cases p with
      | nil => exact (hb : False).elim
      | red => exact (hb : False).elim
      | green => exact (hb : False).elim
      | blue =>
        have h0 : t ≤ 0 := h.1
        linarith
    · exact ih h.2 hr
  | green hab col p ih => exact fun h => ih h
  | blue hab col p ih => exact fun h => ih h

end ColoredPartition

/-- A red–green–blue sequence crossing a longest green interval `[c, d]` has green length
at least `t`. -/
theorem slope_junction {f : ℝ → ℝ} {t a b c d : ℝ} (hf : Continuous f)
    (ha : a ≤ c) (hcd : c < d) (hb : d ≤ b) (hG : Green f t c d)
    (hMax : ∀ x y, a ≤ x → x ≤ y → y ≤ b → Green f t x y → y - x ≤ d - c)
    (L : ColoredPartition f t a c) (R : ColoredPartition f t d b) {x : ℝ}
    (hx : L.OpenStart x) : R.GBTail ((c - x) + (d - c)) := by
  obtain ⟨hxc, hax, ⟨w, haw, hwx, hred⟩, hY, hE⟩ := L.openStart_spec hx
  rcases lt_or_eq_of_le hxc with hlt | heq
  · refine R.gbTail_of_le _ ?_
    by_contra hshort
    have hshort' : d - x ≤ t := by linarith
    have G1 : Green f t x c := ⟨hY, by linarith, hE⟩
    have G2 : Green f t x d := green_join hlt.le G1 hG hshort'
    have h := hMax x d hax (hlt.le.trans hcd.le) hb G2
    linarith
  · have hred' : Red f w c := heq ▸ hred
    have hwc : w < c := heq ▸ hwx
    have hcx : c - x = 0 := by linarith
    rw [hcx, zero_add]
    cases R with
    | nil => exact True.intro
    | red => exact True.intro
    | @green _ y e hdy Gdy R' =>
      show R'.GBTail (d - c + (y - d))
      refine R'.gbTail_of_le _ ?_
      by_contra hshort
      have hshort' : y - c ≤ t := by linarith
      have G2 : Green f t c y := green_join hcd.le hG Gdy hshort'
      have hye : y ≤ b := R'.le_end
      have h := hMax c y ha (hcd.le.trans hdy.le) hye G2
      linarith
    | @blue _ z e hdz B R' =>
      show t ≤ d - c
      by_contra hshort
      have hshort' : d - c < t := by linarith
      obtain ⟨u, v, hwu, huc, hdv, hvz, hGuv⟩ :=
        enlarge_rgb hf hwc hcd.le hdz hred' hG B hshort'
      have hze : z ≤ b := R'.le_end
      have h := hMax u v (haw.trans hwu) (huc.le.trans (hcd.le.trans hdv.le))
        (hvz.trans hze) hGuv
      linarith

/-- Existence of the partition of Lemma 19 from a longest-green selection tree. -/
theorem slope_partition_exists (P : RealProfile) {t a b : ℝ} (ht : 1 ≤ t)
    (T : GreedyTree (rinterpolate P.value) t a b) :
    ∃ Q : ColoredPartition (rinterpolate P.value) t a b, Q.LongRGB ∧
      ∀ u v s, a ≤ u → u < v → v ≤ b → u ≤ s → s ≤ v →
        Green (rinterpolate P.value) t u v → Q.InGreen s := by
  induction T with
  | @leaf a b hab H =>
    obtain ⟨m, ham, hmb, hB, hR⟩ := fill_green_free_gap P ht hab H
    rcases lt_or_eq_of_le ham with h1 | h1
    · have hB' := hB.resolve_left h1.ne
      rcases lt_or_eq_of_le hmb with h2 | h2
      · have hR' := hR.resolve_left h2.ne
        refine ⟨.blue h1 hB' (.red h2 hR' (.nil _)), ⟨True.intro, True.intro⟩, ?_⟩
        exact fun u v s hu huv hv _ _ hg => (H u v hu huv hv hg).elim
      · subst h2
        refine ⟨.blue h1 hB' (.nil _), True.intro, ?_⟩
        exact fun u v s hu huv hv _ _ hg => (H u v hu huv hv hg).elim
    · subst h1
      rcases lt_or_eq_of_le hmb with h2 | h2
      · have hR' := hR.resolve_left h2.ne
        refine ⟨.red h2 hR' (.nil _), ⟨True.intro, True.intro⟩, ?_⟩
        exact fun u v s hu huv hv _ _ hg => (H u v hu huv hv hg).elim
      · subst h2
        refine ⟨.nil _, True.intro, ?_⟩
        exact fun u v s hu huv hv _ _ hg => (H u v hu huv hv hg).elim
  | @split a b c d ha hcd hb hG hMax left right ihL ihR =>
    obtain ⟨L, hL, covL⟩ := ihL
    obtain ⟨R, hR, coverRight⟩ := ihR
    have hf := continuous_rinterpolate P.value
    have hM : (ColoredPartition.green hcd hG R : ColoredPartition _ t c b).LongRGB := hR
    refine ⟨L.append (.green hcd hG R), ?_, ?_⟩
    · refine ColoredPartition.longRGB_append L _ hL hM ?_
      intro x hx
      exact slope_junction hf ha hcd hb hG hMax L R hx
    · intro u v s hu huv hv hus hsv hg
      rw [ColoredPartition.inGreen_append]
      by_cases hs1 : s < c
      · left
        by_cases hvc : v ≤ c
        · exact covL u v s hu huv hvc hus hsv hg
        · have hvc' : c < v := lt_of_not_ge hvc
          have hvd : v ≤ d := by
            by_contra hvd
            have h := hMax u v hu huv.le hv hg
            linarith
          have hA : rinterpolate P.value u - u ≤ rinterpolate P.value c - c :=
            hg.1 ⟨hus.trans hs1.le, hvc'.le⟩
          have hB : rinterpolate P.value c - c ≤ rinterpolate P.value v - v :=
            hG.1 ⟨hvc'.le, hvd⟩
          have hEq : rinterpolate P.value v - v = rinterpolate P.value u - u := hg.2.2
          have hLen : v - u ≤ t := hg.2.1
          exact covL u c s hu (lt_of_le_of_lt hus hs1) le_rfl hus hs1.le
            ⟨fun x hx => hg.1 ⟨hx.1, hx.2.trans hvc'.le⟩, by linarith, by linarith⟩
      · by_cases hs2 : d < s
        · right
          refine Or.inr ?_
          by_cases hud : d ≤ u
          · exact coverRight u v s hud huv hv hus hsv hg
          · have hud' : u < d := lt_of_not_ge hud
            by_cases huc : u < c
            · have h := hMax u v hu huv.le hv hg
              exfalso
              linarith
            · have huc' : c ≤ u := le_of_not_gt huc
              have h1 : rinterpolate P.value c - c ≤ rinterpolate P.value u - u :=
                hG.1 ⟨huc', hud'.le⟩
              have h2 : rinterpolate P.value u - u ≤ rinterpolate P.value d - d :=
                hg.1 ⟨hud'.le, hs2.le.trans hsv⟩
              have hEq : rinterpolate P.value v - v = rinterpolate P.value u - u := hg.2.2
              have hEq' : rinterpolate P.value d - d = rinterpolate P.value c - c := hG.2.2
              have hLen : v - u ≤ t := hg.2.1
              exact coverRight d v s le_rfl (lt_of_lt_of_le hs2 hsv) hv hs2.le hsv
                ⟨fun x hx => by
                    have h3 : rinterpolate P.value u - u ≤ rinterpolate P.value x - x :=
                      hg.1 ⟨hud'.le.trans hx.1, hx.2⟩
                    linarith,
                  by linarith, by linarith⟩
        · right
          exact Or.inl ⟨not_lt.mp hs1, not_lt.mp hs2⟩

/-- `rinterpolate` commutes with division by a constant. -/
theorem rinterpolate_div (F : ℕ → ℝ) (σ : ℝ) :
    rinterpolate (fun n => F n / σ) = fun s => rinterpolate F s / σ := by
  funext s
  simp only [rinterpolate]
  ring

/-- The slope-`σ` red of Section 3.2: the printed `f(d) - f(c) > d - c` with `1` replaced
by `σ`. -/
def SlopeRed (σ : ℝ) (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ c d, a ≤ c → c < d → d ≤ b → σ * (d - c) < g d - g c

/-- `σ`-yellow in the notation of Section 3.2. -/
def SlopeYellow (σ : ℝ) (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ s, a ≤ s → s ≤ b → σ * (s - a) ≤ g s - g a

/-- `σ`-teal in the notation of Section 3.2. -/
def SlopeTeal (σ : ℝ) (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ s, a ≤ s → s ≤ b → g b - g s ≤ σ * (b - s)

private theorem mul_div_cancel_left_aux {σ : ℝ} (hσ : 0 < σ) (g : ℝ → ℝ) (s : ℝ) :
    σ * (g s / σ) = g s := by
  have hne : σ ≠ 0 := hσ.ne'
  field_simp

/-- Red of the profile `g / σ` is the slope-`σ` red of `g`. -/
theorem red_div_iff {σ : ℝ} (hσ : 0 < σ) (g : ℝ → ℝ) (a b : ℝ) :
    Red (fun s => g s / σ) a b ↔ SlopeRed σ g a b := by
  have e := mul_div_cancel_left_aux hσ g
  constructor
  · intro h c d hc hcd hd
    have h1 := h ⟨hc, hcd.le.trans hd⟩ ⟨hc.trans hcd.le, hd⟩ hcd
    have h2 : g c / σ - c < g d / σ - d := h1
    have h3 := mul_lt_mul_of_pos_left h2 hσ
    rw [mul_sub, mul_sub, e, e] at h3
    linarith
  · intro h c hc d hd hcd
    have h1 := h c d hc.1 hcd hd.2
    show g c / σ - c < g d / σ - d
    have h3 : σ * (g c / σ - c) < σ * (g d / σ - d) := by
      rw [mul_sub, mul_sub, e, e]
      linarith
    exact lt_of_mul_lt_mul_left h3 hσ.le

/-- Blue of the profile `g / σ` is blue of `g`. -/
theorem blue_div_iff {σ : ℝ} (hσ : 0 < σ) (g : ℝ → ℝ) (a b : ℝ) :
    Blue (fun s => g s / σ) a b ↔ Blue g a b := by
  constructor
  · intro h x hx
    exact (div_left_inj' hσ.ne').mp (h hx)
  · intro h x hx
    exact congrArg (fun z => z / σ) (h hx)

/-- Green of the profile `g / σ` is the `σ`-green of Section 3.2 (`σ`-yellow, `σ`-teal,
length at most `t`). -/
theorem green_div_iff {σ : ℝ} (hσ : 0 < σ) (g : ℝ → ℝ) {t a b : ℝ} (hab : a ≤ b) :
    Green (fun s => g s / σ) t a b ↔
      SlopeYellow σ g a b ∧ SlopeTeal σ g a b ∧ b - a ≤ t := by
  have e := mul_div_cancel_left_aux hσ g
  constructor
  · rintro ⟨hY, hlen, hE⟩
    have hY' : ∀ s, a ≤ s → s ≤ b → g a / σ - a ≤ g s / σ - s :=
      fun s h1 h2 => hY ⟨h1, h2⟩
    have hE' : g b / σ - b = g a / σ - a := hE
    refine ⟨fun s h1 h2 => ?_, fun s h1 h2 => ?_, hlen⟩
    · have h3 := mul_le_mul_of_nonneg_left (hY' s h1 h2) hσ.le
      rw [mul_sub, mul_sub, e, e] at h3
      linarith
    · have h3 := mul_le_mul_of_nonneg_left (show g b / σ - b ≤ g s / σ - s by
        linarith [hY' s h1 h2]) hσ.le
      rw [mul_sub, mul_sub, e, e] at h3
      linarith
  · rintro ⟨hY, hT, hlen⟩
    have hb := hY b hab le_rfl
    have ha := hT a le_rfl hab
    refine ⟨fun x hx => ?_, hlen, ?_⟩
    · have h1 := hY x hx.1 hx.2
      show g a / σ - a ≤ g x / σ - x
      refine le_of_mul_le_mul_left ?_ hσ
      rw [mul_sub, mul_sub, e, e]
      linarith
    · show g b / σ - b = g a / σ - a
      refine mul_left_cancel₀ hσ.ne' ?_
      rw [mul_sub, mul_sub, e, e]
      linarith

end EffectiveDimension.Distance.ProfilePartitionInteger

namespace Kolmogorov.PointToSet

open EffectiveDimension.Distance.ProfilePartitionInteger

/-- **Fiedler–Stull (2408.00889v2), Lemma 19, repaired.** Let `F` be monotone with steps `0`
or at least `σ`, `f` its interpolation, `σ > 0`, `t ≥ 1` and `a ≤ b`. The interval `[a, b]`
has a partition into pieces that are red for slope `σ` (`Red` of `f / σ`), `σ`-green
(`Green` of `f / σ`) or blue, such that: every point of `[a, b]` in a `σ`-green interval
inside `[a, b]` lies in a green piece; no red piece is followed immediately by a blue piece;
every red–green–blue sequence has green pieces of total length at least `t`. Colours are
translated to `f` by `red_div_iff`, `green_div_iff`, `blue_div_iff`. -/
theorem fiedlerStull2408_lemma19_slope_colours {F : ℕ → ℝ} {σ t a b : ℝ} (hσ : 0 < σ)
    (hF : Monotone F) (hstep : ∀ n, F (n + 1) = F n ∨ F n + σ ≤ F (n + 1))
    (ht : 1 ≤ t) (hab : a ≤ b) :
    ∃ Q : ColoredPartition (fun s => rinterpolate F s / σ) t a b,
      (∀ u v s, a ≤ u → u < v → v ≤ b → u ≤ s → s ≤ v →
        Green (fun s => rinterpolate F s / σ) t u v → Q.InGreen s) ∧
      ¬ Q.HasRedBlue ∧ Q.LongRGB := by
  obtain ⟨P, hP⟩ : ∃ P : RealProfile, ∀ n, P.value n = F n / σ := by
    refine ⟨⟨fun n => F n / σ, ?_, ?_⟩, fun _ => rfl⟩
    · intro m n h
      exact (div_le_div_iff_of_pos_right hσ).mpr (hF h)
    · intro n
      show F (n + 1) / σ = F n / σ ∨ F n / σ + 1 ≤ F (n + 1) / σ
      rcases hstep n with h | h
      · exact Or.inl (congrArg (fun z => z / σ) h)
      · right
        have hne : σ ≠ 0 := hσ.ne'
        rw [show F n / σ + 1 = (F n + σ) / σ by field_simp]
        exact (div_le_div_iff_of_pos_right hσ).mpr h
  have hf : rinterpolate P.value = fun s => rinterpolate F s / σ := by
    have hv : P.value = fun n => F n / σ := funext hP
    rw [hv]
    exact rinterpolate_div F σ
  obtain ⟨T⟩ := greedyTree_exists P.value (show 0 < t by linarith) hab
  have key := slope_partition_exists P ht T
  rw [hf] at key
  obtain ⟨Q, hQ, cov⟩ := key
  exact ⟨Q, cov, ColoredPartition.not_hasRedBlue_of_longRGB (by linarith) Q hQ, hQ⟩

/-- Lemma 19 for an integer profile (`F(n) = K_n^A(x)`) and every slope `σ ∈ (0, 1]`. -/
theorem fiedlerStull2408_lemma19_integer_profile (P : IntegerProfile) {σ t a b : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (ht : 1 ≤ t) (hab : a ≤ b) :
    ∃ Q : ColoredPartition (fun s => interpolate P.value s / σ) t a b,
      (∀ u v s, a ≤ u → u < v → v ≤ b → u ≤ s → s ≤ v →
        Green (fun s => interpolate P.value s / σ) t u v → Q.InGreen s) ∧
      ¬ Q.HasRedBlue ∧ Q.LongRGB := by
  refine fiedlerStull2408_lemma19_slope_colours (F := fun n => (P.value n : ℝ)) hσ
    P.toReal.mono (fun n => ?_) ht hab
  rcases P.toReal.step n with h | h
  · exact Or.inl h
  · right
    have h' : (P.value n : ℝ) + 1 ≤ (P.value (n + 1) : ℝ) := h
    show (P.value n : ℝ) + σ ≤ (P.value (n + 1) : ℝ)
    linarith

end Kolmogorov.PointToSet
