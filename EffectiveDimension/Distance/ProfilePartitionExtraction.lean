/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionGaps

open Set

namespace EffectiveDimension.Distance.ProfilePartitionInteger

private inductive Flat (f : ℝ → ℝ) (t : ℝ) : ℝ → ℝ → Type where
  | nil (a : ℝ) : Flat f t a a
  | red {a b c} : a < b → Red f a b → Flat f t b c → Flat f t a c
  | green {a b c} : a < b → Green f t a b → Flat f t b c → Flat f t a c
  | blue {a b c} : a < b → Blue f a b → Flat f t b c → Flat f t a c

private def Flat.hasRed {f : ℝ → ℝ} {t a b : ℝ} : Flat f t a b → Prop
  | .nil _ => False
  | .red _ _ _ => True
  | .green _ _ p | .blue _ _ p => p.hasRed

private def Flat.hasBlue {f : ℝ → ℝ} {t a b : ℝ} : Flat f t a b → Prop
  | .nil _ => False
  | .blue _ _ _ => True
  | .green _ _ p | .red _ _ p => p.hasBlue

private def Flat.ordered {f : ℝ → ℝ} {t a b : ℝ} : Flat f t a b → Prop
  | .nil _ => True
  | .red _ _ p => (¬ p.hasBlue) ∧ p.ordered
  | .green _ _ p | .blue _ _ p => p.ordered

private def Flat.append {f : ℝ → ℝ} {t a b c : ℝ}
    (p : Flat f t a b) (q : Flat f t b c) : Flat f t a c :=
  match p with
  | .nil _ => q
  | .red h col p => .red h col (p.append q)
  | .green h col p => .green h col (p.append q)
  | .blue h col p => .blue h col (p.append q)

private theorem Flat.hasBlue_append {f : ℝ → ℝ} {t a b c : ℝ}
    (p : Flat f t a b) (q : Flat f t b c) :
    (p.append q).hasBlue ↔ p.hasBlue ∨ q.hasBlue := by
  induction p <;> simp [Flat.append, Flat.hasBlue, *]

private theorem Flat.ordered_append {f : ℝ → ℝ} {t a b c : ℝ}
    (p : Flat f t a b) (q : Flat f t b c) (hp : p.ordered) (hq : q.ordered)
    (h : ¬ (p.hasRed ∧ q.hasBlue)) : (p.append q).ordered := by
  induction p with
  | nil => exact hq
  | red _ _ p ih =>
    have hb : ¬ q.hasBlue := fun hb => h ⟨trivial,hb⟩
    exact ⟨fun hn => (p.hasBlue_append q).mp hn |>.elim hp.1 hb,
      ih q hp.2 hq (fun hh => hb hh.2)⟩
  | green _ _ p ih => exact ih q hp hq h
  | blue _ _ p ih => exact ih q hp hq h

private theorem Flat.le_end {f : ℝ → ℝ} {t a b : ℝ} (p : Flat f t a b) : a ≤ b := by
  induction p with
  | nil => rfl
  | red h _ _ ih | green h _ _ ih | blue h _ _ ih => exact h.le.trans ih

private theorem Flat.last_red_green_of_noBlue {f : ℝ → ℝ} {t a b : ℝ}
    (p : Flat f t a b) (hab : a < b) (h : ¬ p.hasBlue) :
    ∃ x, a ≤ x ∧ x < b ∧ (Red f x b ∨ Green f t x b) := by
  induction p with
  | nil => exact False.elim (lt_irrefl _ hab)
  | @red _ d b hd col p ih =>
    rcases lt_or_eq_of_le p.le_end with he | he
    · obtain ⟨x,hx,hxb,hcol⟩ := ih he h
      exact ⟨x,hd.le.trans hx,hxb,hcol⟩
    · subst b
      exact ⟨_,le_rfl,hd,Or.inl col⟩
  | @green _ d b hd col p ih =>
    rcases lt_or_eq_of_le p.le_end with he | he
    · obtain ⟨x,hx,hxb,hcol⟩ := ih he h
      exact ⟨x,hd.le.trans hx,hxb,hcol⟩
    · subst b
      exact ⟨_,le_rfl,hd,Or.inr col⟩
  | blue => exact False.elim (h trivial)

private theorem Flat.last_red_green {f : ℝ → ℝ} {t a b : ℝ}
    (p : Flat f t a b) (hp : p.ordered) (hr : p.hasRed) :
    ∃ x, a ≤ x ∧ x < b ∧ (Red f x b ∨ Green f t x b) := by
  induction p with
  | nil => contradiction
  | @red _ d b hd col p _ =>
    rcases lt_or_eq_of_le p.le_end with he | he
    · obtain ⟨x,hx,hxb,hcol⟩ := p.last_red_green_of_noBlue he hp.1
      exact ⟨x,hd.le.trans hx,hxb,hcol⟩
    · subst b
      exact ⟨_,le_rfl,hd,Or.inl col⟩
  | green hd _ _ ih | blue hd _ _ ih =>
    obtain ⟨x,hx,hxb,hcol⟩ := ih hp hr
    exact ⟨x,hd.le.trans hx,hxb,hcol⟩

private theorem Flat.first_blue_green {f : ℝ → ℝ} {t a b : ℝ}
    (p : Flat f t a b) (hp : p.ordered) (hBlue : p.hasBlue) :
    ∃ x, a < x ∧ x ≤ b ∧ (Blue f a x ∨ Green f t a x) := by
  cases p with
  | nil => contradiction
  | red => exact False.elim (hp.1 hBlue)
  | green h col p => exact ⟨_,h,p.le_end,Or.inr col⟩
  | blue h col p => exact ⟨_,h,p.le_end,Or.inl col⟩

private def Flat.toOrdered {f : ℝ → ℝ} {t a b : ℝ} (p : Flat f t a b)
    (h : p.ordered) (seen : Bool) (hs : seen = true → ¬ p.hasBlue) :
    OrderedColors f t seen a b :=
  match p with
  | .nil a => .nil seen a
  | .red hd col p => .red hd col (p.toOrdered h.2 true (fun _ => h.1))
  | .green hd col p => .green hd col (p.toOrdered h seen hs)
  | .blue hd col p => by
    cases seen
    · exact .blue hd col (p.toOrdered h false (by intro he; contradiction))
    · exact False.elim (hs rfl trivial)

private theorem flat_gap (P : RealProfile) {t a b : ℝ} (ht : 1 ≤ t) (hab : a ≤ b)
    (H : ∀ c d, a ≤ c → c < d → d ≤ b → ¬ Green (rinterpolate P.value) t c d) :
    ∃ p : Flat (rinterpolate P.value) t a b, p.ordered := by
  obtain ⟨m,ha,hb,hB,hR⟩ := fill_green_free_gap P ht hab H
  have hright : ∃ p : Flat (rinterpolate P.value) t m b, p.ordered := by
    rcases lt_or_eq_of_le hb with h | h
    · exact ⟨.red h (hR.resolve_left h.ne) (.nil b), by simp [Flat.ordered,Flat.hasBlue]⟩
    · subst b
      exact ⟨.nil m,trivial⟩
  obtain ⟨p,hp⟩ := hright
  rcases lt_or_eq_of_le ha with h | h
  · exact ⟨.blue h (hB.resolve_left h.ne) p,hp⟩
  · subst m
    exact ⟨p,hp⟩

/-- A positive full-length green, or two consecutive positive greens
whose total length reaches the cap. -/
def GreenThresholdWitness (f : ℝ → ℝ) (t a b : ℝ) : Prop :=
  ∃ c d k, a ≤ c ∧ d ≤ b ∧ c ≤ d ∧ t ≤ d-c ∧ k ≤ 2 ∧
    Nonempty (Chain (GreenPiece f t) c d k)

private theorem GreenThresholdWitness.weaken {f : ℝ → ℝ} {t a b c d : ℝ}
    (h : GreenThresholdWitness f t c d) (hac : a ≤ c) (hdb : d ≤ b) :
    GreenThresholdWitness f t a b := by
  obtain ⟨u,v,k,hu,hv,hord,hlen,hk,p⟩ := h
  exact ⟨u,v,k,hac.trans hu,hv.trans hdb,hord,hlen,hk,p⟩

private theorem extract_left_pair {f : ℝ → ℝ} {t a b x c d : ℝ}
    (hax : a ≤ x) (hxc : x < c) (hcd : c < d) (hdb : d ≤ b)
    (hL : Green f t x c) (hG : Green f t c d)
    (hMax : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Green f t u v → v-u ≤ d-c) :
    GreenThresholdWitness f t a b := by
  have hlen : t ≤ d-x := by
    by_contra! ht
    have h := hMax x d hax (hxc.trans hcd).le hdb (green_join hxc.le hL hG ht.le)
    linarith
  exact ⟨x,d,2,hax,hdb,(hxc.trans hcd).le,hlen,le_rfl,
    ⟨.cons hxc hL (.cons hcd hG (.nil d))⟩⟩

private theorem extract_right_pair {f : ℝ → ℝ} {t a b c d y : ℝ}
    (hac : a ≤ c) (hcd : c < d) (hdy : d < y) (hyb : y ≤ b)
    (hG : Green f t c d) (hR : Green f t d y)
    (hMax : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Green f t u v → v-u ≤ d-c) :
    GreenThresholdWitness f t a b := by
  have hlen : t ≤ y-c := by
    by_contra! ht
    have h := hMax c y hac (hcd.trans hdy).le hyb (green_join hcd.le hG hR ht.le)
    linarith
  exact ⟨c,y,2,hac,hyb,(hcd.trans hdy).le,hlen,le_rfl,
    ⟨.cons hcd hG (.cons hdy hR (.nil y))⟩⟩

private theorem extract_cross {f : ℝ → ℝ} {t a b c d : ℝ}
    (hf : Continuous f) (ha : a ≤ c) (hcd : c < d) (hb : d ≤ b)
    (hG : Green f t c d) (hshort : d-c < t)
    (hMax : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Green f t u v → v-u ≤ d-c)
    (L : Flat f t a c) (R : Flat f t d b)
    (hL : L.ordered) (hR : R.ordered)
    (hc : L.hasRed ∧ R.hasBlue) :
    GreenThresholdWitness f t a b := by
  obtain ⟨x,hx,hxc,hxCol⟩ := L.last_red_green hL hc.1
  obtain ⟨y,hdy,hy,hyCol⟩ := R.first_blue_green hR hc.2
  rcases hxCol with hRed | hGreen
  · rcases hyCol with hBlue | hGreen
    · obtain ⟨u,v,hu,huc,hdv,hvy,hAdded⟩ :=
        enlarge_rgb hf hxc hcd.le hdy hRed hG hBlue hshort
      have h := hMax u v (hx.trans hu) (huc.trans (hcd.trans hdv)).le (hvy.trans hy) hAdded
      linarith
    · exact extract_right_pair ha hcd hdy hy hG hGreen hMax
  · exact extract_left_pair hx hxc hcd hb hGreen hG hMax

private theorem greedy_extract_flat (P : RealProfile) {t a b : ℝ} (ht : 1 ≤ t)
    (T : GreedyTree (rinterpolate P.value) t a b) :
    (∃ p : Flat (rinterpolate P.value) t a b, p.ordered) ∨
      GreenThresholdWitness (rinterpolate P.value) t a b := by
  classical
  induction T with
  | leaf hab H => exact Or.inl (flat_gap P ht hab H)
  | @split a b c d ha hcd hb hG hMax _ _ ihL ihR =>
    by_cases hfull : t ≤ d-c
    · exact Or.inr ⟨c,d,1,ha,hb,hcd.le,hfull,by omega,⟨.cons hcd hG (.nil d)⟩⟩
    rcases ihL with ⟨L,hL⟩ | hL
    · rcases ihR with ⟨R,hR⟩ | hR
      · by_cases hx : L.hasRed ∧ R.hasBlue
        · exact Or.inr (extract_cross (continuous_rinterpolate P.value)
            ha hcd hb hG (lt_of_not_ge hfull) hMax L R hL hR hx)
        · exact Or.inl ⟨L.append (.green hcd hG R),
            L.ordered_append (.green hcd hG R) hL hR hx⟩
      · exact Or.inr (hR.weaken (ha.trans hcd.le) le_rfl)
    · exact Or.inr (hL.weaken le_rfl (hcd.le.trans hb))

/-- Global extraction from the actual longest-green tree. No tie-break
condition beyond maximum length is needed. -/
theorem greedyTree_extract (P : RealProfile) {t a b : ℝ} (ht : 1 ≤ t)
    (T : GreedyTree (rinterpolate P.value) t a b) :
    Nonempty (OrderedColors (rinterpolate P.value) t false a b) ∨
      GreenThresholdWitness (rinterpolate P.value) t a b := by
  rcases greedy_extract_flat P ht T with ⟨p,hp⟩ | h
  · exact Or.inl ⟨p.toOrdered hp false (by intro he; contradiction)⟩
  · exact Or.inr h

/-- Checked repaired dichotomy: bounded non-yellow length or sufficient
green mass, with the paper's piece bounds in the two cases. -/
theorem lemma21_dichotomy_real (P : RealProfile) {t r s : ℝ}
    (C : ℕ) (hC : 2 ≤ C) (ht : 1 ≤ t) (hst : s ≤ t) (hsr : s ≤ r) (hr : 0 ≤ r)
    (hlen : r ≤ (C : ℝ) * t) (hGrowth : ∀ x ≥ s, rinterpolate P.value 0 < rinterpolate P.value x-x) :
    (∃ n ≤ 3*C, ∃ q : Chain (Admissible (rinterpolate P.value) t) 0 r n,
      q.sum (nonYellow (rinterpolate P.value)) ≤ s) ∨
      (∃ n ≤ 6*C+2, ∃ q : Chain (Admissible (rinterpolate P.value) t) 0 r n,
        t ≤ q.sum (greenLength (rinterpolate P.value) t)) := by
  have htpos : 0 < t := by linarith
  obtain ⟨T⟩ := greedyTree_exists P.value htpos hr
  rcases greedyTree_extract P ht T with ⟨O⟩ | ⟨a,b,k,ha,hb,hab,hG,hk,⟨p⟩⟩
  · exact Or.inl (lemma21_of_ordered_colors C hC (continuous_rinterpolate P.value)
      htpos hst hsr hlen hGrowth O.some)
  · exact Or.inr (complete_green_witness (continuous_rinterpolate P.value)
      htpos.le C hlen ha hb hab hG hk p)


/-- `lemma21_dichotomy_real` for an integer profile. -/
theorem lemma21_dichotomy (P : IntegerProfile) {t r s : ℝ}
    (C : ℕ) (hC : 2 ≤ C) (ht : 1 ≤ t) (hst : s ≤ t) (hsr : s ≤ r) (hr : 0 ≤ r)
    (hlen : r ≤ (C : ℝ) * t) (hGrowth : ∀ x ≥ s, interpolate P.value 0 < interpolate P.value x-x) :
    (∃ n ≤ 3*C, ∃ q : Chain (Admissible (interpolate P.value) t) 0 r n,
      q.sum (nonYellow (interpolate P.value)) ≤ s) ∨
      (∃ n ≤ 6*C+2, ∃ q : Chain (Admissible (interpolate P.value) t) 0 r n,
        t ≤ q.sum (greenLength (interpolate P.value) t)) :=
  lemma21_dichotomy_real P.toReal C hC ht hst hsr hr hlen hGrowth

end EffectiveDimension.Distance.ProfilePartitionInteger
