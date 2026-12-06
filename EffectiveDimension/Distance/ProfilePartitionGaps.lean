/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionGreedy

open Set

namespace EffectiveDimension.Distance.ProfilePartitionInteger

private abbrev NoPositiveGreen (f : ℝ → ℝ) (t a b : ℝ) :=
  ∀ x y, a ≤ x → x < y → y ≤ b → ¬ Green f t x y

private theorem within_cell_red_blue (P : RealProfile) {t a b : ℝ} (ht : 1 ≤ t)
    (hab : a < b) (k : ℤ) (ha : (k : ℝ) ≤ a) (hb : b ≤ (k : ℝ)+1)
    (H : NoPositiveGreen (rinterpolate P.value) t a b) :
    Red (rinterpolate P.value) a b ∨ Blue (rinterpolate P.value) a b := by
  let f := rinterpolate P.value
  let m := P.value (k+1).toNat - P.value k.toNat
  have hstep : m = 0 ∨ 1 ≤ m := by
    rcases le_or_gt 0 k with hk | hk
    · have hn : (k+1).toNat = k.toNat + 1 := by omega
      dsimp only [m]
      rw [hn]
      rcases P.step k.toNat with h | h
      · left; rw [h]; ring
      · right; linarith
    · have h1 : (k+1).toNat = k.toNat := by omega
      left
      dsimp only [m]
      rw [h1, sub_self]
  have hlinear (x : ℝ) (hx : x ∈ Icc a b) :
      f x = P.value k.toNat + (x - (k : ℝ)) * m := by
    dsimp only [f]
    rw [rinterpolate_cell P.value k ⟨ha.trans hx.1, hx.2.trans hb⟩]
  rcases eq_or_ne m 0 with hzero | hzero
  · right
    intro x hx
    change f a = f x
    rw [hlinear a ⟨le_rfl,hab.le⟩, hlinear x hx, hzero]
    simp
  have hm1 : 1 ≤ m := hstep.resolve_left hzero
  rcases eq_or_lt_of_le hm1 with hone | hone
  · exfalso
    apply H a b le_rfl hab le_rfl
    have const (x : ℝ) (hx : x ∈ Icc a b) :
        f x - x = P.value k.toNat - (k : ℝ) := by
      rw [hlinear x hx, ← hone]
      ring
    exact ⟨fun x hx => by
      rw [const a ⟨le_rfl,hab.le⟩, const x hx], by linarith,
      (const b ⟨hab.le,le_rfl⟩).trans (const a ⟨le_rfl,hab.le⟩).symm⟩
  · left
    intro x hx y hy hxy
    change f x - x < f y - y
    rw [hlinear x hx, hlinear y hy]
    nlinarith only [mul_pos (sub_pos.mpr hxy) (show 0 < m - 1 by linarith)]

private theorem noGreen_cell_chain_aux (P : RealProfile) {t : ℝ} (ht : 1 ≤ t)
    (N : ℕ) (a b : ℝ) (hab : a ≤ b)
    (hb : b ≤ (⌊a⌋ : ℝ) + (N : ℝ))
    (H : NoPositiveGreen (rinterpolate P.value) t a b) :
    ∃ n, Nonempty (Chain (fun x y => Red (rinterpolate P.value) x y ∨
      Blue (rinterpolate P.value) x y) a b n) := by
  induction N generalizing a b with
  | zero =>
    have hae := Int.floor_le a
    have hEq : a = b := by push_cast at hb; linarith
    subst b
    exact ⟨0,⟨.nil a⟩⟩
  | succ N ih =>
    rcases lt_or_eq_of_le hab with hlt | hEq
    · let c := (⌊a⌋ : ℝ) + 1
      have hac : a < c := Int.lt_floor_add_one a
      by_cases hbc : b ≤ c
      · exact ⟨1,⟨.cons hlt (within_cell_red_blue P ht hlt ⌊a⌋
          (Int.floor_le a) hbc H) (.nil b)⟩⟩
      · have hcb : c < b := lt_of_not_ge hbc
        have hc : ⌊c⌋ = ⌊a⌋ + 1 := by
          dsimp only [c]
          exact_mod_cast Int.floor_intCast (R := ℝ) (⌊a⌋+1)
        have hlen : b ≤ (⌊c⌋ : ℝ) + (N : ℝ) := by
          rw [hc]
          push_cast at hb ⊢
          linarith
        have HR : NoPositiveGreen (rinterpolate P.value) t c b :=
          fun x y hx hy hyy => H x y (hac.le.trans hx) hy hyy
        have HL : NoPositiveGreen (rinterpolate P.value) t a c :=
          fun x y hx hy hyy => H x y hx hy (hyy.trans hcb.le)
        obtain ⟨n,⟨q⟩⟩ := ih c b hcb.le hlen HR
        exact ⟨n+1,⟨.cons hac (within_cell_red_blue P ht hac ⌊a⌋
          (Int.floor_le a) le_rfl HL) q⟩⟩
    · subst b
      exact ⟨0,⟨.nil a⟩⟩

private theorem red_join {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : Red f a b) (h₂ : Red f b c) : Red f a c := by
  intro x hx y hy hxy
  by_cases hyb : y ≤ b
  · exact h₁ ⟨hx.1,hxy.le.trans hyb⟩ ⟨hy.1,hyb⟩ hxy
  by_cases hbx : b ≤ x
  · exact h₂ ⟨hbx,hx.2⟩ ⟨hbx.trans hxy.le,hy.2⟩ hxy
  have hb₁ : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have hb₂ : b ∈ Icc b c := ⟨le_rfl,hbc⟩
  exact (h₁ ⟨hx.1,(lt_of_not_ge hbx).le⟩ hb₁ (lt_of_not_ge hbx)).trans
    (h₂ hb₂ ⟨(lt_of_not_ge hyb).le,hy.2⟩ (lt_of_not_ge hyb))

private theorem blue_join {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (h₁ : Blue f a b) (h₂ : Blue f b c) : Blue f a c := by
  intro x hx
  rcases le_total x b with h | h
  · exact h₁ ⟨hx.1,h⟩
  · exact (h₁ ⟨hab,le_rfl⟩).trans (h₂ ⟨h,hx.2⟩)

private theorem fill_gap_chain {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ}
    (p : Chain (fun x y => Red f x y ∨ Blue f x y) a b n)
    (hf : Continuous f) (ht : 0 < t) (H : NoPositiveGreen f t a b) :
    ∃ mid, a ≤ mid ∧ mid ≤ b ∧ (a = mid ∨ Blue f a mid) ∧
      (mid = b ∨ Red f mid b) := by
  induction p with
  | nil a => exact ⟨a,le_rfl,le_rfl,Or.inl rfl,Or.inl rfl⟩
  | @cons a d b n had hC q ih =>
    obtain ⟨m,hdm,hmb,hBlue,hRed⟩ := ih
      (fun x y hx hy hz => H x y (had.le.trans hx) hy hz)
    rcases hC with hR | hB
    · have he : d = m := by
        by_contra hne
        rcases hBlue with h | h
        · exact hne h
        · have hdm' := lt_of_le_of_ne hdm hne
          obtain ⟨u,v,hu,hud,hdv,hv,hG⟩ := observation19 hf ht had hdm' hR h
          exact H u v hu (hud.trans hdv) (hv.trans hmb) hG
      subst m
      rcases hRed with he | hR'
      · subst b
        exact ⟨a,le_rfl,had.le,Or.inl rfl,Or.inr hR⟩
      · exact ⟨a,le_rfl,had.le.trans hmb,Or.inl rfl,
          Or.inr (red_join had.le hmb hR hR')⟩
    · rcases hBlue with he | hB'
      · subst m
        exact ⟨d,had.le,hmb,Or.inr hB,hRed⟩
      · exact ⟨m,had.le.trans hdm,hmb,Or.inr (blue_join had.le hB hB'),hRed⟩

/-- Every terminal gap has a blue-then-red fill (either component may
be empty). Red followed directly by blue is ruled out by Observation 19. -/
theorem fill_green_free_gap (P : RealProfile) {t a b : ℝ}
    (ht : 1 ≤ t) (hab : a ≤ b) (H : NoPositiveGreen (rinterpolate P.value) t a b) :
    ∃ mid, a ≤ mid ∧ mid ≤ b ∧ (a = mid ∨ Blue (rinterpolate P.value) a mid) ∧
      (mid = b ∨ Red (rinterpolate P.value) mid b) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (b - (⌊a⌋ : ℝ))
  obtain ⟨n,⟨p⟩⟩ := noGreen_cell_chain_aux P ht N a b hab (by linarith) H
  exact fill_gap_chain p (continuous_rinterpolate P.value) (by linarith) H

def CanonicalPiece (f : ℝ → ℝ) (t a b : ℝ) :=
  Green f t a b ∨ Blue f a b ∨ Red f a b

private theorem fill_gap_pieces (P : RealProfile) {t a b : ℝ}
    (ht : 1 ≤ t) (hab : a ≤ b) (H : NoPositiveGreen (rinterpolate P.value) t a b) :
    ∃ n ≤ 2, Nonempty (Chain (CanonicalPiece (rinterpolate P.value) t) a b n) := by
  obtain ⟨q,ha,hb,hB,hR⟩ := fill_green_free_gap P ht hab H
  rcases lt_or_eq_of_le ha with ha | ha
  · have hB' : Blue (rinterpolate P.value) a q := hB.resolve_left ha.ne
    rcases lt_or_eq_of_le hb with hb | hb
    · have hR' : Red (rinterpolate P.value) q b := hR.resolve_left hb.ne
      exact ⟨2, le_rfl, ⟨.cons ha (Or.inr (Or.inl hB'))
        (.cons hb (Or.inr (Or.inr hR')) (.nil b))⟩⟩
    · subst b
      exact ⟨1, by omega, ⟨.cons ha (Or.inr (Or.inl hB')) (.nil q)⟩⟩
  · subst q
    rcases lt_or_eq_of_le hb with hb | hb
    · exact ⟨1, by omega, ⟨.cons hb (Or.inr (Or.inr (hR.resolve_left hb.ne))) (.nil b)⟩⟩
    · subst b
      exact ⟨0, by omega, ⟨.nil a⟩⟩

/-- Flatten a finite longest-green selection tree using actual terminal
gap fills. This preserves the tree's construction order. -/
theorem greedyTree_filled (P : RealProfile) {t a b : ℝ} (ht : 1 ≤ t)
    (T : GreedyTree (rinterpolate P.value) t a b) :
    ∃ n, Nonempty (Chain (CanonicalPiece (rinterpolate P.value) t) a b n) := by
  induction T with
  | leaf hab H =>
    obtain ⟨n,_,q⟩ := fill_gap_pieces P ht hab H
    exact ⟨n,q⟩
  | @split a b c d ha hcd hb hG hMax left right ihL ihR =>
    obtain ⟨m,⟨L⟩⟩ := ihL
    obtain ⟨n,⟨R⟩⟩ := ihR
    exact ⟨(n+1)+m, ⟨L.append (.cons hcd (Or.inl hG) R)⟩⟩

theorem filled_greedyPartition_exists (P : RealProfile) {t a b : ℝ}
    (ht : 1 ≤ t) (hab : a ≤ b) :
    ∃ n, Nonempty (Chain (CanonicalPiece (rinterpolate P.value) t) a b n) := by
  obtain ⟨T⟩ := greedyTree_exists P.value (show 0 < t by linarith) hab
  exact greedyTree_filled P ht T


end EffectiveDimension.Distance.ProfilePartitionInteger
