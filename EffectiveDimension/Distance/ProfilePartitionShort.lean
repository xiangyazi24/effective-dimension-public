/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionOrdered

/-!
# Short pieces of a join-closed colour, and the excess weight

Tools for the partition in the proof of Fiedler–Stull (2309.11701), Theorem 16.

* A chain of pieces of length at most `t` with a colour `Q` that is closed under
  concatenation (yellow, teal) can be merged into one with at most `2C` pieces
  when its span is at most `C t`.
* A blue piece splits into teal pieces and a red piece into yellow pieces of any
  length.
* The excess weight `max(g(b) - g(a), 0)`, with `g(u) = f(u) - u`, is zero on teal
  pieces and equals `g(b) - g(a)` on yellow pieces. Summed over an admissible chain
  it is bounded by the score increment plus the non-yellow length, and, under a
  slope-two bound, by the yellow-only length.
-/

open Set

namespace EffectiveDimension.Distance.ProfilePartitionInteger

theorem rinterpolate_cell_nat (F : ℕ → ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
    rinterpolate F x = F n + (x - n) * (F (n+1) - F n) := by
  have h := rinterpolate_cell F (n : ℤ) (by exact_mod_cast hx)
  rw [← Int.natCast_succ, Int.toNat_natCast, Int.toNat_natCast, Int.cast_natCast] at h
  exact h

theorem interpolate_cell_nat (F : ℕ → ℕ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
    interpolate F x = (F n : ℝ) + (x - n) * ((F (n+1) : ℝ) - F n) :=
  rinterpolate_cell_nat (fun n => (F n : ℝ)) n hx

theorem rinterpolate_natCast (F : ℕ → ℝ) (n : ℕ) : rinterpolate F (n : ℝ) = F n := by
  rw [rinterpolate_cell_nat F n ⟨le_rfl, by linarith⟩]
  ring

theorem interpolate_natCast (F : ℕ → ℕ) (n : ℕ) : interpolate F (n : ℝ) = F n :=
  rinterpolate_natCast (fun n => (F n : ℝ)) n

theorem rinterpolate_monotoneOn {F : ℕ → ℝ} (hF : Monotone F) :
    MonotoneOn (rinterpolate F) (Ici 0) := by
  intro x hx y hy hxy
  have hx0 : (0:ℝ) ≤ x := hx
  have hy0 : (0:ℝ) ≤ y := hy
  have hxn : x ∈ Icc (⌊x⌋₊ : ℝ) (⌊x⌋₊ + 1) :=
    ⟨Nat.floor_le hx0, (Nat.lt_floor_add_one x).le⟩
  have hym : y ∈ Icc (⌊y⌋₊ : ℝ) (⌊y⌋₊ + 1) :=
    ⟨Nat.floor_le hy0, (Nat.lt_floor_add_one y).le⟩
  rw [rinterpolate_cell_nat _ _ hxn, rinterpolate_cell_nat _ _ hym]
  have hnm : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
  generalize ⌊x⌋₊ = n at hxn hnm ⊢
  generalize ⌊y⌋₊ = m at hym hnm ⊢
  have h1 : F n ≤ F (n+1) := hF (Nat.le_succ n)
  have h2 : F m ≤ F (m+1) := hF (Nat.le_succ m)
  rcases eq_or_lt_of_le hnm with h | h
  · subst h
    nlinarith [mul_le_mul_of_nonneg_right (sub_le_sub_right hxy (n : ℝ)) (sub_nonneg.mpr h1)]
  · have h3 : F (n+1) ≤ F m := hF h
    have h4 := mul_le_mul_of_nonneg_right (show x - n ≤ 1 by linarith [hxn.2])
      (sub_nonneg.mpr h1)
    have h5 := mul_nonneg (show (0:ℝ) ≤ y - m by linarith [hym.1]) (sub_nonneg.mpr h2)
    linarith

theorem interpolate_monotoneOn (P : IntegerProfile) :
    MonotoneOn (interpolate P.value) (Ici 0) :=
  rinterpolate_monotoneOn P.toReal.mono

theorem floor_le_rinterpolate {F : ℕ → ℝ} (hF : Monotone F) {x : ℝ} (hx : 0 ≤ x) :
    F ⌊x⌋₊ ≤ rinterpolate F x := by
  rw [← rinterpolate_natCast F]
  exact rinterpolate_monotoneOn hF (mem_Ici.mpr (Nat.cast_nonneg _))
    (show x ∈ Ici 0 from hx) (Nat.floor_le hx)

theorem rinterpolate_le_ceil {F : ℕ → ℝ} (hF : Monotone F) {x : ℝ} (hx : 0 ≤ x) :
    rinterpolate F x ≤ F ⌈x⌉₊ := by
  rw [← rinterpolate_natCast F]
  exact rinterpolate_monotoneOn hF (show x ∈ Ici 0 from hx)
    (mem_Ici.mpr (Nat.cast_nonneg _)) (Nat.le_ceil x)

theorem floor_le_interpolate (P : IntegerProfile) {x : ℝ} (hx : 0 ≤ x) :
    (P.value ⌊x⌋₊ : ℝ) ≤ interpolate P.value x :=
  floor_le_rinterpolate P.toReal.mono hx

theorem interpolate_le_ceil (P : IntegerProfile) {x : ℝ} (hx : 0 ≤ x) :
    interpolate P.value x ≤ (P.value ⌈x⌉₊ : ℝ) :=
  rinterpolate_le_ceil P.toReal.mono hx

/-- A piece of length at most `t` with colour `Q`. -/
def ShortPiece (Q : ℝ → ℝ → Prop) (t a b : ℝ) : Prop :=
  b - a ≤ t ∧ Q a b

theorem Chain.le_of {P : ℝ → ℝ → Prop} {a b : ℝ} {n : ℕ}
    (p : Chain P a b n) : a ≤ b := by
  induction p with
  | nil => exact le_rfl
  | cons h _ _ ih => exact h.le.trans ih

private def separated {Q : ℝ → ℝ → Prop} {t a b : ℝ} {n : ℕ}
    (p : Chain (ShortPiece Q t) a b n) : Prop :=
  match p with
  | .nil _ => True
  | .cons _ _ (.nil _) => True
  | .cons (a := a) _ _ (tail@(.cons (b := c) _ _ _)) =>
    t < c - a ∧ separated tail

private theorem normalizeShort {Q : ℝ → ℝ → Prop} {t a b : ℝ} {n : ℕ}
    (hjoin : ∀ {a b c : ℝ}, a ≤ b → b ≤ c → Q a b → Q b c → Q a c)
    (p : Chain (ShortPiece Q t) a b n) :
    ∃ m ≤ n, ∃ q : Chain (ShortPiece Q t) a b m, separated q := by
  induction p with
  | nil => exact ⟨0, le_rfl, .nil _, trivial⟩
  | @cons a b c n hab hAB p ih =>
    obtain ⟨m, hm, q, hq⟩ := ih
    cases q with
    | nil => exact ⟨1, by omega, .cons hab hAB (.nil b), trivial⟩
    | @cons _ d _ k hbd hBD tail =>
      by_cases hshort : d - a ≤ t
      · have hy : Q a d := hjoin hab.le hbd.le hAB.2 hBD.2
        refine ⟨k + 1, by omega, .cons (hab.trans hbd) ⟨hshort, hy⟩ tail, ?_⟩
        cases tail with
        | nil => trivial
        | @cons _ e _ _ he hDE rest =>
          change t < e - b ∧ separated (.cons he hDE rest) at hq
          change t < e - a ∧ separated (.cons he hDE rest)
          exact ⟨by linarith [hq.1], hq.2⟩
      · exact ⟨k + 2, by omega, .cons hab hAB (.cons hbd hBD tail),
          lt_of_not_ge hshort, hq⟩

private theorem separated_count {Q : ℝ → ℝ → Prop} {t : ℝ}
    (C : ℕ) {a b : ℝ} {n : ℕ} (p : Chain (ShortPiece Q t) a b n)
    (hsep : separated p) (hspan : b - a ≤ (C : ℝ) * t) : n ≤ 2 * C := by
  induction C generalizing a b n with
  | zero =>
    cases p with
    | nil => simp
    | cons h _ tail =>
      have he := tail.le_of
      push_cast at hspan
      simp only [zero_mul] at hspan
      linarith
  | succ C ih =>
    cases p with
    | nil => omega
    | @cons a d b n h hd tail =>
      cases tail with
      | nil => omega
      | @cons _ e _ m he hde rest =>
        change t < e - a ∧ separated (.cons he hde rest) at hsep
        have hrest : separated rest := by
          cases rest with
          | nil => trivial
          | cons => exact hsep.2.2
        have hb : b - e ≤ (C : ℝ) * t := by
          rw [Nat.cast_succ, add_mul, one_mul] at hspan
          linarith [hsep.1, rest.le_of]
        have hn := ih rest hrest hb
        omega

/-- A short chain of a join-closed colour over a span of at most `C t` can be
merged into one with at most `2C` pieces. -/
theorem shortChain_bounded {Q : ℝ → ℝ → Prop} {t a b : ℝ} {n : ℕ}
    (hjoin : ∀ {a b c : ℝ}, a ≤ b → b ≤ c → Q a b → Q b c → Q a c)
    (C : ℕ) (p : Chain (ShortPiece Q t) a b n) (hspan : b - a ≤ (C : ℝ) * t) :
    ∃ m ≤ 2 * C, Nonempty (Chain (ShortPiece Q t) a b m) := by
  obtain ⟨m, _, q, hq⟩ := normalizeShort hjoin p
  exact ⟨m, separated_count C q hq hspan, ⟨q⟩⟩

/-- A colour that holds on every subinterval of `[a, b]` gives a short chain. -/
theorem split_hereditary {Q : ℝ → ℝ → Prop} {t a b : ℝ} (ht : 0 < t) (hab : a ≤ b)
    (H : ∀ x z, a ≤ x → x < z → z ≤ b → Q x z) :
    ∃ n, Nonempty (Chain (ShortPiece Q t) a b n) := by
  let C := ⌈(b - a) / t⌉₊
  have hC : b - a ≤ (C : ℝ) * t :=
    (div_le_iff₀ ht).mp (Nat.le_ceil _)
  suffices K : ∀ (k : ℕ) (x : ℝ), a ≤ x → x ≤ b → b - x ≤ (k : ℝ) * t →
      ∃ n, Nonempty (Chain (ShortPiece Q t) x b n) from K C a le_rfl hab hC
  intro k
  induction k with
  | zero =>
    intro x _ hx hlen
    have : b = x := by push_cast at hlen; linarith
    subst this
    exact ⟨0, ⟨.nil _⟩⟩
  | succ k ih =>
    intro x hax hx hlen
    by_cases hEq : x = b
    · subst hEq
      exact ⟨0, ⟨.nil _⟩⟩
    let v := min b (x + t)
    have hv : v ≤ b := min_le_left ..
    have hxv : x < v := lt_min (lt_of_le_of_ne hx hEq) (by linarith)
    have hxt : v - x ≤ t := by
      have h := min_le_right b (x+t)
      dsimp only [v]
      linarith
    have hvlen : b - v ≤ (k : ℝ) * t := by
      rcases le_total b (x+t) with h | h
      · rw [show v = b from min_eq_left h]
        exact sub_self b ▸ mul_nonneg (Nat.cast_nonneg k) ht.le
      · rw [show v = x+t from min_eq_right h]
        rw [Nat.cast_succ, add_mul, one_mul] at hlen
        linarith
    obtain ⟨n, ⟨q⟩⟩ := ih v (hax.trans hxv.le) hv hvlen
    exact ⟨n+1, ⟨.cons hxv ⟨hxt, H x v hax hxv hv⟩ q⟩⟩

/-- A chain whose pieces are hereditary for `Q` or already short `Q` pieces
gives a short `Q` chain. -/
theorem toShortChain {Q R : ℝ → ℝ → Prop} {t a b : ℝ} {n : ℕ} (ht : 0 < t)
    (hR : ∀ a b, a < b → R a b →
      (∀ x z, a ≤ x → x < z → z ≤ b → Q x z) ∨ ShortPiece Q t a b)
    (p : Chain R a b n) :
    ∃ m, Nonempty (Chain (ShortPiece Q t) a b m) := by
  induction p with
  | nil => exact ⟨0, ⟨.nil _⟩⟩
  | @cons a b c n h col _ ih =>
    obtain ⟨k, ⟨q⟩⟩ := ih
    rcases hR a b h col with hh | hs
    · obtain ⟨k', ⟨q'⟩⟩ := split_hereditary ht h.le hh
      exact ⟨k+k', ⟨q'.append q⟩⟩
    · exact ⟨k+1, ⟨.cons h hs q⟩⟩

theorem teal_join {f : ℝ → ℝ} {a b c : ℝ}
    (hbc : b ≤ c) (hY : Teal f a b) (hZ : Teal f b c) : Teal f a c := by
  intro x hx
  rcases le_total x b with h | h
  · exact (hZ (show b ∈ Icc b c from ⟨le_rfl, hbc⟩)).trans (hY ⟨hx.1, h⟩)
  · exact hZ ⟨h, hx.2⟩

/-- The excess weight: the positive part of the score increment. -/
noncomputable def excess (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  max ((f b - b) - (f a - a)) 0

theorem excess_teal {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : Teal f a b) :
    excess f a b = 0 := by
  have := h ⟨le_rfl, hab⟩
  unfold excess
  exact max_eq_right (by linarith)

theorem excess_yellow {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : Yellow f a b) :
    excess f a b = (f b - b) - (f a - a) := by
  have := h ⟨hab, le_rfl⟩
  unfold excess
  exact max_eq_left (by linarith)

/-- Short teal pieces as admissible pieces. -/
def tealAdmissible {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ}
    (p : Chain (ShortPiece (Teal f) t) a b n) : Chain (Admissible f t) a b n :=
  p.mapPred (fun _ _ h => ⟨h.1, Or.inr h.2⟩)

/-- Short yellow pieces as admissible pieces. -/
def yellowAdmissible {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ}
    (p : Chain (ShortPiece (Yellow f) t) a b n) : Chain (Admissible f t) a b n :=
  p.mapPred (fun _ _ h => ⟨h.1, Or.inl h.2⟩)

/-- Green pieces as admissible pieces. -/
def greenAdmissible {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ}
    (p : Chain (GreenPiece f t) a b n) : Chain (Admissible f t) a b n :=
  p.mapPred (fun {_ _} w => ⟨w.2.1, Or.inl w.1⟩)

theorem tealAdmissible_excess {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ}
    (p : Chain (ShortPiece (Teal f) t) a b n) :
    (tealAdmissible p).sum (excess f) = 0 := by
  induction p with
  | nil => rfl
  | cons h hp _ ih =>
    simp only [tealAdmissible, Chain.mapPred, Chain.sum] at ih ⊢
    rw [ih, excess_teal h.le hp.2]
    ring

theorem yellowAdmissible_excess {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ}
    (p : Chain (ShortPiece (Yellow f) t) a b n) :
    (yellowAdmissible p).sum (excess f) = (f b - b) - (f a - a) := by
  induction p with
  | nil => simp [yellowAdmissible, Chain.mapPred, Chain.sum]
  | cons h hp _ ih =>
    simp only [yellowAdmissible, Chain.mapPred, Chain.sum] at ih ⊢
    rw [ih, excess_yellow h.le hp.2]
    ring

theorem yellowAdmissible_nonYellow {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ}
    (p : Chain (ShortPiece (Yellow f) t) a b n) :
    (yellowAdmissible p).sum (nonYellow f) = 0 := by
  induction p with
  | nil => rfl
  | cons _ hp _ ih =>
    simp only [yellowAdmissible, Chain.mapPred, Chain.sum] at ih ⊢
    rw [ih, nonYellow, ite_eq_left hp.2]
    ring

theorem greenAdmissible_excess {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ}
    (p : Chain (GreenPiece f t) a b n) :
    (greenAdmissible p).sum (excess f) = 0 := by
  induction p with
  | nil => rfl
  | cons h hp _ ih =>
    simp only [greenAdmissible, Chain.mapPred, Chain.sum] at ih ⊢
    rw [ih, excess_teal h.le (green_teal hp)]
    ring

theorem greenAdmissible_nonYellow {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ}
    (p : Chain (GreenPiece f t) a b n) :
    (greenAdmissible p).sum (nonYellow f) = 0 := by
  induction p with
  | nil => rfl
  | cons _ hp _ ih =>
    have hy : Yellow f _ _ := hp.1
    simp only [greenAdmissible, Chain.mapPred, Chain.sum] at ih ⊢
    rw [ih, nonYellow, ite_eq_left hy]
    ring

theorem greenAdmissible_green {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ}
    (p : Chain (GreenPiece f t) a b n) :
    (greenAdmissible p).sum (greenLength f t) = b - a :=
  greenChain_sum p

/-- The excess is at most the score increment plus the non-yellow length,
for a profile that is nondecreasing on the nonnegative half-line. -/
theorem sum_excess_le_score {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ}
    (hmono : MonotoneOn f (Ici 0)) (ha : 0 ≤ a) (p : Chain (Admissible f t) a b n) :
    p.sum (excess f) ≤ (f b - b) - (f a - a) + p.sum (nonYellow f) := by
  induction p with
  | nil => simp [Chain.sum]
  | @cons a b c n h hp tail ih =>
    have hb : 0 ≤ b := ha.trans h.le
    have k := ih hb
    simp only [Chain.sum]
    by_cases hy : Yellow f a b
    · rw [excess_yellow h.le hy, nonYellow, ite_eq_left hy]
      linarith
    · have ht : Teal f a b := hp.2.resolve_left hy
      rw [excess_teal h.le ht, nonYellow, ite_eq_right hy]
      have hm : f a ≤ f b := hmono (show a ∈ Ici 0 from ha) (show b ∈ Ici 0 from hb) h.le
      linarith

/-- Under a slope-two bound on `[0, R]`, the excess is at most the yellow-only
length plus `c'` per piece. -/
theorem sum_excess_le_length {f : ℝ → ℝ} {t a b R c' : ℝ} {n : ℕ}
    (hslope : ∀ x y, 0 ≤ x → x < y → y ≤ R → f y - f x ≤ 2 * (y - x) + c')
    (hc' : 0 ≤ c') (ha : 0 ≤ a) (hb : b ≤ R) (p : Chain (Admissible f t) a b n) :
    p.sum (excess f) ≤ (b - a) - p.sum (nonYellow f) - p.sum (greenLength f t) +
      (n : ℝ) * c' := by
  induction p with
  | nil => simp [Chain.sum]
  | @cons a b c n h hp tail ih =>
    have hb' : 0 ≤ b := ha.trans h.le
    have k := ih hb' hb
    have hbR : b ≤ R := tail.le_of.trans hb
    simp only [Chain.sum]
    push_cast
    by_cases hy : Yellow f a b
    · rw [nonYellow, ite_eq_left hy]
      by_cases hg : Green f t a b
      · rw [excess_teal h.le (green_teal hg), greenLength, ite_eq_left hg]
        linarith
      · rw [excess_yellow h.le hy, greenLength, ite_eq_right hg]
        have := hslope a b ha h hbR
        linarith
    · have ht : Teal f a b := hp.2.resolve_left hy
      have hg : ¬ Green f t a b := fun g => hy g.1
      rw [excess_teal h.le ht, nonYellow, ite_eq_right hy, greenLength, ite_eq_right hg]
      linarith

/-- An ordered colour chain splits into a blue/green prefix and a red/green tail. -/
theorem orderedColors_split {f : ℝ → ℝ} {t a b : ℝ} {seen : Bool}
    (p : OrderedColors f t seen a b) (hseen : seen = false) :
    ∃ e, (∃ n, Nonempty (Chain (fun x y => Blue f x y ∨ Green f t x y) a e n)) ∧
      (∃ m, Nonempty (Chain (fun x y => Red f x y ∨ Green f t x y) e b m)) := by
  induction p with
  | nil => exact ⟨_, ⟨0, ⟨.nil _⟩⟩, ⟨0, ⟨.nil _⟩⟩⟩
  | red hab hr tail _ =>
    obtain ⟨n, ⟨q⟩⟩ := orderedColors_yellow_tail tail
    exact ⟨_, ⟨0, ⟨.nil _⟩⟩, ⟨n+1, ⟨.cons hab (Or.inl hr) q⟩⟩⟩
  | green hab hg _ ih =>
    obtain ⟨e, ⟨n, ⟨q⟩⟩, hm⟩ := ih hseen
    exact ⟨e, ⟨n+1, ⟨.cons hab (Or.inr hg) q⟩⟩, hm⟩
  | blue hab hb _ ih =>
    obtain ⟨e, ⟨n, ⟨q⟩⟩, hm⟩ := ih rfl
    exact ⟨e, ⟨n+1, ⟨.cons hab (Or.inl hb) q⟩⟩, hm⟩

/-- A blue/green chain over a span of at most `C t` gives at most `2C` short
teal pieces. -/
theorem blueGreen_teal {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ} (ht : 0 < t) (C : ℕ)
    (p : Chain (fun x y => Blue f x y ∨ Green f t x y) a b n)
    (hspan : b - a ≤ (C : ℝ) * t) :
    ∃ m ≤ 2 * C, Nonempty (Chain (ShortPiece (Teal f) t) a b m) := by
  obtain ⟨_, ⟨q⟩⟩ := toShortChain (Q := Teal f) ht (fun a b _ col => by
    rcases col with hb | hg
    · left
      intro x z hax hxz hzb y hy
      have h1 := hb (show z ∈ Icc a b from ⟨hax.trans hxz.le, hzb⟩)
      have h2 := hb (show y ∈ Icc a b from ⟨hax.trans hy.1, hy.2.trans hzb⟩)
      linarith [hy.2]
    · exact Or.inr ⟨hg.2.1, green_teal hg⟩) p
  exact shortChain_bounded (Q := Teal f) (fun _ h hY hZ => teal_join h hY hZ) C q hspan

/-- A red/green chain over a span of at most `C t` gives at most `2C` short
yellow pieces. -/
theorem redGreen_yellow {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ} (ht : 0 < t) (C : ℕ)
    (p : Chain (fun x y => Red f x y ∨ Green f t x y) a b n)
    (hspan : b - a ≤ (C : ℝ) * t) :
    ∃ m ≤ 2 * C, Nonempty (Chain (ShortPiece (Yellow f) t) a b m) := by
  obtain ⟨_, ⟨q⟩⟩ := toShortChain (Q := Yellow f) ht (fun a b _ col => by
    rcases col with hr | hg
    · left
      intro x z hax hxz hzb y hy
      exact hr.monotoneOn ⟨hax, hxz.le.trans hzb⟩ ⟨hax.trans hy.1, hy.2.trans hzb⟩ hy.1
    · exact Or.inr ⟨hg.2.1, hg.1⟩) p
  exact shortChain_bounded (Q := Yellow f) (fun h _ hY hZ => yellow_join h hY hZ) C q hspan

end EffectiveDimension.Distance.ProfilePartitionInteger
