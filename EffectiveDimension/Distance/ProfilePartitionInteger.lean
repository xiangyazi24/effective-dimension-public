/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

open Set Filter

namespace EffectiveDimension.Distance.ProfilePartitionInteger

/-- The affine extension of a real sequence, on the nonnegative half-line;
constant for negative inputs. -/
noncomputable def rinterpolate (F : ℕ → ℝ) (x : ℝ) : ℝ :=
  let k := ⌊x⌋
  F k.toNat + (x - k) * (F (k + 1).toNat - F k.toNat)

theorem rinterpolate_cell (F : ℕ → ℝ) (k : ℤ) {x : ℝ}
    (hx : x ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
    rinterpolate F x = F k.toNat + (x - k) * (F (k+1).toNat - F k.toNat) := by
  rcases lt_or_eq_of_le hx.2 with h | h
  · simp [rinterpolate, Int.floor_eq_iff.mpr ⟨hx.1,h⟩]
  · rw [h, ← Int.cast_one (R := ℝ), ← Int.cast_add, rinterpolate, Int.floor_intCast, Int.cast_add, Int.cast_one]
    ring

theorem continuous_rinterpolate (F : ℕ → ℝ) : Continuous (rinterpolate F) := by
  let A (k : ℤ) : Set ℝ := Icc (k : ℝ) ((k : ℝ) + 1)
  have hl : Tendsto (fun k : ℤ => (k : ℝ)) atTop atTop :=
    tendsto_intCast_atTop_atTop
  have hu : Tendsto (fun k : ℤ => (k : ℝ) + 1) atBot atBot := by
    apply tendsto_atBot_add_const_right _ _
    exact tendsto_intCast_atBot_iff.mpr tendsto_id
  have hfin : LocallyFinite A := locallyFinite_Icc_of_tendsto hl hu
  apply hfin.continuous
  · apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  · exact fun _ => isClosed_Icc
  · intro k
    have ht : Continuous (fun x : ℝ => F k.toNat + (x - k) *
        (F (k+1).toNat - F k.toNat)) := by fun_prop
    exact ht.continuousOn.congr (fun _ hx => rinterpolate_cell F k hx)

/-- The affine extension of an integer sequence. -/
noncomputable def interpolate (F : ℕ → ℕ) (x : ℝ) : ℝ :=
  rinterpolate (fun n => (F n : ℝ)) x

theorem interpolate_eq_rinterpolate (F : ℕ → ℕ) :
    interpolate F = rinterpolate (fun n => (F n : ℝ)) := rfl

theorem interpolate_cell (F : ℕ → ℕ) (k : ℤ) {x : ℝ}
    (hx : x ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
    interpolate F x = (F k.toNat : ℝ) + (x - k) *
      ((F (k+1).toNat : ℝ) - F k.toNat) :=
  rinterpolate_cell _ k hx

theorem continuous_interpolate (F : ℕ → ℕ) : Continuous (interpolate F) :=
  continuous_rinterpolate (fun n => (F n : ℝ))

structure IntegerProfile where
  value : ℕ → ℕ
  mono : Monotone value

/-- A monotone real profile whose unit steps are either zero or at least one,
for example an integer profile, or an integer profile divided by a slope
`σ ∈ (0, 1]` with zero or unit integer steps. -/
structure RealProfile where
  value : ℕ → ℝ
  mono : Monotone value
  step : ∀ n, value (n+1) = value n ∨ value n + 1 ≤ value (n+1)

/-- An integer profile as a real profile. -/
def IntegerProfile.toReal (P : IntegerProfile) : RealProfile where
  value n := P.value n
  mono _ _ h := by simp only; exact_mod_cast P.mono h
  step n := by
    rcases eq_or_lt_of_le (P.mono (Nat.le_succ n)) with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by exact_mod_cast h)

theorem IntegerProfile.interpolate_eq (P : IntegerProfile) :
    interpolate P.value = rinterpolate P.toReal.value := rfl

def Yellow (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ Icc a b → f a - a ≤ f x - x

def Teal (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ Icc a b → f b - b ≤ f x - x

def Red (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  StrictMonoOn (fun x => f x - x) (Icc a b)

def Blue (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ Icc a b → f a = f x

def Green (f : ℝ → ℝ) (t a b : ℝ) : Prop :=
  Yellow f a b ∧ b - a ≤ t ∧ f b - b = f a - a

theorem green_teal {f : ℝ → ℝ} {t a b : ℝ} (h : Green f t a b) : Teal f a b :=
  fun _ hx => h.2.2 ▸ h.1 hx

theorem yellow_join {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hY : Yellow f a b) (hZ : Yellow f b c) : Yellow f a c := by
  intro x hx
  rcases le_total x b with h | h
  · exact hY ⟨hx.1, h⟩
  · exact (hY ⟨hab, le_rfl⟩).trans (hZ ⟨h, hx.2⟩)

/-- An ordered endpoint chain, with positive pieces and their colour witnesses. -/
inductive Chain (P : ℝ → ℝ → Prop) : ℝ → ℝ → ℕ → Type where
  | nil (a : ℝ) : Chain P a a 0
  | cons {a b c : ℝ} {n : ℕ} (h : a < b) (p : P a b) (tail : Chain P b c n) :
      Chain P a c (n + 1)

namespace Chain

def endpoints {P : ℝ → ℝ → Prop} {a b : ℝ} {n : ℕ}
    (p : Chain P a b n) : List ℝ :=
  match p with
  | .nil a => [a]
  | .cons (a := a) _ _ tail => a :: tail.endpoints

def append {P : ℝ → ℝ → Prop} {a b c : ℝ} {n m : ℕ}
    (p : Chain P a b n) (q : Chain P b c m) : Chain P a c (m + n) :=
  match p with
  | .nil _ => q
  | .cons h hp t => .cons h hp (t.append q)

def sum {P : ℝ → ℝ → Prop} {a b : ℝ} {n : ℕ}
    (w : ℝ → ℝ → ℝ) (p : Chain P a b n) : ℝ :=
  match p with
  | .nil _ => 0
  | .cons (a := a) (b := b) _ _ tail => w a b + tail.sum w

theorem sum_append {P : ℝ → ℝ → Prop} {a b c : ℝ} {n m : ℕ}
    (w : ℝ → ℝ → ℝ) (p : Chain P a b n) (q : Chain P b c m) :
    (p.append q).sum w = p.sum w + q.sum w := by
  induction p with
  | nil => simp [append, sum]
  | cons h hp t ih => simp [append, sum, ih, add_assoc]

theorem sum_le_span {P : ℝ → ℝ → Prop} {a b : ℝ} {n : ℕ}
    (w : ℝ → ℝ → ℝ) (hw : ∀ a b, a < b → w a b ≤ b - a)
    (p : Chain P a b n) : p.sum w ≤ b - a := by
  induction p with
  | nil => simp [sum]
  | cons h hp t ih =>
    simp only [sum]
    linarith [hw _ _ h]

end Chain

def Admissible (f : ℝ → ℝ) (t a b : ℝ) : Prop :=
  b - a ≤ t ∧ (Yellow f a b ∨ Teal f a b)

theorem two_pieces {f : ℝ → ℝ} {t a b : ℝ}
    (hf : Continuous f) (hab : a ≤ b) (ht : b - a ≤ t) :
    ∃ n ≤ 2, Nonempty (Chain (Admissible f t) a b n) := by
  obtain ⟨c, hc, hm⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hab⟩
    (hf.sub continuous_id).continuousOn
  have hcY : Yellow f c b := fun _ hx => hm ⟨hc.1.trans hx.1, hx.2⟩
  have hcT : Teal f a c := fun _ hx => hm ⟨hx.1, hx.2.trans hc.2⟩
  rcases lt_or_eq_of_le hc.1 with h | h
  · rcases lt_or_eq_of_le hc.2 with k | k
    · exact ⟨2, le_rfl, ⟨.cons h ⟨by linarith [hc.2], Or.inr hcT⟩
          (.cons k ⟨by linarith [hc.1], Or.inl hcY⟩ (.nil b))⟩⟩
    · subst c
      exact ⟨1, by omega, ⟨.cons h ⟨ht, Or.inr hcT⟩ (.nil b)⟩⟩
  · subst c
    rcases lt_or_eq_of_le hab with h' | h'
    · exact ⟨1, by omega, ⟨.cons h' ⟨ht, Or.inl hcY⟩ (.nil b)⟩⟩
    · subst b
      exact ⟨0, by omega, ⟨.nil a⟩⟩

/-- The admissible-partition conclusion holds with 2C pieces for any continuous profile. -/
theorem lemma18_strong {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t)
    (C : ℕ) {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ (C : ℝ) * t) :
    ∃ n ≤ 2 * C, Nonempty (Chain (Admissible f t) a b n) := by
  induction C generalizing a b with
  | zero =>
    have h : b = a := le_antisymm (by simpa using hlen) hab
    subst b
    exact ⟨0, by omega, ⟨.nil a⟩⟩
  | succ C ih =>
    let z := min b (a + t)
    have haz : a ≤ z := le_min hab (by linarith)
    have hzb : z ≤ b := min_le_left _ _
    have hzt : z - a ≤ t := by
      have := min_le_right b (a + t)
      dsimp [z]
      linarith
    have hzlen : b - z ≤ (C : ℝ) * t := by
      have hC : 0 ≤ (C : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht
      dsimp [z]
      rcases min_cases b (a+t) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
      · linarith
      · rw [Nat.cast_succ, add_mul, one_mul] at hlen
        linarith
    obtain ⟨u, hu, ⟨p⟩⟩ := two_pieces hf haz hzt
    obtain ⟨v, hv, ⟨q⟩⟩ := ih hzb hzlen
    exact ⟨v + u, by omega, ⟨p.append q⟩⟩


noncomputable def nonYellow (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  by classical exact if Yellow f a b then 0 else b - a

theorem nonYellow_le (f : ℝ → ℝ) (a b : ℝ) (h : a < b) :
    nonYellow f a b ≤ b - a := by
  unfold nonYellow
  split <;> linarith

theorem yellow_subdivision {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (C : ℕ) {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ (C : ℝ) * t)
    (Y : MonotoneOn (fun x => f x - x) (Icc a b)) :
    ∃ n ≤ C, ∃ p : Chain (Admissible f t) a b n, p.sum (nonYellow f) = 0 := by
  classical
  induction C generalizing a b with
  | zero =>
    have h : b = a := le_antisymm (by simpa using hlen) hab
    subst b
    exact ⟨0, le_rfl, .nil _, rfl⟩
  | succ C ih =>
    by_cases ae : a = b
    · subst b
      exact ⟨0, Nat.zero_le _, .nil _, rfl⟩
    let z := min b (a+t)
    have hz : z ≤ b := min_le_left _ _
    have haz : a < z := lt_min (lt_of_le_of_ne hab ae) (by
      have ht' : 0 < t := lt_of_le_of_ne ht (fun h => ae (le_antisymm hab (by simpa [← h] using hlen)))
      linarith)
    have hshort : z - a ≤ t := by
      have := min_le_right b (a+t)
      dsimp [z]
      linarith
    have htail : b - z ≤ (C : ℝ) * t := by
      have hC : 0 ≤ (C : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht
      dsimp [z]
      rcases min_cases b (a+t) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
      · linarith
      · rw [Nat.cast_succ, add_mul, one_mul] at hlen
        linarith
    have hY : Yellow f a z := fun _ hx =>
      Y ⟨le_rfl, hab⟩ ⟨hx.1, hx.2.trans hz⟩ hx.1
    obtain ⟨n, hn, p, hp⟩ := ih hz htail
      (fun _ hx _ hy h => Y ⟨haz.le.trans hx.1,hx.2⟩ ⟨haz.le.trans hy.1,hy.2⟩ h)
    refine ⟨n+1, Nat.succ_le_succ hn, .cons haz ⟨hshort, Or.inl hY⟩ p, ?_⟩
    simp [Chain.sum, hp, nonYellow, hY]

/-- Numeric part of Lemma 21 with the yellow tail supplied by the colour analysis. -/
theorem lemma21_of_monotone_tail {f : ℝ → ℝ} {a r t s : ℝ} (C : ℕ)
    (hf : Continuous f) (ha : 0 ≤ a) (har : a ≤ r) (ht : 0 ≤ t)
    (hlen : r ≤ (C : ℝ) * t) (hs : a ≤ s)
    (Y : MonotoneOn (fun x => f x - x) (Icc a r)) :
    ∃ n ≤ 3*C, ∃ p : Chain (Admissible f t) 0 r n, p.sum (nonYellow f) ≤ s := by
  obtain ⟨m, hm, ⟨p⟩⟩ := lemma18_strong hf ht C ha (by linarith : a - 0 ≤ (C:ℝ)*t)
  obtain ⟨n, hn, q, hq⟩ := yellow_subdivision ht C har (by linarith) Y
  refine ⟨n+m, by omega, p.append q, ?_⟩
  rw [Chain.sum_append, hq, add_zero]
  have h := p.sum_le_span (nonYellow f) (nonYellow_le f)
  linarith

/-- Auxiliary finite profile with slopes 2, 0, then 2 forever. -/
noncomputable def obstruction (x : ℝ) : ℝ :=
  if x ≤ 1 then 2*x else if x ≤ 2 then 2 else 2*x-2

theorem obstruction_green_cross {a b : ℝ} (_ha : 0 ≤ a) (hb : b ≤ 2) (h : a < b)
    (G : Green obstruction 1 a b) : a < 1 ∧ 1 < b := by
  have E := G.2.2
  unfold obstruction at E
  split_ifs at E <;> constructor <;> linarith

theorem obstruction_no_green_pair {a b c : ℝ} (ha : 0 ≤ a) (hc : c ≤ 2)
    (h₁ : a < b) (h₂ : b < c) :
    ¬(Green obstruction 1 a b ∧ Green obstruction 1 b c) := by
  rintro ⟨G,H⟩
  have h := obstruction_green_cross ha (h₂.le.trans hc) h₁ G
  have k := obstruction_green_cross (ha.trans h₁.le) hc h₂ H
  linarith

theorem obstruction_certificate :
    Red obstruction 0 (1/2) ∧ Green obstruction 1 (1/2) (3/2) ∧
      Blue obstruction (3/2) 2 := by
  refine ⟨?_, ⟨?_, by norm_num, ?_⟩, ?_⟩
  · intro a ha b hb hab
    have la : a ≤ 1 := by linarith [ha.2]
    have lb : b ≤ 1 := by linarith [hb.2]
    dsimp [obstruction]
    simp only [ite_eq_left la, ite_eq_left lb]
    linarith
  · intro x hx
    have h : x ≤ 2 := by linarith [hx.2]
    norm_num [obstruction, h]
    split_ifs <;> linarith [hx.1, hx.2]
  · norm_num [obstruction]
  · intro x hx
    have h : ¬ x ≤ 1 := by linarith [hx.1]
    norm_num [obstruction, h, hx.2]

noncomputable def greenLength (f : ℝ → ℝ) (t a b : ℝ) : ℝ := by
  classical exact if Green f t a b then b-a else 0

theorem nonneg_greenLength (f : ℝ → ℝ) (t a b : ℝ) (h : a < b) :
    0 ≤ greenLength f t a b := by
  unfold greenLength
  split <;> linarith

theorem greenSum_nonneg {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ}
    (p : Chain (Admissible f t) a b n) :
    0 ≤ p.sum (greenLength f t) := by
  induction p with
  | nil => simp [Chain.sum]
  | cons hab hP tail ih =>
    exact add_nonneg (nonneg_greenLength _ _ _ _ hab) ih

def GreenPiece (f : ℝ → ℝ) (t a b : ℝ) : Prop :=
  Green f t a b

def Chain.mapPred {P Q : ℝ → ℝ → Prop} {a b : ℝ} {n : ℕ}
    (map : ∀ ⦃x y⦄, P x y → Q x y) (p : Chain P a b n) : Chain Q a b n :=
  match p with
  | .nil a => .nil a
  | .cons h hp tail => .cons h (map hp) (tail.mapPred map)

theorem greenChain_sum {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ}
    (p : Chain (GreenPiece f t) a b n) :
    (p.mapPred (fun {_ _} h => ⟨h.2.1, Or.inl h.1⟩) :
        Chain (Admissible f t) a b n).sum (greenLength f t) = b-a := by
  induction p with
  | nil => simp [Chain.mapPred, Chain.sum]
  | cons hab hp p ih =>
    have H : Green f t _ _ := hp
    simp [Chain.mapPred, Chain.sum, greenLength, H]
    linarith

/-- Extending a one-piece or two-piece green witness; no false two-piece assertion. -/
theorem complete_green_witness {f : ℝ → ℝ} {t r a b : ℝ} {k : ℕ}
    (hf : Continuous f) (ht : 0 ≤ t) (C : ℕ) (hC : r ≤ C*t)
    (ha : 0 ≤ a) (hb : b ≤ r) (hab : a ≤ b) (hgreen : t ≤ b-a)
    (hk : k ≤ 2) (middle : Chain (GreenPiece f t) a b k) :
    ∃ n ≤ 6*C+2, ∃ p : Chain (Admissible f t) 0 r n,
      t ≤ p.sum (greenLength f t) := by
  obtain ⟨m, hm, ⟨p⟩⟩ := lemma18_strong hf ht C ha (by linarith)
  obtain ⟨n, hn, ⟨q⟩⟩ := lemma18_strong hf ht C hb (by linarith)
  let g : Chain (Admissible f t) a b k := middle.mapPred (fun {_ _} w => ⟨w.2.1, Or.inl w.1⟩)
  refine ⟨n+(k+m), by omega, (p.append g).append q, ?_⟩
  rw [Chain.sum_append, Chain.sum_append]
  have e : g.sum (greenLength f t) = b-a := greenChain_sum middle
  linarith [greenSum_nonneg p, greenSum_nonneg q]

theorem one_or_two_green {f : ℝ → ℝ} {t a b c : ℝ}
    (h₁ : a < b) (g₁ : Green f t a b)
    (H : t ≤ b-a ∨ (b < c ∧ Green f t b c ∧ t ≤ c-a)) :
    ∃ d k, a ≤ d ∧ t ≤ d-a ∧ k ≤ 2 ∧ Nonempty (Chain (GreenPiece f t) a d k) := by
  rcases H with h | ⟨h₂,g₂,h⟩
  · exact ⟨b,1,h₁.le,h,by omega,⟨.cons h₁ g₁ (.nil b)⟩⟩
  · exact ⟨c,2,h₁.le.trans h₂.le,h,le_rfl,⟨.cons h₁ g₁ (.cons h₂ g₂ (.nil c))⟩⟩

def obstructionValues : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 => 2*(n + 1)

theorem obstructionValues_mono : Monotone obstructionValues := by
  apply monotone_nat_of_le_succ
  rintro (_|_|n) <;> simp [obstructionValues]

theorem obstruction_integer_profile {x : ℝ} (h : 0 ≤ x) :
    interpolate obstructionValues x = obstruction x := by
  rw [interpolate_cell _ ⌊x⌋ ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩]
  have hn : (0:ℤ) ≤ ⌊x⌋ := Int.floor_nonneg.2 h
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le hn
  rw [hk]
  have hkl : (k:ℝ) ≤ x := by exact_mod_cast hk ▸ (Int.floor_le x)
  have hku : x < (k:ℝ)+1 := by exact_mod_cast hk ▸ (Int.lt_floor_add_one x)
  rw [← Int.natCast_succ, Int.toNat_natCast, Int.toNat_natCast, Int.cast_natCast]
  rcases k with (_|_|k)
  · have h₁ : x ≤ 1 := by simpa using hku.le
    norm_num [obstruction, h₁, obstructionValues]
    ring
  · have h₁ : 1 ≤ x := by simpa using hkl
    have h₂ : x ≤ 2 := by norm_num at hku; linarith
    norm_num [obstruction, obstructionValues, h₂]
    intro h₃
    linarith
  · push_cast at hkl
    have h₂ : 2 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h₁ : ¬ x ≤ 1 := by linarith
    simp [obstructionValues, obstruction, h₁]
    split_ifs <;> linarith

theorem real_cell_colours (P : RealProfile) {t : ℝ} (ht : 1 ≤ t)
    (n : ℕ) :
    Red (rinterpolate P.value) n ((n:ℝ)+1) ∨ Blue (rinterpolate P.value) n ((n:ℝ)+1) ∨
      Green (rinterpolate P.value) t n ((n:ℝ)+1) := by
  have cell : ∀ {x : ℝ}, x ∈ Icc (n:ℝ) ((n:ℝ)+1) →
      rinterpolate P.value x = P.value n + (x-n) * (P.value (n+1) - P.value n) := by
    intro x hx
    have E := rinterpolate_cell P.value (n:ℤ) (by exact_mod_cast hx)
    rw [← Int.natCast_succ, Int.toNat_natCast, Int.toNat_natCast, Int.cast_natCast] at E
    exact E
  have left : (n:ℝ) ∈ Icc (n:ℝ) ((n:ℝ)+1) := ⟨le_rfl, by linarith⟩
  have right : (n:ℝ)+1 ∈ Icc (n:ℝ) ((n:ℝ)+1) := ⟨by linarith, le_rfl⟩
  rcases P.step n with h0 | h1
  · exact Or.inr (Or.inl (fun _ hx => by
      rw [cell hx, cell left, h0]; ring))
  rcases eq_or_lt_of_le h1 with h1 | h2
  · right; right
    have m : P.value (n+1) - P.value n = 1 := by rw [← h1]; ring
    refine ⟨?_, by linarith, ?_⟩
    · intro x hx
      rw [cell hx, cell left, m]
      linarith
    · rw [cell right, cell left, m]
      ring
  · left
    intro a ha b hb hab
    change rinterpolate P.value a - a < rinterpolate P.value b - b
    rw [cell ha, cell hb]
    nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < P.value (n+1) - P.value n - 1 by linarith)]

theorem integer_cell_colours (P : IntegerProfile) {t : ℝ} (ht : 1 ≤ t)
    (n : ℕ) :
    Red (interpolate P.value) n ((n:ℝ)+1) ∨ Blue (interpolate P.value) n ((n:ℝ)+1) ∨
      Green (interpolate P.value) t n ((n:ℝ)+1) :=
  real_cell_colours P.toReal ht n

/-- A short red--green--blue bridge can be strictly enlarged on both sides. -/
theorem enlarge_rgb {f : ℝ → ℝ} {t a b c d : ℝ}
    (hf : Continuous f) (hab : a < b) (_hbc : b ≤ c) (hcd : c < d)
    (R : Red f a b) (G : Green f t b c) (B : Blue f c d)
    (hshort : c-b < t) :
    ∃ u v, a ≤ u ∧ u < b ∧ c < v ∧ v ≤ d ∧ Green f t u v := by
  let g := fun x => f x - x
  let e := min ((b-a)/2) ((t-(c-b))/4)
  have he : 0 < e := by dsimp [e]; exact lt_min (by linarith) (by linarith)
  have he1 : e ≤ (b-a)/2 := min_le_left _ _
  have he2 : e ≤ (t-(c-b))/4 := min_le_right _ _
  let w := b-e
  have haw : a ≤ w := by dsimp [w]; linarith
  have hwb : w < b := by dsimp [w]; linarith
  have gap : g w < g b := R ⟨haw,hwb.le⟩ ⟨hab.le,le_rfl⟩ hwb
  let z := min ((g b-g w)/2) (min ((d-c)/2) e)
  have hz : 0 < z := by
    dsimp [z]
    exact lt_min (by linarith) (lt_min (by linarith) he)
  have hz1 : z ≤ (g b-g w)/2 := min_le_left _ _
  have hz2 : z ≤ (d-c)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hz3 : z ≤ e := (min_le_right _ _).trans (min_le_right _ _)
  let v := c+z
  have hcv : c < v := by dsimp [v]; linarith
  have hvd : v ≤ d := by dsimp [v]; linarith
  have Bv := B ⟨hcv.le,hvd⟩
  have gv : g v = g b - z := by
    have ge : g c = g b := G.2.2
    change f v-v = g b-z
    rw [← ge, ← Bv]
    dsimp [g,v]
    ring
  have gwv : g w ≤ g v := by linarith
  have gvb : g v < g b := by linarith
  obtain ⟨u,hu,hgu⟩ := intermediate_value_Icc hwb.le
    (hf.sub continuous_id).continuousOn (show g v ∈ Icc (g w) (g b) from ⟨gwv,gvb.le⟩)
  change g u = g v at hgu
  have hub : u < b := by
    by_contra! hh
    have eq : u = b := le_antisymm hu.2 hh
    rw [eq] at hgu
    exact gvb.ne hgu.symm
  refine ⟨u,v,haw.trans hu.1,hub,hcv,hvd,⟨?_,?_,hgu.symm⟩⟩
  · intro x hx
    change g u ≤ g x
    by_cases hxb : x ≤ b
    · exact R.monotoneOn ⟨haw.trans hu.1,hub.le⟩
        ⟨haw.trans (hu.1.trans hx.1),hxb⟩ hx.1
    by_cases hxc : x ≤ c
    · exact (hgu ▸ gvb.le).trans (G.1 ⟨le_of_not_ge hxb,hxc⟩)
    have Bx := B ⟨le_of_not_ge hxc,hx.2.trans hvd⟩
    rw [hgu]
    change f v-v ≤ f x-x
    linarith [hx.2]
  · have heq : w = b-e := rfl
    have hvq : v = c+z := rfl
    linarith [hu.1]

theorem observation19 {f : ℝ → ℝ} {t a b c : ℝ}
    (hf : Continuous f) (ht : 0 < t) (hab : a < b) (hbc : b < c)
    (R : Red f a b) (B : Blue f b c) :
    ∃ u v, a ≤ u ∧ u < b ∧ b < v ∧ v ≤ c ∧ Green f t u v := by
  have GG : Green f t b b :=
    ⟨fun _ hx => by have := le_antisymm hx.2 hx.1; subst_vars; exact le_rfl,
      by linarith, rfl⟩
  exact enlarge_rgb hf hab le_rfl hbc R GG B (by linarith)

theorem green_join {f : ℝ → ℝ} {t a b c : ℝ} (hab : a ≤ b)
    (G : Green f t a b) (H : Green f t b c) (hlen : c-a ≤ t) :
    Green f t a c :=
  ⟨yellow_join hab G.1 H.1, hlen, H.2.2.trans G.2.2⟩


end EffectiveDimension.Distance.ProfilePartitionInteger
