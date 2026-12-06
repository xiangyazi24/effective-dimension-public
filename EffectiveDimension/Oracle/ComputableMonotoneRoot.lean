/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Oracle.ComputableRationalPower

/-!
# Effective roots of strictly decreasing computable families

If `g : ℚ → ℝ` is an oracle-computable family that decreases on `[a, b]` with a positive rational
modulus, and the rational sign test `s < d ↔ c < g s` locates a real `d`, then `d` is computable
relative to the same oracle. The bisection compares rational approximations of `g` at the midpoint
with `c` against an error band; inside the band the modulus bounds the distance to `d`. Used for
the similarity dimension in Lutz–Mayordomo (2008), Lemma 6.5.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability

private theorem rationalHalfPower_computable :
    Computable (fun n : ℕ => ((2 : ℚ)⁻¹) ^ n) := by
  have hs : Computable (fun z : ℕ × (ℕ × ℚ) => z.2.2) :=
    (Computable.snd : Computable (Prod.snd : ℕ × ℚ → ℚ)).comp
      (Computable.snd :
        Computable (Prod.snd : ℕ × (ℕ × ℚ) → ℕ × ℚ))
  have hstep := computable₂_ratMul.comp
    (Computable.const ((2 : ℚ)⁻¹)) hs
  have h := Computable.nat_rec Computable.id
    (Computable.const (1 : ℚ)) hstep.to₂
  refine h.of_eq ?_
  intro n
  change Nat.rec (1 : ℚ)
    (fun _ x => (2 : ℚ)⁻¹ * x) n = (2 : ℚ)⁻¹ ^ n
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        Nat.rec (1 : ℚ) (fun _ x => (2 : ℚ)⁻¹ * x) (n + 1) =
            (2 : ℚ)⁻¹ * Nat.rec (1 : ℚ)
              (fun _ x => (2 : ℚ)⁻¹ * x) n := by rfl
        _ = (2 : ℚ)⁻¹ * ((2 : ℚ)⁻¹) ^ n := by rw [ih]
        _ = ((2 : ℚ)⁻¹) ^ (n + 1) := by rw [pow_succ]; ring

private def strictAntiBisectionStep
    (v : ℚ × ℕ → ℚ) (c : ℚ) (k : ℕ)
    (s : ℚ × ℚ) : ℚ × ℚ :=
  if v (((s.1 + s.2) * (2 : ℚ)⁻¹), k) ≤ c then
    (s.1, (s.1 + s.2) * (2 : ℚ)⁻¹)
  else
    ((s.1 + s.2) * (2 : ℚ)⁻¹, s.2)

private def strictAntiBisectionBracket
    (v : ℚ × ℕ → ℚ) (a b c : ℚ)
    (k n : ℕ) : ℚ × ℚ :=
  Nat.rec (a, b)
    (fun _ s => strictAntiBisectionStep v c k s) n

private theorem strictAntiBisectionStep_computable
    (O : Set ℕ) (v : ℚ × ℕ → ℚ)
    (hv : ComputableIn {charOracle O} v) (c : ℚ) :
    ComputableIn {charOracle O}
      (fun z : ℕ × (ℚ × ℚ) =>
        strictAntiBisectionStep v c z.1 z.2) := by
  have hk := (Computable.fst :
    Computable (Prod.fst : ℕ × (ℚ × ℚ) → ℕ))
  have hs := (Computable.snd :
    Computable (Prod.snd : ℕ × (ℚ × ℚ) → ℚ × ℚ))
  have hl := (Computable.fst :
    Computable (Prod.fst : ℚ × ℚ → ℚ)).comp hs
  have hu := (Computable.snd :
    Computable (Prod.snd : ℚ × ℚ → ℚ)).comp hs
  have hm := computable₂_ratMul.comp
    (computable₂_ratAdd.comp hl hu)
    (Computable.const ((2 : ℚ)⁻¹))
  have heval := hv.comp ((hm.pair hk).computableIn)
  have hle : Computable₂ (fun x y : ℚ => decide (x ≤ y)) :=
    ComputableReals.primrec_ratLe.decide.to_comp
  have htest := hle.computableIn₂.comp heval
    ((Computable.const c).computableIn)
  exact (PartrecIn.cond htest
      ((hl.pair hm).computableIn (O := {charOracle O})).partrecIn
      ((hm.pair hu).computableIn (O := {charOracle O})).partrecIn).of_eq
    fun z => by
      by_cases hcmp :
          v (((z.2.1 + z.2.2) * (2 : ℚ)⁻¹), z.1) ≤ c
      · simp [strictAntiBisectionStep, hcmp]
      · simp [strictAntiBisectionStep, hcmp]

private theorem strictAntiBisectionBracket_computable
    (O : Set ℕ) (v : ℚ × ℕ → ℚ)
    (hv : ComputableIn {charOracle O} v)
    (a b c : ℚ) (K M : ℕ) :
    ComputableIn {charOracle O}
      (fun p : ℕ =>
        strictAntiBisectionBracket v a b c
          (p + K + 2) (M + p + 2)) := by
  have hcount := (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const M) Primrec.id)
    (Primrec.const 2)).to_comp
  have hprec := (Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const K))
    (Primrec.const 2)).to_comp
  have hp := (Computable.fst :
    Computable (Prod.fst : ℕ × (ℕ × (ℚ × ℚ)) → ℕ))
  have hs := (Computable.snd :
    Computable (Prod.snd :
      ℕ × (ℕ × (ℚ × ℚ)) → ℕ × (ℚ × ℚ)))
  have hstate := (Computable.snd :
    Computable (Prod.snd : ℕ × (ℚ × ℚ) → ℚ × ℚ)).comp hs
  have harg := (hprec.comp hp).pair hstate
  have hstep :=
    (strictAntiBisectionStep_computable O v hv c).comp
      (harg.computableIn (O := {charOracle O}))
  have hrec := ComputableIn.nat_rec hcount.computableIn
    (ComputableIn.const (a, b)) hstep.to₂
  exact hrec.of_eq fun _ => rfl

private theorem strictAntiBisectionStep_enclosure
    (v : ℚ × ℕ → ℚ) (g : ℚ → ℝ)
    (a b c μ : ℚ) (d : ℝ)
    (hmod : ∀ s t : ℚ, a ≤ s → s < t → t ≤ b →
      (μ : ℝ) * (t - s) ≤ g s - g t)
    (hd : (a : ℝ) ≤ d ∧ d ≤ (b : ℝ))
    (hroot : ∀ s : ℚ, a ≤ s → s ≤ b →
      ((s : ℝ) < d ↔ (c : ℝ) < g s))
    (herr : ∀ s p, |(v (s, p) : ℝ) - g s| <
      (2 : ℝ)⁻¹ ^ p)
    (k : ℕ) (e : ℚ) (he : 0 < e)
    (hprec : (2 : ℝ)⁻¹ ^ k < (μ : ℝ) * (e : ℝ))
    (l u : ℚ) (hal : a ≤ l) (hub : u ≤ b)
    (hlu : l ≤ u)
    (hlo : (l : ℝ) ≤ d + (e : ℝ))
    (hhi : d ≤ (u : ℝ) + (e : ℝ)) :
    a ≤ (strictAntiBisectionStep v c k (l, u)).1 ∧
      (strictAntiBisectionStep v c k (l, u)).1 ≤
        (strictAntiBisectionStep v c k (l, u)).2 ∧
      (strictAntiBisectionStep v c k (l, u)).2 ≤ b ∧
      ((strictAntiBisectionStep v c k (l, u)).1 : ℝ) ≤
        d + (e : ℝ) ∧
      d ≤ ((strictAntiBisectionStep v c k (l, u)).2 : ℝ) +
        (e : ℝ) ∧
      (strictAntiBisectionStep v c k (l, u)).2 -
        (strictAntiBisectionStep v c k (l, u)).1 =
          (u - l) * (2 : ℚ)⁻¹ := by
  let m : ℚ := (l + u) * (2 : ℚ)⁻¹
  have hml : l ≤ m := by dsimp [m]; linarith only [hlu]
  have hmu : m ≤ u := by dsimp [m]; linarith only [hlu]
  have ham : a ≤ m := hal.trans hml
  have hmb : m ≤ b := hmu.trans hub
  by_cases hcmp : v (m, k) ≤ c
  · have hcmpMid :
        v (((l + u) * (2 : ℚ)⁻¹), k) ≤ c := by
      simpa only [m] using hcmp
    simp only [strictAntiBisectionStep, hcmpMid, ↓reduceIte]
    change
      a ≤ l ∧ l ≤ m ∧ m ≤ b ∧
        (l : ℝ) ≤ d + (e : ℝ) ∧
        d ≤ (m : ℝ) + (e : ℝ) ∧
        m - l = (u - l) * (2 : ℚ)⁻¹
    refine ⟨hal, hml, hmb, hlo, ?_, by dsimp [m]; ring⟩
    by_contra hn
    have hfar : (m : ℝ) + (e : ℝ) < d := lt_of_not_ge hn
    have hfar' : ((m + e : ℚ) : ℝ) < d := by
      simpa only [Rat.cast_add] using hfar
    have hmt : m < m + e := by linarith only [he]
    have hat : a ≤ m + e := ham.trans hmt.le
    have htb : m + e ≤ b := by
      have htb' : ((m + e : ℚ) : ℝ) ≤ (b : ℝ) :=
        hfar'.le.trans hd.2
      exact_mod_cast htb'
    have hgt : (c : ℝ) < g (m + e) :=
      (hroot (m + e) hat htb).mp hfar'
    have hmod' : (μ : ℝ) * (e : ℝ) ≤ g m - g (m + e) := by
      convert hmod m (m + e) ham hmt htb using 1
      push_cast; ring
    have happrox := (abs_lt.mp (herr m k)).1
    have hcmp' : (v (m, k) : ℝ) ≤ (c : ℝ) := by
      exact_mod_cast hcmp
    linarith only [hmod', hgt, happrox, hcmp', hprec]
  · have hcmpMid :
        ¬ v (((l + u) * (2 : ℚ)⁻¹), k) ≤ c := by
      simpa only [m] using hcmp
    simp only [strictAntiBisectionStep, hcmpMid, ↓reduceIte]
    change
      a ≤ m ∧ m ≤ u ∧ u ≤ b ∧
        (m : ℝ) ≤ d + (e : ℝ) ∧
        d ≤ (u : ℝ) + (e : ℝ) ∧
        u - m = (u - l) * (2 : ℚ)⁻¹
    refine ⟨ham, hmu, hub, ?_, hhi, by dsimp [m]; ring⟩
    by_contra hn
    have hfar : d + (e : ℝ) < (m : ℝ) := lt_of_not_ge hn
    have hfar' : d < (m : ℝ) - (e : ℝ) := by
      linarith only [hfar]
    have htfar : d < ((m - e : ℚ) : ℝ) := by
      simpa only [Rat.cast_sub] using hfar'
    have hta : a ≤ m - e := by
      have hta' : (a : ℝ) ≤ ((m - e : ℚ) : ℝ) :=
        hd.1.trans htfar.le
      exact_mod_cast hta'
    have htm : m - e < m := by linarith only [he]
    have htb : m - e ≤ b := (htm.le.trans hmb)
    have hgt : g (m - e) ≤ (c : ℝ) := by
      apply le_of_not_gt
      intro hgt'
      have hcontr : ((m - e : ℚ) : ℝ) < d :=
        (hroot (m - e) hta htb).mpr hgt'
      exact (not_lt.mpr htfar.le) hcontr
    have hmod' : (μ : ℝ) * (e : ℝ) ≤ g (m - e) - g m := by
      convert hmod (m - e) m hta htm hmb using 1
      push_cast; ring
    have happrox := (abs_lt.mp (herr m k)).2
    have hcmp' : (c : ℝ) < (v (m, k) : ℝ) := by
      exact_mod_cast (lt_of_not_ge hcmp)
    linarith only [hmod', hgt, happrox, hcmp', hprec]

private theorem strictAntiBisectionBracket_enclosure
    (v : ℚ × ℕ → ℚ) (g : ℚ → ℝ)
    (a b c μ : ℚ) (d : ℝ) (hab : a < b)
    (hmod : ∀ s t : ℚ, a ≤ s → s < t → t ≤ b →
      (μ : ℝ) * (t - s) ≤ g s - g t)
    (hd : (a : ℝ) ≤ d ∧ d ≤ (b : ℝ))
    (hroot : ∀ s : ℚ, a ≤ s → s ≤ b →
      ((s : ℝ) < d ↔ (c : ℝ) < g s))
    (herr : ∀ s p, |(v (s, p) : ℝ) - g s| <
      (2 : ℝ)⁻¹ ^ p)
    (k : ℕ) (e : ℚ) (he : 0 < e)
    (hprec : (2 : ℝ)⁻¹ ^ k < (μ : ℝ) * (e : ℝ))
    (n : ℕ) :
    a ≤ (strictAntiBisectionBracket v a b c k n).1 ∧
      (strictAntiBisectionBracket v a b c k n).1 ≤
        (strictAntiBisectionBracket v a b c k n).2 ∧
      (strictAntiBisectionBracket v a b c k n).2 ≤ b ∧
      ((strictAntiBisectionBracket v a b c k n).1 : ℝ) ≤
        d + (e : ℝ) ∧
      d ≤ ((strictAntiBisectionBracket v a b c k n).2 : ℝ) +
        (e : ℝ) ∧
      (strictAntiBisectionBracket v a b c k n).2 -
        (strictAntiBisectionBracket v a b c k n).1 =
          (b - a) * (2 : ℚ)⁻¹ ^ n := by
  induction n with
  | zero =>
      have hzero :
          strictAntiBisectionBracket v a b c k 0 = (a, b) := rfl
      simp only [hzero]
      have heR : (0 : ℝ) ≤ (e : ℝ) := by
        exact_mod_cast he.le
      refine ⟨le_rfl, hab.le, le_rfl, ?_, ?_, by simp⟩
      · exact hd.1.trans (le_add_of_nonneg_right heR)
      · exact hd.2.trans (le_add_of_nonneg_right heR)
  | succ n ih =>
      rcases ih with ⟨hal, hlu, hub, hlo, hhi, hw⟩
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
        strictAntiBisectionStep_enclosure v g a b c μ d
          hmod hd hroot herr k e he hprec
          (strictAntiBisectionBracket v a b c k n).1
          (strictAntiBisectionBracket v a b c k n).2
          hal hub hlu hlo hhi
      refine ⟨h₁, h₂, h₃, h₄, h₅, ?_⟩
      rw [hw] at h₆
      simpa only [strictAntiBisectionBracket, pow_succ, mul_assoc] using h₆

private theorem natural_add_one_le_two_pow (n : ℕ) :
    (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      simp only [Nat.cast_succ, pow_succ]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith only [ih, hn]

/-- A real specified as the rational sign threshold of an oracle-computable
strongly decreasing family is oracle-computable. The positive rational lower
slope gives an effective inverse modulus even without a continuous extension
of the family to real arguments.
Lutz–Mayordomo (2008), Theorem 4.6, effective root selection. -/
theorem computableRealIn_root_of_strictAnti
    (O : Set ℕ) (g : ℚ → ℝ)
    (hg : IsComputableRealFamilyIn O g)
    (a b c μ : ℚ) (hab : a < b) (hμ : 0 < μ)
    (hmod : ∀ s t : ℚ, a ≤ s → s < t → t ≤ b →
      (μ : ℝ) * (t - s) ≤ g s - g t)
    (ha : (c : ℝ) < g a) (hb : g b < c)
    (d : ℝ) (hd : a ≤ d ∧ d ≤ b)
    (hroot : ∀ s : ℚ, a ≤ s → s ≤ b →
      ((s : ℝ) < d ↔ (c : ℝ) < g s)) :
    IsComputableRealIn O d := by
  obtain ⟨v, hv, herr⟩ := hg
  have hleft : (a : ℝ) < d :=
    (hroot a le_rfl hab.le).mpr ha
  have hright : d ≤ (b : ℝ) := by
    by_contra hnot
    have hlt : (b : ℝ) < d := lt_of_not_ge hnot
    have hgt : (c : ℝ) < g b :=
      (hroot b hab.le le_rfl).mp hlt
    linarith only [hb, hgt]
  have hbounds : (a : ℝ) ≤ d ∧ d ≤ (b : ℝ) := by
    constructor
    · linarith only [hd.1, hleft]
    · linarith only [hd.2, hright]
  have hμR : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast hμ
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one
    hμR (by norm_num : (2 : ℝ)⁻¹ < 1)
  obtain ⟨M, hM⟩ := exists_nat_gt ((b : ℝ) - (a : ℝ))
  have hB : (b : ℝ) - (a : ℝ) ≤ (2 : ℝ) ^ M := by
    have hMpow := natural_add_one_le_two_pow M
    linarith only [hM, hMpow]
  have hbracket :=
    strictAntiBisectionBracket_computable O v hv a b c K M
  have hout :=
    (Computable.fst :
      Computable (Prod.fst : ℚ × ℚ → ℚ)).computableIn.comp hbracket
  refine ⟨fun z : Unit × ℕ =>
      (strictAntiBisectionBracket v a b c
        (z.2 + K + 2) (M + z.2 + 2)).1, ?_, ?_⟩
  · have h := hout.comp
      (Computable.snd :
        Computable (Prod.snd : Unit × ℕ → ℕ)).computableIn
    exact h.of_eq fun _ => rfl
  · intro i p
    change |((strictAntiBisectionBracket v a b c
      (p + K + 2) (M + p + 2)).1 : ℝ) - d| <
        (2 : ℝ)⁻¹ ^ p
    have he : (0 : ℚ) < (2 : ℚ)⁻¹ ^ (p + 2) := by positivity
    have heCast :
        ((((2 : ℚ)⁻¹ ^ (p + 2) : ℚ)) : ℝ) =
          (2 : ℝ)⁻¹ ^ (p + 2) := by
      push_cast; norm_num
    have hprecision :
        (2 : ℝ)⁻¹ ^ (p + K + 2) <
          (μ : ℝ) * ((((2 : ℚ)⁻¹ ^ (p + 2) : ℚ)) : ℝ) := by
      calc
        (2 : ℝ)⁻¹ ^ (p + K + 2) =
            (2 : ℝ)⁻¹ ^ (p + 2) * (2 : ℝ)⁻¹ ^ K := by
              rw [show p + K + 2 = (p + 2) + K by omega, pow_add]
        _ < (2 : ℝ)⁻¹ ^ (p + 2) * (μ : ℝ) :=
          mul_lt_mul_of_pos_left hK (by positivity)
        _ = (μ : ℝ) * ((((2 : ℚ)⁻¹ ^ (p + 2) : ℚ)) : ℝ) := by
          rw [heCast]
          ring
    obtain ⟨_, _, _, hlo, hhi, hw⟩ :=
      strictAntiBisectionBracket_enclosure v g a b c μ d hab
        hmod hbounds hroot herr (p + K + 2)
        ((2 : ℚ)⁻¹ ^ (p + 2)) he hprecision (M + p + 2)
    rw [heCast] at hlo hhi
    have hwidth :
        ((strictAntiBisectionBracket v a b c
          (p + K + 2) (M + p + 2)).2 : ℝ) -
        ((strictAntiBisectionBracket v a b c
          (p + K + 2) (M + p + 2)).1 : ℝ) ≤
          (2 : ℝ)⁻¹ ^ (p + 2) := by
      have hw' :
          ((strictAntiBisectionBracket v a b c
            (p + K + 2) (M + p + 2)).2 : ℝ) -
          ((strictAntiBisectionBracket v a b c
            (p + K + 2) (M + p + 2)).1 : ℝ) =
            ((b : ℝ) - (a : ℝ)) *
              (2 : ℝ)⁻¹ ^ (M + p + 2) := by
        have hwcast := congrArg (fun z : ℚ => (z : ℝ)) hw
        push_cast at hwcast
        simpa using hwcast
      rw [hw']
      calc
        ((b : ℝ) - (a : ℝ)) *
            (2 : ℝ)⁻¹ ^ (M + p + 2) ≤
          (2 : ℝ) ^ M * (2 : ℝ)⁻¹ ^ (M + p + 2) :=
            mul_le_mul_of_nonneg_right hB (by positivity)
        _ = (2 : ℝ)⁻¹ ^ (p + 2) := by
          rw [show M + p + 2 = M + (p + 2) by omega, pow_add]
          calc
            (2 : ℝ) ^ M *
                ((2 : ℝ)⁻¹ ^ M * (2 : ℝ)⁻¹ ^ (p + 2)) =
              ((2 : ℝ) ^ M * (2 : ℝ)⁻¹ ^ M) *
                (2 : ℝ)⁻¹ ^ (p + 2) := by ring
            _ = ((2 : ℝ) * (2 : ℝ)⁻¹) ^ M *
                (2 : ℝ)⁻¹ ^ (p + 2) := by rw [mul_pow]
            _ = (2 : ℝ)⁻¹ ^ (p + 2) := by norm_num
    have hscale :
        (2 : ℝ)⁻¹ ^ (p + 2) = (2 : ℝ)⁻¹ ^ p / 4 := by
      norm_num [pow_add]; ring
    have hpositive : 0 < (2 : ℝ)⁻¹ ^ p := by positivity
    apply abs_lt.mpr
    constructor <;>
      linarith only [hlo, hhi, hwidth, hscale, hpositive]

end Kolmogorov.PointToSet
