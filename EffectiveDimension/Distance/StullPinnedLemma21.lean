/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionOrdered
import EffectiveDimension.Projections.UniformProjectionGrowth

/-!
# Stull, pinned distances, Lemma 21 (printed form)

D. M. Stull, *Pinned distance sets using effective dimension*, arXiv:2207.12501v2,
Section 3.3, Lemma 21.

> Let `x ∈ ℝ²`, `C ∈ ℕ`, `t, r ∈ ℕ` with `dim(x) > 1`, `t ≥ r/C`, and `r` sufficiently
> large. If `P̂` contains no red–green–blue sequences, then there is a `3C`-admissible
> partition `𝒫` of `[0, r]` such that `∑_{I ∈ 𝒫 \ 𝒴} |I| ≤ s` for some constant `s`
> depending only on `x`.

Here `f` is the piecewise-linear interpolation of `n ↦ K_n(x)`, the colours are those
of Section 3.3 (`Red`, `Green`, `Blue`, `Yellow`), and `P̂` is the canonical partition of
`[0, r]` into red, green and blue intervals. We prove the conclusion for **every**
partition of `[0, r]` into red, green and blue intervals without a red–green–blue
sequence (`ColoredPartition`, `ColoredPartition.HasRGB`), which contains the canonical
`P̂` as a special case.
-/

open Set

namespace EffectiveDimension.Distance.ProfilePartitionInteger

/-- A partition of `[a, b]` into positive red, green and blue intervals, in order. -/
inductive ColoredPartition (f : ℝ → ℝ) (t : ℝ) : ℝ → ℝ → Type where
  | nil (a : ℝ) : ColoredPartition f t a a
  | red {a b c} : a < b → Red f a b → ColoredPartition f t b c → ColoredPartition f t a c
  | green {a b c} : a < b → Green f t a b → ColoredPartition f t b c →
      ColoredPartition f t a c
  | blue {a b c} : a < b → Blue f a b → ColoredPartition f t b c → ColoredPartition f t a c

namespace ColoredPartition

/-- The partition starts with zero or more green intervals followed by a blue one. -/
def GreensThenBlue {f : ℝ → ℝ} {t a b : ℝ} : ColoredPartition f t a b → Prop
  | .nil _ => False
  | .red _ _ _ => False
  | .green _ _ p => p.GreensThenBlue
  | .blue _ _ _ => True

/-- The partition contains a red–green–blue sequence: a red interval, followed by
consecutive green intervals (possibly none), followed by a blue interval. -/
def HasRGB {f : ℝ → ℝ} {t a b : ℝ} : ColoredPartition f t a b → Prop
  | .nil _ => False
  | .red _ _ p => p.GreensThenBlue ∨ p.HasRGB
  | .green _ _ p => p.HasRGB
  | .blue _ _ p => p.HasRGB

/-- Without a red–green–blue sequence, no blue interval follows a red one. -/
def toOrdered {f : ℝ → ℝ} {t a b : ℝ} (p : ColoredPartition f t a b)
    (h : ¬ p.HasRGB) (seen : Bool) (hs : seen = true → ¬ p.GreensThenBlue) :
    OrderedColors f t seen a b :=
  match p with
  | .nil a => .nil seen a
  | .red hd col q =>
      .red hd col (q.toOrdered (fun hq => h (Or.inr hq)) true (fun _ hq => h (Or.inl hq)))
  | .green hd col q => .green hd col (q.toOrdered h seen hs)
  | .blue hd col q => by
      cases seen
      · exact .blue hd col (q.toOrdered h false (by intro he; contradiction))
      · exact False.elim (hs rfl trivial)

end ColoredPartition

/-- A red/green chain is yellow from its left endpoint. -/
theorem red_green_chain_yellow {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ}
    (p : Chain (fun x y => Red f x y ∨ Green f t x y) a b n) : Yellow f a b := by
  induction p with
  | nil a => intro x hx; rw [show x = a from le_antisymm hx.2 hx.1]
  | @cons a b c n hab col q ih =>
    have hY : Yellow f a b := by
      rcases col with hr | hg
      · intro x hx
        rcases eq_or_lt_of_le hx.1 with h | h
        · rw [h]
        · exact (hr ⟨le_rfl, hab.le⟩ hx h).le
      · exact hg.1
    exact yellow_join hab.le hY ih

/-- Lemma 21 in its profile form, for every `C ≥ 1` (the case `C = 1` is handled
directly: the red/green tail is a single yellow piece). -/
theorem lemma21_of_ordered_colors_one_le {f : ℝ → ℝ} {t r s : ℝ}
    (C : ℕ) (hC : 1 ≤ C) (hf : Continuous f)
    (ht : 0 < t) (hst : s ≤ t) (hsr : s ≤ r)
    (hlen : r ≤ (C : ℝ) * t)
    (hGrowth : ∀ x ≥ s, f 0 < f x - x)
    (p : OrderedColors f t false 0 r) :
    ∃ n ≤ 3*C, ∃ q : Chain (Admissible f t) 0 r n,
      q.sum (nonYellow f) ≤ s := by
  rcases Nat.lt_or_ge C 2 with hC1 | hC2
  · have hCeq : C = 1 := by omega
    subst hCeq
    have hr := hGrowth r hsr
    obtain ⟨d, hd, hv, n, ⟨q⟩⟩ := orderedColors_first_red p rfl (by simpa using hr)
    have hds : d ≤ s := by
      by_contra! hs
      have hbad := hGrowth d hs.le
      linarith
    have hY := red_green_chain_yellow q
    have hdr : d ≤ r := le_trans hds hsr
    obtain ⟨i, hi, ⟨p₀⟩⟩ := two_pieces hf hd (by linarith : d - 0 ≤ t)
    have hpre := p₀.sum_le_span (nonYellow f) (nonYellow_le f)
    rcases eq_or_lt_of_le hdr with he | hlt
    · subst he
      exact ⟨i, by omega, p₀, by linarith⟩
    · refine ⟨1 + i, by omega,
        p₀.append (.cons hlt ⟨by simp at hlen; linarith, Or.inl hY⟩ (.nil r)), ?_⟩
      rw [Chain.sum_append]
      simp only [Chain.sum, nonYellow, hY, ite_true, add_zero]
      linarith
  · exact lemma21_of_ordered_colors C hC2 hf ht hst hsr hlen hGrowth p

end EffectiveDimension.Distance.ProfilePartitionInteger

namespace Kolmogorov.PointToSet

open scoped ENNReal
open EffectiveDimension.Distance.ProfilePartitionInteger

/-- **Stull, pinned distances, Lemma 21** (arXiv:2207.12501v2). Let `x ∈ ℝ²` with
`dim^A(x) > 1` and let `f` be the piecewise-linear interpolation of
`n ↦ K^A_n(x)`. There is a constant `s` depending only on `A` and `x` such that for
every `C ≥ 1`, for all sufficiently large `r` and every `t ≥ r/C`: every partition
of `[0, r]` into red, green and blue intervals with no red–green–blue sequence (in
particular the canonical `P̂`) yields a `3C`-admissible partition of `[0, r]` whose
non-yellow intervals have total length at most `s`. The print is the case `A = ∅`. -/
theorem stull_pinned_lemma21 (A : Set ℕ) (x : PlanePoint)
    (hDim : (1 : ℝ≥0∞) < (staticPointDimensions (euclideanPresentation 2) A x).1) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ C : ℕ, 1 ≤ C → ∃ R : ℕ, ∀ r t : ℕ, R ≤ r →
      (r : ℝ) / C ≤ t →
      ∀ P : ColoredPartition (interpolate (stullPrecisionIntegerProfile A x).value)
          (t : ℝ) 0 (r : ℝ),
        ¬ P.HasRGB →
        ∃ n ≤ 3*C, ∃ q : Chain (Admissible
            (interpolate (stullPrecisionIntegerProfile A x).value) (t : ℝ)) 0 (r : ℝ) n,
          q.sum (nonYellow (interpolate (stullPrecisionIntegerProfile A x).value)) ≤ s := by
  obtain ⟨_, _, s₀, hs₀, _⟩ := stullPrecisionIntegerProfile_growth_of_dimension_gt A x hDim
  refine ⟨s₀, Nat.cast_nonneg _, ?_⟩
  intro C hC
  refine ⟨C * (s₀ + 1), ?_⟩
  intro r t hr hrt P hP
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
  have hlen : (r : ℝ) ≤ (C : ℝ) * t := by
    have := (div_le_iff₀ hCpos).1 hrt
    linarith
  have hrR : ((C * (s₀ + 1) : ℕ) : ℝ) ≤ r := by exact_mod_cast hr
  push_cast at hrR
  have hst : (s₀ : ℝ) + 1 ≤ t := by
    have h1 : (C : ℝ) * ((s₀ : ℝ) + 1) ≤ (C : ℝ) * t := le_trans hrR hlen
    exact le_of_mul_le_mul_left h1 hCpos
  have hsr : (s₀ : ℝ) ≤ r := by
    have h1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
    nlinarith
  have ht : (0 : ℝ) < t := by have := Nat.cast_nonneg (α := ℝ) s₀; linarith
  exact lemma21_of_ordered_colors_one_le C hC (continuous_interpolate _) ht
    (by linarith) hsr hlen (fun u hu => hs₀ u hu) (P.toOrdered hP false (by simp))

end Kolmogorov.PointToSet
