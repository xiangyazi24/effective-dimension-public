/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.VolumeAdditive
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Algebra.BigOperators.Fin

/-!
# Dilation ratios of an expanding-free set

Repair of the tail of O'Regan–Shmerkin–Wang (arXiv:2511.21656), Proposition 4.1. If `|A + xA|` and `|A + x'A|` are at most
`γ|A|`, Ruzsa's triangle inequality with middle set `−A` bounds `|A − (x'/x)A|`; products of such
ratios are controlled by a Ruzsa chain, and the `+` sign by Corollary 2.3. All measures are
Lebesgue measures of compact thick sets (`VolumeAdditive`), which scale exactly under dilation.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace Kolmogorov.PointToSet

/-- Lebesgue measure as a real number. -/
noncomputable abbrev vol (U : Set ℝ) : ℝ := (volume U).toReal

theorem vol_smul (c : ℝ) (U : Set ℝ) : vol (c • U) = |c| * vol U := by
  simp only [vol]
  rw [Measure.addHaar_smul, Module.finrank_self, pow_one, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c)]

theorem vol_neg (U : Set ℝ) : vol (-U) = vol U := by
  have : -U = (-1 : ℝ) • U := by rw [neg_smul_set, one_smul]
  rw [this, vol_smul, abs_neg, abs_one, one_mul]

theorem isCompact_smul_set {U : Set ℝ} (hU : IsCompact U) (c : ℝ) : IsCompact (c • U) :=
  hU.image (continuous_const_smul c)

theorem smul_set_sub' (c : ℝ) (U V : Set ℝ) : c • (U - V) = c • U - c • V := by
  rw [sub_eq_add_neg, smul_add, smul_set_neg, ← sub_eq_add_neg]

/-- Real form of an `ENNReal` inequality `a b ≤ k (c d)` between finite quantities. -/
theorem toReal_mul_le_of_le {a b c d : ℝ≥0∞} (k : ℝ≥0∞) (hk : k ≠ ⊤) (hc : c ≠ ⊤) (hd : d ≠ ⊤)
    (h : a * b ≤ k * (c * d)) : a.toReal * b.toReal ≤ k.toReal * (c.toReal * d.toReal) := by
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top hk (ENNReal.mul_ne_top hc hd)) h
  simpa [ENNReal.toReal_mul] using this

variable {ℓ : ℝ} {A : Set ℝ}

theorem vol_pos_of_thick (hℓ : 0 < ℓ) (hA : IsCompact A) (hth : IsThick ℓ A)
    (hne : A.Nonempty) : 0 < vol A := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨a, -, hsub⟩ := hth u hu
  have h1 : ENNReal.ofReal ℓ ≤ volume A := by
    calc ENNReal.ofReal ℓ = volume (Icc a (a + ℓ)) := by rw [Real.volume_Icc]; congr 1; ring
      _ ≤ volume A := measure_mono hsub
  exact ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hℓ) h1))
    hA.measure_lt_top.ne

/-- Real-valued Ruzsa triangle inequality for compact sets with a thick middle set. -/
theorem vol_ruzsa (hℓ : 0 < ℓ) {X Y Z : Set ℝ} (hX : IsCompact X) (hY : IsCompact Y)
    (hZ : IsCompact Z) (hth : IsThick ℓ Y) :
    vol (X - Z) * vol Y ≤ 288 * (vol (X - Y) * vol (Y - Z)) := by
  have h := volume_sub_mul_le hℓ hX hY hZ hth
  have := toReal_mul_le_of_le 288 (by norm_num) (isCompact_sub' hX hY).measure_lt_top.ne
    (isCompact_sub' hY hZ).measure_lt_top.ne h
  simpa using this

/-- **Ratios.** For `x, x' > 0`: `x |A − (x'/x)A| |A| ≤ 288 |A + xA| |A + x'A|`. -/
theorem vol_ratio_le (hℓ : 0 < ℓ) (hA : IsCompact A) (hth : IsThick ℓ A) {x x' : ℝ}
    (hx : 0 < x) :
    x * vol (A - (x' / x) • A) * vol A ≤ 288 * (vol (A + x • A) * vol (A + x' • A)) := by
  have h := vol_ruzsa hℓ (isCompact_smul_set hA x) hA.neg (isCompact_smul_set hA x') hth.neg
  have e1 : x • A - x' • A = x • (A - (x' / x) • A) := by
    rw [smul_set_sub', smul_smul, mul_div_cancel₀ _ hx.ne']
  have e2 : x • A - -A = A + x • A := by rw [sub_neg_eq_add, add_comm]
  have e3 : -A - x' • A = -(A + x' • A) := by rw [sub_eq_add_neg, neg_add]
  rw [e1, e2, e3, vol_smul, vol_neg, vol_neg, abs_of_pos hx] at h
  linarith

/-- **Chain.** For `ρ, ρ' > 0`: `|A − ρρ'A| |A| ≤ 288 |A − ρA| |A − ρ'A|`. -/
theorem vol_chain_le (hℓ : 0 < ℓ) (hA : IsCompact A) (hth : IsThick ℓ A) {ρ ρ' : ℝ}
    (hρ : 0 < ρ) :
    vol (A - (ρ * ρ') • A) * vol A ≤ 288 * (vol (A - ρ • A) * vol (A - ρ' • A)) := by
  have h := vol_ruzsa (mul_pos hρ hℓ) hA (isCompact_smul_set hA ρ)
    (isCompact_smul_set hA (ρ * ρ')) (hth.smul hρ)
  have e : ρ • A - (ρ * ρ') • A = ρ • (A - ρ' • A) := by rw [smul_set_sub', smul_smul]
  rw [e, vol_smul, vol_smul, abs_of_pos hρ] at h
  have : ρ * (vol (A - (ρ * ρ') • A) * vol A) ≤ ρ * (288 * (vol (A - ρ • A) * vol (A - ρ' • A))) := by
    linarith
  exact le_of_mul_le_mul_left this hρ

/-- **Sign.** `|A + πA| |A| ≤ 288 |A + A| |A − πA|`. -/
theorem vol_add_dil_le (hℓ : 0 < ℓ) (hA : IsCompact A) (hth : IsThick ℓ A) (π : ℝ) :
    vol (A + π • A) * vol A ≤ 288 * (vol (A + A) * vol (A - π • A)) := by
  have h := vol_ruzsa hℓ hA hA.neg (isCompact_smul_set hA π).neg hth.neg
  have e1 : A - -(π • A) = A + π • A := sub_neg_eq_add _ _
  have e2 : A - -A = A + A := sub_neg_eq_add _ _
  have e3 : -A - -(π • A) = -(A - π • A) := by
    rw [sub_neg_eq_add, neg_sub, sub_eq_add_neg, add_comm]
  rw [e1, e2, e3, vol_neg, vol_neg] at h
  exact h

/-- **Doubling.** `|A + A| |A| ≤ 288 |A − A|²`. -/
theorem vol_add_self_le (hℓ : 0 < ℓ) (hA : IsCompact A) (hth : IsThick ℓ A) :
    vol (A + A) * vol A ≤ 288 * vol (A - A) ^ 2 := by
  have h := volume_add_self_mul_le hℓ hA hA.neg hth
  have e : -A + A = A - A := by rw [add_comm, ← sub_eq_add_neg]
  rw [e] at h
  have hfin := ((isCompact_sub' hA hA).measure_lt_top (μ := volume)).ne
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hfin)) h
  have h2 : vol (A + A) * vol (-A) ≤ 288 * vol (A - A) ^ 2 := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, vol] using this
  rwa [vol_neg] at h2

/-- **Products of ratios.** If `|A − A|` and every `|A − ρᵢA|` are at most `L|A|`, then
`|A − (∏ ρᵢ)A| ≤ (288 L)^P L |A|`. -/
theorem vol_sub_prod_le (hℓ : 0 < ℓ) (hA : IsCompact A) (hth : IsThick ℓ A) (hne : A.Nonempty)
    {L : ℝ} (h0 : vol (A - A) ≤ L * vol A) :
    ∀ {P : ℕ} (ρ : Fin P → ℝ), (∀ i, 0 < ρ i) → (∀ i, vol (A - ρ i • A) ≤ L * vol A) →
      vol (A - (∏ i, ρ i) • A) ≤ (288 * L) ^ P * L * vol A
  | 0, ρ, _, _ => by simpa using h0
  | P + 1, ρ, hpos, hρ => by
      have hA0 := vol_pos_of_thick hℓ hA hth hne
      have ih := vol_sub_prod_le hℓ hA hth hne h0 (fun i => ρ i.succ) (fun i => hpos _)
        (fun i => hρ _)
      have hc := vol_chain_le hℓ hA hth (ρ' := ∏ i : Fin P, ρ i.succ) (hpos 0)
      rw [Fin.prod_univ_succ]
      have hL : 0 ≤ L := by
        have := hρ 0
        have h' : 0 ≤ vol (A - ρ 0 • A) := ENNReal.toReal_nonneg
        by_contra hneg; push Not at hneg; nlinarith
      have key : vol (A - (ρ 0 * ∏ i : Fin P, ρ i.succ) • A) * vol A ≤
          ((288 * L) ^ (P + 1) * L * vol A) * vol A := by
        refine hc.trans ?_
        calc 288 * (vol (A - ρ 0 • A) * vol (A - (∏ i : Fin P, ρ i.succ) • A))
            ≤ 288 * ((L * vol A) * ((288 * L) ^ P * L * vol A)) := by
              gcongr
              exact hρ 0
          _ = ((288 * L) ^ (P + 1) * L * vol A) * vol A := by ring
      exact le_of_mul_le_mul_right key hA0

end Kolmogorov.PointToSet
