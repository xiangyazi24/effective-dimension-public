/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RW67Blocks
import EffectiveDimension.Geometry.RW41Seq

/-!
# Ren–Wang, Lemma 6.6: block hypotheses from the branching function

For a set `P` uniform on the scales `ℓ i` with branching function `f = osLogf ℓ Nf`
(RW text l. 1265–1290, Lemma 6.6, here on the fine scale `ℓ`):

* `os_regBlock_of_logf`: if `f` is within `E` of a line of slope `σ` on `[i, j]`, then `P` is regular
  between the levels `ℓ i` and `ℓ j` (`OSRegBlock`) with constant `2^{ℓ(2σ + 2E)}`;
* `os_sizeLower_of_logf`: the exact size `|P ∩ Q|_{ℓ d} = 2^{ℓ (f d - f c)}`;
* `OSBetween.semiSpaced`: an `(2 - s)`-set between two levels is semi-well spaced.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

theorem OSBetween.mono_const {a b N : ℕ} {s C C' : ℝ} {P : Finset (ℤ × ℤ)}
    (h : OSBetween a b N s C P) (hCC' : C ≤ C') : OSBetween a b N s C' P := by
  intro Q hQ l h1 h2 R
  refine (h Q hQ l h1 h2 R).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC'
    (Real.rpow_nonneg (FrostmanDyadic.side_pos _).le _)) (Nat.cast_nonneg _)

/-- A `(2 - s, C)`-set between two levels is semi-well spaced with the same constant. -/
theorem OSBetween.semiSpaced {a b N : ℕ} {s C : ℝ} {P : Finset (ℤ × ℤ)} (hC : 0 ≤ C)
    (h : OSBetween a b N (2 - s) C P) : OSSemiSpaced a b N s C P := by
  intro Q hQ l h1 h2 R
  refine (h Q hQ l h1 h2 R).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) hC

/-- **Lemma 6.6(b), size.** On a block `c < d`, `|P ∩ Q|_{ℓ d} = 2^{ℓ (f d - f c)}`. -/
theorem os_sizeLower_of_logf {ℓ n : ℕ} (hℓ : 0 < ℓ) {Nf : ℕ → ℕ} {P : Finset (ℤ × ℤ)}
    (hne : P.Nonempty) (hU : OSUniformOn (ℓ * ·) Nf 0 n (ℓ * n) P) {c d : ℕ} (hcd : c < d)
    (hdn : d ≤ n) :
    OSSizeLower (ℓ * c) (ℓ * d) (ℓ * n)
      ((osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)) 1 P := by
  have hk : Monotone (ℓ * ·) := fun a b h => Nat.mul_le_mul_left ℓ h
  intro Q hQ
  have hcnt := card_osChildren_of_uniform (k := (ℓ * ·)) hk rfl hU hcd.le hdn hQ
  rw [one_mul, hcnt,
    prod_eq_rpow_logf hℓ hcd.le (fun r hr => one_le_Nf_of_uniform hne hU (by omega))]
  apply le_of_eq
  congr 1
  have hpos : (0 : ℝ) < (d : ℝ) - c := by
    have : (c : ℝ) < d := by exact_mod_cast hcd
    linarith
  rw [Nat.cast_sub (Nat.mul_le_mul_left ℓ hcd.le)]
  push_cast
  field_simp

/-- **Lemma 6.6(a).** Two-sided bounds `|f x - f i - σ (x - i)| ≤ E` on `[i, j]` make `P` regular
between the levels `ℓ i` and `ℓ j`, with constant `2^{ℓ(2σ + 2E)}`. -/
theorem os_regBlock_of_logf {ℓ n : ℕ} (hℓ : 0 < ℓ) {Nf : ℕ → ℕ} {P : Finset (ℤ × ℤ)}
    (hne : P.Nonempty) (hU : OSUniformOn (ℓ * ·) Nf 0 n (ℓ * n) P) {i j : ℕ} (hij : i ≤ j)
    (hjn : j ≤ n) {σ E : ℝ} (hσ : 0 ≤ σ)
    (hlin : ∀ x, i ≤ x → x ≤ j → |osLogf ℓ Nf x - osLogf ℓ Nf i - σ * ((x : ℝ) - i)| ≤ E) :
    OSRegBlock (ℓ * i) (ℓ * j) (ℓ * n) σ ((2 : ℝ) ^ ((ℓ : ℝ) * (2 * σ + 2 * E))) P := by
  classical
  have hk : Monotone (ℓ * ·) := fun a b h => Nat.mul_le_mul_left ℓ h
  have h1 : ∀ r, r < n → 1 ≤ Nf r := fun r hr => one_le_Nf_of_uniform hne hU hr
  have hE : 0 ≤ E := (abs_nonneg _).trans (hlin i le_rfl hij)
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  refine ⟨?_, fun Q hQ l l' hl hll' hl' Q' => ?_⟩
  · have h := os_between_of_logf hℓ hne hU hij hjn hσ (E := σ + 2 * E) fun x h1 h2 => by
      have := (abs_le.mp (hlin x h1 h2)).1; linarith
    rwa [show σ + (σ + 2 * E) = 2 * σ + 2 * E by ring] at h
  set x := l / ℓ with hx
  set y := min (l' / ℓ + 1) j with hy
  have hxl : ℓ * x ≤ l := by rw [mul_comm]; exact Nat.div_mul_le_self l ℓ
  have hlx : l < ℓ * x + ℓ := by
    have := Nat.lt_div_mul_add (a := l) hℓ
    rw [← hx] at this; linarith [mul_comm x ℓ]
  have hix : i ≤ x := (Nat.le_div_iff_mul_le hℓ).mpr (by rw [mul_comm]; exact hl)
  have hxj : x ≤ j := Nat.div_le_of_le_mul (hll'.trans hl')
  have hxy : x ≤ y := le_min ((Nat.div_le_div_right hll').trans (Nat.le_succ _)) hxj
  have hyj : y ≤ j := min_le_right _ _
  have hl'y : l' ≤ ℓ * y := by
    rcases le_total (l' / ℓ + 1) j with h | h
    · rw [hy, min_eq_left h]
      have := Nat.lt_div_mul_add (a := l') hℓ
      nlinarith [mul_comm (l' / ℓ) ℓ]
    · rw [hy, min_eq_right h]; exact hl'
  have hyl' : ℓ * y ≤ l' + ℓ := by
    have : ℓ * y ≤ ℓ * (l' / ℓ + 1) := Nat.mul_le_mul_left ℓ (min_le_left _ _)
    have h2 : ℓ * (l' / ℓ) ≤ l' := by rw [mul_comm]; exact Nat.div_mul_le_self l' ℓ
    nlinarith
  have hly : l ≤ ℓ * y := hll'.trans hl'y
  have hyn : y ≤ n := hyj.trans hjn
  have hkij : ℓ * i ≤ ℓ * j := Nat.mul_le_mul_left ℓ hij
  have hkjN : ℓ * j ≤ ℓ * n := Nat.mul_le_mul_left ℓ hjn
  have hkiy : ℓ * i ≤ ℓ * y := Nat.mul_le_mul_left ℓ (hix.trans hxy)
  have hkyj : ℓ * y ≤ ℓ * j := Nat.mul_le_mul_left ℓ hyj
  -- reduce to the level `ℓ y`
  have hsub : (((osChildren (ℓ * i) (ℓ * j) (ℓ * n) P Q).filter fun c => osAnc l (ℓ * j) c = Q').image
      (osAnc (ℓ * y) (ℓ * j))) ⊆
      ((osChildren (ℓ * i) (ℓ * y) (ℓ * n) P Q).filter fun c => osAnc l (ℓ * y) c = Q') := by
    intro c hc
    obtain ⟨c0, hc0, rfl⟩ := mem_image.mp hc
    obtain ⟨hc01, hc02⟩ := mem_filter.mp hc0
    obtain ⟨-, p, hp, hpQ, rfl⟩ := mem_osChildren hkij hkjN hc01
    refine mem_filter.mpr ⟨?_, ?_⟩
    · rw [osAnc_comp hkyj hkjN]
      exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, hpQ⟩, rfl⟩
    · rw [osAnc_comp hly hkyj]; exact hc02
  have himg : (((osChildren (ℓ * i) (ℓ * j) (ℓ * n) P Q).filter fun c => osAnc l (ℓ * j) c = Q').image
      (osAnc l' (ℓ * j))) = ((((osChildren (ℓ * i) (ℓ * j) (ℓ * n) P Q).filter
        fun c => osAnc l (ℓ * j) c = Q').image (osAnc (ℓ * y) (ℓ * j))).image (osAnc l' (ℓ * y))) := by
    rw [image_image]
    exact image_congr fun c _ => (osAnc_comp hl'y hkyj c).symm
  have hcnt := card_filter_osChildren_le (k := (ℓ * ·)) hk rfl hU hix hxy hyn hxl hly Q Q'
  have hcard : ((((osChildren (ℓ * i) (ℓ * j) (ℓ * n) P Q).filter
      fun c => osAnc l (ℓ * j) c = Q').image (osAnc l' (ℓ * j))).card : ℝ) ≤
      ((∏ r ∈ Ico x y, Nf r : ℕ) : ℝ) := by
    rw [himg]
    exact_mod_cast (card_image_le.trans (card_le_card hsub)).trans hcnt
  refine hcard.trans ?_
  rw [prod_eq_rpow_logf hℓ hxy (fun r hr => h1 r (by omega)), ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have hfy := abs_le.mp (hlin y (hix.trans hxy) hyj)
  have hfx := abs_le.mp (hlin x hix hxj)
  have hcast : (((l' - l : ℕ)) : ℝ) = (l' : ℝ) - l := by push_cast [hll']; ring
  rw [hcast]
  have hxlR : (ℓ : ℝ) * x ≤ l := by exact_mod_cast hxl
  have hlxR : (l : ℝ) < ℓ * x + ℓ := by exact_mod_cast hlx
  have hl'yR : (l' : ℝ) ≤ ℓ * y := by exact_mod_cast hl'y
  have hyl'R : (ℓ : ℝ) * y ≤ l' + ℓ := by exact_mod_cast hyl'
  have hdiff : osLogf ℓ Nf y - osLogf ℓ Nf x ≤ σ * ((y : ℝ) - x) + 2 * E := by
    nlinarith [hfy.2, hfx.1]
  have h3 : (ℓ : ℝ) * (osLogf ℓ Nf y - osLogf ℓ Nf x) ≤ ℓ * (σ * ((y : ℝ) - x) + 2 * E) :=
    mul_le_mul_of_nonneg_left hdiff hℓR.le
  have h4 : σ * ((ℓ : ℝ) * y - ℓ * x) ≤ σ * ((l' : ℝ) - l + 2 * ℓ) :=
    mul_le_mul_of_nonneg_left (by linarith) hσ
  nlinarith

end

end Kolmogorov.PointToSet
