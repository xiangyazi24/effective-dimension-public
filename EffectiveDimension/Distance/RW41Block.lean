/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RW41Logf

/-!
# Ren–Wang, proof of Theorem 4.1: the hypotheses on one structured block

Source: K. Ren, H. Wang, arXiv:2308.08819v3, proof of Theorem 4.1 (text l. 1351–1400), item (2), with
Lemma 6.6. A block `[c, d]` of `rw_prop_64` (fine scale `ℓ`) of slope `σ = (f d - f c)/(d - c)` is

* a tent (`RWTent`): a `semi` block (Lemma 6.6(b), `os_semiSpaced_of_tent`, `os_sizeLower_of_logf`);
* `ε₀`-linear (`RWLinBlock`), slope `σ ≥ s - ε₀`:
  `σ < s`: a `normal` block; `s ≤ σ ≤ 2 - s`: a `reg` block (Lemma 6.6(a), `os_regBlock_of_logf`);
  `σ > 2 - s`: a `semi` block (an `(2 - s)`-set between the levels is semi-well spaced).

`rw41_block` gives the block hypothesis `RWBlockHyp'` (with the allowance `Λ`), the gain
`≥ (s + σ)/2 - (ε₀/2 + 36/L₀ + ε₁)` and the loss `≤ 2^{ℓ(s + 2ε₀(d - c))}`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- `RWBlockHyp` for one block `a ≤ b` of type `ty` and slope `tb`. -/
def RWBlockHyp' (a b N : ℕ) (s η : ℝ) (L0 m₀ : ℕ) (ty : RWBlockType) (tb : ℝ) (Λ C : ℝ)
    (P : Finset (ℤ × ℤ)) : Prop :=
  match ty with
  | .normal => 1 ≤ b - a ∧ OSBetween a b N s C P
  | .semi => s ≤ tb ∧ OSSemiSpaced a b N s C P ∧ OSSizeLower a b N tb C P ∧
      Λ * C ≤ (2 : ℝ) ^ (((b - a : ℕ) : ℝ) / L0 ^ 2)
  | .reg => s ≤ tb ∧ tb ≤ 2 - s ∧ m₀ ≤ b - a ∧ OSRegBlock a b N tb C P ∧
      Λ * C ≤ (2 : ℝ) ^ (η * ((b - a : ℕ) : ℝ))
  | .bad => True

theorem RWBlockHyp.of' {k : ℕ → ℕ} {N : ℕ} {s η : ℝ} {L0 m₀ : ℕ} {ty : ℕ → RWBlockType}
    {tb : ℕ → ℝ} {i : ℕ} {Λ C : ℝ} {P : Finset (ℤ × ℤ)}
    (h : RWBlockHyp' (k i) (k (i + 1)) N s η L0 m₀ (ty i) (tb i) Λ C P) :
    RWBlockHyp k N s η L0 m₀ ty tb i Λ C P := by
  unfold RWBlockHyp' at h; unfold RWBlockHyp; exact h

theorem OSSizeLower.mono_const {a b N : ℕ} {t C C' : ℝ} {P : Finset (ℤ × ℤ)}
    (h : OSSizeLower a b N t C P) (hCC' : C ≤ C') : OSSizeLower a b N t C' P :=
  fun Q hQ => (h Q hQ).trans (mul_le_mul_of_nonneg_right hCC' (Nat.cast_nonneg _))

private theorem rw41_tent_block {ℓ m : ℕ} (hℓ : 0 < ℓ) {Nf : ℕ → ℕ} {P : Finset (ℤ × ℤ)} (hne : P.Nonempty)
    (hU : OSUniformOn (ℓ * ·) Nf 0 m (ℓ * m) P) {c d : ℕ} (hdm : d ≤ m)
    {s ε₀ ε₁ η₁ Λ : ℝ} {L0 m₁ : ℕ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁)
    (hΛ : 0 ≤ Λ)
    (h : RWTent (osLogf ℓ Nf) s (2 - s) c d)
    (hsemi : Λ * (2 : ℝ) ^ ((ℓ : ℝ) * (2 + ε₀ * ((d : ℝ) - c))) ≤
      (2 : ℝ) ^ (((ℓ * d - ℓ * c : ℕ) : ℝ) / L0 ^ 2)) :
    ∃ ty : RWBlockType, ∃ CB : ℝ, 1 ≤ CB ∧
      RWBlockHyp' (ℓ * c) (ℓ * d) (ℓ * m) s η₁ L0 m₁ ty
        ((osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)) Λ CB P ∧
      ((d : ℝ) - c) * ((s + (osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)) / 2 -
          (ε₀ / 2 + 36 / L0 + ε₁)) ≤
        ((d : ℝ) - c) * rwGain s ε₁ L0 ((osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)) ty ∧
      rwLoss ty CB ≤ (2 : ℝ) ^ ((ℓ : ℝ) * (s + 2 * ε₀ * ((d : ℝ) - c))) := by
  set f := osLogf ℓ Nf
  set σ := (f d - f c) / ((d : ℝ) - c) with hσdef
  have hcd : c < d := h.1
  have hcdR : (c : ℝ) < d := by exact_mod_cast hcd
  set len := (d : ℝ) - c with hlen
  have hlen0 : 0 < len := by rw [hlen]; exact sub_pos.mpr hcdR
  have hone : ∀ x : ℝ, 0 ≤ x → (1 : ℝ) ≤ (2 : ℝ) ^ x := fun x hx => Real.one_le_rpow (by norm_num) hx
  have hlossle : (1 : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) * (s + 2 * ε₀ * len)) := hone _ (by positivity)
  have hT := h
  have hsσ : s ≤ σ := by rw [hσdef, le_div_iff₀ hlen0]; exact hT.2.1
  have hσu : σ ≤ 2 - s := by rw [hσdef, div_le_iff₀ hlen0]; exact hT.2.2.1
  have hCB : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (ℓ : ℝ)) := hone _ (by positivity)
  refine ⟨.semi, (2 : ℝ) ^ (2 * (ℓ : ℝ)), hCB, ⟨hsσ,
    os_semiSpaced_of_tent hℓ hne hU hdm hs0 (by linarith only [hs1]) le_rfl hT,
    (os_sizeLower_of_logf hℓ hne hU hcd hdm).mono_const hCB, ?_⟩, ?_, ?_⟩
  · refine le_trans ?_ hsemi
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) hΛ
    rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hε₀ hlen0.le)) (Nat.cast_nonneg _)
  · simp only [rwGain, min_eq_left hσu]
    apply mul_le_mul_of_nonneg_left _ hlen0.le
    linarith only [hε₀, hε₁]
  · simpa only [rwLoss] using hlossle

private theorem rw41_normal_block {ℓ m : ℕ} (hℓ : 0 < ℓ) {Nf : ℕ → ℕ} {P : Finset (ℤ × ℤ)} (hne : P.Nonempty)
    (hU : OSUniformOn (ℓ * ·) Nf 0 m (ℓ * m) P) {c d : ℕ} (hdm : d ≤ m)
    {s ε₀ ε₁ η₁ Λ : ℝ} {L0 m₁ : ℕ} (hs0 : 0 ≤ s) (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁)
    (h : RWLinBlock (osLogf ℓ Nf) s (2 - s) ε₀ c d)
    (h1 : ((osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)) < s) :
    ∃ ty : RWBlockType, ∃ CB : ℝ, 1 ≤ CB ∧
      RWBlockHyp' (ℓ * c) (ℓ * d) (ℓ * m) s η₁ L0 m₁ ty
        ((osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)) Λ CB P ∧
      ((d : ℝ) - c) * ((s + (osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)) / 2 -
          (ε₀ / 2 + 36 / L0 + ε₁)) ≤
        ((d : ℝ) - c) * rwGain s ε₁ L0 ((osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)) ty ∧
      rwLoss ty CB ≤ (2 : ℝ) ^ ((ℓ : ℝ) * (s + 2 * ε₀ * ((d : ℝ) - c))) := by
  set f := osLogf ℓ Nf
  set σ := (f d - f c) / ((d : ℝ) - c) with hσdef
  have hcd : c < d := h.1
  have hcdR : (c : ℝ) < d := by exact_mod_cast hcd
  set len := (d : ℝ) - c with hlen
  have hlen0 : 0 < len := by rw [hlen]; exact sub_pos.mpr hcdR
  have hL0 : (0 : ℝ) ≤ 36 / L0 := by positivity
  have h1ℓ : 1 ≤ ℓ * d - ℓ * c := by
    have : ℓ * c + ℓ ≤ ℓ * d := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left ℓ hcd
    omega
  have hone : ∀ x : ℝ, 0 ≤ x → (1 : ℝ) ≤ (2 : ℝ) ^ x := fun x hx => Real.one_le_rpow (by norm_num) hx
  have hlossle : (1 : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) * (s + 2 * ε₀ * len)) := hone _ (by positivity)
  obtain ⟨-, hlin, hlo, -⟩ := h
  have hσlo : s - ε₀ ≤ σ := by rw [hσdef, le_div_iff₀ hlen0]; exact hlo
  have hlin' : ∀ x, c ≤ x → x ≤ d → |f x - f c - σ * ((x : ℝ) - c)| ≤ ε₀ * len := by
    intro x h1 h2
    have := hlin x h1 h2
    rwa [show (f d - f c) / ((d : ℝ) - c) * ((x : ℝ) - c) = σ * ((x : ℝ) - c) by rw [hσdef]]
      at this
  refine ⟨.normal, (2 : ℝ) ^ ((ℓ : ℝ) * (s + 2 * ε₀ * len)), hlossle, ⟨h1ℓ, ?_⟩, ?_, ?_⟩
  · have h := os_between_of_logf hℓ hne hU hcd.le hdm hs0 (E := 2 * ε₀ * len) fun x hx1 hx2 => by
      have hx := (abs_le.mp (hlin' x hx1 hx2)).1
      have hxc : (c : ℝ) ≤ x := by exact_mod_cast hx1
      have hxd : (x : ℝ) ≤ d := by exact_mod_cast hx2
      have : (s - σ) * ((x : ℝ) - c) ≤ ε₀ * len :=
        mul_le_mul (by linarith only [hσlo]) (by rw [hlen]; exact sub_le_sub_right hxd _) (sub_nonneg.mpr hxc) hε₀
      linarith only [hx, this]
    exact h
  · simp only [rwGain]
    apply mul_le_mul_of_nonneg_left _ hlen0.le
    linarith only [h1, hε₀, hε₁, hL0]
  · simp only [rwLoss, le_refl]

private theorem rw41_regular_block {ℓ m : ℕ} (hℓ : 0 < ℓ) {Nf : ℕ → ℕ} {P : Finset (ℤ × ℤ)} (hne : P.Nonempty)
    (hU : OSUniformOn (ℓ * ·) Nf 0 m (ℓ * m) P) {c d : ℕ} (hdm : d ≤ m)
    {s ε₀ ε₁ η₁ Λ : ℝ} {L0 m₁ : ℕ} (hs0 : 0 ≤ s) (hε₀ : 0 ≤ ε₀)
    (hΛ : 0 ≤ Λ)
    (h : RWLinBlock (osLogf ℓ Nf) s (2 - s) ε₀ c d)
    (h1 : s ≤ ((osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c))) (h2 : ((osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)) ≤ 2 - s)
    (hreg : Λ * (2 : ℝ) ^ ((ℓ : ℝ) * (4 + 2 * ε₀ * ((d : ℝ) - c))) ≤
      (2 : ℝ) ^ (η₁ * ((ℓ * d - ℓ * c : ℕ) : ℝ)))
    (hm₁ : m₁ ≤ ℓ * d - ℓ * c) :
    ∃ ty : RWBlockType, ∃ CB : ℝ, 1 ≤ CB ∧
      RWBlockHyp' (ℓ * c) (ℓ * d) (ℓ * m) s η₁ L0 m₁ ty
        ((osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)) Λ CB P ∧
      ((d : ℝ) - c) * ((s + (osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)) / 2 -
          (ε₀ / 2 + 36 / L0 + ε₁)) ≤
        ((d : ℝ) - c) * rwGain s ε₁ L0 ((osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)) ty ∧
      rwLoss ty CB ≤ (2 : ℝ) ^ ((ℓ : ℝ) * (s + 2 * ε₀ * ((d : ℝ) - c))) := by
  set f := osLogf ℓ Nf
  set σ := (f d - f c) / ((d : ℝ) - c) with hσdef
  have hcd : c < d := h.1
  have hcdR : (c : ℝ) < d := by exact_mod_cast hcd
  set len := (d : ℝ) - c with hlen
  have hlen0 : 0 < len := by rw [hlen]; exact sub_pos.mpr hcdR
  have hL0 : (0 : ℝ) ≤ 36 / L0 := by positivity
  have hone : ∀ x : ℝ, 0 ≤ x → (1 : ℝ) ≤ (2 : ℝ) ^ x := fun x hx => Real.one_le_rpow (by norm_num) hx
  have hlossle : (1 : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) * (s + 2 * ε₀ * len)) := hone _ (by positivity)
  obtain ⟨-, hlin, -, -⟩ := h
  have hlin' : ∀ x, c ≤ x → x ≤ d → |f x - f c - σ * ((x : ℝ) - c)| ≤ ε₀ * len := by
    intro x h1 h2
    have := hlin x h1 h2
    rwa [show (f d - f c) / ((d : ℝ) - c) * ((x : ℝ) - c) = σ * ((x : ℝ) - c) by rw [hσdef]]
      at this
  have hσ0 : 0 ≤ σ := hs0.trans h1
  have hCB : (1 : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) * (2 * σ + 2 * (ε₀ * len))) := hone _ (by positivity)
  refine ⟨.reg, (2 : ℝ) ^ ((ℓ : ℝ) * (2 * σ + 2 * (ε₀ * len))), hCB, ⟨h1, h2, hm₁,
    os_regBlock_of_logf hℓ hne hU hcd.le hdm hσ0 hlin', ?_⟩, ?_, ?_⟩
  · refine le_trans ?_ hreg
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) hΛ
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith only [h2, hs0]
  · simp only [rwGain]
    apply mul_le_mul_of_nonneg_left _ hlen0.le
    linarith only [hε₀, hL0]
  · simpa only [rwLoss] using hlossle

private theorem rw41_steep_block {ℓ m : ℕ} (hℓ : 0 < ℓ) {Nf : ℕ → ℕ} {P : Finset (ℤ × ℤ)} (hne : P.Nonempty)
    (hU : OSUniformOn (ℓ * ·) Nf 0 m (ℓ * m) P) {c d : ℕ} (hdm : d ≤ m)
    {s ε₀ ε₁ η₁ Λ : ℝ} {L0 m₁ : ℕ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁)
    (hΛ : 0 ≤ Λ)
    (h : RWLinBlock (osLogf ℓ Nf) s (2 - s) ε₀ c d)
    (h1 : s ≤ ((osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c))) (h2 : 2 - s < ((osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)))
    (hsemi : Λ * (2 : ℝ) ^ ((ℓ : ℝ) * (2 + ε₀ * ((d : ℝ) - c))) ≤
      (2 : ℝ) ^ (((ℓ * d - ℓ * c : ℕ) : ℝ) / L0 ^ 2)) :
    ∃ ty : RWBlockType, ∃ CB : ℝ, 1 ≤ CB ∧
      RWBlockHyp' (ℓ * c) (ℓ * d) (ℓ * m) s η₁ L0 m₁ ty
        ((osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)) Λ CB P ∧
      ((d : ℝ) - c) * ((s + (osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)) / 2 -
          (ε₀ / 2 + 36 / L0 + ε₁)) ≤
        ((d : ℝ) - c) * rwGain s ε₁ L0 ((osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)) ty ∧
      rwLoss ty CB ≤ (2 : ℝ) ^ ((ℓ : ℝ) * (s + 2 * ε₀ * ((d : ℝ) - c))) := by
  set f := osLogf ℓ Nf
  set σ := (f d - f c) / ((d : ℝ) - c) with hσdef
  have hcd : c < d := h.1
  have hcdR : (c : ℝ) < d := by exact_mod_cast hcd
  set len := (d : ℝ) - c with hlen
  have hlen0 : 0 < len := by rw [hlen]; exact sub_pos.mpr hcdR
  have hone : ∀ x : ℝ, 0 ≤ x → (1 : ℝ) ≤ (2 : ℝ) ^ x := fun x hx => Real.one_le_rpow (by norm_num) hx
  have hlossle : (1 : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) * (s + 2 * ε₀ * len)) := hone _ (by positivity)
  obtain ⟨-, hlin, -, hhi⟩ := h
  have hσhi : σ ≤ 2 - s + ε₀ := by rw [hσdef, div_le_iff₀ hlen0]; exact hhi
  have hlin' : ∀ x, c ≤ x → x ≤ d → |f x - f c - σ * ((x : ℝ) - c)| ≤ ε₀ * len := by
    intro x h1 h2
    have := hlin x h1 h2
    rwa [show (f d - f c) / ((d : ℝ) - c) * ((x : ℝ) - c) = σ * ((x : ℝ) - c) by rw [hσdef]]
      at this
  have h2s : (0 : ℝ) ≤ 2 - s := by linarith only [hs1]
  have hCB : (1 : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) * (2 - s + ε₀ * len)) := hone _ (by positivity)
  have hbet := os_between_of_logf hℓ hne hU hcd.le hdm h2s (E := ε₀ * len) fun x hx1 hx2 => by
    have hx := (abs_le.mp (hlin' x hx1 hx2)).1
    have hxc : (c : ℝ) ≤ x := by exact_mod_cast hx1
    have : (2 - s) * ((x : ℝ) - c) ≤ σ * ((x : ℝ) - c) :=
      mul_le_mul_of_nonneg_right h2.le (sub_nonneg.mpr hxc)
    linarith only [hx, this]
  refine ⟨.semi, (2 : ℝ) ^ ((ℓ : ℝ) * (2 - s + ε₀ * len)), hCB, ⟨h1,
    OSBetween.semiSpaced (le_trans zero_le_one hCB) hbet,
    (os_sizeLower_of_logf hℓ hne hU hcd hdm).mono_const hCB, ?_⟩, ?_, ?_⟩
  · refine le_trans ?_ hsemi
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) hΛ
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith only [hs0]
  · simp only [rwGain, min_eq_right h2.le]
    apply mul_le_mul_of_nonneg_left _ hlen0.le
    linarith only [hσhi, hε₁]
  · simpa only [rwLoss] using hlossle

/-- **The hypotheses on one structured block.** -/
theorem rw41_block {ℓ m : ℕ} (hℓ : 0 < ℓ) {Nf : ℕ → ℕ} {P : Finset (ℤ × ℤ)} (hne : P.Nonempty)
    (hU : OSUniformOn (ℓ * ·) Nf 0 m (ℓ * m) P) {c d : ℕ} (hdm : d ≤ m)
    {s ε₀ ε₁ η₁ Λ : ℝ} {L0 m₁ : ℕ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁)
    (hΛ : 0 ≤ Λ)
    (hblk : RWTent (osLogf ℓ Nf) s (2 - s) c d ∨ RWLinBlock (osLogf ℓ Nf) s (2 - s) ε₀ c d)
    (hsemi : Λ * (2 : ℝ) ^ ((ℓ : ℝ) * (2 + ε₀ * ((d : ℝ) - c))) ≤
      (2 : ℝ) ^ (((ℓ * d - ℓ * c : ℕ) : ℝ) / L0 ^ 2))
    (hreg : Λ * (2 : ℝ) ^ ((ℓ : ℝ) * (4 + 2 * ε₀ * ((d : ℝ) - c))) ≤
      (2 : ℝ) ^ (η₁ * ((ℓ * d - ℓ * c : ℕ) : ℝ)))
    (hm₁ : m₁ ≤ ℓ * d - ℓ * c) :
    ∃ ty : RWBlockType, ∃ CB : ℝ, 1 ≤ CB ∧
      RWBlockHyp' (ℓ * c) (ℓ * d) (ℓ * m) s η₁ L0 m₁ ty
        ((osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)) Λ CB P ∧
      ((d : ℝ) - c) * ((s + (osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)) / 2 -
          (ε₀ / 2 + 36 / L0 + ε₁)) ≤
        ((d : ℝ) - c) * rwGain s ε₁ L0 ((osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)) ty ∧
      rwLoss ty CB ≤ (2 : ℝ) ^ ((ℓ : ℝ) * (s + 2 * ε₀ * ((d : ℝ) - c))) := by
  rcases hblk with hT | hL
  · exact rw41_tent_block hℓ hne hU hdm hs0 hs1 hε₀ hε₁ hΛ hT hsemi
  · by_cases h1 : ((osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)) < s
    · exact rw41_normal_block hℓ hne hU hdm hs0 hε₀ hε₁ hL h1
    · have hslope := le_of_not_gt h1
      by_cases h2 : ((osLogf ℓ Nf d - osLogf ℓ Nf c) / ((d : ℝ) - c)) ≤ 2 - s
      · exact rw41_regular_block hℓ hne hU hdm hs0 hε₀ hΛ hL hslope h2 hreg hm₁
      · exact rw41_steep_block hℓ hne hU hdm hs0 hs1 hε₀ hε₁ hΛ hL hslope (lt_of_not_ge h2) hsemi

/-- The total gain `∏_j (2^{-L_j})^{-g_j}` on the coarse scales `ℓ e_j`. -/
theorem rw41_gain_prod {ℓ n : ℕ} {e : ℕ → ℕ} (he : ∀ j < n, e j < e (j + 1)) (g : ℕ → ℝ) :
    ∏ j ∈ range n, FrostmanDyadic.side (ℓ * e (min (j + 1) n) - ℓ * e (min j n)) ^ (-g j) =
      (2 : ℝ) ^ ((ℓ : ℝ) * ∑ j ∈ range n, ((e (j + 1) : ℝ) - e j) * g j) := by
  have hterm : ∀ j ∈ range n,
      FrostmanDyadic.side (ℓ * e (min (j + 1) n) - ℓ * e (min j n)) ^ (-g j) =
        (2 : ℝ) ^ ((ℓ : ℝ) * (((e (j + 1) : ℝ) - e j) * g j)) := by
    intro j hj
    have hj' := mem_range.mp hj
    rw [min_eq_left hj'.le, min_eq_left hj', side_neg_rpow_eq,
      Nat.cast_sub (Nat.mul_le_mul_left ℓ (he j hj').le)]
    push_cast
    congr 1; ring
  rw [prod_congr rfl hterm, ← Real.rpow_sum_of_pos (by norm_num), ← mul_sum]

end

end Kolmogorov.PointToSet
