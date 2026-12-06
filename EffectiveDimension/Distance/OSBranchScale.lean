/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSSlopeUniform

/-!
# Orponen–Shmerkin 2301.10199, the branching scale of Proposition 4.34(a)

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, §4.5 (text l. 1442–1520), Corollary 2.13.

* `exists_branch_scale`: a discrete form of Corollary 2.13. If `f : ℕ → ℝ` satisfies
  `s x - E ≤ f x` on `[0, m]` and `f a ≤ 2 a` at `a = ⌈ζ m / 12⌉`, then some `m̄ ∈ [ζ m / 12, m / 3]`
  has `f m̄ + (s - ζ)(x - m̄) ≤ f x` for all `x ∈ [m̄, m]`. The point `m̄` minimises
  `f x - (s - ζ) x` on `[⌈ζ m / 12⌉, m]`. The paper applies Corollary 2.13 with `√ζ`; here the
  slope loss `ζ` is a free parameter.
* `IsDeltaSetZ.refine`: a `(2^{-n}, s, C)`-set of slopes `E` is a `(2^{-(n+d)}, s, 2^d C)`-set when
  written at level `n + d`, i.e. as `E · 2^d`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- **OS Corollary 2.13**, discrete form (the argmin of `f x - (s - ζ) x`). -/
theorem exists_branch_scale {f : ℕ → ℝ} {m : ℕ} {s ζ E : ℝ} (hζ : 0 < ζ) (hζs : ζ ≤ s)
    (hζ1 : ζ ≤ 1) (hE : 0 ≤ E) (hm : 6 * E + 24 ≤ ζ * m) (hlow : ∀ x, x ≤ m → s * x - E ≤ f x)
    (hup : ∀ x, x ≤ m → f x ≤ 2 * x) :
    ∃ mb : ℕ, ζ * m / 12 ≤ mb ∧ 3 * mb ≤ m ∧
      ∀ x : ℕ, mb ≤ x → x ≤ m → f mb + (s - ζ) * ((x : ℝ) - mb) ≤ f x := by
  set a0 : ℕ := ⌈ζ * m / 12⌉₊ with ha0
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ha0lt : (a0 : ℝ) < ζ * m / 12 + 1 := Nat.ceil_lt_add_one (by positivity)
  have ha0ge : ζ * m / 12 ≤ a0 := Nat.le_ceil _
  have hζm : ζ * m ≤ m := by nlinarith
  have ha0m : a0 ≤ m := by
    have : (a0 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  obtain ⟨mb, hmb, hmin⟩ := (Icc a0 m).exists_min_image (fun x => f x - (s - ζ) * x)
    ⟨a0, mem_Icc.2 ⟨le_rfl, ha0m⟩⟩
  rw [mem_Icc] at hmb
  have hmbge : (a0 : ℝ) ≤ mb := by exact_mod_cast hmb.1
  have h1 := hmin a0 (mem_Icc.2 ⟨le_rfl, ha0m⟩)
  have h2 := hlow mb hmb.2
  have h3 := hup a0 ha0m
  have ha0n : (0 : ℝ) ≤ a0 := Nat.cast_nonneg _
  have hsz : 0 ≤ s - ζ := by linarith
  have h4 : (s - ζ) * 0 ≤ (s - ζ) * a0 := mul_le_mul_of_nonneg_left ha0n hsz
  refine ⟨mb, ha0ge.trans hmbge, ?_, fun x hx hxm => ?_⟩
  · have hle : ζ * mb ≤ ζ * m / 3 := by nlinarith
    have : (3 * mb : ℝ) ≤ m := by
      have := (mul_le_mul_iff_of_pos_left hζ).1 (show ζ * (3 * mb) ≤ ζ * m by linarith)
      exact this
    exact_mod_cast this
  · have := hmin x (mem_Icc.2 ⟨hmb.1.trans hx, hxm⟩)
    linarith

/-- A `(2^{-n}, s, C)`-set of slopes written at level `n + d`. -/
theorem IsDeltaSetZ.refine {n d : ℕ} {s C : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {E : Finset ℤ}
    (h : IsDeltaSetZ ((2 : ℝ) ^ (-(n : ℝ))) s C E) :
    IsDeltaSetZ ((2 : ℝ) ^ (-((n + d : ℕ) : ℝ))) s (C * 2 ^ d) (E.image (· * 2 ^ d)) := by
  classical
  have hδ : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ)) := by positivity
  have hδ1 : (2 : ℝ) ^ (-(n : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  have hC := h.nonneg_const hδ hδ1
  obtain ⟨hne, hb⟩ := h
  have hinj : Function.Injective (fun k : ℤ => k * 2 ^ d) := fun a b hab =>
    mul_right_cancel₀ (by positivity) hab
  have hcard : (E.image (· * 2 ^ d)).card = E.card := card_image_of_injective _ hinj
  have hval : ∀ k : ℤ, (((k * 2 ^ d : ℤ) : ℝ)) * (2 : ℝ) ^ (-((n + d : ℕ) : ℝ)) =
      (k : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) := by
    intro k
    push_cast
    rw [show (-((n : ℝ) + d)) = -(n : ℝ) + -(d : ℝ) by ring,
      Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num) (d : ℝ), Real.rpow_natCast]
    field_simp
  refine ⟨hne.image _, fun x r hr hr1 => ?_⟩
  have hsub : ((E.image (· * 2 ^ d)).filter fun k : ℤ =>
      |(k : ℝ) * (2 : ℝ) ^ (-((n + d : ℕ) : ℝ)) - x| < r) ⊆
      (E.filter fun k : ℤ => |(k : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) - x| < r).image (· * 2 ^ d) := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hq1
    rw [hval] at hq2
    exact mem_image_of_mem _ (mem_filter.2 ⟨hk, hq2⟩)
  have hc1 := (card_le_card hsub).trans card_image_le
  have hc1' : (((E.image (· * 2 ^ d)).filter fun k : ℤ =>
      |(k : ℝ) * (2 : ℝ) ^ (-((n + d : ℕ) : ℝ)) - x| < r).card : ℝ) ≤
      (E.filter fun k : ℤ => |(k : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) - x| < r).card := by exact_mod_cast hc1
  rw [hcard]
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hrs : 0 ≤ r ^ s := Real.rpow_nonneg hr0.le s
  have hEc : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  rcases le_or_gt ((2 : ℝ) ^ (-(n : ℝ))) r with hrn | hrn
  · have := hb x r hrn hr1
    have : C * r ^ s * E.card ≤ C * 2 ^ d * r ^ s * E.card := by
      have : C * r ^ s * E.card * 1 ≤ C * r ^ s * E.card * 2 ^ d :=
        mul_le_mul_of_nonneg_left h2d (by positivity)
      linarith
    linarith
  · have hmono : (E.filter fun k : ℤ => |(k : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) - x| < r) ⊆
        (E.filter fun k : ℤ => |(k : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) - x| < (2 : ℝ) ^ (-(n : ℝ))) :=
      fun k hk => by
        simp only [mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.trans hrn⟩
    have hmono' := (card_le_card hmono)
    have h5 := hb x _ le_rfl hδ1
    have h6 : (2 : ℝ) ^ (-(n : ℝ)) ≤ 2 ^ d * r := by
      have : (2 : ℝ) ^ (-((n + d : ℕ) : ℝ)) * 2 ^ d = (2 : ℝ) ^ (-(n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]; push_cast; ring_nf
      nlinarith
    have h7 : ((2 : ℝ) ^ (-(n : ℝ))) ^ s ≤ 2 ^ d * r ^ s := by
      calc ((2 : ℝ) ^ (-(n : ℝ))) ^ s ≤ (2 ^ d * r) ^ s := Real.rpow_le_rpow hδ.le h6 hs0
        _ = (2 ^ d) ^ s * r ^ s := Real.mul_rpow (by positivity) hr0.le
        _ ≤ 2 ^ d * r ^ s := by
          gcongr
          calc ((2 : ℝ) ^ d) ^ s ≤ ((2 : ℝ) ^ d) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2d hs1
            _ = 2 ^ d := Real.rpow_one _
    have h8 : ((E.filter fun k : ℤ => |(k : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) - x| < r).card : ℝ) ≤
        C * ((2 : ℝ) ^ (-(n : ℝ))) ^ s * E.card := le_trans (by exact_mod_cast hmono') h5
    have h9 : C * ((2 : ℝ) ^ (-(n : ℝ))) ^ s * E.card ≤ C * (2 ^ d * r ^ s) * E.card := by
      gcongr
    linarith

/-- Fibres of constant size: the preimage of `Z ⊆ q(S)` has `K |Z|` elements. -/
theorem card_filter_mem_of_const_fibre {S : Finset ℤ} {q : ℤ → ℤ} {K : ℕ}
    (hK : ∀ R ∈ S.image q, (S.filter (q · = R)).card = K) {Z : Finset ℤ} (hZ : Z ⊆ S.image q) :
    (S.filter fun k => q k ∈ Z).card = K * Z.card := by
  classical
  rw [card_eq_sum_card_fiberwise (s := S.filter fun k => q k ∈ Z) (f := q) (t := Z)
    (fun x hx => (mem_filter.1 hx).2)]
  have e : ∀ b ∈ Z, ((S.filter fun k => q k ∈ Z).filter fun a => q a = b) =
      S.filter (q · = b) := by
    intro b hb
    ext k
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hb⟩, h3⟩
  rw [sum_congr rfl fun b hb => (e b hb ▸ hK b (hZ hb)), sum_const, smul_eq_mul, mul_comm]

theorem ediv_two_pow_ediv_two_pow (k : ℤ) (a b : ℕ) : k / 2 ^ a / 2 ^ b = k / 2 ^ (a + b) := by
  rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_add]

theorem mul_two_pow_ediv_two_pow (k : ℤ) (c d : ℕ) : k * 2 ^ d / 2 ^ (c + d) = k / 2 ^ c := by
  rw [pow_add, mul_comm k, mul_comm ((2 : ℤ) ^ c)]
  exact Int.mul_ediv_mul_of_pos _ _ (by positivity)

end

end Kolmogorov.PointToSet
