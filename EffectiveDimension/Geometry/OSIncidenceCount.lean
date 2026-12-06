/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSDualTubes
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Orponen–Shmerkin, §2.4: counting tubes through squares

Source: Orponen–Shmerkin, arXiv:2106.03338v3, Lemma 2.11, Corollary 2.12 and the pair bound (2.7) in the
proof of Proposition 2.13.

* `card_le_of_box`: a part of a normalized `(δ,s,C)`-family lying in a box of `j` dyadic blocks of
  side `2^{n-m}` per coordinate has at most `(j+1)² C (2⁻ᵐ)^s |S|` elements.
* `card_slopeWindow_le`: at most `7(ℓ+1)` tubes through one square have slope indices in a window of
  `ℓ+1` consecutive values (Lemma 2.11).
* `card_slopeWindow_le_nc`: for a `(δ,s,C)`-family of tubes through one square, a slope window of `ℓ+1`
  values carries at most `4 C (2(2ℓ+6)δ)^s |S|` tubes (Corollary 2.12 (ii)).
* `card_inter_le`: for squares `p ≠ q` at `ℓ∞`-distance `D` and `(δ,s,C_T)`-families of at most `M`
  tubes, `|T(p) ∩ T(q)| ≤ 560 (C_T M)^θ (2ⁿ)^{1-θ} D^{-t}` whenever `t = sθ + 1 - θ`, `0 ≤ θ ≤ 1`
  (the bound `min{C_T M (δ/d)^s, 1/d} ≤ (C_T M δ^s)^θ d^{-t}` of (2.7)).
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

theorem os_parent_iterate (k : ℕ) (a : DyadicCellAddress) :
    (FrostmanDyadic.parent^[k]) a = (a.1 / 2 ^ k, a.2 / 2 ^ k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [FrostmanDyadic.parent, pow_succ']
    rw [Int.ediv_ediv_of_nonneg (by norm_num), Int.ediv_ediv_of_nonneg (by norm_num)]

theorem os_dyadicAncestor_eq {m n : ℕ} (a : DyadicCellAddress) :
    dyadicAncestor m n a = (a.1 / 2 ^ (n - m), a.2 / 2 ^ (n - m)) := by
  unfold dyadicAncestor; exact os_parent_iterate _ _

/-- Integers in `[c, c + jK)` have quotients by `K` in `[c/K, c/K + j]`. -/
theorem ediv_mem_Icc {K c x : ℤ} {j : ℕ} (hK : 0 < K) (h1 : c ≤ x) (h2 : x < c + j * K) :
    x / K ∈ Icc (c / K) (c / K + j) := by
  rw [mem_Icc]; constructor
  · exact Int.ediv_le_ediv hK h1
  · have : x / K ≤ (c + j * K) / K := Int.ediv_le_ediv hK h2.le
    rw [Int.add_mul_ediv_right _ _ hK.ne'] at this
    exact this

/-- **Box count.** If every element of `F ⊆ S` lies in a box `[c₁, c₁ + jK) × [c₂, c₂ + jK)` with
`K = 2^{n-m}`, then `|F| ≤ (j+1)² C (2⁻ᵐ)^s |S|` for a normalized `(δ,s,C)`-family `S`. -/
theorem card_le_of_box {n m : ℕ} (hm : m ≤ n) {s C : ℝ} {S F : Finset (ℤ × ℤ)}
    (hS : IsDyadicNonconcentrated n s C S) (hFS : F ⊆ S) (c₁ c₂ : ℤ) (j : ℕ)
    (hbox : ∀ T ∈ F, c₁ ≤ T.1 ∧ T.1 < c₁ + j * 2 ^ (n - m) ∧ c₂ ≤ T.2 ∧ T.2 < c₂ + j * 2 ^ (n - m)) :
    (F.card : ℝ) ≤ ((j : ℝ) + 1) ^ 2 * (C * (FrostmanDyadic.side m) ^ s * S.card) := by
  set K : ℤ := 2 ^ (n - m)
  have hK : 0 < K := by positivity
  set Q : Finset (ℤ × ℤ) := (Icc (c₁ / K) (c₁ / K + j)) ×ˢ (Icc (c₂ / K) (c₂ / K + j))
  have hsub : F ⊆ Q.biUnion (fun A => dyadicDescendants m n S A) := by
    intro T hT
    obtain ⟨h1, h2, h3, h4⟩ := hbox T hT
    rw [mem_biUnion]
    refine ⟨dyadicAncestor m n T, ?_, ?_⟩
    · rw [os_dyadicAncestor_eq, mem_product]
      exact ⟨ediv_mem_Icc hK h1 h2, ediv_mem_Icc hK h3 h4⟩
    · simp only [dyadicDescendants, mem_filter]; exact ⟨hFS hT, trivial⟩
  have hQ : (Q.card : ℝ) = ((j : ℝ) + 1) ^ 2 := by
    simp only [Q, card_product, Int.card_Icc]
    rw [show c₁ / K + j + 1 - c₁ / K = (j : ℤ) + 1 by ring,
      show c₂ / K + j + 1 - c₂ / K = (j : ℤ) + 1 by ring]
    rw [show ((j : ℤ) + 1).toNat = j + 1 by omega]
    push_cast; ring
  calc (F.card : ℝ) ≤ ((Q.biUnion (fun A => dyadicDescendants m n S A)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ A ∈ Q, ((dyadicDescendants m n S A).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _A ∈ Q, C * (FrostmanDyadic.side m) ^ s * S.card :=
        sum_le_sum (fun A _ => hS.descendant_le m hm A)
    _ = _ := by rw [sum_const, nsmul_eq_mul, hQ]

/-- **Lemma 2.11.** Tubes through one square with a fixed slope index: at most `7`. -/
theorem card_slopeFibre_le {n : ℕ} {p : ℤ × ℤ} (hp : OSUnitCell n p) (S : Finset (ℤ × ℤ))
    (hS : ∀ T ∈ S, OSSlopeOK n T ∧ osMeets n p T) (u : ℤ) :
    (S.filter (fun T => T.1 = u)).card ≤ 7 := by
  rcases (S.filter (fun T => T.1 = u)).eq_empty_or_nonempty with h | ⟨T₀, hT₀⟩
  · rw [h]; simp
  rw [mem_filter] at hT₀
  have hsub : S.filter (fun T => T.1 = u) ⊆ ({u} : Finset ℤ) ×ˢ Icc (T₀.2 - 3) (T₀.2 + 3) := by
    intro T hT
    rw [mem_filter] at hT
    have := intercept_close hp (hS T hT.1).1 (hT.2.trans hT₀.2.symm) (hS T hT.1).2 (hS T₀ hT₀.1).2
    rw [abs_le] at this
    rw [mem_product, mem_singleton, mem_Icc]
    exact ⟨hT.2, by omega, by omega⟩
  calc _ ≤ (({u} : Finset ℤ) ×ˢ Icc (T₀.2 - 3) (T₀.2 + 3)).card := card_le_card hsub
    _ = 7 := by simp only [card_product, card_singleton, Int.card_Icc, one_mul]; omega

/-- **Slope window, counting form.** Tubes through one square with slope index in `[u₀, u₀ + ℓ]`:
at most `7(ℓ+1)`. -/
theorem card_slopeWindow_le {n : ℕ} {p : ℤ × ℤ} (hp : OSUnitCell n p) (S : Finset (ℤ × ℤ))
    (hS : ∀ T ∈ S, OSSlopeOK n T ∧ osMeets n p T) (u₀ : ℤ) (ℓ : ℕ) :
    ((S.filter (fun T => u₀ ≤ T.1 ∧ T.1 ≤ u₀ + ℓ)).card : ℝ) ≤ 7 * ((ℓ : ℝ) + 1) := by
  have hsub : S.filter (fun T => u₀ ≤ T.1 ∧ T.1 ≤ u₀ + ℓ) ⊆
      (Icc u₀ (u₀ + ℓ)).biUnion (fun u => S.filter (fun T => T.1 = u)) := by
    intro T hT
    rw [mem_filter] at hT
    rw [mem_biUnion]
    exact ⟨T.1, mem_Icc.mpr hT.2, mem_filter.mpr ⟨hT.1, rfl⟩⟩
  have h1 := card_le_card hsub
  have h2 := card_biUnion_le (s := Icc u₀ (u₀ + ℓ)) (t := fun u => S.filter (fun T => T.1 = u))
  have h3 : ∑ u ∈ Icc u₀ (u₀ + ℓ), (S.filter (fun T => T.1 = u)).card ≤
      ∑ _u ∈ Icc u₀ (u₀ + ℓ), 7 := sum_le_sum (fun u _ => card_slopeFibre_le hp S hS u)
  rw [sum_const, smul_eq_mul, Int.card_Icc,
    show u₀ + ℓ + 1 - u₀ = ((ℓ + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast] at h3
  have : (S.filter (fun T => u₀ ≤ T.1 ∧ T.1 ≤ u₀ + ℓ)).card ≤ (ℓ + 1) * 7 := h1.trans (h2.trans h3)
  have : ((S.filter (fun T => u₀ ≤ T.1 ∧ T.1 ≤ u₀ + ℓ)).card : ℝ) ≤ ((ℓ + 1) * 7 : ℕ) := by
    exact_mod_cast this
  push_cast at this; linarith

theorem side_eq_mul_two_pow {n k : ℕ} (hk : k ≤ n) :
    FrostmanDyadic.side (n - k) = FrostmanDyadic.side n * 2 ^ k := by
  unfold FrostmanDyadic.side
  conv_rhs => rw [show n = (n - k) + k by omega, pow_add]
  rw [mul_assoc, ← mul_pow]; norm_num

/-- **Corollary 2.12 (ii), counting form.** For a normalized `(δ,s,C)`-family of tubes through one
square, a window of `ℓ+1` consecutive slope indices carries at most `4 C (2(2ℓ+6)δ)^s |S|` tubes. -/
theorem card_slopeWindow_le_nc {n : ℕ} {p : ℤ × ℤ} (hp : OSUnitCell n p) {S : Finset (ℤ × ℤ)}
    (hS : ∀ T ∈ S, OSSlopeOK n T ∧ osMeets n p T) {s C : ℝ} (hs : 0 ≤ s) (hC : 1 ≤ C)
    (hnc : IsDyadicNonconcentrated n s C S) (u₀ : ℤ) (ℓ : ℕ) :
    ((S.filter (fun T => u₀ ≤ T.1 ∧ T.1 ≤ u₀ + ℓ)).card : ℝ) ≤
      4 * C * (2 * (2 * (ℓ : ℝ) + 6) * FrostmanDyadic.side n) ^ s * S.card := by
  set F := S.filter (fun T => u₀ ≤ T.1 ∧ T.1 ≤ u₀ + ℓ)
  have hδ := osSide_mul_two_pow n
  have hsd := FrostmanDyadic.side_pos n
  have hFS : F ⊆ S := filter_subset _ _
  have hSpos : (0 : ℝ) ≤ S.card := by positivity
  rcases F.eq_empty_or_nonempty with hF | ⟨T₀, hT₀⟩
  · rw [hF, card_empty, Nat.cast_zero]; positivity
  have hT₀' := (mem_filter.mp hT₀)
  set L : ℕ := 2 * ℓ + 6
  set k : ℕ := Nat.log 2 L + 1
  have hLk : L < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) L
  have hkL : 2 ^ k ≤ 2 * L := by
    have := Nat.pow_log_le_self 2 (show L ≠ 0 by omega)
    rw [show k = Nat.log 2 L + 1 from rfl, pow_succ]; omega
  have hLr : ((L : ℕ) : ℝ) = 2 * (ℓ : ℝ) + 6 := by simp [L]
  rcases le_or_gt k n with hkn | hkn
  · -- box of one block at level `n - k`
    have hbox := card_le_of_box (m := n - k) (Nat.sub_le n k) hnc hFS u₀ (T₀.2 - ℓ - 3) 1 (by
      intro T hT
      have hT' := mem_filter.mp hT
      have hv := intercept_close_gen hp (hS T hT'.1).1 (hS T hT'.1).2 (hS T₀ hT₀'.1).2
      rw [abs_le] at hv
      have hu : |T.1 - T₀.1| ≤ ℓ := by rw [abs_le]; constructor <;> omega
      rw [show n - (n - k) = k by omega]
      have hLk' : (L : ℤ) < 2 ^ k := by exact_mod_cast hLk
      simp only [L] at hLk'; push_cast at hLk'
      refine ⟨hT'.2.1, by omega, by omega, by omega⟩)
    rw [side_eq_mul_two_pow hkn] at hbox
    have hmono : (FrostmanDyadic.side n * 2 ^ k) ^ s ≤
        (2 * (2 * (ℓ : ℝ) + 6) * FrostmanDyadic.side n) ^ s := by
      apply Real.rpow_le_rpow (by positivity) _ hs
      have : ((2 ^ k : ℕ) : ℝ) ≤ ((2 * L : ℕ) : ℝ) := by exact_mod_cast hkL
      push_cast at this; rw [hLr] at this
      nlinarith
    calc (F.card : ℝ) ≤ ((1 : ℕ) + 1 : ℝ) ^ 2 * (C * (FrostmanDyadic.side n * 2 ^ k) ^ s * S.card) :=
          hbox
      _ ≤ ((1 : ℕ) + 1 : ℝ) ^ 2 * (C * (2 * (2 * (ℓ : ℝ) + 6) * FrostmanDyadic.side n) ^ s * S.card) := by
          gcongr
      _ = _ := by push_cast; ring
  · -- the window is coarser than the unit scale
    have h1 : (2 : ℝ) ^ n ≤ L := by
      have := Nat.pow_log_le_self 2 (show L ≠ 0 by omega)
      have h' : 2 ^ n ≤ L := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) this
      exact_mod_cast h'
    have hge : 1 ≤ (2 * (2 * (ℓ : ℝ) + 6) * FrostmanDyadic.side n) := by
      rw [← hLr]; nlinarith
    have hp1 : 1 ≤ (2 * (2 * (ℓ : ℝ) + 6) * FrostmanDyadic.side n) ^ s := Real.one_le_rpow hge hs
    have hFc : (F.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card hFS
    calc (F.card : ℝ) ≤ 1 * 1 * 1 * S.card := by linarith
      _ ≤ 4 * C * (2 * (2 * (ℓ : ℝ) + 6) * FrostmanDyadic.side n) ^ s * S.card := by
          gcongr; linarith

/-- Interpolation: `x ≤ A` and `x ≤ B` give `x ≤ A^θ B^{1-θ}`. -/
theorem le_rpow_interp {x A B θ : ℝ} (hx : 0 ≤ x) (hA : x ≤ A) (hB : x ≤ B) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) : x ≤ A ^ θ * B ^ (1 - θ) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (Real.rpow_nonneg (h ▸ hA) _) (Real.rpow_nonneg (h ▸ hB) _)
  calc x = x ^ θ * x ^ (1 - θ) := by rw [← Real.rpow_add h]; simp
    _ ≤ A ^ θ * B ^ (1 - θ) := by
        exact mul_le_mul (Real.rpow_le_rpow hx hA hθ0) (Real.rpow_le_rpow hx hB (by linarith))
          (Real.rpow_nonneg hx _) (Real.rpow_nonneg (hx.trans hA) _)

theorem interp_identity {X Y D s θ : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hD : 0 < D) :
    (X * D ^ (-s)) ^ θ * (Y / D) ^ (1 - θ) = X ^ θ * Y ^ (1 - θ) * D ^ (-(s * θ + (1 - θ))) := by
  rw [Real.mul_rpow hX (by positivity), ← Real.rpow_mul hD.le, Real.div_rpow hY hD.le,
    neg_add, Real.rpow_add hD, Real.rpow_neg hD.le (1 - θ), neg_mul]
  field_simp

/-- **The pair bound (2.7).** For squares `p ≠ q` and tubes through them (those through `p` forming a
normalized `(δ,s,C)`-family of at most `M` tubes),
`|T(p) ∩ T(q)| ≤ 600 (C M)^θ (2ⁿ)^{1-θ} D^{-t}` where `D` is the `ℓ∞`-distance and `t = sθ + (1-θ)`. -/
theorem card_inter_le {n : ℕ} {p q : ℤ × ℤ} (hp : OSUnitCell n p) (hq : OSUnitCell n q) (hpq : p ≠ q)
    {Sp Sq : Finset (ℤ × ℤ)} (hSp : ∀ T ∈ Sp, OSSlopeOK n T ∧ osMeets n p T)
    (hSq : ∀ T ∈ Sq, OSSlopeOK n T ∧ osMeets n q T)
    {s t θ C M : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : t = s * θ + (1 - θ))
    (hC : 1 ≤ C) (hnc : IsDyadicNonconcentrated n s C Sp) (hM : (Sp.card : ℝ) ≤ M) :
    ((Sp ∩ Sq).card : ℝ) ≤ 600 * (C * M) ^ θ * ((2 : ℝ) ^ n) ^ (1 - θ) * (osDist p q : ℝ) ^ (-t) := by
  have hδ := osSide_mul_two_pow n
  have hsd := FrostmanDyadic.side_pos n
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hDpos : (0 : ℝ) < osDist p q := by exact_mod_cast osDist_pos hpq
  have hDlt : (osDist p q : ℝ) < 2 ^ n := by exact_mod_cast osDist_lt hp hq
  set D : ℝ := (osDist p q : ℝ) with hDdef
  have ht0 : 0 ≤ t := by rw [ht]; nlinarith
  have ht1 : t ≤ 1 := by rw [ht]; nlinarith
  set x : ℝ := ((Sp ∩ Sq).card : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hxS : x ≤ Sp.card := by simp only [x]; exact_mod_cast card_le_card inter_subset_left
  have hxM : x ≤ M := le_trans hxS hM
  have hM0 : 0 ≤ M := le_trans hx0 hxM
  have hCM : M ≤ C * M := le_mul_of_one_le_left hM0 hC
  have hRpos : 0 ≤ 600 * (C * M) ^ θ * ((2 : ℝ) ^ n) ^ (1 - θ) * D ^ (-t) := by positivity
  rcases lt_or_ge (osDist p q) 8 with hD8 | hD8
  · -- nearby squares: `x ≤ min(M, 14·2ⁿ)`
    have hB : x ≤ 14 * 2 ^ n := by
      have hsub : Sp ∩ Sq ⊆ Sp.filter (fun T => -(2 : ℤ) ^ n ≤ T.1 ∧ T.1 ≤ -(2 : ℤ) ^ n + (2 ^ (n + 1) - 1 : ℕ)) := by
        intro T hT
        have h := (hSp T (mem_inter.mp hT).1).1
        refine mem_filter.mpr ⟨(mem_inter.mp hT).1, h.1, ?_⟩
        have := h.2
        have h' : ((2 ^ (n + 1) - 1 : ℕ) : ℤ) = 2 * 2 ^ n - 1 := by
          rw [Nat.cast_sub (Nat.one_le_two_pow), pow_succ]; push_cast; ring
        rw [h']; omega
      have := card_slopeWindow_le hp Sp hSp (-(2 : ℤ) ^ n) (2 ^ (n + 1) - 1)
      have hc : ((2 ^ (n + 1) - 1 : ℕ) : ℝ) + 1 = 2 * 2 ^ n := by
        rw [Nat.cast_sub (Nat.one_le_two_pow), pow_succ]; push_cast; ring
      rw [hc] at this
      have h0 : x ≤ ((Sp.filter (fun T => -(2 : ℤ) ^ n ≤ T.1 ∧
          T.1 ≤ -(2 : ℤ) ^ n + (2 ^ (n + 1) - 1 : ℕ))).card : ℝ) := by
        simp only [x]; exact_mod_cast card_le_card hsub
      linarith
    have hi := le_rpow_interp hx0 (hxM.trans hCM) hB hθ0 hθ1
    have hD8' : D ≤ 8 := by rw [hDdef]; exact_mod_cast hD8.le
    have hDt : (1 : ℝ) / 8 ≤ D ^ (-t) := by
      rw [Real.rpow_neg hDpos.le]
      have : D ^ t ≤ 8 := by
        calc D ^ t ≤ 8 ^ t := Real.rpow_le_rpow hDpos.le hD8' ht0
          _ ≤ 8 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht1
          _ = 8 := by simp
      rw [one_div]; exact inv_anti₀ (by positivity) this
    have h14 : (14 * (2 : ℝ) ^ n) ^ (1 - θ) ≤ 14 * ((2 : ℝ) ^ n) ^ (1 - θ) := by
      rw [Real.mul_rpow (by norm_num) h2n.le]
      gcongr
      calc (14 : ℝ) ^ (1 - θ) ≤ 14 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 14 := by simp
    calc x ≤ (C * M) ^ θ * (14 * 2 ^ n) ^ (1 - θ) := hi
      _ ≤ (C * M) ^ θ * (14 * ((2 : ℝ) ^ n) ^ (1 - θ)) := by gcongr
      _ = 112 * (C * M) ^ θ * ((2 : ℝ) ^ n) ^ (1 - θ) * (1 / 8) := by ring
      _ ≤ 600 * (C * M) ^ θ * ((2 : ℝ) ^ n) ^ (1 - θ) * D ^ (-t) := by gcongr; norm_num
  · -- separated squares
    rcases (Sp ∩ Sq).eq_empty_or_nonempty with he | ⟨T₀, hT₀⟩
    · simp only [x, he, card_empty, Nat.cast_zero]; exact hRpos
    have hT₀p := hSp T₀ (mem_inter.mp hT₀).1
    have hT₀q := hSq T₀ (mem_inter.mp hT₀).2
    set ℓ : ℕ := ⌊16 * 2 ^ n / D⌋₊
    have hℓ : (ℓ : ℝ) ≤ 16 * 2 ^ n / D := Nat.floor_le (by positivity)
    have hℓ' : 16 * 2 ^ n / D < (ℓ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hwin : Sp ∩ Sq ⊆ Sp.filter (fun T => T₀.1 - (ℓ + 1 : ℕ) ≤ T.1 ∧
        T.1 ≤ T₀.1 - (ℓ + 1 : ℕ) + (2 * ℓ + 2 : ℕ)) := by
      intro T hT
      have hTp := hSp T (mem_inter.mp hT).1
      have hTq := hSq T (mem_inter.mp hT).2
      have hc := slope_close hq hTp.1 hT₀p.1 hTp.2 hTq.2 hT₀p.2 hT₀q.2 hD8
      have hlt : |T.1 - T₀.1| < (ℓ : ℤ) + 2 := by
        have h1 : (|T.1 - T₀.1| : ℝ) < 16 * 2 ^ n / D + 1 := by
          rw [div_add_one hDpos.ne', lt_div_iff₀ hDpos]; exact hc
        have : ((|T.1 - T₀.1| : ℤ) : ℝ) < (((ℓ : ℤ) + 2 : ℤ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast this
      rw [abs_lt] at hlt
      refine mem_filter.mpr ⟨(mem_inter.mp hT).1, by push_cast; omega, by push_cast; omega⟩
    have hA := card_slopeWindow_le_nc hp hSp hs hC hnc (T₀.1 - (ℓ + 1 : ℕ)) (2 * ℓ + 2)
    have hBw := card_slopeWindow_le hp Sp hSp (T₀.1 - (ℓ + 1 : ℕ)) (2 * ℓ + 2)
    have hxw : x ≤ ((Sp.filter (fun T => T₀.1 - (ℓ + 1 : ℕ) ≤ T.1 ∧
        T.1 ≤ T₀.1 - (ℓ + 1 : ℕ) + (2 * ℓ + 2 : ℕ))).card : ℝ) := by
      simp only [x]; exact_mod_cast card_le_card hwin
    have hD1 : 1 ≤ D := by rw [hDdef]; exact_mod_cast (show (1 : ℤ) ≤ osDist p q by
      have := osDist_pos hpq; omega)
    -- the nonconcentration bound
    have hwidth : 2 * (2 * ((2 * ℓ + 2 : ℕ) : ℝ) + 6) * FrostmanDyadic.side n ≤ 148 / D := by
      push_cast
      have h1 : 2 * (2 * (2 * (ℓ : ℝ) + 2) + 6) ≤ 148 * 2 ^ n / D := by
        have : (ℓ : ℝ) * D ≤ 16 * 2 ^ n := by rwa [le_div_iff₀ hDpos] at hℓ
        rw [le_div_iff₀ hDpos]; nlinarith
      calc 2 * (2 * (2 * (ℓ : ℝ) + 2) + 6) * FrostmanDyadic.side n
          ≤ 148 * 2 ^ n / D * FrostmanDyadic.side n := by gcongr
        _ = 148 / D := by
          rw [div_mul_eq_mul_div, mul_assoc, mul_comm ((2:ℝ) ^ n), hδ, mul_one]
    have hAx : x ≤ 592 * C * M * D ^ (-s) := by
      have hp148 : (148 / D) ^ s ≤ 148 * D ^ (-s) := by
        rw [Real.div_rpow (by norm_num) hDpos.le, Real.rpow_neg hDpos.le, div_eq_mul_inv]
        gcongr
        calc (148 : ℝ) ^ s ≤ 148 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
          _ = 148 := by simp
      calc x ≤ 4 * C * (2 * (2 * ((2 * ℓ + 2 : ℕ) : ℝ) + 6) * FrostmanDyadic.side n) ^ s * Sp.card :=
            hxw.trans hA
        _ ≤ 4 * C * (148 / D) ^ s * M := by
            gcongr
        _ ≤ 4 * C * (148 * D ^ (-s)) * M := by gcongr
        _ = 592 * C * M * D ^ (-s) := by ring
    have hBx : x ≤ 245 * 2 ^ n / D := by
      have : x ≤ 7 * (((2 * ℓ + 2 : ℕ) : ℝ) + 1) := hxw.trans hBw
      push_cast at this
      have h3 : (3 : ℝ) ≤ 3 * 2 ^ n / D := by
        rw [le_div_iff₀ hDpos]; linarith
      calc x ≤ 7 * (2 * (ℓ : ℝ) + 2 + 1) := this
        _ ≤ 7 * (2 * (16 * 2 ^ n / D) + 3 * 2 ^ n / D) := by linarith
        _ = 245 * 2 ^ n / D := by ring
    have hi := le_rpow_interp hx0 hAx hBx hθ0 hθ1
    rw [show 592 * C * M * D ^ (-s) = (592 * (C * M)) * D ^ (-s) by ring,
      show 245 * (2 : ℝ) ^ n / D = (245 * 2 ^ n) / D by ring,
      interp_identity (by positivity) (by positivity) hDpos, ← ht] at hi
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by norm_num) h2n.le] at hi
    have h592 : (592 : ℝ) ^ θ * 245 ^ (1 - θ) ≤ 600 := by
      calc (592 : ℝ) ^ θ * 245 ^ (1 - θ) ≤ 592 ^ θ * 592 ^ (1 - θ) := by
            gcongr; norm_num
        _ = 592 := by rw [← Real.rpow_add (by norm_num)]; simp
        _ ≤ 600 := by norm_num
    calc x ≤ 592 ^ θ * (C * M) ^ θ * (245 ^ (1 - θ) * ((2 : ℝ) ^ n) ^ (1 - θ)) * D ^ (-t) := hi
      _ = (592 ^ θ * 245 ^ (1 - θ)) * (C * M) ^ θ * ((2 : ℝ) ^ n) ^ (1 - θ) * D ^ (-t) := by ring
      _ ≤ 600 * (C * M) ^ θ * ((2 : ℝ) ^ n) ^ (1 - θ) * D ^ (-t) := by gcongr

end

end Kolmogorov.PointToSet
