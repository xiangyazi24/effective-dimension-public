/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSThmA1SlopeFibreEnergy

/-!
# Orponen–Shmerkin, Appendix A: heavy squares (A.8) and counting bounds

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Appendix A, §A.3 (text l. 2330–2345).

* `card_tubes_through_le`: at most `2^{k+4}` tubes with slopes in `[-1, 1)` meet a square.
* `card_unitCells_le`: at most `2^{2n}` squares in `[0, 1)²`.
* `os_heavy_squares` ((A.8)): the squares `Q` with `|P ∩ Q| ≥ |P| / (2 |D_Δ(P)|)` carry half of `P`,
  and they form a `(Δ, t)`-set.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- At most `2^{k+4}` tubes with slopes in `[-1, 1)` meet one square. -/
theorem card_tubes_through_le {k : ℕ} {p : ℤ × ℤ} (hp : OSUnitCell k p) {S : Finset (ℤ × ℤ)}
    (hS : ∀ T ∈ S, OSSlopeOK k T ∧ osMeets k p T) : S.card ≤ 2 ^ (k + 4) := by
  classical
  have h7 : S.card ≤ 7 * (S.image Prod.fst).card :=
    card_le_mul_card_image S 7 fun u _ => card_slopeFibre_le hp S hS u
  have hsub : S.image Prod.fst ⊆ Ico (-(2 : ℤ) ^ k) (2 ^ k) := by
    intro a ha
    obtain ⟨T, hT, rfl⟩ := mem_image.mp ha
    obtain ⟨h1, h2⟩ := (hS T hT).1
    exact mem_Ico.mpr ⟨h1, h2⟩
  have hc : (Ico (-(2 : ℤ) ^ k) (2 ^ k)).card = 2 ^ (k + 1) := by
    rw [Int.card_Ico, pow_succ]
    have : (2 : ℤ) ^ k - -2 ^ k = ((2 ^ k * 2 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have := card_le_card hsub
  rw [hc] at this
  calc S.card ≤ 7 * 2 ^ (k + 1) := h7.trans (Nat.mul_le_mul_left 7 this)
    _ ≤ 2 ^ (k + 4) := by
        rw [show 2 ^ (k + 4) = 8 * 2 ^ (k + 1) by rw [show k + 4 = (k + 1) + 3 by omega, pow_add]; ring]
        omega

/-- At most `2^{2n}` squares lie in `[0, 1)²`. -/
theorem card_unitCells_le {n : ℕ} {P : Finset (ℤ × ℤ)} (hP : ∀ p ∈ P, OSUnitCell n p) :
    P.card ≤ 2 ^ (2 * n) := by
  have hsub : P ⊆ Ico (0 : ℤ) (2 ^ n) ×ˢ Ico (0 : ℤ) (2 ^ n) := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := hP p hp
    exact mem_product.mpr ⟨mem_Ico.mpr ⟨h1, h2⟩, mem_Ico.mpr ⟨h3, h4⟩⟩
  have := card_le_card hsub
  rw [card_product, Int.card_Ico, sub_zero] at this
  have e : ((2 : ℤ) ^ n).toNat = 2 ^ n := by
    rw [show (2 : ℤ) ^ n = ((2 ^ n : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
  rw [e, ← pow_add, ← two_mul] at this
  exact this

/-- **Heavy squares** ((A.8)). Let `P` be a `(δ, t, C)`-set at level `n` and `Q₀ = D_Δ(P)`. The squares
`Q ∈ Q₀` with `|P| ≤ 2 |Q₀| |P ∩ Q|` carry at least half of `P`, and they form a
`(Δ, t, 4 C² |Q₀| Δ^t)`-set. -/
theorem os_heavy_squares {m n : ℕ} (hmn : m ≤ n) {t C : ℝ} {P : Finset (ℤ × ℤ)}
    (hP : IsDyadicNonconcentrated n t C P) :
    ∃ Qh ⊆ P.image (osAnc m n),
      (P.card : ℝ) ≤ 2 * (P.filter fun p => osAnc m n p ∈ Qh).card ∧
      (∀ Q ∈ Qh, (P.card : ℝ) ≤ 2 * (P.image (osAnc m n)).card * osFib m n P Q) ∧
      IsDyadicNonconcentrated m t
        (4 * C ^ 2 * (P.image (osAnc m n)).card * FrostmanDyadic.side m ^ t) Qh := by
  classical
  set Q0 := P.image (osAnc m n) with hQ0
  set Qh := Q0.filter fun Q => P.card ≤ 2 * Q0.card * osFib m n P Q with hQh
  obtain ⟨hPne, ht0, hC, hcount⟩ := hP
  have hPpos : (0 : ℝ) < P.card := by exact_mod_cast hPne.card_pos
  have hQ0pos : (0 : ℝ) < Q0.card := by exact_mod_cast (hPne.image _).card_pos
  -- `|P| = Σ_{Q ∈ Q₀} |P ∩ Q|`
  have htot : (P.card : ℝ) = ∑ Q ∈ Q0, (osFib m n P Q : ℝ) := by
    unfold osFib; exact_mod_cast card_eq_sum_card_image (osAnc m n) P
  have hsplit := sum_filter_add_sum_filter_not Q0
    (fun Q => P.card ≤ 2 * Q0.card * osFib m n P Q) (fun Q => (osFib m n P Q : ℝ))
  have hlight : ∑ Q ∈ Q0.filter (fun Q => ¬ P.card ≤ 2 * Q0.card * osFib m n P Q),
      (osFib m n P Q : ℝ) ≤ P.card / 2 := by
    calc _ ≤ ∑ _Q ∈ Q0.filter (fun Q => ¬ P.card ≤ 2 * Q0.card * osFib m n P Q),
          (P.card : ℝ) / (2 * Q0.card) := by
          apply sum_le_sum; intro Q hQ
          have h := (mem_filter.mp hQ).2; push Not at h
          have h' : ((2 * Q0.card * osFib m n P Q : ℕ) : ℝ) < P.card := by exact_mod_cast h
          push_cast at h'
          rw [le_div_iff₀ (by positivity)]; linarith
      _ ≤ Q0.card * ((P.card : ℝ) / (2 * Q0.card)) := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset _ _))
            (by positivity)
      _ = P.card / 2 := by field_simp
  have hP1 : (P.filter fun p => osAnc m n p ∈ Qh).card = ∑ Q ∈ Qh, osFib m n P Q := by
    unfold osFib
    have hfw := card_eq_sum_card_fiberwise (f := osAnc m n)
      (s := P.filter fun p => osAnc m n p ∈ Qh) (t := Qh) (fun p hp => (mem_filter.mp hp).2)
    rw [hfw]
    refine sum_congr rfl fun Q hQ => ?_
    congr 1; ext p; simp only [mem_filter]
    constructor
    · rintro ⟨⟨hp, -⟩, hpQ⟩; exact ⟨hp, hpQ⟩
    · rintro ⟨hp, hpQ⟩; exact ⟨⟨hp, hpQ ▸ hQ⟩, hpQ⟩
  have hheavy : (P.card : ℝ) ≤ 2 * (P.filter fun p => osAnc m n p ∈ Qh).card := by
    rw [hP1]; push_cast; linarith
  have hfib_le : ∀ Q, (osFib m n P Q : ℝ) ≤ C * FrostmanDyadic.side m ^ t * P.card := fun Q =>
    hcount m hmn Q
  -- `1 ≤ 2 C Δ^t |Qh|`
  have hQhlow : (1 : ℝ) ≤ 2 * C * FrostmanDyadic.side m ^ t * Qh.card := by
    have h1 : (P.card : ℝ) ≤ 2 * ∑ Q ∈ Qh, (osFib m n P Q : ℝ) := by
      have := hheavy; rw [hP1] at this; push_cast at this; exact this
    have h2 : ∑ Q ∈ Qh, (osFib m n P Q : ℝ) ≤ Qh.card * (C * FrostmanDyadic.side m ^ t * P.card) := by
      calc _ ≤ ∑ _Q ∈ Qh, C * FrostmanDyadic.side m ^ t * P.card := sum_le_sum fun Q _ => hfib_le Q
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have : (P.card : ℝ) * 1 ≤ P.card * (2 * C * FrostmanDyadic.side m ^ t * Qh.card) := by nlinarith
    exact le_of_mul_le_mul_left this hPpos
  have hQhne : Qh.Nonempty := by
    rw [← card_pos]; by_contra h; push Not at h
    rw [Nat.le_zero.mp h, Nat.cast_zero, mul_zero] at hQhlow; linarith
  refine ⟨Qh, filter_subset _ _, hheavy, fun Q hQ => ?_, hQhne, ht0,
    mul_nonneg (by positivity) (Real.rpow_nonneg (FrostmanDyadic.side_pos m).le _), fun j hj R => ?_⟩
  · have := (mem_filter.mp hQ).2
    exact_mod_cast this
  -- descendants of `R`
  set D := dyadicDescendants j m Qh R
  have hsum := sum_osFib_le_desc hj hmn P D R fun U hU => (mem_filter.mp hU).2
  have hlowD : (D.card : ℝ) * (P.card / (2 * Q0.card)) ≤ ∑ Q ∈ D, (osFib m n P Q : ℝ) := by
    calc (D.card : ℝ) * (P.card / (2 * Q0.card)) = ∑ _Q ∈ D, (P.card : ℝ) / (2 * Q0.card) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          apply sum_le_sum; intro Q hQ
          have hQ' := (mem_filter.mp (mem_filter.mp hQ).1).2
          have h' : ((P.card : ℕ) : ℝ) ≤ ((2 * Q0.card * osFib m n P Q : ℕ) : ℝ) := by exact_mod_cast hQ'
          push_cast at h'
          rw [div_le_iff₀ (by positivity)]; linarith
  have hdesc : (∑ Q ∈ D, (osFib m n P Q : ℝ)) ≤ C * FrostmanDyadic.side j ^ t * P.card := by
    have : ((∑ Q ∈ D, osFib m n P Q : ℕ) : ℝ) ≤ (dyadicDescendants j n P R).card := by
      exact_mod_cast hsum
    push_cast at this
    exact this.trans (hcount j (hj.trans hmn) R)
  have hD : (D.card : ℝ) ≤ 2 * Q0.card * C * FrostmanDyadic.side j ^ t := by
    have h := hlowD.trans hdesc
    have e : (D.card : ℝ) * (P.card / (2 * Q0.card)) = D.card * P.card / (2 * Q0.card) := by ring
    rw [e, div_le_iff₀ (by positivity)] at h
    have : (D.card : ℝ) * P.card ≤ (2 * Q0.card * C * FrostmanDyadic.side j ^ t) * P.card := by
      linarith
    exact le_of_mul_le_mul_right this hPpos
  have hsj : 0 ≤ FrostmanDyadic.side j ^ t := Real.rpow_nonneg (FrostmanDyadic.side_pos j).le _
  calc (D.card : ℝ) ≤ 2 * Q0.card * C * FrostmanDyadic.side j ^ t * 1 := by linarith
    _ ≤ 2 * Q0.card * C * FrostmanDyadic.side j ^ t * (2 * C * FrostmanDyadic.side m ^ t * Qh.card) := by
        gcongr
    _ = 4 * C ^ 2 * Q0.card * FrostmanDyadic.side m ^ t * FrostmanDyadic.side j ^ t * Qh.card := by ring

end

end Kolmogorov.PointToSet
