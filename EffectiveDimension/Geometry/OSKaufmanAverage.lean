/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSKaufmanEnergy
import EffectiveDimension.Geometry.OSElementaryIncidence
import EffectiveDimension.Geometry.OSCellFrostman

/-!
# Orponen–Shmerkin, Lemma A.6: good directions by Kaufman's averaging argument

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Lemma A.6 and its proof (text l. 2439–2503).

Everything is at one level `k` (unit `Δ = 2⁻ᵏ`). The points are unit cells `q ∈ [0, 2^k)²` of a
`(Δ, s, C_P)`-set `P` (the paper's `(Δ, t)`-set with `t > s`; only the exponent `s` is used) (the rescaled `S_Q(P ∩ Q)`), the directions are integers `a` with `|a| ≤ 2^k` forming
a `(Δ, s, C_S)`-set `S` (slope `σ = a Δ`), and the projection `π_σ(x, y) = y − σ x` (the main-text
convention; the appendix writes `x − σ y` with the coordinates swapped) is read at scale `Δ` as
`osProj k a q = ⌊(2^k q₂ − a q₁) / 2^k⌋`.

* `card_le_of_diam`: a subset of diameter `< ρ` of a one-dimensional `(Δ, s, C)`-set has
  at most `2 C (2ρΔ)^s |X|` points.
* `card_slope_near_le`: for `p ≠ q` at `ℓ∞` distance `D`, at most `2 C_S (8(r + 1)/D)^s |S|` directions
  bring `π_σ p` and `π_σ q` within `r` cells (the Frostman property of `ν` in the paper).
* `sum_slope_energy_le`: the inner integral `∫ |π_σ(x) − π_σ(y)|^{-s} dν(σ) ≲ |x − y|^{-s}`.
* `os_kaufman_good_slopes` (**Lemma A.6**): at least half of the directions `σ ∈ S` are good: for every
  `P' ⊆ P` with `|P| ≤ L |P'|`, the projection `π_σ(P')` contains a `(Δ, s, C)`-set with
  `C = 52800 C_P C_S (k + 2)² L² (k + 5)`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- The projection `π_σ(x, y) = y − σ x`, `σ = a 2^{-k}`, of the unit cell `q`, as a level-`k` index. -/
def osProj (k : ℕ) (a : ℤ) (q : ℤ × ℤ) : ℤ := (2 ^ k * q.2 - a * q.1) / 2 ^ k

theorem osProj_near {k : ℕ} (a : ℤ) (p q : ℤ × ℤ) {r : ℤ} (h : |osProj k a p - osProj k a q| ≤ r) :
    |2 ^ k * (p.2 - q.2) - a * (p.1 - q.1)| < (r + 1) * 2 ^ k := by
  have hD : (0 : ℤ) < 2 ^ k := by positivity
  obtain ⟨h1, h2⟩ := int_ediv_bounds hD (2 ^ k * p.2 - a * p.1)
  obtain ⟨h3, h4⟩ := int_ediv_bounds hD (2 ^ k * q.2 - a * q.1)
  rw [abs_le] at h
  have e1 : (osProj k a p - osProj k a q) * 2 ^ k ≤ r * 2 ^ k :=
    mul_le_mul_of_nonneg_right h.2 hD.le
  have e2 : -r * 2 ^ k ≤ (osProj k a p - osProj k a q) * 2 ^ k :=
    mul_le_mul_of_nonneg_right h.1 hD.le
  simp only [osProj] at e1 e2
  rw [abs_lt]; constructor <;> nlinarith

theorem osProj_mem {k : ℕ} {a : ℤ} (ha : |a| ≤ 2 ^ k) {q : ℤ × ℤ} (hq : OSUnitCell k q) :
    -2 ^ k ≤ osProj k a q ∧ osProj k a q < 2 * 2 ^ k := by
  have hD : (0 : ℤ) < 2 ^ k := by positivity
  obtain ⟨q1, q2, q3, q4⟩ := hq
  rw [abs_le] at ha
  have hb1 : -(2 ^ k * 2 ^ k) ≤ 2 ^ k * q.2 - a * q.1 := by nlinarith
  have hb2 : 2 ^ k * q.2 - a * q.1 < 2 * 2 ^ k * 2 ^ k := by nlinarith
  constructor
  · exact Int.le_ediv_of_mul_le hD (by linarith)
  · exact Int.ediv_lt_of_lt_mul hD hb2

/-- **Diameter counts.** A subset of diameter `< ρ` (`ρ ≥ 1`) of a one-dimensional `(Δ, s, C)`-set `X` has
at most `2 C (2 ρ Δ)^s |X|` points. -/
theorem card_le_of_diam {k : ℕ} {s C : ℝ} (hs0 : 0 ≤ s) (hC : 1 ≤ C) {X F : Finset ℤ}
    (hX : IsDyadicNonconcentrated k s C (X.image fun x => (x, (0 : ℤ)))) (hF : F ⊆ X) {ρ : ℝ}
    (hρ : 1 ≤ ρ) (hdiam : ∀ a ∈ F, ∀ a' ∈ F, ((a - a' : ℤ) : ℝ) < ρ) :
    (F.card : ℝ) ≤ 2 * C * (2 * ρ * FrostmanDyadic.side k) ^ s * X.card := by
  classical
  have hsd := FrostmanDyadic.side_pos k
  rcases F.eq_empty_or_nonempty with hF0 | hFne
  · rw [hF0, card_empty, Nat.cast_zero]; positivity
  obtain ⟨j, hj1, hj2⟩ : ∃ j : ℕ, ρ ≤ 2 ^ j ∧ (2 : ℝ) ^ j < 2 * ρ := by
    rcases hρ.eq_or_lt with h | h
    · exact ⟨0, by rw [← h]; norm_num, by rw [← h]; norm_num⟩
    · exact exists_two_pow_window h
  have hXF : (F.card : ℝ) ≤ X.card := by exact_mod_cast card_le_card hF
  rcases le_or_gt j k with hjk | hjk
  · set a₀ := F.min' hFne
    have hsub : F ⊆ X.filter fun x => a₀ ≤ x ∧ x ≤ a₀ + (2 ^ j - 1) := by
      intro x hx
      refine mem_filter.mpr ⟨hF hx, F.min'_le x hx, ?_⟩
      have h := hdiam x hx a₀ (F.min'_mem hFne)
      push_cast at h
      have h' : ((x - a₀ : ℤ) : ℝ) < ((2 ^ j : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_lt.mp h'
      linarith
    have hcnt := card_filter_Icc_le (m := k - j) (L := 1) (Nat.sub_le k j) hX
      (lo := a₀) (hi := a₀ + (2 ^ j - 1)) (by rw [show k - (k - j) = j by omega]; push_cast; linarith)
    rw [side_eq_mul_two_pow hjk] at hcnt
    calc (F.card : ℝ) ≤ ((X.filter fun x => a₀ ≤ x ∧ x ≤ a₀ + (2 ^ j - 1)).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ _ := hcnt
      _ = 2 * C * (FrostmanDyadic.side k * 2 ^ j) ^ s * X.card := by push_cast; ring
      _ ≤ 2 * C * (2 * ρ * FrostmanDyadic.side k) ^ s * X.card := by
          have hle : FrostmanDyadic.side k * 2 ^ j ≤ 2 * ρ * FrostmanDyadic.side k := by nlinarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hle hs0) (by positivity)) (Nat.cast_nonneg _)
  · have h1 : (1 : ℝ) ≤ 2 * ρ * FrostmanDyadic.side k := by
      have hk1 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hjk
      have e := side_mul_two_pow k
      rw [pow_succ] at hk1
      nlinarith
    have h2 : (1 : ℝ) ≤ (2 * ρ * FrostmanDyadic.side k) ^ s := Real.one_le_rpow h1 hs0
    calc (F.card : ℝ) ≤ X.card := hXF
      _ ≤ 2 * C * (2 * ρ * FrostmanDyadic.side k) ^ s * X.card := by
          have h3 : (1 : ℝ) ≤ 2 * C * (2 * ρ * FrostmanDyadic.side k) ^ s := by nlinarith
          nlinarith [(Nat.cast_nonneg X.card : (0 : ℝ) ≤ X.card)]

/-- **The directions are Frostman.** For `p ≠ q` at `ℓ∞` distance `D`, at most `2 C (8(r + 1)/D)^s |S|`
directions `a ∈ S` give `|π_σ p − π_σ q| ≤ r` (in cells). -/
theorem card_slope_near_le {k : ℕ} {s C : ℝ} (hs0 : 0 ≤ s) (hC : 1 ≤ C) {S : Finset ℤ}
    (hS : ∀ a ∈ S, |a| ≤ 2 ^ k)
    (hSnc : IsDyadicNonconcentrated k s C (S.image fun a => (a, (0 : ℤ))))
    {p q : ℤ × ℤ} (hp : OSUnitCell k p) (hq : OSUnitCell k q) (hpq : p ≠ q) (r : ℕ) :
    ((S.filter fun a => |osProj k a p - osProj k a q| ≤ r).card : ℝ) ≤
      2 * C * (8 * (r + 1) / (osDist p q : ℝ)) ^ s * S.card := by
  classical
  set F := S.filter fun a => |osProj k a p - osProj k a q| ≤ r with hFdef
  set D := osDist p q with hDdef
  have hD0 : 0 < D := osDist_pos hpq
  have hDk : D < 2 ^ k := osDist_lt hp hq
  have hD0' : (0 : ℝ) < D := by exact_mod_cast hD0
  have hDk' : (D : ℝ) < 2 ^ k := by exact_mod_cast hDk
  have hK : (0 : ℤ) < 2 ^ k := by positivity
  have hsd := FrostmanDyadic.side_pos k
  have e := side_mul_two_pow k
  set d1 := p.1 - q.1 with hd1
  set d2 := p.2 - q.2 with hd2
  have hnear : ∀ a ∈ F, |2 ^ k * d2 - a * d1| < (r + 1) * 2 ^ k := by
    intro a ha
    exact osProj_near a p q (mem_filter.mp ha).2
  have hFS : (F.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card (filter_subset _ _)
  have hDmax : D = max |d1| |d2| := by
    simp only [hDdef, osDist, hd1, hd2, abs_sub_comm q.1, abs_sub_comm q.2]
  rcases le_or_gt D (2 * |d1|) with h1 | h1
  · -- a window of length `4(r + 1) 2^k / D` in the direction index
    set ρ : ℝ := 4 * (r + 1) * 2 ^ k / D with hρ
    have hρ1 : 1 ≤ ρ := by
      rw [hρ, le_div_iff₀ hD0']; nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have hρ0 : 0 < ρ := by linarith
    have hdiam : ∀ a ∈ F, ∀ a' ∈ F, ((a - a' : ℤ) : ℝ) < ρ := by
      intro a ha a' ha'
      rcases le_or_gt (a - a') 0 with h | h
      · have : ((a - a' : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
        linarith
      have ea := hnear a ha
      have ea' := hnear a' ha'
      have hab : |(a - a') * d1| < 2 * ((r + 1) * 2 ^ k) := by
        have : (a - a') * d1 = (2 ^ k * d2 - a' * d1) - (2 ^ k * d2 - a * d1) := by ring
        rw [this]
        calc _ ≤ |2 ^ k * d2 - a' * d1| + |2 ^ k * d2 - a * d1| := abs_sub _ _
          _ < _ := by linarith
      rw [abs_mul, abs_of_pos h] at hab
      have h2 : (a - a') * D ≤ (a - a') * (2 * |d1|) := mul_le_mul_of_nonneg_left h1 h.le
      have h3 : (a - a') * D < 4 * ((r + 1) * 2 ^ k) := by linarith
      have h3' : ((a - a' : ℤ) : ℝ) * D < 4 * ((r + 1) * 2 ^ k) := by exact_mod_cast h3
      rw [hρ, lt_div_iff₀ hD0']; linarith
    have hc := card_le_of_diam hs0 hC hSnc (filter_subset _ _) hρ1 hdiam
    have hρe : 2 * ρ * FrostmanDyadic.side k = 8 * (r + 1) / D := by
      calc 2 * ρ * FrostmanDyadic.side k = 8 * (r + 1) * (FrostmanDyadic.side k * 2 ^ k) / D := by
            rw [hρ]; ring
        _ = 8 * (r + 1) / D := by rw [e, mul_one]
    rwa [hρe] at hc
  · -- `|d₂| = D` and the directions cannot bring the projections close unless `D < 2(r + 1)`
    rcases F.eq_empty_or_nonempty with hF0 | ⟨a, ha⟩
    · rw [hF0, card_empty, Nat.cast_zero]
      have : (0 : ℝ) ≤ (8 * (r + 1) / (D : ℝ)) ^ s := by positivity
      positivity
    have hd1D : |d1| < D := by have := abs_nonneg d1; linarith
    have hd2 : |d2| = D := by
      rw [hDmax] at hd1D ⊢
      rcases le_total |d1| |d2| with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at hd1D; exact absurd hd1D (lt_irrefl _)
    have ea := hnear a ha
    have haS := hS a (mem_filter.mp ha).1
    have hb : |2 ^ k * d2| ≤ |2 ^ k * d2 - a * d1| + |a * d1| := by
      have := abs_add_le (2 ^ k * d2 - a * d1) (a * d1)
      rwa [sub_add_cancel] at this
    rw [abs_mul, abs_of_pos hK, hd2, abs_mul] at hb
    have hb2 : |a| * |d1| ≤ 2 ^ k * |d1| := mul_le_mul_of_nonneg_right haS (abs_nonneg _)
    have hlt : 2 ^ k * D < 2 ^ k * ((r + 1) + |d1|) := by linarith
    have hlt' : D < (r + 1) + |d1| := lt_of_mul_lt_mul_left hlt hK.le
    have hD2 : D < 2 * (r + 1) := by linarith
    have hD2' : (D : ℝ) < 2 * (r + 1) := by exact_mod_cast hD2
    have h8 : (1 : ℝ) ≤ 8 * (r + 1) / D := by rw [le_div_iff₀ hD0']; linarith
    have h9 : (1 : ℝ) ≤ (8 * (r + 1) / D) ^ s := Real.one_le_rpow h8 hs0
    have h10 : (1 : ℝ) ≤ 2 * C * (8 * (r + 1) / D) ^ s := by nlinarith
    nlinarith [(Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]

/-- **The inner integral.** `Σ_{a ∈ S} (|π_σ p − π_σ q| + 1)^{-s} ≤ 64 (k + 2) C D^{-s} |S|` for `p ≠ q`
at `ℓ∞` distance `D` (layer cake over the dyadic size of the projected distance). -/
theorem sum_slope_energy_le {k : ℕ} {s C : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hC : 1 ≤ C)
    {S : Finset ℤ} (hS : ∀ a ∈ S, |a| ≤ 2 ^ k)
    (hSnc : IsDyadicNonconcentrated k s C (S.image fun a => (a, (0 : ℤ))))
    {p q : ℤ × ℤ} (hp : OSUnitCell k p) (hq : OSUnitCell k q) (hpq : p ≠ q) :
    ∑ a ∈ S, (((|osProj k a p - osProj k a q| : ℤ) : ℝ) + 1) ^ (-s) ≤
      64 * (k + 2) * C * (osDist p q : ℝ) ^ (-s) * S.card := by
  classical
  set z : ℤ → ℤ := fun a => |osProj k a p - osProj k a q| with hz
  set D := osDist p q with hDdef
  have hD0' : (0 : ℝ) < D := by exact_mod_cast osDist_pos hpq
  have hz0 : ∀ a, 0 ≤ z a := fun a => abs_nonneg _
  set g : ℤ → ℕ := fun a => Nat.log 2 (z a + 1).toNat with hg
  have hmaps : ∀ a ∈ S, g a ∈ range (k + 2) := by
    intro a ha
    obtain ⟨h1, h2⟩ := osProj_mem (hS a ha) hp
    obtain ⟨h3, h4⟩ := osProj_mem (hS a ha) hq
    have hzlt : z a + 1 < 2 ^ (k + 2) := by
      have : z a < 3 * 2 ^ k := by simp only [hz]; rw [abs_lt]; constructor <;> linarith
      rw [pow_add]; linarith
    rw [mem_range]
    apply Nat.log_lt_of_lt_pow (by have := hz0 a; omega)
    have : ((z a + 1).toNat : ℤ) < ((2 ^ (k + 2) : ℕ) : ℤ) := by
      push_cast; rw [Int.toNat_of_nonneg (by linarith [hz0 a])]; exact hzlt
    exact_mod_cast this
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ j ∈ range (k + 2), ∑ a ∈ S.filter (fun a => g a = j), ((z a : ℝ) + 1) ^ (-s) ≤
      64 * C * (D : ℝ) ^ (-s) * S.card := by
    intro j _
    set F := S.filter (fun a => g a = j)
    have hbounds : ∀ a ∈ F, (2 : ℝ) ^ j ≤ z a + 1 ∧ z a ≤ ((2 ^ (j + 1) : ℕ) : ℤ) := by
      intro a ha
      have hgj := (mem_filter.mp ha).2
      have hn0 : (z a + 1).toNat ≠ 0 := by have := hz0 a; omega
      have e1 : ((z a + 1).toNat : ℤ) = z a + 1 := Int.toNat_of_nonneg (by linarith [hz0 a])
      have hle : 2 ^ j ≤ (z a + 1).toNat := by rw [← hgj]; exact Nat.pow_log_le_self 2 hn0
      have hlt : (z a + 1).toNat < 2 ^ (j + 1) := by
        rw [← hgj]; exact Nat.lt_pow_succ_log_self (by norm_num) _
      have hle' : ((2 ^ j : ℕ) : ℤ) ≤ z a + 1 := by rw [← e1]; exact_mod_cast hle
      have hlt' : z a + 1 < ((2 ^ (j + 1) : ℕ) : ℤ) := by rw [← e1]; exact_mod_cast hlt
      constructor
      · have : ((2 ^ j : ℕ) : ℝ) ≤ ((z a + 1 : ℤ) : ℝ) := by exact_mod_cast hle'
        push_cast at this; exact this
      · linarith
    have hterm : ∀ a ∈ F, ((z a : ℝ) + 1) ^ (-s) ≤ ((2 : ℝ) ^ j) ^ (-s) := fun a ha =>
      Real.rpow_le_rpow_of_nonpos (by positivity) (hbounds a ha).1 (by linarith)
    have hsubF : F ⊆ S.filter fun a => |osProj k a p - osProj k a q| ≤ ((2 ^ (j + 1) : ℕ) : ℤ) := by
      intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).1, (hbounds a ha).2⟩
    have hcnt := card_slope_near_le hs0 hC hS hSnc hp hq hpq (2 ^ (j + 1))
    have hcF : (F.card : ℝ) ≤ 2 * C * (32 * 2 ^ j / D) ^ s * S.card := by
      calc (F.card : ℝ) ≤ _ := by exact_mod_cast card_le_card hsubF
        _ ≤ _ := hcnt
        _ ≤ 2 * C * (32 * 2 ^ j / D) ^ s * S.card := by
          have h1 : 8 * (((2 ^ (j + 1) : ℕ) : ℝ) + 1) / (D : ℝ) ≤ 32 * 2 ^ j / D := by
            apply div_le_div_of_nonneg_right _ hD0'.le
            push_cast; rw [pow_succ]; nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (n := j) (by norm_num)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) h1 hs0) (by positivity)) (Nat.cast_nonneg _)
    have h32 : (32 : ℝ) ^ s ≤ 32 := by
      calc (32 : ℝ) ^ s ≤ 32 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
        _ = 32 := Real.rpow_one 32
    have hid : (32 * 2 ^ j / (D : ℝ)) ^ s * ((2 : ℝ) ^ j) ^ (-s) = 32 ^ s * (D : ℝ) ^ (-s) := by
      rw [Real.div_rpow (by positivity) hD0'.le, Real.mul_rpow (by norm_num) (by positivity),
        Real.rpow_neg (by positivity), Real.rpow_neg hD0'.le]
      have : ((2 : ℝ) ^ j) ^ s ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      field_simp
    calc ∑ a ∈ F, ((z a : ℝ) + 1) ^ (-s) ≤ ∑ _a ∈ F, ((2 : ℝ) ^ j) ^ (-s) := sum_le_sum hterm
      _ = F.card * ((2 : ℝ) ^ j) ^ (-s) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * C * (32 * 2 ^ j / D) ^ s * S.card) * ((2 : ℝ) ^ j) ^ (-s) := by
          gcongr
      _ = 2 * C * S.card * ((32 * 2 ^ j / (D : ℝ)) ^ s * ((2 : ℝ) ^ j) ^ (-s)) := by ring
      _ = 2 * C * S.card * (32 ^ s * (D : ℝ) ^ (-s)) := by rw [hid]
      _ ≤ 2 * C * S.card * (32 * (D : ℝ) ^ (-s)) := by
          gcongr
      _ = 64 * C * (D : ℝ) ^ (-s) * S.card := by ring
  calc ∑ j ∈ range (k + 2), ∑ a ∈ S.filter (fun a => g a = j), ((z a : ℝ) + 1) ^ (-s)
      ≤ ∑ _j ∈ range (k + 2), 64 * C * (D : ℝ) ^ (-s) * S.card := sum_le_sum hfib
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- A `(δ, t, C)`-set is a `(δ, s, C)`-set for `0 ≤ s ≤ t`. -/
theorem IsDyadicNonconcentrated.of_le_exp {n : ℕ} {s t C : ℝ} {P : Finset (ℤ × ℤ)}
    (hP : IsDyadicNonconcentrated n t C P) (hs0 : 0 ≤ s) (hst : s ≤ t) :
    IsDyadicNonconcentrated n s C P := by
  refine ⟨hP.1, hs0, hP.2.2.1, fun m hm Q => ?_⟩
  refine (hP.2.2.2 m hm Q).trans ?_
  have hsd := FrostmanDyadic.side_pos m
  have hs1 : FrostmanDyadic.side m ≤ 1 := by
    unfold FrostmanDyadic.side; exact pow_le_one₀ (by norm_num) (by norm_num)
  have := Real.rpow_le_rpow_of_exponent_ge hsd hs1 hst
  have hC := hP.2.2.1
  gcongr

/-- `1 ≤ C δ^s |P|` for a `(δ, s, C)`-set (count the descendants of one of its own cells). -/
theorem one_le_nonconc_mul {n : ℕ} {s C : ℝ} {P : Finset (ℤ × ℤ)} (hP : IsDyadicNonconcentrated n s C P) :
    1 ≤ C * FrostmanDyadic.side n ^ s * P.card := by
  obtain ⟨p₀, hp₀⟩ := hP.1
  have h := hP.descendant_le n le_rfl p₀
  have hmem : p₀ ∈ dyadicDescendants n n P p₀ := by
    simp only [dyadicDescendants, mem_filter, dyadicAncestor, Nat.sub_self,
      Function.iterate_zero, id_eq]; exact ⟨hp₀, trivial⟩
  have h1 : (1 : ℝ) ≤ (dyadicDescendants n n P p₀).card := by
    exact_mod_cast card_pos.mpr ⟨p₀, hmem⟩
  linarith

/-- The (unnormalized) discrete `s`-energy of the projection of `P` in direction `a`. -/
def osProjEnergy (k : ℕ) (s : ℝ) (a : ℤ) (P : Finset (ℤ × ℤ)) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ P, (((|osProj k a p - osProj k a q| : ℤ) : ℝ) + 1) ^ (-s)

theorem osProjEnergy_nonneg (k : ℕ) (s : ℝ) (a : ℤ) (P : Finset (ℤ × ℤ)) : 0 ≤ osProjEnergy k s a P :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

theorem osProjEnergy_mono (k : ℕ) (s : ℝ) (a : ℤ) {P' P : Finset (ℤ × ℤ)} (h : P' ⊆ P) :
    osProjEnergy k s a P' ≤ osProjEnergy k s a P := by
  unfold osProjEnergy
  calc ∑ p ∈ P', ∑ q ∈ P', (((|osProj k a p - osProj k a q| : ℤ) : ℝ) + 1) ^ (-s)
      ≤ ∑ p ∈ P', ∑ q ∈ P, (((|osProj k a p - osProj k a q| : ℤ) : ℝ) + 1) ^ (-s) :=
        sum_le_sum fun p _ => sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sum_nonneg fun _ _ => by positivity

/-- **Kaufman's average.** `Σ_{a ∈ S} I_s(π_a P) ≤ 1200 C_P C_S (k + 2)² δ^s |P|² |S|`. -/
theorem sum_osProjEnergy_le {k : ℕ} {s CP CS : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hCS : 1 ≤ CS) {P : Finset (ℤ × ℤ)} (hP : ∀ p ∈ P, OSUnitCell k p)
    (hPnc : IsDyadicNonconcentrated k s CP P) {S : Finset ℤ} (hS : ∀ a ∈ S, |a| ≤ 2 ^ k)
    (hSnc : IsDyadicNonconcentrated k s CS (S.image fun a => (a, (0 : ℤ)))) :
    ∑ a ∈ S, osProjEnergy k s a P ≤
      1200 * CP * CS * (k + 2) ^ 2 * FrostmanDyadic.side k ^ s * (P.card : ℝ) ^ 2 * S.card := by
  have hPs := hPnc
  have hCP : 0 ≤ CP := hPnc.2.2.1
  have hone := one_le_nonconc_mul hPs
  set σ := FrostmanDyadic.side k ^ s with hσ
  have hσ0 : 0 < σ := Real.rpow_pos_of_pos (FrostmanDyadic.side_pos k) s
  unfold osProjEnergy
  rw [sum_comm]
  have hrow : ∀ p ∈ P, ∑ a ∈ S, ∑ q ∈ P, (((|osProj k a p - osProj k a q| : ℤ) : ℝ) + 1) ^ (-s) ≤
      1200 * CP * CS * (k + 2) ^ 2 * σ * P.card * S.card := by
    intro p hp
    rw [sum_comm, ← add_sum_erase P _ hp]
    simp only [sub_self, abs_zero, Int.cast_zero, zero_add, Real.one_rpow, sum_const, nsmul_eq_mul,
      mul_one]
    have hdist := sum_dist_rpow_le hP hs0 hs1 hPs (hP p hp)
    have h2 : ∑ q ∈ P.erase p, ∑ a ∈ S, (((|osProj k a p - osProj k a q| : ℤ) : ℝ) + 1) ^ (-s) ≤
        64 * (k + 2) * CS * (18 * k * CP * σ * P.card) * S.card := by
      calc _ ≤ ∑ q ∈ P.erase p, 64 * (k + 2) * CS * (osDist p q : ℝ) ^ (-s) * S.card :=
            sum_le_sum fun q hq => sum_slope_energy_le hs0 hs1 hCS hS hSnc (hP p hp)
              (hP q (mem_of_mem_erase hq)) (ne_of_mem_erase hq).symm
        _ = 64 * (k + 2) * CS * (∑ q ∈ P.erase p, (osDist p q : ℝ) ^ (-s)) * S.card := by
            rw [mul_sum, sum_mul]
        _ ≤ _ := by gcongr
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hSc : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hA : (S.card : ℝ) ≤ CP * σ * P.card * S.card := by nlinarith
    have hB : 0 ≤ CP * σ * P.card * S.card := by positivity
    have hC : 1 + 1152 * k * (k + 2) * CS ≤ 1200 * CS * (k + 2) ^ 2 := by nlinarith
    calc (S.card : ℝ) + ∑ q ∈ P.erase p, ∑ a ∈ S,
          (((|osProj k a p - osProj k a q| : ℤ) : ℝ) + 1) ^ (-s)
        ≤ CP * σ * P.card * S.card + 64 * (k + 2) * CS * (18 * k * CP * σ * P.card) * S.card := by
          linarith
      _ = (1 + 1152 * k * (k + 2) * CS) * (CP * σ * P.card * S.card) := by ring
      _ ≤ 1200 * CS * (k + 2) ^ 2 * (CP * σ * P.card * S.card) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ _p ∈ P, 1200 * CP * CS * (k + 2) ^ 2 * σ * P.card * S.card := sum_le_sum hrow
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- The energy of the pushforward of the uniform measure on `P'` under `π_a`. -/
theorem pushforward_energy_eq (k : ℕ) (s : ℝ) (a : ℤ) (P' : Finset (ℤ × ℤ)) :
    ∑ z ∈ P'.image (osProj k a), ∑ z' ∈ P'.image (osProj k a),
      (((P'.filter fun p => osProj k a p = z).card : ℝ) / P'.card) *
      (((P'.filter fun p => osProj k a p = z').card : ℝ) / P'.card) * ((|(z : ℝ) - z'|) + 1) ^ (-s) =
      osProjEnergy k s a P' / (P'.card : ℝ) ^ 2 := by
  classical
  set u := osProj k a
  set U := P'.image u
  set w : ℤ → ℤ → ℝ := fun z z' => ((|(z : ℝ) - z'|) + 1) ^ (-s) with hw
  set nf : ℤ → ℝ := fun z => ((P'.filter fun p => u p = z).card : ℝ)
  have hE : osProjEnergy k s a P' = ∑ p ∈ P', ∑ q ∈ P', w (u p) (u q) := by
    unfold osProjEnergy; push_cast; rfl
  have key : ∑ p ∈ P', ∑ q ∈ P', w (u p) (u q) = ∑ z ∈ U, ∑ z' ∈ U, nf z * nf z' * w z z' := by
    have h1 : ∀ p ∈ P', ∑ q ∈ P', w (u p) (u q) = (fun z => ∑ z' ∈ U, nf z' * w z z') (u p) := by
      intro p _
      rw [sum_comp (fun z' => w (u p) z') u]
      simp only [nsmul_eq_mul, nf, U]
    rw [sum_congr rfl h1, sum_comp (fun z => ∑ z' ∈ U, nf z' * w z z') u]
    refine sum_congr rfl fun z _ => ?_
    rw [nsmul_eq_mul, mul_sum]
    refine sum_congr rfl fun z' _ => ?_
    simp only [nf]; ring
  rw [hE, key, sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun z' _ => ?_
  simp only [nf, hw]; ring

/-- **Orponen–Shmerkin, Lemma A.6 (good directions).** Let `P` be a `(Δ, s, C_P)`-set of unit cells
in `[0, 2^k)²` (a `(Δ, t)`-set with `t ≥ s` is one, `IsDyadicNonconcentrated.of_le_exp`) and `S` a
`(Δ, s, C_S)`-set of directions `|a| ≤ 2^k`, `0 ≤ s ≤ 1`, `C_S ≥ 1`. Then at
least half of the directions are good: for `a ∈ G`, every `P' ⊆ P` with `|P| ≤ L |P'|` has projection
`π_a(P')` containing a `(Δ, s, 52800 C_P C_S (k + 2)² L² (k + 5))`-set. -/
theorem os_kaufman_good_slopes {k : ℕ} {s CP CS : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hCS : 1 ≤ CS) {P : Finset (ℤ × ℤ)} (hP : ∀ p ∈ P, OSUnitCell k p)
    (hPnc : IsDyadicNonconcentrated k s CP P) {S : Finset ℤ} (hS : ∀ a ∈ S, |a| ≤ 2 ^ k)
    (hSnc : IsDyadicNonconcentrated k s CS (S.image fun a => (a, (0 : ℤ)))) :
    ∃ G ⊆ S, S.card ≤ 2 * G.card ∧ ∀ a ∈ G, ∀ P' ⊆ P, P'.Nonempty → ∀ L : ℝ,
      (P.card : ℝ) ≤ L * P'.card → ∃ U ⊆ P'.image (osProj k a),
        IsDyadicNonconcentrated k s (52800 * CP * CS * (k + 2) ^ 2 * L ^ 2 * (k + 5))
          (U.image fun u => (u, (0 : ℤ))) := by
  classical
  have hone := one_le_nonconc_mul hPnc
  set σ := FrostmanDyadic.side k ^ s with hσ
  have hσ0 : 0 < σ := Real.rpow_pos_of_pos (FrostmanDyadic.side_pos k) s
  have hCP : 0 < CP := by
    by_contra h; push Not at h
    have : CP * σ * P.card ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hσ0.le) (Nat.cast_nonneg _)
    linarith
  have hPc : (0 : ℝ) < P.card := by exact_mod_cast hPnc.1.card_pos
  set B : ℝ := 1200 * CP * CS * (k + 2) ^ 2 * σ * (P.card : ℝ) ^ 2 with hB
  have hB0 : 0 < B := by positivity
  have havg := sum_osProjEnergy_le hs0 hs1 hCS hP hPnc hS hSnc
  rw [← hσ] at havg
  set G := S.filter fun a => osProjEnergy k s a P ≤ 2 * B with hG
  refine ⟨G, filter_subset _ _, ?_, ?_⟩
  · -- Chebyshev
    have hbad : 2 * B * ((S.filter fun a => ¬ osProjEnergy k s a P ≤ 2 * B).card : ℝ) ≤ B * S.card := by
      calc 2 * B * ((S.filter fun a => ¬ osProjEnergy k s a P ≤ 2 * B).card : ℝ)
          = ∑ _a ∈ S.filter (fun a => ¬ osProjEnergy k s a P ≤ 2 * B), 2 * B := by
            rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ a ∈ S.filter (fun a => ¬ osProjEnergy k s a P ≤ 2 * B), osProjEnergy k s a P :=
            sum_le_sum fun a ha => (not_le.mp (mem_filter.mp ha).2).le
        _ ≤ ∑ a ∈ S, osProjEnergy k s a P :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              fun a _ _ => osProjEnergy_nonneg k s a P
        _ ≤ B * S.card := by rw [hB]; linarith
    have hsplit := card_filter_add_card_filter_not (s := S)
      (fun a => osProjEnergy k s a P ≤ 2 * B)
    have hbad' : 2 * ((S.filter fun a => ¬ osProjEnergy k s a P ≤ 2 * B).card : ℝ) ≤ S.card := by
      have : B * (2 * ((S.filter fun a => ¬ osProjEnergy k s a P ≤ 2 * B).card : ℝ)) ≤ B * S.card := by
        linarith
      exact le_of_mul_le_mul_left this hB0
    have hsplit' : ((S.filter fun a => osProjEnergy k s a P ≤ 2 * B).card : ℝ) +
        ((S.filter fun a => ¬ osProjEnergy k s a P ≤ 2 * B).card : ℝ) = S.card := by
      exact_mod_cast hsplit
    have : (S.card : ℝ) ≤ 2 * G.card := by rw [hG]; linarith
    exact_mod_cast this
  · intro a ha P' hP' hP'ne L hL
    have haG := (mem_filter.mp ha).2
    have hN : (0 : ℝ) < P'.card := by exact_mod_cast hP'ne.card_pos
    set U := P'.image (osProj k a) with hU
    set μ : ℤ → ℝ := fun z => ((P'.filter fun p => osProj k a p = z).card : ℝ) / P'.card with hμ
    have hUcard : U.card ≤ 2 ^ (k + 2) := by
      have hsub : U ⊆ Ico (-(2 : ℤ) ^ k) (2 * 2 ^ k) := by
        intro z hz
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
        obtain ⟨h1, h2⟩ := osProj_mem (hS a (mem_filter.mp ha).1) (hP q (hP' hq))
        exact mem_Ico.mpr ⟨h1, h2⟩
      refine (card_le_card hsub).trans ?_
      rw [Int.card_Ico, Int.toNat_le]
      push_cast; rw [pow_add]; linarith [pow_pos (show (0 : ℤ) < 2 by norm_num) k]
    have hμ0 : ∀ z ∈ U, 0 ≤ μ z := fun z _ => by positivity
    have hμ1 : ∑ z ∈ U, μ z = 1 := by
      simp only [hμ, ← sum_div]
      have := card_eq_sum_card_image (osProj k a) P'
      rw [div_eq_one_iff_eq hN.ne']
      exact_mod_cast this.symm
    have hE := pushforward_energy_eq k s a P'
    have hEP := osProjEnergy_mono k s a hP'
    have hLN : (P.card : ℝ) ^ 2 ≤ L ^ 2 * (P'.card : ℝ) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hL 2
    have hen : ∑ u ∈ U, ∑ u' ∈ U, μ u * μ u' * ((|(u : ℝ) - u'|) + 1) ^ (-s) ≤
        (2 * (1200 * CP * CS * (k + 2) ^ 2) * L ^ 2) * FrostmanDyadic.side k ^ s := by
      rw [hE, div_le_iff₀ (by positivity)]
      calc osProjEnergy k s a P' ≤ 2 * B := hEP.trans haG
        _ = 2 * (1200 * CP * CS * (k + 2) ^ 2) * σ * (P.card : ℝ) ^ 2 := by rw [hB]; ring
        _ ≤ 2 * (1200 * CP * CS * (k + 2) ^ 2) * σ * (L ^ 2 * (P'.card : ℝ) ^ 2) := by gcongr
        _ = _ := by rw [hσ]; ring
    obtain ⟨U', hU'U, -, hU'nc⟩ := exists_nonconc_of_energy hs0 hs1 U hUcard μ hμ0 hμ1 hen
    refine ⟨U', hU'U, ?_⟩
    have e : 22 * (2 * (1200 * CP * CS * (k + 2) ^ 2) * L ^ 2) * ((k : ℝ) + 5) =
        52800 * CP * CS * (k + 2) ^ 2 * L ^ 2 * (k + 5) := by ring
    rwa [e] at hU'nc

end

end Kolmogorov.PointToSet
