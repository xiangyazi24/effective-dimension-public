/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSThickCover

/-!
# Orponen–Shmerkin, §5: nice configurations and the rescaling `S_Q`

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Definition 5.1 and §5.1 (text l. 1046–1060,
1314–1335).

* `OSNice n s C M P T`: Definition 5.1. Every square `p ∈ P` carries a `(δ, s, C)`-set `T(p) ⊆ T` of
  exactly `M` tubes (slopes in `[-1,1)`) meeting `p`.
* `IsDyadicNonconcentrated.of_subset`: a subset `F ⊆ S` with `|S| ≤ r|F|` is a `(δ, s, rC)`-set; this
  is how families are trimmed to a common cardinality (Remark (b) after Definition 5.1).
* The homothety `S_Q` (`Q` a level-`m` square, so `Δ = 2⁻ᵐ` and `δ/Δ = 2^{-(n-m)}`): on squares
  `osResc m n Q p = p - 2^{n-m} Q`; on tubes the slope index becomes `T₁ / 2^m` and the intercept index
  lies in `[f, f + 2]` with `f = osRescInt m n Q T = T₂ - 2^{n-m} Q₂ + ⌊T₁ Q₁ / 2^m⌋`
  (`osMeets_resc`; this is the paper's `S_Q(T) ⊂ D(I × (x₀ I + J - y₀)/Δ)`).
* `osRescInt_close`: two δ-tubes through one δ-square with the same `(δ/Δ)`-slope have rescaled
  intercepts within `4` (the estimate behind (5.21) and Lemmas 5.7–5.8).
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- **Orponen–Shmerkin, Definition 5.1.** A `(δ, s, C, M)`-nice configuration at level `n`. -/
def OSNice (n : ℕ) (s C : ℝ) (M : ℕ) (P T : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ P, ∃ Tp ⊆ T, IsDyadicNonconcentrated n s C Tp ∧ Tp.card = M ∧
    ∀ T' ∈ Tp, OSSlopeOK n T' ∧ osMeets n p T'

/-- **Trimming.** A nonempty subset `F ⊆ S` with `|S| ≤ r |F|` is a `(δ, s, r C)`-set. -/
theorem IsDyadicNonconcentrated.of_subset {n : ℕ} {s C r : ℝ} {S F : Finset (ℤ × ℤ)}
    (hS : IsDyadicNonconcentrated n s C S) (hFS : F ⊆ S) (hF : F.Nonempty)
    (hr : (S.card : ℝ) ≤ r * F.card) : IsDyadicNonconcentrated n s (r * C) F := by
  obtain ⟨hSne, hs, hC, hcount⟩ := hS
  have hFpos : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have hr0 : 0 ≤ r := by
    by_contra h; push Not at h; nlinarith
  refine ⟨hF, hs, mul_nonneg hr0 hC, fun l hl Q => ?_⟩
  have h1 : ((dyadicDescendants l n F Q).card : ℝ) ≤ (dyadicDescendants l n S Q).card := by
    exact_mod_cast card_le_card (filter_subset_filter _ hFS)
  have hsp : 0 ≤ (FrostmanDyadic.side l) ^ s := Real.rpow_nonneg (FrostmanDyadic.side_pos l).le _
  have h2 := hcount l hl Q
  have h3 : C * (FrostmanDyadic.side l) ^ s * S.card ≤ C * (FrostmanDyadic.side l) ^ s * (r * F.card) :=
    mul_le_mul_of_nonneg_left hr (mul_nonneg hC hsp)
  calc ((dyadicDescendants l n F Q).card : ℝ) ≤ C * (FrostmanDyadic.side l) ^ s * (r * F.card) := by
        linarith
    _ = r * C * (FrostmanDyadic.side l) ^ s * F.card := by ring

/-- Trimming to an exact cardinality `k` with `|S| ≤ r k`. -/
theorem exists_trim {n : ℕ} {s C r : ℝ} {S : Finset (ℤ × ℤ)} (hS : IsDyadicNonconcentrated n s C S)
    {k : ℕ} (hk0 : 0 < k) (hkS : k ≤ S.card) (hr : (S.card : ℝ) ≤ r * k) :
    ∃ F ⊆ S, F.card = k ∧ IsDyadicNonconcentrated n s (r * C) F := by
  obtain ⟨F, hFS, hFk⟩ := exists_subset_card_eq hkS
  refine ⟨F, hFS, hFk, hS.of_subset hFS ?_ (by rw [hFk]; exact hr)⟩
  rw [← card_pos, hFk]; exact hk0

/-- The homothety `S_Q` on squares: a level-`n` square inside the level-`m` square `Q` becomes a
level-`(n - m)` square. -/
def osResc (m n : ℕ) (Q p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 - 2 ^ (n - m) * Q.1, p.2 - 2 ^ (n - m) * Q.2)

/-- The rescaled intercept index of a tube (up to `+2`). -/
def osRescInt (m n : ℕ) (Q T : ℤ × ℤ) : ℤ :=
  T.2 - 2 ^ (n - m) * Q.2 + T.1 * Q.1 / 2 ^ m

theorem osResc_injective (m n : ℕ) (Q : ℤ × ℤ) : Function.Injective (osResc m n Q) := by
  intro p p' h
  simp only [osResc, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

/-- A level-`n` square `p` inside `Q = osAnc m n p` with `2^{n-m}`-block bounds. -/
theorem osAnc_block {m n : ℕ} {p Q : ℤ × ℤ} (hQ : osAnc m n p = Q) :
    2 ^ (n - m) * Q.1 ≤ p.1 ∧ p.1 < 2 ^ (n - m) * Q.1 + 2 ^ (n - m) ∧
      2 ^ (n - m) * Q.2 ≤ p.2 ∧ p.2 < 2 ^ (n - m) * Q.2 + 2 ^ (n - m) := by
  rw [osAnc_eq] at hQ
  have hK : (0 : ℤ) < 2 ^ (n - m) := by positivity
  rw [← hQ]
  have a1 := Int.ediv_mul_le p.1 hK.ne'
  have a2 := Int.lt_ediv_add_one_mul_self p.1 hK
  have b1 := Int.ediv_mul_le p.2 hK.ne'
  have b2 := Int.lt_ediv_add_one_mul_self p.2 hK
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem osResc_unitCell {m n : ℕ} {p Q : ℤ × ℤ} (hQ : osAnc m n p = Q) :
    OSUnitCell (n - m) (osResc m n Q p) := by
  obtain ⟨h1, h2, h3, h4⟩ := osAnc_block hQ
  simp only [OSUnitCell, osResc]
  omega

/-- `2^n = 2^m 2^{n-m}` in `ℤ`. -/
theorem two_pow_split {m n : ℕ} (hmn : m ≤ n) : (2 : ℤ) ^ n = 2 ^ m * 2 ^ (n - m) := by
  rw [← pow_add]; congr 1; omega

/-- **Rescaling a tube (§5.1).** A δ-tube `T` through a δ-square `p ⊂ Q` gives a `(δ/Δ)`-tube with
slope index `T₁ / 2^m` and intercept index in `[f, f+2]`, `f = osRescInt m n Q T`, through
`S_Q(p)`. -/
theorem osMeets_resc {m n : ℕ} (hmn : m ≤ n) {p Q T : ℤ × ℤ} (hp : OSUnitCell n p)
    (hT : OSSlopeOK n T) (hpT : osMeets n p T) (hQ : osAnc m n p = Q) :
    ∃ c : ℤ, osRescInt m n Q T ≤ c ∧ c ≤ osRescInt m n Q T + 2 ∧
      OSSlopeOK (n - m) (T.1 / 2 ^ m, c) ∧ osMeets (n - m) (osResc m n Q p) (T.1 / 2 ^ m, c) := by
  obtain ⟨X, a, B, hX1, hX2, ha1, ha2, hB1, hB2, hy1, hy2⟩ := hpT
  obtain ⟨b1, b2, b3, b4⟩ := osAnc_block hQ
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
  obtain ⟨hT1, hT2⟩ := hT
  set K : ℤ := 2 ^ (n - m) with hKdef
  set P : ℤ := 2 ^ m with hPdef
  have hK : 0 < K := by positivity
  have hP : 0 < P := by positivity
  have hKP : (2 : ℤ) ^ n = P * K := two_pow_split hmn
  have hQ1 : 0 ≤ Q.1 := by nlinarith
  have hQ1P : Q.1 < P := by nlinarith
  -- reals
  have hsn := FrostmanDyadic.side_pos n
  have hδ := osSide_mul_two_pow n
  have hKPr : ((2 : ℝ) ^ n) = (P : ℝ) * K := by exact_mod_cast hKP
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hsnm : FrostmanDyadic.side (n - m) = FrostmanDyadic.side n * P := by
    rw [hPdef]; push_cast; exact side_eq_mul_two_pow (by omega)
  -- `δ K P = 1`
  have hδKP : FrostmanDyadic.side n * K * P = 1 := by rw [← hδ, hKPr]; ring
  set u := T.1 / P with hu
  obtain ⟨u1, u2⟩ := ediv_real_bounds (x := T.1) hP
  set g := T.1 * Q.1 / P with hg
  obtain ⟨g1, g2⟩ := ediv_real_bounds (x := T.1 * Q.1) hP
  set B' : ℝ := a * K * Q.1 + B - K * Q.2 with hB'
  -- `a K Q₁` lies in `[g, g + 2)`
  have hQ1r : (0 : ℝ) ≤ Q.1 := by exact_mod_cast hQ1
  have hQ1Pr : (Q.1 : ℝ) + 1 ≤ P := by exact_mod_cast hQ1P
  have haK1 : (g : ℝ) ≤ a * K * Q.1 := by
    have e : ((T.1 * Q.1 : ℤ) : ℝ) = T.1 * FrostmanDyadic.side n * K * Q.1 * P := by
      push_cast; rw [show (T.1 : ℝ) * FrostmanDyadic.side n * K * Q.1 * P =
        T.1 * Q.1 * (FrostmanDyadic.side n * K * P) by ring, hδKP, mul_one]
    have h1 : (T.1 : ℝ) * FrostmanDyadic.side n * K * Q.1 ≤ a * K * Q.1 := by
      have := mul_le_mul_of_nonneg_right ha1 (mul_nonneg hKr.le hQ1r)
      linarith [this]
    have h2 : (g : ℝ) * P ≤ T.1 * FrostmanDyadic.side n * K * Q.1 * P := by rw [← e]; exact g1
    have := le_of_mul_le_mul_right (h2.trans_eq rfl) hPr
    linarith
  have haK2 : a * K * Q.1 < g + 2 := by
    have e : ((T.1 * Q.1 : ℤ) : ℝ) = T.1 * FrostmanDyadic.side n * K * Q.1 * P := by
      push_cast; rw [show (T.1 : ℝ) * FrostmanDyadic.side n * K * Q.1 * P =
        T.1 * Q.1 * (FrostmanDyadic.side n * K * P) by ring, hδKP, mul_one]
    have h1 : a * K * Q.1 ≤ ((T.1 : ℝ) + 1) * FrostmanDyadic.side n * K * Q.1 := by
      have := mul_le_mul_of_nonneg_right ha2.le (mul_nonneg hKr.le hQ1r)
      linarith [this]
    -- `(T₁ + 1) δ K Q₁ P = T₁ Q₁ + Q₁ < (g + 1) P + P`
    have h3 : ((T.1 : ℝ) + 1) * FrostmanDyadic.side n * K * Q.1 * P = T.1 * Q.1 + Q.1 := by
      rw [show ((T.1 : ℝ) + 1) * FrostmanDyadic.side n * K * Q.1 * P =
        (T.1 + 1) * Q.1 * (FrostmanDyadic.side n * K * P) by ring, hδKP]; ring
    have h4 : ((T.1 : ℝ) * Q.1 + 1) ≤ ((g : ℝ) + 1) * P := by push_cast at g2; exact g2
    have h5 : ((T.1 : ℝ) + 1) * FrostmanDyadic.side n * K * Q.1 * P < (g + 2) * P := by
      rw [h3]; nlinarith
    have h6 : ((T.1 : ℝ) + 1) * FrostmanDyadic.side n * K * Q.1 < g + 2 :=
      lt_of_mul_lt_mul_right h5 hPr.le
    linarith
  refine ⟨⌊B'⌋, ?_, ?_, ?_, ?_⟩
  · -- `f ≤ ⌊B'⌋`
    apply Int.le_floor.mpr
    simp only [osRescInt, ← hKdef, ← hPdef, ← hg]
    push_cast
    have : (T.2 : ℝ) ≤ B := hB1
    linarith
  · -- `⌊B'⌋ ≤ f + 2`
    have := Int.floor_le B'
    have h : (⌊B'⌋ : ℝ) < (osRescInt m n Q T : ℝ) + 3 := by
      simp only [osRescInt, ← hKdef, ← hPdef, ← hg]
      push_cast
      linarith
    have : (⌊B'⌋ : ℤ) < osRescInt m n Q T + 3 := by exact_mod_cast h
    omega
  · -- slope range
    have hlo : -(K * P) ≤ T.1 := by have := hT1; rw [hKP] at this; linarith
    have hhi : T.1 < K * P := by have := hT2; rw [hKP] at this; linarith
    constructor
    · show -(2 : ℤ) ^ (n - m) ≤ T.1 / P
      rw [← hKdef, Int.le_ediv_iff_mul_le hP]; linarith
    · show T.1 / P < (2 : ℤ) ^ (n - m)
      rw [← hKdef, Int.ediv_lt_iff_lt_mul hP]; linarith
  · -- the witness
    refine ⟨X - K * Q.1, a, B', ?_, ?_, ?_, ?_, Int.floor_le _, Int.lt_floor_add_one _, ?_, ?_⟩
    · simp only [osResc, ← hKdef]; push_cast; linarith
    · simp only [osResc, ← hKdef]; push_cast; linarith
    · rw [hsnm]
      show ((T.1 / P : ℤ) : ℝ) * (FrostmanDyadic.side n * P) ≤ a
      have : ((T.1 / P : ℤ) : ℝ) * P * FrostmanDyadic.side n ≤ T.1 * FrostmanDyadic.side n :=
        mul_le_mul_of_nonneg_right u1 hsn.le
      nlinarith
    · rw [hsnm]
      show a < (((T.1 / P : ℤ) : ℝ) + 1) * (FrostmanDyadic.side n * P)
      have : ((T.1 : ℝ) + 1) * FrostmanDyadic.side n ≤
          (((T.1 / P : ℤ) : ℝ) + 1) * P * FrostmanDyadic.side n :=
        mul_le_mul_of_nonneg_right u2 hsn.le
      nlinarith
    · simp only [osResc, ← hKdef, hB']; push_cast; nlinarith
    · simp only [osResc, ← hKdef, hB']; push_cast; nlinarith

/-- Real bounds for the rescaled intercept index along a witness `(a, B)` of `T`. -/
theorem osRescInt_real {m n : ℕ} (hmn : m ≤ n) {Q T : ℤ × ℤ} (hQ1 : 0 ≤ Q.1) (hQ1P : Q.1 < 2 ^ m)
    {a B : ℝ} (ha1 : (T.1 : ℝ) * FrostmanDyadic.side n ≤ a)
    (ha2 : a < ((T.1 : ℝ) + 1) * FrostmanDyadic.side n) (hB1 : (T.2 : ℝ) ≤ B) (hB2 : B < T.2 + 1) :
    (osRescInt m n Q T : ℝ) ≤ B + a * (2 ^ (n - m) : ℤ) * Q.1 - (2 ^ (n - m) : ℤ) * Q.2 ∧
      B + a * (2 ^ (n - m) : ℤ) * Q.1 - (2 ^ (n - m) : ℤ) * Q.2 < osRescInt m n Q T + 3 := by
  set K : ℤ := 2 ^ (n - m) with hKdef
  set P : ℤ := 2 ^ m with hPdef
  have hK : 0 < K := by positivity
  have hP : 0 < P := by positivity
  have hKP : (2 : ℤ) ^ n = P * K := two_pow_split hmn
  have hδ := osSide_mul_two_pow n
  have hKPr : ((2 : ℝ) ^ n) = (P : ℝ) * K := by exact_mod_cast hKP
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hδKP : FrostmanDyadic.side n * K * P = 1 := by rw [← hδ, hKPr]; ring
  set g := T.1 * Q.1 / P with hg
  obtain ⟨g1, g2⟩ := ediv_real_bounds (x := T.1 * Q.1) hP
  have hQ1r : (0 : ℝ) ≤ Q.1 := by exact_mod_cast hQ1
  have hQ1Pr : (Q.1 : ℝ) + 1 ≤ P := by
    have : Q.1 + 1 ≤ P := hQ1P
    exact_mod_cast this
  have e : ((T.1 * Q.1 : ℤ) : ℝ) = T.1 * FrostmanDyadic.side n * K * Q.1 * P := by
    push_cast; rw [show (T.1 : ℝ) * FrostmanDyadic.side n * K * Q.1 * P =
      T.1 * Q.1 * (FrostmanDyadic.side n * K * P) by ring, hδKP, mul_one]
  have haK1 : (g : ℝ) ≤ a * K * Q.1 := by
    have h1 : (T.1 : ℝ) * FrostmanDyadic.side n * K * Q.1 ≤ a * K * Q.1 := by
      have := mul_le_mul_of_nonneg_right ha1 (mul_nonneg hKr.le hQ1r)
      linarith [this]
    have h2 : (g : ℝ) * P ≤ T.1 * FrostmanDyadic.side n * K * Q.1 * P := by rw [← e]; exact g1
    have := le_of_mul_le_mul_right h2 hPr
    linarith
  have haK2 : a * K * Q.1 < g + 2 := by
    have h1 : a * K * Q.1 ≤ ((T.1 : ℝ) + 1) * FrostmanDyadic.side n * K * Q.1 := by
      have := mul_le_mul_of_nonneg_right ha2.le (mul_nonneg hKr.le hQ1r)
      linarith [this]
    have h3 : ((T.1 : ℝ) + 1) * FrostmanDyadic.side n * K * Q.1 * P = T.1 * Q.1 + Q.1 := by
      rw [show ((T.1 : ℝ) + 1) * FrostmanDyadic.side n * K * Q.1 * P =
        (T.1 + 1) * Q.1 * (FrostmanDyadic.side n * K * P) by ring, hδKP]; ring
    have h4 : ((T.1 : ℝ) * Q.1 + 1) ≤ ((g : ℝ) + 1) * P := by push_cast at g2; exact g2
    have h5 : ((T.1 : ℝ) + 1) * FrostmanDyadic.side n * K * Q.1 * P < (g + 2) * P := by
      rw [h3]; nlinarith
    have h6 : ((T.1 : ℝ) + 1) * FrostmanDyadic.side n * K * Q.1 < g + 2 :=
      lt_of_mul_lt_mul_right h5 hPr.le
    linarith
  simp only [osRescInt, ← hKdef, ← hPdef, ← hg]
  push_cast
  constructor <;> linarith

/-- **Rescaled intercepts of one tube group (behind (5.21), Lemmas 5.7–5.8).** Two δ-tubes through
one δ-square `p ⊂ Q` with the same `(δ/Δ)`-slope index have rescaled intercept indices within `5`. -/
theorem osRescInt_close {m n : ℕ} (hmn : m ≤ n) {p Q T T' : ℤ × ℤ} (hp : OSUnitCell n p)
    (hT : OSSlopeOK n T) (hpT : osMeets n p T) (hpT' : osMeets n p T')
    (hQ : osAnc m n p = Q) (hs : T.1 / 2 ^ m = T'.1 / 2 ^ m) :
    |osRescInt m n Q T - osRescInt m n Q T'| ≤ 5 := by
  obtain ⟨b1, b2, b3, b4⟩ := osAnc_block hQ
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
  set K : ℤ := 2 ^ (n - m) with hKdef
  set P : ℤ := 2 ^ m with hPdef
  have hK : 0 < K := by positivity
  have hP : 0 < P := by positivity
  have hKP : (2 : ℤ) ^ n = P * K := two_pow_split hmn
  have hQ1 : 0 ≤ Q.1 := by nlinarith
  have hQ1P : Q.1 < P := by nlinarith
  obtain ⟨X, a, B, hX1, hX2, ha1, ha2, hB1, hB2, hy1, hy2⟩ := hpT
  obtain ⟨X', a', B', hX1', hX2', ha1', ha2', hB1', hB2', hy1', hy2'⟩ := hpT'
  have hab := abs_slope_le_one hT ha1 ha2
  have r := osRescInt_real (Q := Q) (T := T) hmn hQ1 hQ1P ha1 ha2 hB1 hB2
  have r' := osRescInt_real (Q := Q) (T := T') hmn hQ1 hQ1P ha1' ha2' hB1' hB2'
  rw [← hKdef] at r r'
  have hδ := osSide_mul_two_pow n
  have hsn := FrostmanDyadic.side_pos n
  have hKPr : ((2 : ℝ) ^ n) = (P : ℝ) * K := by exact_mod_cast hKP
  have hδKP : FrostmanDyadic.side n * K * P = 1 := by rw [← hδ, hKPr]; ring
  -- both slopes lie in the `(δ/Δ)`-interval of `u = T₁ / P`
  set u := T.1 / P with hu
  obtain ⟨u1, u2⟩ := ediv_real_bounds (x := T.1) hP
  obtain ⟨u1', u2'⟩ := ediv_real_bounds (x := T'.1) hP
  rw [← hs] at u1' u2'
  have hda : |a - a'| ≤ P * FrostmanDyadic.side n := by
    have i1 : ((u : ℤ) : ℝ) * P * FrostmanDyadic.side n ≤ T.1 * FrostmanDyadic.side n :=
      mul_le_mul_of_nonneg_right u1 hsn.le
    have i2 : ((T.1 : ℝ) + 1) * FrostmanDyadic.side n ≤ (((u : ℤ) : ℝ) + 1) * P * FrostmanDyadic.side n :=
      mul_le_mul_of_nonneg_right u2 hsn.le
    have i1' : ((u : ℤ) : ℝ) * P * FrostmanDyadic.side n ≤ T'.1 * FrostmanDyadic.side n :=
      mul_le_mul_of_nonneg_right u1' hsn.le
    have i2' : ((T'.1 : ℝ) + 1) * FrostmanDyadic.side n ≤
        (((u : ℤ) : ℝ) + 1) * P * FrostmanDyadic.side n :=
      mul_le_mul_of_nonneg_right u2' hsn.le
    rw [abs_le]; constructor <;> nlinarith
  -- `|X' - K Q₁| ≤ K`
  have hX0 : |X' - K * Q.1| ≤ K := by
    have c1 : ((K * Q.1 : ℤ) : ℝ) ≤ p.1 := by exact_mod_cast b1
    have c2 : (p.1 : ℝ) + 1 ≤ ((K * Q.1 + K : ℤ) : ℝ) := by exact_mod_cast b2
    push_cast at c1 c2
    rw [abs_le]; constructor <;> linarith
  have hprod : |(a - a') * (X' - K * Q.1)| ≤ 1 := by
    rw [abs_mul]
    calc |a - a'| * |X' - K * Q.1| ≤ (P * FrostmanDyadic.side n) * K :=
          mul_le_mul hda hX0 (abs_nonneg _) (by positivity)
      _ = 1 := by rw [← hδKP]; ring
  have hXX : |X - X'| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have haX : |a * (X - X')| ≤ 1 := by
    rw [abs_mul]
    calc |a| * |X - X'| ≤ 1 * 1 := mul_le_mul hab hXX (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have e1 : B + a * K * Q.1 - K * Q.2 - (B' + a' * K * Q.1 - K * Q.2) =
      (a * X + B) - (a' * X' + B') - a * (X - X') - (a - a') * (X' - K * Q.1) := by ring
  have hlt : ((osRescInt m n Q T - osRescInt m n Q T' : ℤ) : ℝ) < 6 ∧
      -6 < ((osRescInt m n Q T - osRescInt m n Q T' : ℤ) : ℝ) := by
    rw [abs_le] at hprod haX
    push_cast
    constructor <;> linarith [r.1, r.2, r'.1, r'.2]
  have h1 : osRescInt m n Q T - osRescInt m n Q T' < 6 := by exact_mod_cast hlt.1
  have h2 : -6 < osRescInt m n Q T - osRescInt m n Q T' := by exact_mod_cast hlt.2
  rw [abs_le]; constructor <;> omega

end

end Kolmogorov.PointToSet
