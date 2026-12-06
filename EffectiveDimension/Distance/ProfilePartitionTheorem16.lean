/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionExtraction
import EffectiveDimension.Distance.ProfilePartitionShort

/-!
# The partition of Fiedler–Stull (2309.11701), Theorem 16

For the interpolated profile `f` of an integer profile, the longest-green
extraction is run once on `[0, r]` and, when it finds a green witness `[c, d]`,
once more on `[0, c]` and on `[d, r]`. This gives an admissible chain of
boundedly many pieces in one of three cases:

* (no green witness) non-yellow length at most `s`;
* (two green witnesses) green length at least `2t`;
* (one green witness) a chain `[0, c]` with non-yellow length at most `s`, the
  witness `[c, d]`, teal pieces on `[d, e]` and yellow pieces on `[e, r]`. The
  excess of the chain is then at most `g(c) - g(0) + s + g(r) - g(e)`, with
  `g(u) = f(u) - u`.

This is the case split `S = 0`, `S ≥ 2`, `S = 1` of the paper's proof.
-/

open Set

namespace EffectiveDimension.Distance.ProfilePartitionInteger

/-- Fiedler–Stull, Theorem 16: the three cases of the partition. The hypothesis
`0 ≤ s` of the printed statement is not needed in the proof. -/
theorem theorem16_trichotomy (P : RealProfile) {t r s : ℝ}
    (C : ℕ) (hC : 2 ≤ C) (ht : 1 ≤ t) (hst : s ≤ t) (_hs : 0 ≤ s) (hr : 0 ≤ r)
    (hlen : r ≤ (C : ℝ) * t)
    (hGrowth : ∀ x ≥ s, rinterpolate P.value 0 < rinterpolate P.value x - x) :
    ∃ n ≤ 8 * C + 4, ∃ p : Chain (Admissible (rinterpolate P.value) t) 0 r n,
      p.sum (nonYellow (rinterpolate P.value)) ≤ s ∨
      2 * t ≤ p.sum (greenLength (rinterpolate P.value) t) ∨
      ∃ c e : ℝ, 0 ≤ c ∧ c ≤ e ∧ e ≤ r ∧
        p.sum (excess (rinterpolate P.value)) ≤
          (rinterpolate P.value c - c) - (rinterpolate P.value 0 - 0) + s +
            ((rinterpolate P.value r - r) - (rinterpolate P.value e - e)) ∧
        p.sum (nonYellow (rinterpolate P.value)) + t ≤ s + (e - c) := by
  set f := rinterpolate P.value with hfdef
  have hf : Continuous f := continuous_rinterpolate P.value
  have htpos : 0 < t := by linarith
  have hCt : (0 : ℝ) ≤ (C : ℝ) * t := by positivity
  -- a chain over `[a, b]` with `0 ≤ a ≤ b ≤ r` and non-yellow length at most its span
  have hfill : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ r →
      ∃ n ≤ 2 * C, ∃ q : Chain (Admissible f t) a b n,
        q.sum (nonYellow f) ≤ b - a := by
    intro a b ha hab hb
    obtain ⟨n, hn, ⟨q⟩⟩ := lemma18_strong hf htpos.le C hab (by linarith)
    exact ⟨n, hn, q, q.sum_le_span _ (nonYellow_le f)⟩
  -- a chain over `[0, c]` with non-yellow length at most `s`, from an ordered colouring
  have hleft : ∀ c : ℝ, 0 ≤ c → c ≤ r → OrderedColors f t false 0 c →
      ∃ n ≤ 3 * C, ∃ q : Chain (Admissible f t) 0 c n, q.sum (nonYellow f) ≤ s := by
    intro c hc hcr O
    by_cases hsc : s ≤ c
    · exact lemma21_of_ordered_colors C hC hf htpos hst hsc (hcr.trans hlen) hGrowth O
    · obtain ⟨n, hn, q, hq⟩ := hfill 0 c le_rfl hc hcr
      exact ⟨n, by omega, q, by linarith⟩
  obtain ⟨T⟩ := greedyTree_exists P.value htpos hr
  rcases greedyTree_extract P ht T with ⟨O⟩ | ⟨c, d, k, hc, hd, hcd, hG, hk, ⟨g₁⟩⟩
  · obtain ⟨n, hn, q, hq⟩ := hleft r hr le_rfl O.some
    exact ⟨n, by omega, q, Or.inl hq⟩
  have hdr : d ≤ r := hd
  have hc0 : 0 ≤ c := hc
  have hcr : c ≤ r := hcd.trans hdr
  have hd0 : 0 ≤ d := hc0.trans hcd
  let G₁ := greenAdmissible g₁
  have hG₁e : G₁.sum (excess f) = 0 := greenAdmissible_excess g₁
  have hG₁n : G₁.sum (nonYellow f) = 0 := greenAdmissible_nonYellow g₁
  have hG₁g : G₁.sum (greenLength f t) = d - c := greenAdmissible_green g₁
  obtain ⟨T₁⟩ := greedyTree_exists P.value htpos hc0
  obtain ⟨T₂⟩ := greedyTree_exists P.value htpos hdr
  rcases greedyTree_extract P ht T₁ with ⟨O₁⟩ | ⟨c', d', k', hc', hd', hcd', hG', hk', ⟨g₂⟩⟩
  · rcases greedyTree_extract P ht T₂ with ⟨O₂⟩ | ⟨c', d', k', hc', hd', hcd', hG', hk', ⟨g₂⟩⟩
    · -- one green witness: case `S = 1`
      obtain ⟨nL, hnL, L, hL⟩ := hleft c hc0 hcr O₁.some
      obtain ⟨e, ⟨_, ⟨pre⟩⟩, ⟨_, ⟨tail⟩⟩⟩ := orderedColors_split O₂.some rfl
      have hde : d ≤ e := pre.le_of
      have her : e ≤ r := tail.le_of
      obtain ⟨nT, hnT, ⟨Tc⟩⟩ := blueGreen_teal htpos C pre (by linarith)
      obtain ⟨nY, hnY, ⟨Yc⟩⟩ := redGreen_yellow htpos C tail (by linarith)
      let TA := tealAdmissible Tc
      let YA := yellowAdmissible Yc
      refine ⟨nY + nT + k + nL, by omega, L.append (G₁.append (TA.append YA)),
        Or.inr (Or.inr ⟨c, e, hc0, hcd.trans hde, her, ?_, ?_⟩)⟩
      · simp only [Chain.sum_append]
        have h1 := sum_excess_le_score (rinterpolate_monotoneOn P.mono) le_rfl L
        have h2 : TA.sum (excess f) = 0 := tealAdmissible_excess Tc
        have h3 : YA.sum (excess f) = _ := yellowAdmissible_excess Yc
        rw [hG₁e, h2, h3]
        linarith
      · simp only [Chain.sum_append]
        have h2 : TA.sum (nonYellow f) ≤ e - d := TA.sum_le_span _ (nonYellow_le f)
        have h3 : YA.sum (nonYellow f) = 0 := yellowAdmissible_nonYellow Yc
        rw [hG₁n, h3]
        linarith
    · -- a second green witness to the right
      have hd'r : d' ≤ r := hd'
      obtain ⟨n₁, hn₁, q₁, _⟩ := hfill 0 c le_rfl hc0 hcr
      obtain ⟨n₂, hn₂, q₂, _⟩ := hfill d c' hd0 hc' (hcd'.trans hd'r)
      obtain ⟨n₃, hn₃, q₃, _⟩ := hfill d' r ((hd0.trans hc').trans hcd') hd'r le_rfl
      let G₂ := greenAdmissible g₂
      refine ⟨n₃ + k' + n₂ + k + n₁, by omega,
        q₁.append (G₁.append (q₂.append (G₂.append q₃))), Or.inr (Or.inl ?_)⟩
      simp only [Chain.sum_append]
      rw [hG₁g, greenAdmissible_green g₂]
      linarith [greenSum_nonneg q₁, greenSum_nonneg q₂, greenSum_nonneg q₃]
  · -- a second green witness to the left
    have hd'c : d' ≤ c := hd'
    have hc'0 : 0 ≤ c' := hc'
    obtain ⟨n₁, hn₁, q₁, _⟩ := hfill 0 c' le_rfl hc'0 (hcd'.trans (hd'c.trans hcr))
    obtain ⟨n₂, hn₂, q₂, _⟩ := hfill d' c (hc'0.trans hcd') hd'c hcr
    obtain ⟨n₃, hn₃, q₃, _⟩ := hfill d r hd0 hdr le_rfl
    let G₂ := greenAdmissible g₂
    refine ⟨n₃ + k + n₂ + k' + n₁, by omega,
      q₁.append (G₂.append (q₂.append (G₁.append q₃))), Or.inr (Or.inl ?_)⟩
    simp only [Chain.sum_append]
    rw [hG₁g, greenAdmissible_green g₂]
    linarith [greenSum_nonneg q₁, greenSum_nonneg q₂, greenSum_nonneg q₃]

/-- `theorem16_trichotomy` for an integer profile. -/
theorem theorem16_trichotomy_int (P : IntegerProfile) {t r s : ℝ}
    (C : ℕ) (hC : 2 ≤ C) (ht : 1 ≤ t) (hst : s ≤ t) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hlen : r ≤ (C : ℝ) * t)
    (hGrowth : ∀ x ≥ s, interpolate P.value 0 < interpolate P.value x - x) :
    ∃ n ≤ 8 * C + 4, ∃ p : Chain (Admissible (interpolate P.value) t) 0 r n,
      p.sum (nonYellow (interpolate P.value)) ≤ s ∨
      2 * t ≤ p.sum (greenLength (interpolate P.value) t) ∨
      ∃ c e : ℝ, 0 ≤ c ∧ c ≤ e ∧ e ≤ r ∧
        p.sum (excess (interpolate P.value)) ≤
          (interpolate P.value c - c) - (interpolate P.value 0 - 0) + s +
            ((interpolate P.value r - r) - (interpolate P.value e - e)) ∧
        p.sum (nonYellow (interpolate P.value)) + t ≤ s + (e - c) :=
  theorem16_trichotomy P.toReal C hC ht hst hs hr hlen hGrowth

/-- Fiedler–Stull, Theorem 16, partition bound: an admissible chain of boundedly
many pieces whose excess is at most
`max{(D-1)/D (dr - t) + f(r) - dr, f(r) - r}` up to additive errors.
The integer profile has slope at most two up to `c'`, lies between `d u - c₀`
and `D u + c₀`, and (P2) `d(2 - D) r ≤ 2t` holds. -/
theorem theorem16_excess_bound (P : IntegerProfile) {t s c' c₀ d D : ℝ} {r : ℕ}
    (C : ℕ) (hC : 2 ≤ C) (ht : 1 ≤ t) (hst : s ≤ t) (hs : 0 ≤ s)
    (hlen : (r : ℝ) ≤ (C : ℝ) * t)
    (hGrowth : ∀ x ≥ s, interpolate P.value 0 < interpolate P.value x - x)
    (hc' : 0 ≤ c') (hc₀ : 0 ≤ c₀) (hd : 1 < d) (hdD : d ≤ D)
    (hslope : ∀ i j : ℕ, i ≤ j → j ≤ r →
      (P.value j : ℝ) - P.value i ≤ 2 * ((j : ℝ) - i) + c')
    (hup : ∀ u : ℕ, u ≤ r → (P.value u : ℝ) ≤ D * u + c₀)
    (hlo : ∀ u : ℕ, u ≤ r → d * u - c₀ ≤ (P.value u : ℝ))
    (hP2 : d * (2 - D) * r ≤ 2 * t) :
    ∃ n ≤ 8 * C + 4, ∃ p : Chain (Admissible (interpolate P.value) t) 0 r n,
      p.sum (excess (interpolate P.value)) ≤
        max ((D - 1) / D * (d * r - t) + P.value r - d * r) ((P.value r : ℝ) - r) +
          s + 2 * c₀ + 2 * D + (n : ℝ) * (c' + 4) := by
  set f := interpolate P.value with hfdef
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hDpos : 0 < D := by linarith
  have hq : D * ((D - 1) / D) = D - 1 := by field_simp
  have hq0 : 0 ≤ (D - 1) / D := div_nonneg (by linarith) hDpos.le
  have hfr : f r = P.value r := interpolate_natCast P.value r
  have hf0 : 0 ≤ f 0 := by
    have h := interpolate_natCast P.value 0
    rw [Nat.cast_zero] at h
    rw [hfdef, h]
    exact Nat.cast_nonneg _
  have hFlo := hlo r le_rfl
  -- the real slope bound
  have hslopeR : ∀ x y, 0 ≤ x → x < y → y ≤ (r : ℝ) → f y - f x ≤ 2 * (y - x) + (c' + 4) := by
    intro x y hx hxy hy
    have hy0 : 0 ≤ y := hx.trans hxy.le
    have h1 := interpolate_le_ceil P hy0
    have h2 := floor_le_interpolate P hx
    have hcr : ⌈y⌉₊ ≤ r := Nat.ceil_le.mpr hy
    have hfc : ⌊x⌋₊ ≤ ⌈y⌉₊ := by
      have := Nat.floor_le_ceil x
      exact this.trans (Nat.ceil_mono hxy.le)
    have h3 := hslope _ _ hfc hcr
    have h4 : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
    have h5 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith
  have hmax : ∀ X : ℝ, X ≤ (D - 1) / D * (d * r - t) + P.value r - d * r →
      X ≤ max ((D - 1) / D * (d * r - t) + P.value r - d * r) ((P.value r : ℝ) - r) :=
    fun X h => h.trans (le_max_left _ _)
  have hmax' : ∀ X : ℝ, X ≤ (P.value r : ℝ) - r →
      X ≤ max ((D - 1) / D * (d * r - t) + P.value r - d * r) ((P.value r : ℝ) - r) :=
    fun X h => h.trans (le_max_right _ _)
  have hD2 : 0 ≤ 2 * D := by linarith
  obtain ⟨n, hn, p, hcase⟩ := theorem16_trichotomy_int P C hC ht hst hs hr hlen hGrowth
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnc : 0 ≤ (n : ℝ) * (c' + 4) := mul_nonneg hnR (by linarith)
  have S1 : p.sum (excess f) ≤ (f r - r) - (f 0 - 0) + p.sum (nonYellow f) :=
    sum_excess_le_score (interpolate_monotoneOn P) le_rfl p
  have S2 : p.sum (excess f) ≤ ((r : ℝ) - 0) - p.sum (nonYellow f) -
      p.sum (greenLength f t) + (n : ℝ) * (c' + 4) :=
    sum_excess_le_length hslopeR (by linarith) le_rfl le_rfl p
  refine ⟨n, hn, p, ?_⟩
  rw [hfr] at S1
  rcases hcase with hA | hB | ⟨c, e, hc0, hce, her, hW, hN⟩
  · -- no green witness
    have hA' : p.sum (nonYellow f) ≤ s := hA
    have := hmax' (p.sum (excess f) - s) (by linarith)
    linarith
  · -- two green witnesses
    have hB' : 2 * t ≤ p.sum (greenLength f t) := hB
    obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = (r : ℝ) - p.sum (nonYellow f) - p.sum (greenLength f t) :=
      ⟨_, rfl⟩
    by_cases hBsmall : B + (n : ℝ) * (c' + 4) ≤ (D - 1) / D * (d * r - t) + P.value r - d * r
    · have := hmax (p.sum (excess f) - 2 * c₀ - s - 2 * D) (by linarith)
      linarith
    · push Not at hBsmall
      -- (P2): `F - 2t - M₁ ≤ M₁ + c₀`
      have hkey : 0 ≤ D * (2 * ((D - 1) / D) * (d * r - t) - d * r + 2 * t) := by
        have : D * (2 * ((D - 1) / D) * (d * r - t) - d * r + 2 * t) = 2 * t - d * (2 - D) * r := by
          rw [show D * (2 * ((D - 1) / D) * (d * r - t) - d * r + 2 * t) =
            2 * (D * ((D - 1) / D)) * (d * r - t) - D * d * r + 2 * D * t by ring, hq]
          ring
        linarith
      have hkey' : 0 ≤ 2 * ((D - 1) / D) * (d * r - t) - d * r + 2 * t := by
        by_contra hneg
        push Not at hneg
        have := mul_neg_of_pos_of_neg hDpos hneg
        linarith
      have := hmax (p.sum (excess f) - 2 * c₀ - s - 2 * D - (n : ℝ) * (c' + 4)) (by linarith)
      linarith
  · -- one green witness
    have hcr : c ≤ (r : ℝ) := hce.trans her
    have he0 : 0 ≤ e := hc0.trans hce
    have hfc : f c ≤ D * (c + 1) + c₀ := by
      have h1 := interpolate_le_ceil P hc0
      have h2 := hup _ (Nat.ceil_le.mpr hcr)
      have h3 : (⌈c⌉₊ : ℝ) < c + 1 := Nat.ceil_lt_add_one hc0
      have h4 := mul_le_mul_of_nonneg_left h3.le hDpos.le
      linarith
    have hfe : d * (e - 1) - c₀ ≤ f e := by
      have h1 := floor_le_interpolate P he0
      have h2 := hlo _ (Nat.floor_le_of_le her |> fun h => by exact_mod_cast h)
      have h3 : e < (⌊e⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one e
      have h4 := mul_le_mul_of_nonneg_left (show e - 1 ≤ (⌊e⌋₊ : ℝ) by linarith)
        (show (0:ℝ) ≤ d by linarith)
      linarith
    have hWf : p.sum (excess f) ≤ (f c - c) - (f 0 - 0) + s + ((f r - r) - (f e - e)) := hW
    have hNf : p.sum (nonYellow f) + t ≤ s + (e - c) := hN
    rw [hfr] at hWf
    set B' := c + ((r : ℝ) - e)
    have hW' : p.sum (excess f) ≤ P.value r - d * r + (D - 1) * B' + s + (2 * D + 2 * c₀) := by
      have h1 : (d - 1) * ((r : ℝ) - e) ≤ (D - 1) * ((r : ℝ) - e) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h2 : d ≤ D := hdD
      nlinarith
    by_cases hBsmall : D * B' ≤ d * r - t
    · have h1 : (D - 1) * B' ≤ (D - 1) / D * (d * r - t) := by
        have e1 : (D - 1) * B' = (D - 1) / D * (D * B') := by field_simp
        rw [e1]
        exact mul_le_mul_of_nonneg_left hBsmall hq0
      have := hmax (p.sum (excess f) - s - 2 * c₀ - 2 * D) (by linarith)
      linarith
    · push Not at hBsmall
      have h1 : (1 - (D - 1) / D) * (d * r - t) ≤ B' := by
        have : D * ((1 - (D - 1) / D) * (d * r - t)) = d * r - t := by
          rw [show D * ((1 - (D - 1) / D) * (d * r - t)) = (D - D * ((D - 1) / D)) * (d * r - t) by ring, hq]
          ring
        by_contra hneg
        push Not at hneg
        have := mul_lt_mul_of_pos_left hneg hDpos
        linarith
      have := hmax (p.sum (excess f) - s) (by nlinarith)
      linarith

end EffectiveDimension.Distance.ProfilePartitionInteger
