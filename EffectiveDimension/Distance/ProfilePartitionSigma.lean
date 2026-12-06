/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionTheorem16

/-!
# The partition of Fiedler–Stull (2408.00889), Theorem 11

The colours of Fiedler–Stull, Section 3.2 with slope `σ` are the slope-one
colours of the profile divided by `σ`. The trichotomy of
`theorem16_trichotomy` is restated with the case of one green witness split
at the start `c` of the witness: a chain on `[0, c]` with non-yellow length at
most `s`, and a chain on `[c, r]` whose excess is the score increment over its
final yellow part `[e, r]`.

On a piece `[a, b]` the information cost of Proposition 17 and Lemma 16 is
`min(σ · excess, b - a)` on a piece that is not teal and `0` on a teal piece;
`sigmaCost` is this cost written with the non-yellow and green lengths.
`theorem11_sigma_partition` bounds the total cost of a chain of boundedly many
pieces by `σ(g(r) - r) + σ(α - σ)/α · (r - t)` up to additive errors.
-/

open Set

namespace EffectiveDimension.Distance.ProfilePartitionInteger

theorem theorem16_trichotomy_split (P : RealProfile) {t r s : ℝ}
    (C : ℕ) (hC : 2 ≤ C) (ht : 1 ≤ t) (hst : s ≤ t) (hr : 0 ≤ r)
    (hlen : r ≤ (C : ℝ) * t)
    (hGrowth : ∀ x ≥ s, rinterpolate P.value 0 < rinterpolate P.value x - x) :
    ∃ n ≤ 8 * C + 4, ∃ p : Chain (Admissible (rinterpolate P.value) t) 0 r n,
      p.sum (nonYellow (rinterpolate P.value)) ≤ s ∨
      2 * t ≤ p.sum (greenLength (rinterpolate P.value) t) ∨
      ∃ c e : ℝ, 0 ≤ c ∧ c ≤ e ∧ e ≤ r ∧ ∃ n₁ n₂ : ℕ, n₁ + n₂ ≤ 8 * C + 4 ∧
        ∃ L : Chain (Admissible (rinterpolate P.value) t) 0 c n₁,
        ∃ R : Chain (Admissible (rinterpolate P.value) t) c r n₂,
          L.sum (nonYellow (rinterpolate P.value)) ≤ s ∧
          R.sum (excess (rinterpolate P.value)) ≤
            (rinterpolate P.value r - r) - (rinterpolate P.value e - e) ∧
          L.sum (nonYellow (rinterpolate P.value)) +
            R.sum (nonYellow (rinterpolate P.value)) + t ≤ s + (e - c) := by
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
      let R := G₁.append (TA.append YA)
      refine ⟨nY + nT + k + nL, by omega, L.append R,
        Or.inr (Or.inr ⟨c, e, hc0, hcd.trans hde, her, nL, nY + nT + k, by omega, L, R,
          hL, ?_, ?_⟩)⟩
      · simp only [R, Chain.sum_append]
        have h2 : TA.sum (excess f) = 0 := tealAdmissible_excess Tc
        have h3 : YA.sum (excess f) = _ := yellowAdmissible_excess Yc
        rw [hG₁e, h2, h3]
        linarith
      · simp only [R, Chain.sum_append]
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


/-! ### The slope-`σ` cost of a chain -/

/-- The cost of a piece: `min(σ · excess, b - a)` on a yellow piece that is not
teal, and `0` on a teal piece (written with the non-yellow and green lengths,
which agree with this on admissible pieces). -/
noncomputable def sigmaCost (σ : ℝ) (f : ℝ → ℝ) (t a b : ℝ) : ℝ :=
  min (σ * excess f a b) ((b - a) - nonYellow f a b - greenLength f t a b)

theorem sum_sigmaCost_le_excess {σ : ℝ} {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ}
    (p : Chain (Admissible f t) a b n) :
    p.sum (sigmaCost σ f t) ≤ σ * p.sum (excess f) := by
  induction p with
  | nil => simp [Chain.sum]
  | @cons x y z m _ _ _ ih =>
    simp only [Chain.sum]
    have : sigmaCost σ f t x y ≤ σ * excess f x y := min_le_left _ _
    linarith

theorem sum_sigmaCost_le_length {σ : ℝ} {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ}
    (p : Chain (Admissible f t) a b n) :
    p.sum (sigmaCost σ f t) ≤
      (b - a) - p.sum (nonYellow f) - p.sum (greenLength f t) := by
  induction p with
  | nil => simp [Chain.sum]
  | @cons x y z m _ _ _ ih =>
    simp only [Chain.sum]
    have : sigmaCost σ f t x y ≤ (y - x) - nonYellow f x y - greenLength f t x y :=
      min_le_right _ _
    linarith

theorem nonYellowSum_nonneg {f : ℝ → ℝ} {t a b : ℝ} {n : ℕ}
    (p : Chain (Admissible f t) a b n) : 0 ≤ p.sum (nonYellow f) := by
  induction p with
  | nil => simp [Chain.sum]
  | @cons x y z m hab _ _ ih =>
    simp only [Chain.sum]
    have : 0 ≤ nonYellow f x y := by unfold nonYellow; split <;> linarith
    linarith

theorem rinterpolate_zero (F : ℕ → ℝ) : rinterpolate F 0 = F 0 := by
  simp [rinterpolate]

/-- Fiedler–Stull (2408.00889), the partition in the proof of Theorem 11. For
`g` the profile divided by `σ`, an admissible chain of boundedly many pieces has
cost at most `σ(g(r) - r) + σ(α - σ)/α · (r - t)` plus `γ r + 2c₁ + σ s`.
`hcap` is the upper bound `K_x ≤ α x` (with `α = min{D, 1 + σ}`), `hlo` the
lower bound `K_x ≥ σ x`, and `hlam` the hypothesis `t ≥ λ r` of the theorem with
its denominator cleared. -/
theorem theorem11_sigma_partition (P : RealProfile) {σ α γ t r s c₁ : ℝ}
    (C : ℕ) (hC : 2 ≤ C) (ht : 1 ≤ t) (hst : s ≤ t) (hs : 0 ≤ s) (htr : t ≤ r)
    (hlen : r ≤ (C : ℝ) * t)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσα : σ ≤ α) (hγ : 0 ≤ γ) (hc₁ : 0 ≤ c₁)
    (hlam : σ * (1 + σ - α) * r ≤ (α + σ + σ ^ 2 - σ * α) * t)
    (hP0 : 0 ≤ P.value 0)
    (hGrowth : ∀ x ≥ s, rinterpolate P.value 0 < rinterpolate P.value x - x)
    (hlo : ∀ x, 0 ≤ x → x ≤ r → -c₁ ≤ σ * (rinterpolate P.value x - x))
    (hcap : ∀ x, 0 ≤ x → x ≤ r →
      min (σ * (rinterpolate P.value x - x)) x ≤ (α - σ + γ) * x + c₁) :
    ∃ n ≤ 8 * C + 4, ∃ p : Chain (Admissible (rinterpolate P.value) t) 0 r n,
      p.sum (sigmaCost σ (rinterpolate P.value) t) ≤
        σ * (rinterpolate P.value r - r) + σ * (α - σ) / α * (r - t) +
          γ * r + 2 * c₁ + σ * s := by
  set f := rinterpolate P.value with hfdef
  have hr : 0 ≤ r := by linarith
  have hα : 0 < α := lt_of_lt_of_le hσ hσα
  have hmono : MonotoneOn f (Ici 0) := rinterpolate_monotoneOn P.mono
  have hf0 : f 0 = P.value 0 := rinterpolate_zero _
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = σ * (α - σ) / α := ⟨_, rfl⟩
  have hΛα : Λ * α = σ * (α - σ) := by rw [hΛ]; field_simp
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; exact div_nonneg (mul_nonneg hσ.le (by linarith)) hα.le
  rw [← hΛ]
  set X := σ * (f r - r) with hX
  have hXlo : -c₁ ≤ X := hlo r hr le_rfl
  have hΛrt : 0 ≤ Λ * (r - t) := mul_nonneg hΛ0 (by linarith)
  have hγr : 0 ≤ γ * r := mul_nonneg hγ hr
  have hσs : 0 ≤ σ * s := mul_nonneg hσ.le hs
  obtain ⟨n, hn, p, hcase⟩ := theorem16_trichotomy_split P C hC ht hst hr hlen hGrowth
  have hσf0 : 0 ≤ σ * f 0 := mul_nonneg hσ.le (by rw [hf0]; exact hP0)
  -- the score bound for any chain on `[0, r]`
  have score : ∀ {m : ℕ} (q : Chain (Admissible f t) 0 r m),
      q.sum (sigmaCost σ f t) ≤ X + σ * q.sum (nonYellow f) := by
    intro m q
    have S1 := sum_excess_le_score hmono le_rfl q
    have Cx := sum_sigmaCost_le_excess (σ := σ) q
    have := mul_le_mul_of_nonneg_left S1 hσ.le
    rw [hX]; nlinarith
  rcases hcase with hA | hB | ⟨c, e, hc0, hce, her, n₁, n₂, hn₁₂, L, R, hL, hR, hN⟩
  · -- no green witness
    refine ⟨n, hn, p, ?_⟩
    have := score p
    have := mul_le_mul_of_nonneg_left hA hσ.le
    linarith
  · -- green length at least `2t`
    refine ⟨n, hn, p, ?_⟩
    have Cl := sum_sigmaCost_le_length (σ := σ) p
    have Sc := score p
    set N := p.sum (nonYellow f)
    by_cases hcmp : r - N - 2 * t ≤ X + Λ * (r - t)
    · linarith
    · push Not at hcmp
      have hσN : σ * N ≤ σ * (r - 2 * t - X - Λ * (r - t)) :=
        mul_le_mul_of_nonneg_left (by linarith) hσ.le
      have h1 := mul_le_mul_of_nonneg_left hlam hσ.le
      have e2 : Λ * α * (r - t) * (1 + σ) = σ * (α - σ) * (r - t) * (1 + σ) := by rw [hΛα]
      have key : α * (σ * r - 2 * σ * t) ≤ α * ((1 + σ) * Λ * (r - t)) := by nlinarith
      have key' : σ * r - 2 * σ * t ≤ (1 + σ) * Λ * (r - t) := le_of_mul_le_mul_left key hα
      have hσX : -c₁ ≤ σ * X := by nlinarith
      nlinarith
  · -- one green witness, starting at `c`
    refine ⟨n₂ + n₁, by omega, L.append R, ?_⟩
    have hcr : c ≤ r := hce.trans her
    -- the left part
    have SL := sum_excess_le_score hmono le_rfl L
    have CLx := sum_sigmaCost_le_excess (σ := σ) L
    have hcapc := hcap c hc0 hcr
    have hLx : L.sum (sigmaCost σ f t) ≤ σ * (f c - c) + σ * s := by
      have := mul_le_mul_of_nonneg_left SL hσ.le
      have := mul_le_mul_of_nonneg_left hL hσ.le
      nlinarith
    have hLl : L.sum (sigmaCost σ f t) ≤ c := by
      have := sum_sigmaCost_le_length (σ := σ) L
      have := greenSum_nonneg L
      have := nonYellowSum_nonneg L
      linarith
    have hLcost : L.sum (sigmaCost σ f t) ≤ (α - σ + γ) * c + c₁ + σ * s := by
      rcases le_total (σ * (f c - c)) c with hm | hm
      · rw [min_eq_left hm] at hcapc; linarith
      · rw [min_eq_right hm] at hcapc; linarith
    -- the right part
    have hRcost : R.sum (sigmaCost σ f t) ≤ X + c₁ := by
      have CRx := sum_sigmaCost_le_excess (σ := σ) R
      have := mul_le_mul_of_nonneg_left hR hσ.le
      have := hlo e (hc0.trans hce) her
      linarith [hX]
    -- the whole chain
    have hWcost : (L.append R).sum (sigmaCost σ f t) ≤ X + σ * (r - t - c) + σ * s := by
      have := score (L.append R)
      simp only [Chain.sum_append] at this ⊢
      have := mul_le_mul_of_nonneg_left (show L.sum (nonYellow f) + R.sum (nonYellow f) ≤
        s + (r - t - c) by linarith) hσ.le
      linarith
    simp only [Chain.sum_append] at hWcost ⊢
    have hγc : γ * c ≤ γ * r := mul_le_mul_of_nonneg_left hcr hγ
    rcases le_total (σ * (r - t)) (α * c) with hcase | hcase
    · -- the green witness starts late: the score bound
      have e1 : α * (Λ * (r - t)) = σ * (α - σ) * (r - t) := by
        rw [← mul_assoc, mul_comm α Λ, hΛα]
      have h1 := mul_le_mul_of_nonneg_left hcase hσ.le
      have key : α * (σ * (r - t - c)) ≤ α * (Λ * (r - t)) := by rw [e1]; linarith
      have key' := le_of_mul_le_mul_left key hα
      linarith
    · -- the green witness starts early: the length bound on `[0, c]`
      have e1 : α * (Λ * (r - t)) = σ * (α - σ) * (r - t) := by
        rw [← mul_assoc, mul_comm α Λ, hΛα]
      have h1 := mul_le_mul_of_nonneg_left hcase (show 0 ≤ α - σ by linarith)
      have key : α * ((α - σ) * c) ≤ α * (Λ * (r - t)) := by rw [e1]; linarith
      have key' := le_of_mul_le_mul_left key hα
      linarith

end EffectiveDimension.Distance.ProfilePartitionInteger
