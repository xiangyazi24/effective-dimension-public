/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullTheorem16
import EffectiveDimension.Projections.FiedlerStullNormalLine
import EffectiveDimension.Projections.FiedlerStullProfileDeficit
import EffectiveDimension.Distance.ProfilePartitionFloor
import EffectiveDimension.Products.ConditionalDimension
import EffectiveDimension.Projections.FiniteFibrePartition

/-!
# Fiedler–Stull (2408.00889v2), Theorem 11

For a point `x` with `σ < dim^A(x)` and `Dim^A(x) ≤ D`, `α = min{D, 1 + σ}`,
and a unit direction `e` with `K^{A,x}_u(e) ≥ σ u - Cdir log₂(u + 2)` for `u ≤ t`,

  K^A_r(x | p_e x, e) ≤ K^A_r(x) - σ r + σ(α - σ)/α · (r - t) + ε r

for all sufficiently large `r`, with `t < r`,
`t ≥ σ(σ + 1 - α)/(α + σ + σ² - σα) · r`, and `r ≤ M t`.
The fraction inequality is stated with its denominator cleared.

The printed Theorem 11(2) (arXiv:2408.00889v2, pp. 7 and 14) requires
`t ≥ max{σ(σ + 1 - α) r/(α + σ + σ² - σα), r/C}`.
The formalization uses separate fixed natural constants `M` for this
bounded-ratio condition and `Cdir` for the direction-complexity allowance.
It extends the printed domain from rational `0 < σ < dim^A(x) ≤ 1`
to real `0 < σ ≤ 1` with `σ < dim^A(x)`, without the upper bound
`dim^A(x) ≤ 1`.

The proof partitions `[1, r]` with `theorem11_sigma_partition` (the cases
`S = 0`, `S ≥ 2`, `S = 1` of the paper) applied to the profile `K_{n+1}/σ`,
rounds the pieces down to natural endpoints, and obtains a Proposition 17-style
rounded-piece bound using the auxiliary variable-deficit estimate
`fiedlerStull_profile_deficit` and `fiedlerStull2408_lemma16` (Lemma 16).
The full printed Proposition 17 is separately formalized as
`fiedlerStull2408_proposition17` in `FiedlerStull2408Proposition17.lean`.
The proof then sums with `finiteFibre_partition_sum` (symmetry of information).
-/

namespace Kolmogorov.PointToSet

open EffectiveDimension.Distance.ProfilePartitionInteger
open scoped ENNReal Topology

/-- One rounded piece: the fibre information over `[⌊a⌋ + 1, ⌊b⌋ + 1]` is at
most the slope-`σ` cost of the real piece `[a, b]` of the profile `F = K_{·+1}/σ`,
plus the unit step `κ`, the colour and direction tolerance `δ`, and a
logarithm. Fiedler–Stull, Proposition 17 and Lemma 16. -/
private theorem theorem11_piece (A : Set ℕ) (x : PlanePoint) {σ : ℝ} (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ (e : PlanePoint) (F : ℕ → ℝ) (t : ℕ) (a b κ δ : ℝ),
      ‖e‖ = 1 → (∀ n, σ * F n = finiteFibrePointCost A x (n + 1)) → Monotone F →
      0 ≤ a → a < b → Admissible (rinterpolate F) (t : ℝ) a b → ⌊a⌋₊ < ⌊b⌋₊ →
      σ * (F (⌊a⌋₊ + 1) - F ⌊a⌋₊) ≤ κ → κ + σ ≤ δ →
      (∀ u : ℕ, u ≤ ⌊b⌋₊ - ⌊a⌋₊ →
        σ * (u : ℝ) - δ ≤ finiteFibreConditionCost A e x u (⌊b⌋₊ + 1)) →
      (fibreConditionalComplexityNat A x e (⌊b⌋₊ + 1) (⌊a⌋₊ + 1) : ℝ) ≤
        sigmaCost σ (rinterpolate F) t a b + κ + 1 + (2 + 2 / σ) * δ +
          Z * finiteFibreAllowance (⌊b⌋₊ + 1) := by
  obtain ⟨Z₁, hZ₁, hDef⟩ := fiedlerStull_profile_deficit A x σ hσ
  obtain ⟨D₁, hD₁, h16⟩ := fiedlerStull2408_lemma16 A x
  refine ⟨Z₁ + D₁, add_nonneg hZ₁ hD₁, ?_⟩
  intro e F t a b κ δ he hF hFm ha hab hP hlt hstep hδ hdir
  set i := ⌊a⌋₊ with hi
  set j := ⌊b⌋₊ with hj
  set U := finiteFibreAllowance (j + 1) with hU
  have hU0 : 0 ≤ U := by
    have := finiteConditionedLog_one_le (j + 1)
    rw [hU]; unfold finiteFibreAllowance; linarith
  have hκ0 : 0 ≤ κ := by
    have h1 := hFm (Nat.le_succ i)
    have : 0 ≤ σ * (F (i + 1) - F i) := mul_nonneg hσ.le (by linarith)
    linarith
  have hδ0 : 0 ≤ δ := by linarith
  have hw : 0 ≤ (2 + 2 / σ) * δ := mul_nonneg (by positivity) hδ0
  have hstep' : F (i + 1) - F i ≤ κ / σ := by
    rw [le_div_iff₀ hσ]; linarith
  have hcost0 := sigmaCost_nonneg (σ := σ) (f := rinterpolate F) (t := (t : ℝ)) hσ.le hab
  have hdir' : ∀ u : ℕ, u ≤ (j + 1) - (i + 1) →
      σ * (u : ℝ) - δ ≤ finiteFibreConditionCost A e x u (j + 1) := by
    intro u hu
    exact hdir u (by omega)
  have hFi0 : 0 ≤ F i := by
    have h := hF i
    have : 0 ≤ finiteFibrePointCost A x (i + 1) := by
      unfold finiteFibrePointCost; positivity
    nlinarith
  have hij : i ≤ j := hlt.le
  have hZU : 0 ≤ Z₁ * U := mul_nonneg hZ₁ hU0
  have hDU : 0 ≤ D₁ * U := mul_nonneg hD₁ hU0
  have hσκ : σ * (κ / σ) = κ := by field_simp
  -- reindex `k ∈ [i+1, j+1]` as `k' + 1`
  have hreix : ∀ (G : ℕ → Prop), (∀ k' : ℕ, i ≤ k' → k' ≤ j → G (k' + 1)) →
      ∀ k : ℕ, i + 1 ≤ k → k ≤ j + 1 → G k := by
    intro G hG k hk1 hk2
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact hG k' (by omega) (by omega)
  have hcast : ∀ k' : ℕ, k' ≤ j → (((j + 1) - (k' + 1) : ℕ) : ℝ) = (j : ℝ) - k' := by
    intro k' hk
    rw [Nat.add_sub_add_right, Nat.cast_sub hk]
  by_cases hT : Teal (rinterpolate F) a b
  · -- teal: compare with the endpoint `K_{j+1}`
    have hfl := floor_teal hFm ha hab hT hstep'
    have h0T : 0 ≤ σ * F j := by nlinarith [hFm hij]
    have hbd := hDef e (i + 1) (j + 1) (σ * F j) δ he (by omega) (by omega) h0T hδ0 hdir'
      (hreix _ (fun k' hk1 hk2 => by
        rw [hcast k' hk2, ← hF k']
        have := hfl k' hk1 hk2
        have : σ * (F j - j) ≤ σ * (F k' - k' + κ / σ + 1) :=
          mul_le_mul_of_nonneg_left this hσ.le
        nlinarith))
    rw [← hF j, sub_self, max_self] at hbd
    nlinarith
  · -- yellow, not teal
    have hY : Yellow (rinterpolate F) a b := hP.2.resolve_right hT
    rw [sigmaCost_of_not_teal hP hT]
    have hfl := floor_yellow hFm ha hab hY
    have hex := floor_excess hFm ha hab hstep'
    have hex0 : 0 ≤ excess (rinterpolate F) a b := le_max_right _ _
    set T := σ * (F i + (j - i)) with hTdef
    have hji : (0 : ℝ) ≤ (j : ℝ) - i := by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      linarith
    have hT0 : 0 ≤ T := by rw [hTdef]; positivity
    have hbd := hDef e (i + 1) (j + 1) T δ he (by omega) (by omega) hT0 hδ0 hdir'
      (hreix _ (fun k' hk1 hk2 => by
        rw [hcast k' hk2, ← hF k', hTdef]
        have := hfl k' hk1 hk2
        have : σ * (F i - i) ≤ σ * (F k' - k' + 1) :=
          mul_le_mul_of_nonneg_left this hσ.le
        nlinarith))
    rw [← hF j] at hbd
    have hmax : max 0 (σ * F j - T) ≤ σ * excess (rinterpolate F) a b + κ + σ := by
      apply max_le (by positivity)
      have : σ * ((F j - j) - (F i - i)) ≤ σ * (excess (rinterpolate F) a b + κ / σ + 1) :=
        mul_le_mul_of_nonneg_left hex hσ.le
      rw [hTdef]; nlinarith
    have h16' := h16 e (i + 1) (j + 1) he (by omega)
    have hlen : (((j + 1) - (i + 1) : ℕ) : ℝ) ≤ b - a + 1 := by
      rw [Nat.add_sub_add_right, Nat.cast_sub hij]
      have h1 : (j : ℝ) ≤ b := Nat.floor_le (ha.trans hab.le)
      have h2 : a < (i : ℝ) + 1 := Nat.lt_floor_add_one a
      linarith
    rcases le_total (σ * excess (rinterpolate F) a b) (b - a) with hm | hm
    · rw [min_eq_left hm]; nlinarith
    · rw [min_eq_right hm]; nlinarith

/-- A strict lower dimension bound and an enlarged upper dimension bound
give an affine strip for the point profile, including its initial precisions. -/
private theorem theorem11_dimension_strip (A : Set ℕ) (x : PlanePoint)
    {σ D γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hdim : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D) :
    ∃ d' c₀ : ℝ, σ < d' ∧ d' < D ∧ 0 ≤ c₀ ∧
      (∀ u : ℕ, finiteFibrePointCost A x u ≤ (D + γ) * u + c₀) ∧
      (∀ u : ℕ, d' * u - c₀ ≤ finiteFibrePointCost A x u) := by
  set K : ℕ → ℝ := fun n => finiteFibrePointCost A x n with hKdef
  have hK0 : ∀ n, 0 ≤ K n := fun n => Nat.cast_nonneg _
  have hKmono : Monotone K := fun a b h => by
    simp only [hKdef, finiteFibrePointCost]
    exact_mod_cast euclideanPrecisionComplexityNat_scale_monotone 2 A x a b h
  -- dimensions
  have hdimle : (staticPointDimensions (euclideanPresentation 2) A x).1 ≤
      (staticPointDimensions (euclideanPresentation 2) A x).2 := Filter.liminf_le_limsup
  obtain ⟨q, hq1, hq2⟩ := exists_between hdim
  have hqtop : q ≠ ⊤ :=
    ne_top_of_lt ((lt_of_lt_of_le hq2 hdimle).trans_le (hDim.trans ENNReal.ofReal_lt_top.le))
  set d' := q.toReal with hd'def
  have hqd : ENNReal.ofReal d' = q := ENNReal.ofReal_toReal hqtop
  have hσd : σ < d' := by
    rw [← hqd] at hq1
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hq1).1
  have hLower : ENNReal.ofReal d' < (staticPointDimensions (euclideanPresentation 2) A x).1 := by
    rw [hqd]; exact hq2
  have hd'D : d' < D := by
    have h := lt_of_lt_of_le (lt_of_lt_of_le hLower hdimle) hDim
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp h).1
  have hD'pos : 0 < D + γ := by linarith only [hσ, hσd, hd'D, hγ]
  have hUpper : (staticPointDimensions (euclideanPresentation 2) A x).2 <
      ENNReal.ofReal (D + γ) :=
    lt_of_le_of_lt hDim ((ENNReal.ofReal_lt_ofReal_iff hD'pos).mpr (by linarith))
  obtain ⟨L₀, hL₀⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) A x
    hLower
  obtain ⟨U₀, hU₀⟩ := Filter.eventually_atTop.mp
    (precisionDyadic_eventually_le_of_upperDimension_lt (euclideanPresentation 2) A x hUpper)
  set a₀ := max L₀ U₀ with ha₀
  set c₀ := (D + γ) * (a₀ : ℝ) with hc₀def
  have hc₀ : 0 ≤ c₀ := mul_nonneg hD'pos.le (Nat.cast_nonneg _)
  have hup : ∀ u : ℕ, K u ≤ (D + γ) * u + c₀ := by
    intro u
    rcases le_or_gt a₀ u with hu | hu
    · have hupper := hU₀ u ((le_max_right _ _).trans hu)
      change K u ≤ _ at hupper
      linarith only [hupper, hc₀]
    · have h1 := hKmono hu.le
      have h2 := hU₀ a₀ (le_max_right _ _)
      change K a₀ ≤ _ at h2
      have hnon : 0 ≤ (D + γ) * (u : ℝ) := by positivity
      linarith only [h1, h2, hnon, hc₀def]
  have hlo : ∀ u : ℕ, d' * u - c₀ ≤ K u := by
    intro u
    rcases le_or_gt a₀ u with hu | hu
    · have := hL₀ u ((le_max_left _ _).trans hu)
      change _ ≤ K u at this
      linarith only [this, hc₀]
    · have hua : (u : ℝ) ≤ a₀ := by exact_mod_cast hu.le
      have h1 : d' * (u : ℝ) ≤ (D + γ) * (a₀ : ℝ) :=
        mul_le_mul (by linarith) hua (Nat.cast_nonneg _) hD'pos.le
      linarith only [h1, hK0 u, hc₀def]
  exact ⟨d', c₀, hσd, hd'D, hc₀, hup, hlo⟩


/-- The shifted and scaled integer complexity profile meets the growth and
capped affine-strip hypotheses of the real partition in Theorem 11. -/
private theorem theorem11_scaled_profile (A : Set ℕ) (x : PlanePoint)
    {σ D γ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hγ : 0 < γ)
    (hdim : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D) :
    ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∃ s₀ : ℕ, ∃ Q : RealProfile,
      σ ≤ min D (1 + σ) ∧
      (∀ n, σ * Q.value n = finiteFibrePointCost A x (n + 1)) ∧
      0 ≤ Q.value 0 ∧
      (∀ y ≥ (s₀ : ℝ), rinterpolate Q.value 0 < rinterpolate Q.value y - y) ∧
      (∀ y : ℝ, 0 ≤ y → -c₁ ≤ σ * (rinterpolate Q.value y - y)) ∧
      (∀ y : ℝ, 0 ≤ y →
        min (σ * (rinterpolate Q.value y - y)) y ≤
          (min D (1 + σ) - σ + γ) * y + c₁) := by
  obtain ⟨d', c₀, hσd, hd'D, hc₀, hup, hlo⟩ :=
    theorem11_dimension_strip A x hσ hγ hdim hDim
  set α := min D (1 + σ) with hαdef
  have hσα : σ ≤ α := le_min (by linarith only [hσd, hd'D]) (by linarith)
  have hD'pos : 0 < D + γ := by linarith only [hσ, hσd, hd'D, hγ]
  set K : ℕ → ℝ := fun n => finiteFibrePointCost A x n with hKdef
  have hK0 : ∀ n, 0 ≤ K n := fun n => Nat.cast_nonneg _
  have hKmono : Monotone K := fun a b h => by
    simp only [hKdef, finiteFibrePointCost]
    exact_mod_cast euclideanPrecisionComplexityNat_scale_monotone 2 A x a b h
  -- the profile `K_{n+1}/σ`
  have hMono : Monotone (fun n : ℕ => K (n + 1) / σ) := by
    intro a b hab
    exact div_le_div_of_nonneg_right (hKmono (Nat.add_le_add_right hab 1)) hσ.le
  have hStep : ∀ n : ℕ, K (n + 1 + 1) / σ = K (n + 1) / σ ∨
      K (n + 1) / σ + 1 ≤ K (n + 1 + 1) / σ := by
    intro n
    have hle := euclideanPrecisionComplexityNat_scale_monotone 2 A x (n + 1) (n + 1 + 1)
      (Nat.le_succ _)
    rcases eq_or_lt_of_le hle with h | h
    · have heq : K (n + 1) = K (n + 1 + 1) := by
        simp only [hKdef, finiteFibrePointCost, h]
      exact Or.inl (congrArg (fun z : ℝ => z / σ) heq.symm)
    · right
      have hnat := Nat.succ_le_of_lt h
      have h' : K (n + 1) + 1 ≤ K (n + 1 + 1) := by
        simp only [hKdef, finiteFibrePointCost]
        simp only [Nat.succ_eq_add_one] at hnat
        exact_mod_cast hnat
      rw [show K (n + 1) / σ + 1 = (K (n + 1) + σ) / σ by field_simp]
      exact div_le_div_of_nonneg_right (by linarith only [h', hσ1]) hσ.le
  obtain ⟨Q, hQval⟩ : ∃ Q : RealProfile, ∀ n, Q.value n = K (n + 1) / σ :=
    ⟨⟨fun n => K (n + 1) / σ, hMono, hStep⟩, fun _ => rfl⟩
  have hQ : ∀ n, σ * Q.value n = finiteFibrePointCost A x (n + 1) := by
    intro n
    rw [hQval]
    show σ * (K (n + 1) / σ) = K (n + 1)
    field_simp
  have hQlo : ∀ n : ℕ, (d' / σ) * n + (d' - c₀) / σ ≤ Q.value n := by
    intro n
    rw [hQval]
    rw [show (d' / σ) * n + (d' - c₀) / σ = (d' * ((n + 1 : ℕ) : ℝ) - c₀) / σ by
      push_cast; field_simp; ring]
    exact div_le_div_of_nonneg_right (hlo _) hσ.le
  have hQup : ∀ n : ℕ, Q.value n ≤ ((D + γ) / σ) * n + (D + γ + c₀) / σ := by
    intro n
    rw [hQval]
    rw [show ((D + γ) / σ) * n + (D + γ + c₀) / σ = ((D + γ) * ((n + 1 : ℕ) : ℝ) + c₀) / σ by
      push_cast; field_simp; ring]
    exact div_le_div_of_nonneg_right (hup _) hσ.le
  set s₀ := ⌈(K 1 + c₀ + 1) / (d' - σ)⌉₊ with hs₀def
  have hs₀ : K 1 + c₀ + 1 ≤ (d' - σ) * s₀ := by
    have := Nat.le_ceil ((K 1 + c₀ + 1) / (d' - σ))
    rw [div_le_iff₀ (sub_pos.mpr hσd)] at this
    linarith only [this]
  set c₁ := D + γ + c₀ with hc₁def
  have hc₁ : 0 ≤ c₁ := add_nonneg hD'pos.le hc₀
  have hP0 : 0 ≤ Q.value 0 := by
    rw [hQval]
    exact div_nonneg (hK0 _) hσ.le
  have hGrowth : ∀ y ≥ (s₀ : ℝ), rinterpolate Q.value 0 < rinterpolate Q.value y - y := by
    intro y hy
    have hy0 : 0 ≤ y := le_trans (Nat.cast_nonneg _) hy
    have h1 := rinterpolate_affine_le hQlo hy0
    rw [rinterpolate_zero, hQval]
    show K 1 / σ < _
    rw [div_lt_iff₀ hσ]
    have h3 := mul_le_mul_of_nonneg_left h1 hσ.le
    have e1 : σ * ((d' / σ) * y + (d' - c₀) / σ) = d' * y + (d' - c₀) := by field_simp
    have h4 := mul_le_mul_of_nonneg_left hy (show 0 ≤ d' - σ by linarith only [hσd])
    rw [e1] at h3
    nlinarith only [h3, h4, hs₀, hσd, hσ]
  have hloR : ∀ y : ℝ, 0 ≤ y → -c₁ ≤ σ * (rinterpolate Q.value y - y) := by
    intro y hy0
    have h1 := rinterpolate_affine_le hQlo hy0
    have h3 := mul_le_mul_of_nonneg_left h1 hσ.le
    have e1 : σ * ((d' / σ) * y + (d' - c₀) / σ) = d' * y + (d' - c₀) := by field_simp
    have h4 := mul_le_mul_of_nonneg_left hy0 (show 0 ≤ d' - σ by linarith only [hσd])
    rw [e1] at h3
    rw [hc₁def]
    nlinarith only [h3, h4, hσd, hσ, hD'pos]
  have hcap : ∀ y : ℝ, 0 ≤ y →
      min (σ * (rinterpolate Q.value y - y)) y ≤ (α - σ + γ) * y + c₁ := by
    intro y hy0
    rcases le_total D (1 + σ) with hD1 | hD1
    · have hαD : α = D := min_eq_left hD1
      have h1 := rinterpolate_le_affine hQup hy0
      have h3 := mul_le_mul_of_nonneg_left h1 hσ.le
      have e1 : σ * (((D + γ) / σ) * y + (D + γ + c₀) / σ) = (D + γ) * y + (D + γ + c₀) := by
        field_simp
      rw [e1] at h3
      rw [hαD, hc₁def]
      exact (min_le_left _ _).trans (by nlinarith only [h3])
    · have hαD : α = 1 + σ := min_eq_right hD1
      rw [hαD]
      exact (min_le_right _ _).trans (by nlinarith only [mul_nonneg hγ.le hy0, hc₁])
  exact ⟨c₁, hc₁, s₀, Q, hσα, hQ, hP0, hGrowth, hloR, hcap⟩


/-- Each noncollapsed floor-rounded admissible piece pays its sigma cost
plus a uniform logarithmic allowance. The direction premise is transferred
from the pin oracle to mixed finite-precision information. -/
private theorem theorem11_rounded_piece_cost (A : Set ℕ) (x : PlanePoint)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (Cdir : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r t : ℕ) (e : PlanePoint) (F : ℕ → ℝ) (a b : ℝ),
      1 ≤ r → t ≤ r → ‖e‖ = 1 →
      (∀ n, σ * F n = finiteFibrePointCost A x (n + 1)) → Monotone F →
      (∀ u : ℕ, u ≤ t → σ * (u : ℝ) - (Cdir : ℝ) * Real.logb 2 ((u : ℝ) + 2) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) e (dyadicRadius u) : ℝ)) →
      0 ≤ a → a < b → Admissible (rinterpolate F) (t : ℝ) a b →
      b ≤ ((r - 1 : ℕ) : ℝ) → ⌊a⌋₊ < ⌊b⌋₊ →
      (fibreConditionalComplexityNat A x e (⌊b⌋₊ + 1) (⌊a⌋₊ + 1) : ℝ) ≤
        sigmaCost σ (rinterpolate F) t a b + B * Real.logb 2 ((r : ℝ) + 2) := by
  obtain ⟨Cg, hCg, hGrow⟩ := stullPrecisionGrowth_le A x
  obtain ⟨C', c', hC', hc', hOr⟩ :=
    euclideanPointOracle_le_conditionalPrecision 2 2 (by norm_num) (by norm_num) A x
  obtain ⟨Z, hZ, hPiece⟩ := theorem11_piece A x hσ hσ1
  set w := 2 + 2 / σ with hwdef
  have hw : 0 ≤ w := by positivity
  have hCdirR : (0 : ℝ) ≤ Cdir := Nat.cast_nonneg _
  set δ₁ := 2 + 2 * Cg + σ + Cdir + C' + c' with hδ₁
  set E₁ := 3 + 2 * Cg + w * δ₁ + 2 * Z with hE₁
  have hδ₁0 : 0 ≤ δ₁ := by positivity
  have hE₁0 : 0 ≤ E₁ := by positivity
  refine ⟨E₁, hE₁0, ?_⟩
  intro r t e F a b hr1 htr he hQ hFm hRand ha hab hP hbR hlt
  set L := Real.logb 2 ((r : ℝ) + 2) with hLdef
  have hL1 : 1 ≤ L := finiteConditionedLog_one_le r
  have hlogle : ∀ k : ℕ, k ≤ r → Real.logb 2 ((k : ℝ) + 2) ≤ L := by
    intro k hk
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    have : (k : ℝ) ≤ r := by exact_mod_cast hk
    linarith
  set κ := 2 + Cg * L + Cg with hκdef
  set δ := κ + σ + (Cdir + C') * L + c' with hδdef
  set E := κ + 1 + w * δ + Z * (L + 1) with hEdef
  have hκ0 : 0 ≤ κ := by positivity
  have hRfl : ⌊((r - 1 : ℕ) : ℝ)⌋₊ = r - 1 := Nat.floor_natCast _
  have hjR : ⌊b⌋₊ ≤ r - 1 := by rw [← hRfl]; exact Nat.floor_mono hbR
  have hjr : ⌊b⌋₊ + 1 ≤ r := by omega
  have hwid : ⌊b⌋₊ ≤ ⌊a⌋₊ + t := floor_width ha hP.1
  have hstep : σ * (F (⌊a⌋₊ + 1) - F ⌊a⌋₊) ≤ κ := by
    rw [mul_sub, hQ, hQ]
    have hg := hGrow (⌊a⌋₊ + 1) (⌊a⌋₊ + 1 + 1) (Nat.le_succ _)
    have hlg := hlogle (⌊a⌋₊ + 1 + 1) (by omega)
    have := mul_le_mul_of_nonneg_left hlg hCg
    push_cast at hg this ⊢
    change finiteFibrePointCost A x (⌊a⌋₊ + 1 + 1) -
      finiteFibrePointCost A x (⌊a⌋₊ + 1) ≤ _ at hg
    rw [hκdef]
    nlinarith only [hg, this]
  have hδ : κ + σ ≤ δ := by
    have : 0 ≤ (Cdir + C') * L := by positivity
    rw [hδdef]; linarith
  have hdir : ∀ u : ℕ, u ≤ ⌊b⌋₊ - ⌊a⌋₊ →
      σ * (u : ℝ) - δ ≤ finiteFibreConditionCost A e x u (⌊b⌋₊ + 1) := by
    intro u hu
    have hut : u ≤ t := by omega
    have h1 := hRand u hut
    have h2 := hOr e u (⌊b⌋₊ + 1) (by omega)
    simp only [euclideanPointOracle] at h2
    have hl1 := mul_le_mul_of_nonneg_left (hlogle u (by omega)) hCdirR
    have hl2 := mul_le_mul_of_nonneg_left (hlogle (⌊b⌋₊ + 1) hjr) hC'
    have hc : finiteFibreConditionCost A e x u (⌊b⌋₊ + 1) =
        (conditionalPrecisionComplexityNat 2 2 (by norm_num) (by norm_num) A e x u
          (⌊b⌋₊ + 1) : ℝ) := rfl
    push_cast at h2 hl2
    rw [hc, hδdef]
    nlinarith only [h1, h2, hl1, hl2, hκ0, hσ]
  have hpc := hPiece e F t a b κ δ he hQ hFm ha hab hP hlt hstep hδ hdir
  have hal : finiteFibreAllowance (⌊b⌋₊ + 1) ≤ L + 1 := by
    have := hlogle (⌊b⌋₊ + 1) hjr
    show Real.logb 2 (((⌊b⌋₊ + 1 : ℕ) : ℝ) + 2) + 1 ≤ L + 1
    linarith
  have := mul_le_mul_of_nonneg_left hal hZ
  have hpiece : (fibreConditionalComplexityNat A x e (⌊b⌋₊ + 1) (⌊a⌋₊ + 1) : ℝ) ≤
      sigmaCost σ (rinterpolate F) t a b + E := by
    rw [hEdef, hwdef]
    linarith only [hpc, this]
  have hκL : κ ≤ (2 + 2 * Cg) * L := by
    rw [hκdef]
    nlinarith only [hL1, mul_nonneg hCg (sub_nonneg.mpr hL1)]
  have hδL : δ ≤ δ₁ * L := by
    rw [hδdef, hδ₁]
    have : 0 ≤ (σ + c') * (L - 1) := mul_nonneg (by positivity) (by linarith)
    nlinarith only [hκL, this]
  have hEL : E ≤ E₁ * L := by
    have h1 := mul_le_mul_of_nonneg_left hδL hw
    have h2 : Z ≤ Z * L := le_mul_of_one_le_right hZ hL1
    have e1 : E₁ * L = (2 + 2 * Cg) * L + L + w * (δ₁ * L) + Z * L + Z * L := by
      rw [hE₁]; ring
    have e2 : E = κ + 1 + w * δ + Z * L + Z := by rw [hEdef]; ring
    rw [e1, e2]
    linarith only [hκL, h1, h2, hL1]
  exact hpiece.trans (add_le_add (le_refl (sigmaCost σ (rinterpolate F) t a b)) hEL)


/-- Symmetry of information over the noncollapsed floor-rounded chain.
The logarithmic charge is uniform in the direction and grows at most
linearly with the number of original pieces. -/
private theorem theorem11_partition_information (A : Set ℕ) (x : PlanePoint)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (Cdir : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r t n : ℕ) (e : PlanePoint) (Q : RealProfile),
      1 ≤ r → t ≤ r → ‖e‖ = 1 →
      (∀ j, σ * Q.value j = finiteFibrePointCost A x (j + 1)) →
      (∀ u : ℕ, u ≤ t → σ * (u : ℝ) - (Cdir : ℝ) * Real.logb 2 ((u : ℝ) + 2) ≤
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) e (dyadicRadius u) : ℝ)) →
      ∀ p : Chain (Admissible (rinterpolate Q.value) (t : ℝ)) 0 ((r - 1 : ℕ) : ℝ) n,
        stullProjectionConditionalInformation A x e r ≤
          finiteFibrePointCost A x 1 + p.sum (sigmaCost σ (rinterpolate Q.value) t) +
            ((n : ℝ) + 1) * B * Real.logb 2 ((r : ℝ) + 2) := by
  obtain ⟨Bp, hBp, hPiece⟩ := theorem11_rounded_piece_cost A x hσ hσ1 Cdir
  obtain ⟨Cp, hCp, hPart⟩ := finiteFibre_partition_sum A
  refine ⟨Bp + 2 * Cp, by positivity, ?_⟩
  intro r t n e Q hr1 htr he hQ hRand p
  set L := Real.logb 2 ((r : ℝ) + 2) with hLdef
  have hL1 : 1 ≤ L := finiteConditionedLog_one_le r
  have hL0 : 0 ≤ L := by linarith only [hL1]
  have hE0 : 0 ≤ Bp * L := mul_nonneg hBp hL0
  have hRfl : ⌊((r - 1 : ℕ) : ℝ)⌋₊ = r - 1 := Nat.floor_natCast _
  obtain ⟨m, hm, qc, hqc⟩ := Chain.roundFloor_weighted p.bounded le_rfl
    (fun a b => sigmaCost σ (rinterpolate Q.value) t a b + Bp * L)
    (fun i j => (fibreConditionalComplexityNat A x e (j + 1) (i + 1) : ℝ))
    (fun a b _ hab _ => add_nonneg (sigmaCost_nonneg hσ.le hab) hE0)
    (by
      intro a b ha hab hPb hlt
      exact hPiece r t e Q.value a b hr1 htr he hQ Q.mono hRand ha hab hPb.1 hPb.2 hlt)
  rw [Chain.sum_add_const, Chain.sum_bounded] at hqc
  have hpart := hPart x e r 1 m (fun i => qc.toFun i + 1) hr1
    (by simp only [NatChain.toFun_zero, Nat.floor_zero])
    (by simp only [NatChain.toFun_of_le qc m le_rfl, hRfl]; omega)
    (by
      intro i hi
      have h1 := (NatChain.toFun_pair qc i hi).1
      have h2 := (NatChain.le_toFun qc (i + 1)).2.trans hRfl.le
      constructor <;> omega)
  have hsum : ∑ i ∈ Finset.range m,
      (fibreConditionalComplexityNat A x e (qc.toFun (i + 1) + 1) (qc.toFun i + 1) : ℝ) =
      qc.sum (fun i j => (fibreConditionalComplexityNat A x e (j + 1) (i + 1) : ℝ)) :=
    NatChain.sum_toFun qc (fun i j => (fibreConditionalComplexityNat A x e (j + 1) (i + 1) : ℝ))
  rw [hsum] at hpart
  have hal : finiteFibreAllowance r = L + 1 := rfl
  rw [hal] at hpart
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnE : (n : ℝ) * (Bp * L) ≤ ((n : ℝ) + 1) * (Bp * L) := by
    exact mul_le_mul_of_nonneg_right (by linarith) hE0
  have hCpm : Cp * ((m : ℝ) + 1) * (L + 1) ≤ Cp * ((n : ℝ) + 1) * (2 * L) := by
    have h1 : Cp * ((m : ℝ) + 1) ≤ Cp * ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hmn]) hCp
    have h2 : L + 1 ≤ 2 * L := by linarith only [hL1]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hsumBound : ((n : ℝ) + 1) * (Bp * L) + Cp * ((n : ℝ) + 1) * (2 * L) =
      ((n : ℝ) + 1) * (Bp + 2 * Cp) * L := by ring
  change _ ≤ finiteFibrePointCost A x 1 + p.sum (sigmaCost σ (rinterpolate Q.value) t) +
    ((n : ℝ) + 1) * (Bp + 2 * Cp) * L
  linarith only [hpart, hqc, hnE, hCpm, hsumBound]

/-- **Fiedler–Stull (2408.00889v2), Theorem 11**, with the printed bounded-ratio
condition `t ≥ r/C` represented by `r ≤ M t`. For real `0 < σ ≤ 1`
with `σ < dim^A(x)`, `Dim^A(x) ≤ D`, put `α = min{D, 1 + σ}`.
For a unit direction `e`, assume `K^{A,x}_u(e) ≥ σ u - Cdir log₂(u + 2)`
for `u ≤ t` and `t ≥ σ(σ + 1 - α) r/(α + σ + σ² - σα)`
(denominator cleared), as well as `t < r` and `r ≤ M t`. Then

  `K^A_r(x | p_e x, e) ≤ K^A_r(x) - σ r + σ(α - σ)/α · (r - t) + ε r`

for all sufficiently large `r`. The two fixed natural constants `M` and
`Cdir` control the precision ratio and direction allowance separately,
rather than using the paper's common constant `C`. The threshold is chosen
before `r`, `t` and `e` once the point, oracle, dimensions, constants
and positive error are fixed. This extends the printed domain from
rational `0 < σ < dim^A(x) ≤ 1` to real `0 < σ ≤ 1` and
`σ < dim^A(x)`. -/
theorem fiedlerStull2408_theorem11 (A : Set ℕ) (x : PlanePoint) {σ D : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hdim : ENNReal.ofReal σ < (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hDim : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D)
    (M Cdir : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (r t : ℕ) (e : PlanePoint),
      N ≤ r → t < r → r ≤ M * t →
      σ * (1 + σ - min D (1 + σ)) * r ≤
        (min D (1 + σ) + σ + σ ^ 2 - σ * min D (1 + σ)) * t →
      ‖e‖ = 1 →
      (∀ u : ℕ, u ≤ t → σ * (u : ℝ) - (Cdir : ℝ) * Real.logb 2 ((u : ℝ) + 2) ≤
          (precisionComplexityNat (euclideanPresentation 2)
            (oracleJoin A (pointOracle x)) e (dyadicRadius u) : ℝ)) →
      stullProjectionConditionalInformation A x e r ≤
        finiteFibrePointCost A x r - σ * r +
          σ * (min D (1 + σ) - σ) / min D (1 + σ) * ((r : ℝ) - t) + ε * r := by
  set α := min D (1 + σ) with hαdef
  set γ := ε / 4 with hγdef
  have hγ : 0 < γ := by rw [hγdef]; linarith only [hε]
  obtain ⟨c₁, hc₁, s₀, Q, hσα, hQ, hP0, hGrowth, hloR, hcap⟩ :=
    theorem11_scaled_profile A x hσ hσ1 hγ hdim hDim
  have hα : 0 < α := lt_of_lt_of_le hσ hσα
  have hα1 : α ≤ 1 + σ := min_le_right _ _
  obtain ⟨B, hB, hInfo⟩ := theorem11_partition_information A x hσ hσ1 Cdir
  set K : ℕ → ℝ := fun n => finiteFibrePointCost A x n with hKdef
  have hK0 : 0 ≤ K 1 := Nat.cast_nonneg _
  set C := max M 2 with hCdef
  have hC : 2 ≤ C := le_max_right _ _
  set n₀ := 8 * C + 4 with hn₀
  set X := K 1 + σ + 2 * c₁ + σ * s₀ + ((n₀ : ℝ) + 1) * B with hXdef
  have hX0 : 0 ≤ X := by rw [hXdef]; positivity
  obtain ⟨NLog, hLog⟩ := eventually_logarithmic_precision_bound X (ε / 2) (by linarith only [hε])
  refine ⟨max NLog (max (C * s₀) 1), ?_⟩
  intro r t e hr htr hrM hlamr he hRand
  have hNLog : NLog ≤ r := (le_max_left _ _).trans hr
  have hCs : C * s₀ ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hr1 : 1 ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  have hrC : r ≤ C * t := hrM.trans (Nat.mul_le_mul_right t (le_max_left _ _))
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h, mul_zero] at hrC; omega
    · exact h
  have hs₀t : s₀ ≤ t := Nat.le_of_mul_le_mul_left (hCs.trans hrC) (by omega)
  have hrR : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set L := Real.logb 2 ((r : ℝ) + 2) with hLdef
  have hL1 : 1 ≤ L := finiteConditionedLog_one_le r
  set R : ℝ := ((r - 1 : ℕ) : ℝ) with hRdef
  have hRr : R = r - 1 := by rw [hRdef, Nat.cast_sub hr1]; simp
  change σ * (1 + σ - α) * r ≤ (α + σ + σ ^ 2 - σ * α) * t at hlamr
  have hlamR : σ * (1 + σ - α) * R ≤ (α + σ + σ ^ 2 - σ * α) * t := by
    have hco : 0 ≤ σ * (1 + σ - α) := mul_nonneg hσ.le (by linarith)
    have := mul_le_mul_of_nonneg_left (show R ≤ r by rw [hRr]; linarith) hco
    linarith only [this, hlamr]
  have htR : (t : ℝ) ≤ R := by rw [hRdef]; exact_mod_cast (show t ≤ r - 1 by omega)
  have hlenR : R ≤ (C : ℝ) * t := by
    have : (r : ℝ) ≤ C * t := by exact_mod_cast hrC
    rw [hRr]; linarith
  obtain ⟨n, hn, p, hp⟩ := theorem11_sigma_partition Q (σ := σ) (α := α) (γ := γ) (t := t)
    (r := R) (s := s₀) (c₁ := c₁) C hC (by exact_mod_cast ht1) (by exact_mod_cast hs₀t)
    (Nat.cast_nonneg _) htR hlenR hσ hσ1 hσα hγ.le hc₁ hlamR hP0 hGrowth
    (fun y hy _ => hloR y hy) (fun y hy _ => hcap y hy)
  have hinfo := hInfo r t n e Q hr1 htr.le he hQ hRand p
  change stullProjectionConditionalInformation A x e r ≤
    K 1 + p.sum (sigmaCost σ (rinterpolate Q.value) t) + ((n : ℝ) + 1) * B * L at hinfo
  have hend : σ * (rinterpolate Q.value R - R) = K r - σ * r + σ := by
    rw [hRdef, rinterpolate_natCast, mul_sub, hQ, ← hRdef, hRr]
    have : r - 1 + 1 = r := by omega
    rw [this]; ring
  rw [hend] at hp
  have hΛ : 0 ≤ σ * (α - σ) / α := div_nonneg (mul_nonneg hσ.le (sub_nonneg.mpr hσα)) hα.le
  have hRt : σ * (α - σ) / α * (R - t) ≤ σ * (α - σ) / α * ((r : ℝ) - t) :=
    mul_le_mul_of_nonneg_left (by rw [hRr]; linarith) hΛ
  have hγR : γ * R ≤ ε / 4 * r := by
    rw [hRr, hγdef]
    nlinarith only [hε]
  have hnn : (n : ℝ) ≤ n₀ := by exact_mod_cast hn
  have hL0 : 0 ≤ L := by linarith only [hL1]
  have hcount : ((n : ℝ) + 1) * B * L ≤ ((n₀ : ℝ) + 1) * B * L :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hnn]) hB) hL0
  have hconst : K 1 + σ + 2 * c₁ + σ * s₀ ≤ (K 1 + σ + 2 * c₁ + σ * s₀) * L := by
    have hbase : 0 ≤ K 1 + σ + 2 * c₁ + σ * s₀ := by positivity
    exact le_mul_of_one_le_right hbase hL1
  have hXL : X * L ≤ ε / 2 * r := by
    have h := hLog r hNLog
    rw [← hLdef] at h
    linarith only [h, hX0]
  have hXexp : X * L = (K 1 + σ + 2 * c₁ + σ * s₀) * L +
      ((n₀ : ℝ) + 1) * B * L := by rw [hXdef]; ring
  have hbudget : K 1 + σ + 2 * c₁ + σ * s₀ + ((n : ℝ) + 1) * B * L ≤
      ε / 2 * r := by
    linarith only [hconst, hcount, hXL, hXexp]
  change _ ≤ K r - σ * r + σ * (α - σ) / α * ((r : ℝ) - t) + ε * r
  have hεr : 0 ≤ ε * r := mul_nonneg hε.le hrR
  linarith only [hinfo, hp, hRt, hγR, hbudget, hεr]

end Kolmogorov.PointToSet
