/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.LineIncidenceNormalize
import EffectiveDimension.Projections.RadialDimensionMin
import EffectiveDimension.Distance.FiedlerStullMixedChain
import EffectiveDimension.Projections.OptimalHausdorffClosure
import EffectiveDimension.Line.ConditionalDimension

/-!
# Theorem 3.7 of Csörnyei–Stull in precision complexity

Pointwise form of Theorem 3.7, phrased with precision complexities
`K_n(ℓ)` and `K_{m,n}(ℓ | y)`, exactly as the window elimination
(`radial_window_elimination`, hypothesis `hT37`) consumes it. The line `ℓ`
through the point `y` has slope `|ℓ₀| ≤ 1`, and `y` has
effective dimension at least `b`; the constants may depend on `(y, ℓ)`.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

theorem renWangExponent_le_min_one (s b : ℝ) :
    renWangExponent s b ≤ renWangExponent (min s 1) b := by
  unfold renWangExponent
  have h1 := min_le_left b (min ((s + b) / 2) 1)
  have h2 := min_le_right b (min ((s + b) / 2) 1)
  have h3 := min_le_left ((s + b) / 2) 1
  have h4 := min_le_right ((s + b) / 2) 1
  refine le_min h1 (le_min ?_ (by linarith))
  rcases le_total s 1 with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

/-- **Theorem 3.7, pointwise precision form.** -/
theorem lineIncidence_precision_T37 (A : Set ℕ) (hRW : RenWangIncidenceEstimate)
    (y ℓ : PlanePoint) (hl0 : |ℓ 0| ≤ 1) (hinc : y 1 = ℓ 0 * y 0 + ℓ 1)
    {b : ℝ} (hb : 0 < b) (hb₂ : b ≤ 2)
    (hdim : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (b - δ) * (m:ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius m) : ℝ)) :
    ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε →
      ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
        ((∃ N : ℕ, ∀ n m : ℕ, N ≤ n → θ * n ≤ m → m ≤ n →
            s * m ≤ (conditionalPrecisionComplexityNat 2 2 two_pos two_pos A ℓ y m n : ℝ)) →
          ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
            (conditionalPrecisionComplexityNat 2 2 two_pos two_pos A ℓ y n n : ℝ) +
                (phi b s - ε) * n ≤
              (precisionComplexityNat (euclideanPresentation 2) A ℓ (dyadicRadius n) : ℝ)) := by
  intro s hs ε hε
  -- bounding box
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (max |y 0| (max |y 1| |ℓ 1|)) one_lt_two
  have hy0' : |y 0| < 2^j := lt_of_le_of_lt (le_max_left _ _) hj
  have hy1 : |y 1| < 2^j := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hj
  have hl1 : |ℓ 1| < 2^j := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hj
  -- exponents
  set s₁ := min s 1 with hs₁
  have hs₁0 : 0 < s₁ := lt_min hs one_pos
  have hs₁1 : s₁ ≤ 1 := min_le_right _ _
  have hs₁s : s₁ ≤ s := min_le_left _ _
  set μ := min (s₁/2) (ε/4) with hμ
  have hμ0 : 0 < μ := lt_min (by linarith) (by linarith)
  have hμ1 : μ ≤ s₁/2 := min_le_left _ _
  have hμ2 : μ ≤ ε/4 := min_le_right _ _
  set δ := min (b/4) (ε/16) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ b/4 := min_le_left _ _
  have hδ2 : δ ≤ ε/16 := min_le_right _ _
  have hRWp : renWangExponent s₁ b - ε/4 ≤ renWangExponent (s₁ - μ) (b - 2*δ) :=
    renWangExponent_perturb (by linarith) (by linarith) hε
  have hphi : phi b s ≤ renWangExponent s₁ b := renWangExponent_le_min_one s b
  obtain ⟨θ, hθ, hθ₁, c, hc, N₀, hg⟩ := lineIncidence_grid_gain_bounded A hRW
    (s₁ - μ) (b - 2*δ) (ε/2) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) j
  refine ⟨θ, hθ, hθ₁, ?_⟩
  rintro ⟨N₁, hwin⟩
  obtain ⟨N₂, hN₂⟩ := hdim δ hδ0
  obtain ⟨cE, hE⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv A 2
  obtain ⟨CM, hCM0, hCM⟩ := conditionalGrid_mixed_equiv 2 2 two_pos two_pos A
  obtain ⟨R₁, hR₁⟩ := eventually_log_add_le 4 |cE| (δ*θ) (by norm_num) (by positivity)
  obtain ⟨R₂, hR₂⟩ := eventually_log_add_le CM CM (μ*θ) hCM0 (by positivity)
  obtain ⟨R₃, hR₃⟩ := eventually_log_add_le (c + CM + 4) (CM + |cE|) (ε/4)
    (by positivity) (by positivity)
  refine ⟨N₀ + N₁ + ⌈(N₂:ℝ)/θ⌉₊ + R₁ + R₂ + R₃, fun n hn => ?_⟩
  have hcE := le_abs_self cE
  have hcE0 := abs_nonneg cE
  have hL0 : 0 ≤ Real.logb 2 ((n:ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hLm : ∀ m : ℕ, m ≤ n → Real.logb 2 ((m:ℝ) + 2) ≤ Real.logb 2 ((n:ℝ) + 2) := by
    intro m hm
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (by exact_mod_cast (by omega : m + 2 ≤ n + 2))
  have hpg : ∀ (z : PlanePoint) (r : ℕ),
      planeGridCode z r = rationalEuclideanVectorCode 2 (realDyadicGrid z r) := fun _ _ => rfl
  have hN₂θ : (N₂:ℝ) ≤ θ * n := by
    have h1 := Nat.le_ceil ((N₂:ℝ)/θ)
    have h2 : ((⌈(N₂:ℝ)/θ⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega)
    have := (div_le_iff₀ hθ).mp (h1.trans h2)
    linarith
  have G := hg n (by omega) y ℓ hy0' hy1 hl0 hl1 hinc ?_ ?_
  · simp only [hpg] at G
    obtain ⟨-, e2⟩ := hE ℓ n
    obtain ⟨e3, -⟩ := hCM ℓ y n n
    simp only [max_self] at e3
    have hR := hR₃ n (by omega)
    have hmul : (phi b s - ε) * (n:ℝ) + (ε/4) * n ≤
        (renWangExponent (s₁ - μ) (b - 2*δ) - ε/2) * n := by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have e : (c + CM + 4) * Real.logb 2 ((n:ℝ) + 2) =
        c * Real.logb 2 ((n:ℝ) + 2) + CM * Real.logb 2 ((n:ℝ) + 2) +
          4 * Real.logb 2 ((n:ℝ) + 2) := by ring
    linarith
  · intro m hm1 hm2
    obtain ⟨e1, -⟩ := hE y m
    simp only [hpg]
    have hm : N₂ ≤ m := by exact_mod_cast hN₂θ.trans hm1
    have h := hN₂ m hm
    have := hLm m hm2
    have hθm : δ * (θ * n) ≤ δ * m := mul_le_mul_of_nonneg_left hm1 hδ0.le
    have hR := hR₁ n (by omega)
    have e : (b - 2*δ) * (m:ℝ) = (b - δ) * m - δ * m := by ring
    have e2 : δ * θ * (n:ℝ) = δ * (θ * n) := by ring
    linarith
  · intro m hm1 hm2
    obtain ⟨e2, -⟩ := hCM ℓ y m n
    simp only [Nat.max_eq_right hm2] at e2
    simp only [hpg]
    have h := hwin n m (by omega) hm1 hm2
    have hθm : μ * (θ * n) ≤ μ * m := mul_le_mul_of_nonneg_left hm1 hμ0.le
    have hR := hR₂ n (by omega)
    have hsm : s₁ * (m:ℝ) ≤ s * m := mul_le_mul_of_nonneg_right hs₁s (Nat.cast_nonneg _)
    have e : (s₁ - μ) * (m:ℝ) = s₁ * m - μ * m := by ring
    have e2' : μ * θ * (n:ℝ) = μ * (θ * n) := by ring
    linarith

/-- An oracle computing the base oracle and the pin `x` knows the line `ℓ` at
least as well as the finite conditions on `x`. Lutz–Stull (2020), Lemma 2.7. -/
theorem pointOracle_line_bound (A : Set ℕ) (x ℓ : PlanePoint) (J : Set ℕ)
    (hJ : charOracle (oracleJoin A (pointOracle x)) ≤ᵀ charOracle J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q r : ℕ, q ≤ r →
      (precisionComplexityNat (euclideanPresentation 2) J ℓ (dyadicRadius q) : ℝ) ≤
        (conditionalPrecisionComplexityNat 2 2 two_pos two_pos A ℓ x q r : ℝ) +
          C * Real.logb 2 ((r:ℝ) + 2) + C := by
  obtain ⟨cm, hcm⟩ := hausdorffRet_precision_bound (euclideanPresentation 2) hJ
  obtain ⟨C, c, hC, hc, h2⟩ :=
    conditionalPrecisionComplexityNat_pointOracle_two_scales 2 2 two_pos two_pos A x
  refine ⟨C + c + cm, by positivity, fun q r hqr => ?_⟩
  have e2 := hcm ℓ (dyadicRadius q) (by unfold dyadicRadius; positivity)
  have e2' : (precisionComplexityNat (euclideanPresentation 2) J ℓ (dyadicRadius q) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) (oracleJoin A (pointOracle x)) ℓ
        (dyadicRadius q) : ℝ) + cm := by exact_mod_cast e2
  have e3 := h2 ℓ q r hqr
  have hL : 0 ≤ Real.logb 2 ((r:ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have : C * Real.logb 2 ((r:ℝ) + 2) ≤ (C + c + cm) * Real.logb 2 ((r:ℝ) + 2) :=
    mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) cm]) hL
  linarith

/-- **Theorem 3.5, pointwise precision form.** At the pin `x`, with `ℓ` a line
through it of slope `|ℓ₀| ≤ 1`: if `ℓ` has dimension at least `u` relative to
an oracle `J` that knows `ℓ` at least as well as the finite conditions on the
pin (`pointOracle_line_bound`), then for every `s < u`,
`K_m(ℓ | x) + (Φ(a, s) - ε) m ≤ K_m(ℓ)` eventually. Here `Φ = phi` and `a`
lower-bounds the dimension of `x`. This is hypothesis `hT35` of
`radial_window_elimination`. The paper derives it from Theorem 3.7 through
`K_{m,n}(ℓ | x) ≥ K^{x}_m(ℓ) - O(log n)`. -/
theorem lineIncidence_precision_T35 (A : Set ℕ) (hRW : RenWangIncidenceEstimate)
    (x ℓ : PlanePoint) (hl0 : |ℓ 0| ≤ 1) (hinc : x 1 = ℓ 0 * x 0 + ℓ 1)
    {a : ℝ} (ha : 0 < a) (ha₂ : a ≤ 2)
    (hdim : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (a - δ) * (m:ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius m) : ℝ))
    (J : Set ℕ) (hJx : ∃ C : ℝ, 0 ≤ C ∧ ∀ q r : ℕ, q ≤ r →
      (precisionComplexityNat (euclideanPresentation 2) J ℓ (dyadicRadius q) : ℝ) ≤
        (conditionalPrecisionComplexityNat 2 2 two_pos two_pos A ℓ x q r : ℝ) +
          C * Real.logb 2 ((r:ℝ) + 2) + C)
    {u : ℝ} (hu : ∀ s : ℝ, s < u → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      s * (m:ℝ) ≤ (precisionComplexityNat (euclideanPresentation 2) J ℓ (dyadicRadius m) : ℝ)) :
    ∀ s : ℝ, 0 < s → s < u → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        (conditionalPrecisionComplexityNat 2 2 two_pos two_pos A ℓ x m m : ℝ) +
            (phi a s - ε) * m ≤
          (precisionComplexityNat (euclideanPresentation 2) A ℓ (dyadicRadius m) : ℝ) := by
  intro s hs hsu ε hε
  obtain ⟨θ, hθ, -, himp⟩ :=
    lineIncidence_precision_T37 A hRW x ℓ hl0 hinc ha ha₂ hdim s hs ε hε
  apply himp
  set s' := (s + u) / 2 with hs'
  have hss' : s < s' := by rw [hs']; linarith
  obtain ⟨N₁, hN₁⟩ := hu s' (by rw [hs']; linarith)
  obtain ⟨C, hC, h2⟩ := hJx
  obtain ⟨R, hR⟩ := eventually_log_add_le C C ((s' - s) * θ) hC
    (mul_pos (by linarith) hθ)
  refine ⟨⌈(N₁:ℝ)/θ⌉₊ + R, fun n m hn hm1 hm2 => ?_⟩
  have hN₁θ : (N₁:ℝ) ≤ θ * n := by
    have h1 := Nat.le_ceil ((N₁:ℝ)/θ)
    have h2 : ((⌈(N₁:ℝ)/θ⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega)
    have := (div_le_iff₀ hθ).mp (h1.trans h2)
    linarith
  have hm : N₁ ≤ m := by exact_mod_cast hN₁θ.trans hm1
  have e1 := hN₁ m hm
  have e3 := h2 m n hm2
  have e4 := hR n (by omega)
  have hθm : (s' - s) * (θ * n) ≤ (s' - s) * m :=
    mul_le_mul_of_nonneg_left hm1 (by linarith)
  have e : (s' - s) * θ * (n:ℝ) = (s' - s) * (θ * n) := by ring
  have e' : s' * (m:ℝ) = s * m + (s' - s) * m := by ring
  linarith

end Kolmogorov.PointToSet
