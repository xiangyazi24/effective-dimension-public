/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.LineIncidenceAffine

/-!
# Theorem 3.7 of Csörnyei–Stull for general bounded configurations

`lineIncidence_grid_gain` treats a point and a line in the unit square, with
slope in `[0,1)`. A point `y` with `|y₀| < 2^j`, `|y₁| < 2^j` on a line of
slope `a ∈ [-1,1]` is moved there by the coordinatewise affine map
`y ↦ (2^{-j} y₀, σ 2^{-(j+2)} y₁ + 1/2)`, where `σ` is the sign of the slope;
the line parameters move by `(a, b) ↦ (σ a/4, σ 2^{-(j+2)} b + 1/2)`. Both
maps and their inverses change grid codes at cost `O(log n)`
(`coordAffine_grid_transfer`), with a fixed precision shift `J = j+2`.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- The identity as a coordinatewise affine map. -/
theorem coordAffine_id (z : PlanePoint) :
    coordAffine (fun _ => 1) (fun _ => 0) z = z := by
  ext i; simp

/-- Point normalization. -/
def normPtα (σ τ : ℚ) (j : ℕ) : Fin 2 → ℚ := ![τ * ((2:ℚ)^j)⁻¹, σ * ((2:ℚ)^(j+2))⁻¹]
def normPtβ : Fin 2 → ℚ := ![0, 1/2]
/-- Line-parameter normalization. -/
def normLnα (σ τ : ℚ) (j : ℕ) : Fin 2 → ℚ := ![σ * τ / 4, σ * ((2:ℚ)^(j+2))⁻¹]
/-- Inverse of the point normalization. -/
def invPtα (σ τ : ℚ) (j : ℕ) : Fin 2 → ℚ := ![τ * (2:ℚ)^j, σ * (2:ℚ)^(j+2)]
def invβ (σ : ℚ) (j : ℕ) : Fin 2 → ℚ := ![0, -(σ * (2:ℚ)^(j+1))]
/-- Inverse of the line-parameter normalization. -/
def invLnα (σ τ : ℚ) (j : ℕ) : Fin 2 → ℚ := ![4 * (σ * τ), σ * (2:ℚ)^(j+2)]

theorem sigma_sq {σ : ℚ} (hσ : σ = 1 ∨ σ = -1) : (σ:ℝ) * σ = 1 := by
  rcases hσ with h | h <;> subst h <;> norm_num

theorem abs_sigma {σ : ℚ} (hσ : σ = 1 ∨ σ = -1) : |(σ:ℝ)| = 1 := by
  rcases hσ with h | h <;> subst h <;> norm_num

theorem invPt_normPt {σ τ : ℚ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (j : ℕ)
    (z : PlanePoint) :
    coordAffine (invPtα σ τ j) (invβ σ j) (coordAffine (normPtα σ τ j) normPtβ z) = z := by
  ext i
  fin_cases i <;> rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
    simp [coordAffine_apply, invPtα, invβ, normPtα, normPtβ] <;> (try field_simp) <;> (try ring)

theorem invLn_normLn {σ τ : ℚ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (j : ℕ)
    (z : PlanePoint) :
    coordAffine (invLnα σ τ j) (invβ σ j) (coordAffine (normLnα σ τ j) normPtβ z) = z := by
  ext i
  fin_cases i <;> rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
    simp [coordAffine_apply, invLnα, invβ, normLnα, normPtβ] <;> (try field_simp) <;> (try ring)

theorem abs_mul_le_of_le {α : ℚ} {M : ℕ} (h : |(α:ℝ)| ≤ M) (r : ℕ) :
    |(α:ℝ)| * (2:ℝ)^r ≤ M * (2:ℝ)^r :=
  mul_le_mul_of_nonneg_right h (by positivity)

theorem inv_two_pow_le_one (k : ℕ) : ((2:ℝ)^k)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

/-- The four grid-complexity transfers used to normalize a configuration
whose coordinates are bounded by `2^j`. -/
theorem normalization_transfer (A : Set ℕ) (j : ℕ) {σ τ : ℚ} (hσ : σ = 1 ∨ σ = -1)
    (hτ : τ = 1 ∨ τ = -1) :
    ∃ c : ℝ, ∀ (y ℓ : PlanePoint) (m n : ℕ) (u v : BitString),
      (oracleComplexity A (planeGridCode y m) : ℝ) ≤
          (oracleComplexity A (planeGridCode (coordAffine (normPtα σ τ j) normPtβ y) m) : ℝ) +
            4 * Real.logb 2 ((m:ℝ) + 2) + c ∧
      (oraclePrefixComplexityNat A u (planeGridCode y n) : ℝ) ≤
          (oraclePrefixComplexityNat A u
            (planeGridCode (coordAffine (normPtα σ τ j) normPtβ y) n) : ℝ) +
            4 * Real.logb 2 ((n:ℝ) + 2) + c ∧
      (oraclePrefixComplexityNat A (planeGridCode ℓ m) v : ℝ) ≤
          (oraclePrefixComplexityNat A
            (planeGridCode (coordAffine (normLnα σ τ j) normPtβ ℓ) m) v : ℝ) +
            4 * Real.logb 2 ((m:ℝ) + 2) + c ∧
      (oracleComplexity A (planeGridCode (coordAffine (normLnα σ τ j) normPtβ ℓ) n) : ℝ) ≤
          (oracleComplexity A (planeGridCode ℓ n) : ℝ) + 4 * Real.logb 2 ((n:ℝ) + 2) + c := by
  have hs := abs_sigma hσ
  have ht := abs_sigma hτ
  have hM : ((2^(j+2) : ℕ) : ℝ) = (2:ℝ)^(j+2) := by push_cast; ring
  have hjle : (2:ℝ)^j ≤ (2:ℝ)^(j+2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4le : (4:ℝ) ≤ (2:ℝ)^(j+2) := by
    calc (4:ℝ) = 2^2 := by norm_num
      _ ≤ 2^(j+2) := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨c₁, h₁⟩ := coordAffine_grid_transfer A (invPtα σ τ j) (invβ σ j) (2^(j+2))
  obtain ⟨c₂, h₂⟩ := coordAffine_grid_transfer A (normPtα σ τ j) normPtβ 1
  obtain ⟨c₃, h₃⟩ := coordAffine_grid_transfer A (invLnα σ τ j) (invβ σ j) (2^(j+2))
  obtain ⟨c₄, h₄⟩ := coordAffine_grid_transfer A (normLnα σ τ j) normPtβ 1
  have bInvPt : ∀ i, |((invPtα σ τ j i : ℚ) : ℝ)| ≤ ((2^(j+2) : ℕ) : ℝ) := by
    intro i; rw [hM]; fin_cases i
    · simp [invPtα, abs_mul, ht, hjle]
    · simp [invPtα, abs_mul, hs]
  have bInvLn : ∀ i, |((invLnα σ τ j i : ℚ) : ℝ)| ≤ ((2^(j+2) : ℕ) : ℝ) := by
    intro i; rw [hM]; fin_cases i
    · simp [invLnα, abs_mul, hs, ht, h4le]
    · simp [invLnα, abs_mul, hs]
  have bPt : ∀ i, |((normPtα σ τ j i : ℚ) : ℝ)| ≤ ((1 : ℕ) : ℝ) := by
    intro i; fin_cases i
    · simp [normPtα, abs_mul, ht, inv_two_pow_le_one]
    · simp [normPtα, abs_mul, hs, inv_two_pow_le_one]
  have bLn : ∀ i, |((normLnα σ τ j i : ℚ) : ℝ)| ≤ ((1 : ℕ) : ℝ) := by
    intro i; fin_cases i
    · simp [normLnα, abs_div, abs_mul, hs, ht]; norm_num
    · simp [normLnα, abs_mul, hs, inv_two_pow_le_one]
  refine ⟨|c₁| + |c₂| + |c₃| + |c₄|, fun y ℓ m n u v => ⟨?_, ?_, ?_, ?_⟩⟩
  · have := (h₁ (coordAffine (normPtα σ τ j) normPtβ y) m m
      (fun i => abs_mul_le_of_le (bInvPt i) m)).1 []
    rw [invPt_normPt hσ hτ] at this
    have : (c₁ : ℝ) ≤ |c₁| := le_abs_self _
    unfold oracleComplexity
    linarith [abs_nonneg c₂, abs_nonneg c₃, abs_nonneg c₄]
  · have := (h₂ y n n (fun i => abs_mul_le_of_le (bPt i) n)).2 u
    have : (c₂ : ℝ) ≤ |c₂| := le_abs_self _
    linarith [abs_nonneg c₁, abs_nonneg c₃, abs_nonneg c₄]
  · have := (h₃ (coordAffine (normLnα σ τ j) normPtβ ℓ) m m
      (fun i => abs_mul_le_of_le (bInvLn i) m)).1 v
    rw [invLn_normLn hσ hτ] at this
    have : (c₃ : ℝ) ≤ |c₃| := le_abs_self _
    linarith [abs_nonneg c₁, abs_nonneg c₂, abs_nonneg c₄]
  · have := (h₄ ℓ n n (fun i => abs_mul_le_of_le (bLn i) n)).1 []
    have : (c₄ : ℝ) ≤ |c₄| := le_abs_self _
    unfold oracleComplexity
    linarith [abs_nonneg c₁, abs_nonneg c₂, abs_nonneg c₃]

theorem normalization_transfer_uniform (A : Set ℕ) (j : ℕ) :
    ∃ c : ℝ, ∀ σ τ : ℚ, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → ∀ (y ℓ : PlanePoint) (m n : ℕ) (u v : BitString),
      (oracleComplexity A (planeGridCode y m) : ℝ) ≤
          (oracleComplexity A (planeGridCode (coordAffine (normPtα σ τ j) normPtβ y) m) : ℝ) +
            4 * Real.logb 2 ((m:ℝ) + 2) + c ∧
      (oraclePrefixComplexityNat A u (planeGridCode y n) : ℝ) ≤
          (oraclePrefixComplexityNat A u
            (planeGridCode (coordAffine (normPtα σ τ j) normPtβ y) n) : ℝ) +
            4 * Real.logb 2 ((n:ℝ) + 2) + c ∧
      (oraclePrefixComplexityNat A (planeGridCode ℓ m) v : ℝ) ≤
          (oraclePrefixComplexityNat A
            (planeGridCode (coordAffine (normLnα σ τ j) normPtβ ℓ) m) v : ℝ) +
            4 * Real.logb 2 ((m:ℝ) + 2) + c ∧
      (oracleComplexity A (planeGridCode (coordAffine (normLnα σ τ j) normPtβ ℓ) n) : ℝ) ≤
          (oracleComplexity A (planeGridCode ℓ n) : ℝ) + 4 * Real.logb 2 ((n:ℝ) + 2) + c := by
  obtain ⟨a, ha⟩ := normalization_transfer A j (σ := 1) (τ := 1) (Or.inl rfl) (Or.inl rfl)
  obtain ⟨b, hb⟩ := normalization_transfer A j (σ := -1) (τ := 1) (Or.inr rfl) (Or.inl rfl)
  obtain ⟨a', ha'⟩ := normalization_transfer A j (σ := 1) (τ := -1) (Or.inl rfl) (Or.inr rfl)
  obtain ⟨b', hb'⟩ := normalization_transfer A j (σ := -1) (τ := -1) (Or.inr rfl) (Or.inr rfl)
  set K := max (max a b) (max a' b')
  have h1 : a ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : b ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : a' ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : b' ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, ?_⟩
  rintro σ τ (rfl | rfl) (rfl | rfl) y ℓ m n u v
  · obtain ⟨e1, e2, e3, e4⟩ := ha y ℓ m n u v
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨e1, e2, e3, e4⟩ := ha' y ℓ m n u v
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨e1, e2, e3, e4⟩ := hb y ℓ m n u v
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨e1, e2, e3, e4⟩ := hb' y ℓ m n u v
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The normalized configuration lies in the unit square and keeps the incidence. -/
theorem normalize_inUnitSquare {σ τ : ℚ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (j : ℕ)
    (y ℓ : PlanePoint) (hτy : (τ:ℝ) * y 0 = |y 0|) (hσℓ : (σ:ℝ) * τ * ℓ 0 = |ℓ 0|)
    (hy0' : |y 0| < 2^j) (hy1 : |y 1| < 2^j) (hl0 : |ℓ 0| ≤ 1)
    (hl1 : |ℓ 1| < 2^j) (hinc : y 1 = ℓ 0 * y 0 + ℓ 1) :
    InUnitSquare (coordAffine (normPtα σ τ j) normPtβ y) ∧
      InUnitSquare (coordAffine (normLnα σ τ j) normPtβ ℓ) ∧
      (coordAffine (normPtα σ τ j) normPtβ y) 1 =
        (coordAffine (normLnα σ τ j) normPtβ ℓ) 0 * (coordAffine (normPtα σ τ j) normPtβ y) 0 +
          (coordAffine (normLnα σ τ j) normPtβ ℓ) 1 := by
  have hs := abs_sigma hσ
  have hp : (0:ℝ) < 2^j := by positivity
  have h4 : (2:ℝ)^(j+2) = 4 * 2^j := by ring
  have key : ∀ w : ℝ, |w| < 2^j → |(σ:ℝ) * ((2:ℝ)^(j+2))⁻¹ * w| < 1/2 := by
    intro w hw
    rw [abs_mul, abs_mul, hs, abs_inv, abs_of_pos (by positivity : (0:ℝ) < 2^(j+2)), h4]
    rw [one_mul, inv_mul_lt_iff₀ (by positivity)]
    linarith
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · fin_cases i
    · simp only [coordAffine_apply, normPtα, normPtβ, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero]
      push_cast
      have : (τ:ℝ) * ((2:ℝ)^j)⁻¹ * y 0 = ((2:ℝ)^j)⁻¹ * |y 0| := by rw [← hτy]; ring
      rw [add_zero, this]
      refine ⟨by positivity, ?_⟩
      rw [inv_mul_lt_iff₀ hp]; linarith
    · simp only [coordAffine_apply, normPtα, normPtβ, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      push_cast
      have := abs_lt.mp (key (y 1) hy1)
      constructor <;> linarith
  · fin_cases i
    · simp only [coordAffine_apply, normLnα, normPtβ, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero]
      push_cast
      have : (σ:ℝ) * τ / 4 * ℓ 0 = |ℓ 0| / 4 := by rw [← hσℓ]; ring
      rw [this]
      constructor
      · have := abs_nonneg (ℓ 0); linarith
      · linarith
    · simp only [coordAffine_apply, normLnα, normPtβ, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      push_cast
      have := abs_lt.mp (key (ℓ 1) hl1)
      constructor <;> linarith
  · simp only [coordAffine_apply, normLnα, normPtα, normPtβ,
      Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    push_cast
    rw [hinc, h4]
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> push_cast <;> field_simp <;> ring

/-- **Theorem 3.7 at grid level for bounded configurations.** A point `y`
with `|y₀| < 2^j`, `|y₁| < 2^j` on a line `ℓ` of slope `|ℓ₀| ≤ 1` and
intercept `|ℓ₁| < 2^j`; the constants depend only on `j`. -/
theorem lineIncidence_grid_gain_bounded (A : Set ℕ) (hRW : RenWangIncidenceEstimate)
    (s t ε : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) (ht : 0 < t) (ht₂ : t ≤ 2) (hε : 0 < ε) (j : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∃ c : ℝ, 0 ≤ c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ y ℓ : PlanePoint, |y 0| < 2^j → |y 1| < 2^j → |ℓ 0| ≤ 1 → |ℓ 1| < 2^j →
      y 1 = ℓ 0 * y 0 + ℓ 1 →
      (∀ m : ℕ, θ * (n:ℝ) ≤ m → m ≤ n →
        t * (m:ℝ) ≤ (oracleComplexity A (planeGridCode y m) : ℝ)) →
      (∀ m : ℕ, θ * (n:ℝ) ≤ m → m ≤ n →
        s * (m:ℝ) ≤ (oraclePrefixComplexityNat A (planeGridCode ℓ m) (planeGridCode y n) : ℝ)) →
      (oraclePrefixComplexityNat A (planeGridCode ℓ n) (planeGridCode y n) : ℝ) +
          (renWangExponent s t - ε) * (n:ℝ) - c * Real.logb 2 ((n:ℝ) + 2) ≤
        (oracleComplexity A (planeGridCode ℓ n) : ℝ) := by
  set μs := min (s/2) (ε/4) with hμs
  set μt := min (t/2) (ε/8) with hμt
  have hμs0 : 0 < μs := lt_min (by linarith) (by linarith)
  have hμt0 : 0 < μt := lt_min (by linarith) (by linarith)
  have hμs1 : μs ≤ s/2 := min_le_left _ _
  have hμs2 : μs ≤ ε/4 := min_le_right _ _
  have hμt1 : μt ≤ t/2 := min_le_left _ _
  have hμt2 : μt ≤ ε/8 := min_le_right _ _
  have hRWp : renWangExponent s t - ε/4 ≤ renWangExponent (s - μs) (t - μt) :=
    renWangExponent_perturb (by linarith) (by linarith) hε
  obtain ⟨θ, hθ, hθ₁, c₀, hc₀, N₀, hg⟩ := lineIncidence_grid_gain A hRW
    (s - μs) (t - μt) (ε/2) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  obtain ⟨C, hC⟩ := normalization_transfer_uniform A j
  obtain ⟨N₁, hN₁⟩ := eventually_log_add_le 8 (2*|C|) (μt*θ) (by norm_num) (by positivity)
  obtain ⟨N₂, hN₂⟩ := eventually_log_add_le 8 (2*|C|) (μs*θ) (by norm_num) (by positivity)
  refine ⟨θ, hθ, hθ₁, c₀ + 12 + 3*|C|, by positivity, max N₀ (max N₁ N₂), ?_⟩
  intro n hn y ℓ hy0' hy1 hl0 hl1 hinc H1 H2
  have hn₀ : N₀ ≤ n := le_of_max_le_left hn
  have hn₁ : N₁ ≤ n := le_of_max_le_left (le_of_max_le_right hn)
  have hn₂ : N₂ ≤ n := le_of_max_le_right (le_of_max_le_right hn)
  have hCabs : C ≤ |C| := le_abs_self C
  have hL1 : 1 ≤ Real.logb 2 ((n:ℝ) + 2) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    norm_num
  have hLm : ∀ m : ℕ, m ≤ n → Real.logb 2 ((m:ℝ) + 2) ≤ Real.logb 2 ((n:ℝ) + 2) := by
    intro m hm
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast (by omega : m + 2 ≤ n + 2))
  set τ : ℚ := if 0 ≤ y 0 then 1 else -1 with hτdef
  have hτ : τ = 1 ∨ τ = -1 := by
    rw [hτdef]; split_ifs <;> simp
  have hτy : (τ:ℝ) * y 0 = |y 0| := by
    rw [hτdef]; split_ifs with h
    · simp [abs_of_nonneg h]
    · push Not at h; simp [abs_of_neg h]
  set σ : ℚ := if 0 ≤ (τ:ℝ) * ℓ 0 then 1 else -1 with hσdef
  have hσ : σ = 1 ∨ σ = -1 := by
    rw [hσdef]; split_ifs <;> simp
  have hσℓ : (σ:ℝ) * τ * ℓ 0 = |ℓ 0| := by
    have hτa : |(τ:ℝ) * ℓ 0| = |ℓ 0| := by rw [abs_mul, abs_sigma hτ, one_mul]
    rw [mul_assoc, ← hτa, hσdef]; split_ifs with h
    · simp [abs_of_nonneg h]
    · push Not at h; simp [abs_of_neg h]
  obtain ⟨hyU, hℓU, hinc'⟩ :=
    normalize_inUnitSquare hσ hτ j y ℓ hτy hσℓ hy0' hy1 hl0 hl1 hinc
  have T := hC σ τ hσ hτ y ℓ
  -- conclusion-side transfers
  obtain ⟨-, a2, -, -⟩ := T n n (planeGridCode ℓ n) []
  obtain ⟨-, -, a3, a4⟩ := T n n [] (planeGridCode (coordAffine (normPtα σ τ j) normPtβ y) n)
  have G := hg n hn₀ _ _ hyU hℓU hinc' ?_ ?_
  · have hmul : (renWangExponent s t - ε) * (n:ℝ) ≤
        (renWangExponent (s - μs) (t - μt) - ε/2) * n :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have hCL : |C| ≤ |C| * Real.logb 2 ((n:ℝ) + 2) := le_mul_of_one_le_right (abs_nonneg _) hL1
    have e : (c₀ + 12 + 3*|C|) * Real.logb 2 ((n:ℝ) + 2) =
        c₀ * Real.logb 2 ((n:ℝ) + 2) + 12 * Real.logb 2 ((n:ℝ) + 2) +
          3 * (|C| * Real.logb 2 ((n:ℝ) + 2)) := by ring
    linarith
  · intro m hm1 hm2
    obtain ⟨b1, -, -, -⟩ := T m n [] []
    have h := H1 m hm1 hm2
    have := hLm m hm2
    have hθm : μt * (θ * n) ≤ μt * m := mul_le_mul_of_nonneg_left hm1 hμt0.le
    have hθn := hN₁ n hn₁
    have e : (t - μt) * (m:ℝ) = t * m - μt * m := by ring
    have := abs_nonneg C
    have e2 : μt * θ * (n:ℝ) = μt * (θ * n) := by ring
    linarith
  · intro m hm1 hm2
    obtain ⟨-, b2, -, -⟩ := T m n (planeGridCode ℓ m) []
    obtain ⟨-, -, b3, -⟩ := T m n [] (planeGridCode (coordAffine (normPtα σ τ j) normPtβ y) n)
    have h := H2 m hm1 hm2
    have := hLm m hm2
    have hθm : μs * (θ * n) ≤ μs * m := mul_le_mul_of_nonneg_left hm1 hμs0.le
    have hθn := hN₂ n hn₂
    have e : (s - μs) * (m:ℝ) = s * m - μs * m := by ring
    have e2 : μs * θ * (n:ℝ) = μs * (θ * n) := by ring
    linarith

end Kolmogorov.PointToSet
