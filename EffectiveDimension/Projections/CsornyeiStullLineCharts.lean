/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.LineIncidencePrecision
import EffectiveDimension.Projections.RenWangFromThm61
import EffectiveDimension.Distance.RWThm61OS

/-!
# Line incidence complexity in graph charts

Csörnyei–Stull, arXiv:2508.18228v4, Theorems 3.5 and 3.7.
A fixed dyadic rescaling of the dependent coordinate makes an arbitrary
graph slope bounded, with logarithmic cost in the complexity comparisons.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

noncomputable section

local notation "K[" A "," z "," r "]" =>
  (precisionComplexityNat (euclideanPresentation 2) A z (dyadicRadius r) : ℝ)

local notation "C[" A "," z "," x "," m "," n "]" =>
  (conditionalPrecisionComplexityNat 2 2 two_pos two_pos A z x m n : ℝ)

local notation "L[" n "]" => Real.logb 2 ((n : ℝ) + 2)

private theorem chart_log_nonneg (n : ℕ) : 0 ≤ L[n] :=
  Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem chart_log_mono {m n : ℕ} (h : m ≤ n) : L[m] ≤ L[n] := by
  have hm : (m : ℝ) ≤ n := by exact_mod_cast h
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)

private theorem exists_chart_scaleBound (α : Fin 2 → ℚ) :
    ∃ M : ℕ, ∀ i, |(α i : ℝ)| ≤ M := by
  refine ⟨⌈max |(α 0 : ℝ)| |(α 1 : ℝ)|⌉₊, ?_⟩
  intro i
  fin_cases i
  · exact (le_max_left _ _).trans (Nat.le_ceil _)
  · exact (le_max_right _ _).trans (Nat.le_ceil _)

/-- An affine output map has logarithmic coding cost, unconditionally and
with mixed-precision conditions. The conditional comparison takes an affine
map from the new condition back to the original condition. -/
theorem coordAffine_precision_transfer (A : Set ℕ) (α β γ ρ : Fin 2 → ℚ) :
    ∃ c : ℝ, 0 ≤ c ∧
      (∀ z r, K[A,coordAffine α β z,r] ≤ K[A,z,r] + c * L[r] + c) ∧
      (∀ z x m n, m ≤ n →
        C[A,coordAffine α β z,x,m,n] ≤ C[A,z,coordAffine γ ρ x,m,n] + c * L[n] + c) := by
  obtain ⟨M, hM⟩ := exists_chart_scaleBound α
  obtain ⟨N, hN⟩ := exists_chart_scaleBound γ
  obtain ⟨a, ha⟩ := coordAffine_grid_transfer A α β M
  obtain ⟨b, hb⟩ := coordAffine_grid_transfer A γ ρ N
  obtain ⟨e, he⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv A 2
  obtain ⟨d, hd, hmixed⟩ := conditionalGrid_mixed_equiv 2 2 two_pos two_pos A
  let c := 12 + 2 * d + |a| + |b| + 2 * |e|
  have hc₁ : 12 ≤ c := by
    dsimp [c]
    linarith [abs_nonneg a, abs_nonneg b, abs_nonneg e]
  have hc₂ : 8 + 2 * d ≤ c := by
    dsimp [c]
    linarith [abs_nonneg a, abs_nonneg b, abs_nonneg e]
  refine ⟨c, by linarith, ?_, ?_⟩
  · intro z r
    have h₁ := (he (coordAffine α β z) r).1
    have h₂ := (ha z r r (fun i => abs_mul_le_of_le (hM i) r)).1 []
    have h₃ := (he z r).2
    change K[A,coordAffine α β z,r] ≤
      (oraclePrefixComplexityNat A (planeGridCode (coordAffine α β z) r) [] : ℝ) +
        4 * L[r] + e at h₁
    change (oraclePrefixComplexityNat A (planeGridCode z r) [] : ℝ) ≤
      K[A,z,r] + 4 * L[r] + e at h₃
    have hc₃ : a + 2 * e ≤ c := by
      dsimp [c]
      linarith [le_abs_self a, le_abs_self e, abs_nonneg b]
    have := mul_le_mul_of_nonneg_right hc₁ (chart_log_nonneg r)
    linarith
  · intro z x m n hmn
    obtain ⟨h₁, -⟩ := hmixed (coordAffine α β z) x m n
    obtain ⟨-, h₄⟩ := hmixed z (coordAffine γ ρ x) m n
    rw [Nat.max_eq_right hmn] at h₁ h₄
    change C[A,coordAffine α β z,x,m,n] ≤
      (oraclePrefixComplexityNat A (planeGridCode (coordAffine α β z) m)
        (planeGridCode x n) : ℝ) + d * L[n] + d at h₁
    change (oraclePrefixComplexityNat A (planeGridCode z m)
        (planeGridCode (coordAffine γ ρ x) n) : ℝ) ≤
      C[A,z,coordAffine γ ρ x,m,n] + d * L[n] + d at h₄
    have h₂ := (ha z m m (fun i => abs_mul_le_of_le (hM i) m)).1 (planeGridCode x n)
    have h₃ := (hb x n n (fun i => abs_mul_le_of_le (hN i) n)).2 (planeGridCode z m)
    have hc₃ : a + b + 2 * d ≤ c := by
      dsimp [c]
      linarith [le_abs_self a, le_abs_self b, abs_nonneg e]
    have := mul_le_mul_of_nonneg_right hc₂ (chart_log_nonneg n)
    linarith [chart_log_mono hmn]

private def pointScale (q : ℚ) : Fin 2 → ℚ := ![1, q]
private def lineScale (q : ℚ) : Fin 2 → ℚ := fun _ => q
local notation "Z" => (fun _ : Fin 2 => (0 : ℚ))

private theorem coordAffine_scale_inv (q : ℚ) (hq : q ≠ 0) (z : PlanePoint) :
    coordAffine (pointScale q⁻¹) Z (coordAffine (pointScale q) Z z) = z ∧
    coordAffine (lineScale q⁻¹) Z (coordAffine (lineScale q) Z z) = z := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  constructor
  · ext i
    fin_cases i <;> simp [pointScale, hqR]
  · ext i
    simp [lineScale, hqR]

/-- The loss in the incidence exponent is at most half the decrease in the
line exponent. -/
theorem phi_sub_le_phi_of_le {t s u : ℝ} (hsu : s ≤ u) :
    phi t u - (u - s) / 2 ≤ phi t s := by
  unfold phi
  have h : 0 ≤ (u - s) / 2 := by linarith
  refine le_min ?_ (le_min ?_ ?_)
  · linarith [min_le_left t (min ((u + t) / 2) 1)]
  · linarith [min_le_right t (min ((u + t) / 2) 1), min_le_left ((u + t) / 2) (1 : ℝ)]
  · linarith [min_le_right t (min ((u + t) / 2) 1), min_le_right ((u + t) / 2) (1 : ℝ)]

/-- **Csörnyei–Stull, Theorem 3.7, with separate accuracy and window
parameters.** The point and line are written in either graph chart, with
arbitrary real slope and intercept. -/
theorem lineIncidence_precision_T37_graph (A : Set ℕ)
    (x ℓ : PlanePoint) (hinc : x 1 = ℓ 0 * x 0 + ℓ 1)
    {t : ℝ} (ht : 0 < t) (ht₂ : t ≤ 2)
    (hdim : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, (t - δ) * (n : ℝ) ≤ K[A,x,n]) :
    ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε →
      ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
        ((∃ N : ℕ, ∀ n m : ℕ, N ≤ n → θ * n ≤ m → m ≤ n →
            s * m ≤ C[A,ℓ,x,m,n]) →
          ∃ N : ℕ, ∀ n ≥ N, C[A,ℓ,x,n,n] + (phi t s - ε) * n ≤ K[A,ℓ,n]) := by
  intro s hs ε hε
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt |ℓ 0| (by norm_num : (1 : ℝ) < 2)
  let q : ℚ := ((2 : ℚ) ^ j)⁻¹
  have hq : 0 < q := by dsimp [q]; positivity
  have hqR : (q : ℝ) = ((2 : ℝ) ^ j)⁻¹ := by simp [q]
  let x' := coordAffine (pointScale q) Z x
  let ℓ' := coordAffine (lineScale q) Z ℓ
  have hx₀ : x' 0 = x 0 := by simp [x', pointScale]
  have hx₁ : x' 1 = (q : ℝ) * x 1 := by simp [x', pointScale]
  have hℓ₀ : ℓ' 0 = (q : ℝ) * ℓ 0 := by simp [ℓ', lineScale]
  have hℓ₁ : ℓ' 1 = (q : ℝ) * ℓ 1 := by simp [ℓ', lineScale]
  have hinc' : x' 1 = ℓ' 0 * x' 0 + ℓ' 1 := by rw [hx₀, hx₁, hℓ₀, hℓ₁, hinc]; ring
  have hℓ' : |ℓ' 0| ≤ 1 := by
    rw [hℓ₀, abs_mul, hqR, abs_of_pos (by positivity), ← div_eq_inv_mul]
    exact (div_le_one (by positivity)).2 hj.le
  have hxi : coordAffine (pointScale q⁻¹) Z x' = x :=
    (coordAffine_scale_inv q hq.ne' x).1
  have hℓi : coordAffine (lineScale q⁻¹) Z ℓ' = ℓ :=
    (coordAffine_scale_inv q hq.ne' ℓ).2
  obtain ⟨a, ha, haK, _⟩ := coordAffine_precision_transfer A (pointScale q⁻¹) Z (pointScale q) Z
  obtain ⟨b, hb, hbK, _⟩ := coordAffine_precision_transfer A (lineScale q) Z (pointScale q⁻¹) Z
  obtain ⟨c, hc, _, hcC⟩ := coordAffine_precision_transfer A (lineScale q⁻¹) Z (pointScale q) Z
  have hdim' : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, (t - δ) * (n : ℝ) ≤ K[A,x',n] := by
    intro δ hδ
    obtain ⟨N, hN⟩ := hdim (δ / 2) (by positivity)
    obtain ⟨R, hR⟩ := eventually_log_add_le a a (δ / 2) ha (by positivity)
    refine ⟨N + R, fun n hn => ?_⟩
    have h := haK x' n
    rw [hxi] at h
    linarith [hN n (by omega), hR n (by omega)]
  let d := min (s / 2) (ε / 4)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hds : d ≤ s / 2 := min_le_left _ _
  have hdε : d ≤ ε / 4 := min_le_right _ _
  have hs' : 0 < s - d := by linarith
  obtain ⟨θ, hθ, hθ₁, H⟩ := lineIncidence_precision_T37 A
    (renWangIncidence_of_thm61 fun _ hs₀ hs₁ _ hε => rw_thm_61 hs₀ hs₁ hε)
    x' ℓ' hℓ' hinc' ht ht₂ hdim' (s - d) hs' (ε / 2) (by positivity)
  refine ⟨θ, hθ, hθ₁, ?_⟩
  rintro ⟨N, hN⟩
  obtain ⟨R, hR⟩ := eventually_log_add_le c c (d * θ) hc (by positivity)
  have hwin : ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → θ * n ≤ m → m ≤ n →
      (s - d) * m ≤ C[A,ℓ',x',m,n] := by
    refine ⟨N + R, fun n m hn hθm hmn => ?_⟩
    have hC := hcC ℓ' x m n hmn
    rw [hℓi] at hC
    change C[A,ℓ,x,m,n] ≤ C[A,ℓ',x',m,n] + c * L[n] + c at hC
    have hm := mul_le_mul_of_nonneg_left hθm hd.le
    have hprod : d * (θ * (n : ℝ)) = d * θ * n := by ring
    have hdiff : (s - d) * (m : ℝ) = s * m - d * m := by ring
    linarith [hN n m (by omega) hθm hmn, hR n (by omega)]
  obtain ⟨N', hN'⟩ := H hwin
  obtain ⟨S, hS⟩ := eventually_log_add_le (b + c) (b + c) (ε / 4)
    (by positivity) (by positivity)
  refine ⟨N' + S, fun n hn => ?_⟩
  have hK := hbK ℓ n
  change K[A,ℓ',n] ≤ K[A,ℓ,n] + b * L[n] + b at hK
  have hC := hcC ℓ' x n n le_rfl
  rw [hℓi] at hC
  change C[A,ℓ,x,n,n] ≤ C[A,ℓ',x',n,n] + c * L[n] + c at hC
  have hφ := phi_sub_le_phi_of_le (t := t) (show s - d ≤ s by linarith)
  have hgain : (phi t s - ε) * (n : ℝ) + ε / 4 * n ≤
      (phi t (s - d) - ε / 2) * n := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  linarith [hN' n (by omega), hS n (by omega)]

/-- **Csörnyei–Stull, Theorem 3.5.** The point and line are written in
either graph chart, with arbitrary real slope and intercept. -/
theorem lineIncidence_precision_T35_graph_oracle (A : Set ℕ)
    (x ℓ : PlanePoint) (hinc : x 1 = ℓ 0 * x 0 + ℓ 1)
    {t : ℝ} (ht : 0 < t) (ht₂ : t ≤ 2)
    (hdim : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, (t - δ) * (n : ℝ) ≤ K[A,x,n])
    (J : Set ℕ) (hJx : ∃ c : ℝ, 0 ≤ c ∧ ∀ m n : ℕ, m ≤ n →
      K[J,ℓ,m] ≤ C[A,ℓ,x,m,n] + c * L[n] + c)
    {u : ℝ} (hu : ∀ s : ℝ, s < u → ∃ N : ℕ, ∀ n ≥ N, s * (n : ℝ) ≤ K[J,ℓ,n]) :
    ∀ s : ℝ, 0 < s → s < u → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, C[A,ℓ,x,n,n] + (phi t s - ε) * n ≤ K[A,ℓ,n] := by
  intro s hs hsu ε hε
  obtain ⟨θ, hθ, -, H⟩ := lineIncidence_precision_T37_graph A x ℓ hinc ht ht₂ hdim s hs ε hε
  apply H
  let s' := (s + u) / 2
  have hss' : s < s' := by dsimp [s']; linarith
  obtain ⟨N₁, hN₁⟩ := hu s' (by dsimp [s']; linarith)
  obtain ⟨c, hc, hK⟩ := hJx
  obtain ⟨R, hR⟩ := eventually_log_add_le c c ((s' - s) * θ) hc
    (mul_pos (sub_pos.mpr hss') hθ)
  refine ⟨⌈(N₁ : ℝ) / θ⌉₊ + R, fun n m hn hθm hmn => ?_⟩
  have hN₁θ : (N₁ : ℝ) ≤ θ * n := by
    have h₁ := Nat.le_ceil ((N₁ : ℝ) / θ)
    have h₂ : ((⌈(N₁ : ℝ) / θ⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega)
    have := (div_le_iff₀ hθ).mp (h₁.trans h₂)
    linarith
  have hm : N₁ ≤ m := by exact_mod_cast hN₁θ.trans hθm
  have hθm' := mul_le_mul_of_nonneg_left hθm (sub_nonneg.mpr hss'.le)
  have he : (s' - s) * θ * (n : ℝ) = (s' - s) * (θ * n) := by ring
  have he' : s' * (m : ℝ) = s * m + (s' - s) * m := by ring
  linarith [hN₁ m hm, hK m n hmn, hR n (by omega)]

/-- **Csörnyei–Stull, Theorem 3.5**, taking the oracle for the line rate
to be the join of the base oracle and the point oracle. -/
theorem lineIncidence_precision_T35_graph (A : Set ℕ)
    (x ℓ : PlanePoint) (hinc : x 1 = ℓ 0 * x 0 + ℓ 1)
    {t : ℝ} (ht : 0 < t) (ht₂ : t ≤ 2)
    (hdim : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, (t - δ) * (n : ℝ) ≤ K[A,x,n])
    {u : ℝ} (hu : ∀ s : ℝ, s < u → ∃ N : ℕ, ∀ n ≥ N,
      s * (n : ℝ) ≤ K[oracleJoin A (pointOracle x),ℓ,n]) :
    ∀ s : ℝ, 0 < s → s < u → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, C[A,ℓ,x,n,n] + (phi t s - ε) * n ≤ K[A,ℓ,n] :=
  lineIncidence_precision_T35_graph_oracle A x ℓ hinc ht ht₂ hdim _
    (pointOracle_line_bound A x ℓ _ (TuringReducible.refl _)) hu

end

end Kolmogorov.PointToSet
