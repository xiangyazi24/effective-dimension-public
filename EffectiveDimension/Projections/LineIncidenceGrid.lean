/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.LineIncidenceComplexity
import EffectiveDimension.Projections.LineInformationInequalities

/-!
# Theorem 3.7 of Csörnyei–Stull on dyadic grid codes

`LineIncidenceComplexity` proves the incidence gain for the scale-`n` cell
words `dyadicCellWord n (coord n z)`. The line-information inequalities and
the window elimination are stated for the dyadic grid codes
`planeGridCode z r`. For points of the unit square the two codes are
computable from each other, given the precision, so their complexities
agree up to `O(log r)`.

This file proves that translation and states the incidence gain on grid
codes, conditioned on the grid code of the point instead of on the tube
advice `(K(ℓ), x)`.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-! ## Cell words and grid codes -/

theorem coord_eq_floor_mul (r : ℕ) (z : PlanePoint) (j : Fin 2) :
    FrostmanDyadic.coord r z j = ⌊z j * (2:ℝ)^r⌋ := by
  unfold FrostmanDyadic.coord FrostmanDyadic.side
  congr 1
  rw [one_div, inv_pow, div_inv_eq_mul]

theorem realDyadicGrid_eq_coord (z : PlanePoint) (r : ℕ) (j : Fin 2) :
    realDyadicGrid z r j = (FrostmanDyadic.coord r z j : ℚ) / (2:ℚ)^r := by
  simp only [realDyadicGrid, realDyadicFloor, coord_eq_floor_mul]

/-- The coordinate numerals of a cell word. -/
def cellWordCoord (w : BitString) (j : Fin 2) : ℕ :=
  if j = 0 then decodeBits (decodeFirst (decodeSecond w))
  else decodeBits (decodeSecond (decodeSecond w))

/-- The grid code read off a cell word. -/
def cellWordToGrid (w : BitString) : BitString :=
  rationalEuclideanVectorCode 2
    (fun j => (cellWordCoord w j : ℚ) * ((2:ℚ)^(decodeBits (decodeFirst w)))⁻¹)

theorem cellWordToGrid_computable : Computable cellWordToGrid := by
  have hpow : Computable (fun w : BitString => ((2:ℚ)^(decodeBits (decodeFirst w)))⁻¹) :=
    computable_rational_dyadic_unit.comp (decodeBits_computable.comp decodeFirst_computable)
  have hvec : Computable (fun w : BitString => fun j : Fin 2 =>
      (cellWordCoord w j : ℚ) * ((2:ℚ)^(decodeBits (decodeFirst w)))⁻¹) := by
    apply computable_rational_coordinates
    intro j
    have hc : Computable (fun w : BitString => cellWordCoord w j) := by
      by_cases hj : j = 0
      · exact (decodeBits_computable.comp (decodeFirst_computable.comp
          decodeSecond_computable)).of_eq (fun w => by simp [cellWordCoord, hj])
      · exact (decodeBits_computable.comp (decodeSecond_computable.comp
          decodeSecond_computable)).of_eq (fun w => by simp [cellWordCoord, hj])
    exact computable₂_ratMul.comp (computable_nat_to_rat.comp hc) hpow
  exact (rationalEuclideanVectorCode_computable 2).comp hvec

/-- For nonnegative cells the cell word determines the grid code. -/
theorem cellWordToGrid_cellWord (r : ℕ) (z : PlanePoint)
    (hz : ∀ j, 0 ≤ FrostmanDyadic.coord r z j) :
    cellWordToGrid (dyadicCellWord r (FrostmanDyadic.coord r z)) = planeGridCode z r := by
  unfold cellWordToGrid planeGridCode
  congr 1
  funext j
  rw [realDyadicGrid_eq_coord, div_eq_mul_inv]
  have hj : (cellWordCoord (dyadicCellWord r (FrostmanDyadic.coord r z)) j : ℚ) =
      (FrostmanDyadic.coord r z j : ℚ) := by
    have h0 := hz j
    have hb (t : ℕ) : decodeBits (natBits t) = t := decodeBits_natBits t
    fin_cases j <;>
    · simp only [cellWordCoord, dyadicCellWord, decodeFirst_pairCode, decodeSecond_pairCode, hb]
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero]
      exact_mod_cast Int.toNat_of_nonneg h0
  have hb (t : ℕ) : decodeBits (natBits t) = t := decodeBits_natBits t
  rw [hj]
  simp only [dyadicCellWord, decodeFirst_pairCode, hb]

/-- The cell word read off a grid code and its precision. -/
def gridToCellWord (p : BitString × ℕ) : BitString :=
  pairCode (natBits p.2)
    (pairCode (natBits (ratDyadicFloor (rationalEuclideanVectorDecode 2 p.1 0) p.2))
      (natBits (ratDyadicFloor (rationalEuclideanVectorDecode 2 p.1 1) p.2)))

private theorem computable_pairCode_of {α : Type} [Primcodable α] (f g : α → BitString)
    (hf : Computable f) (hg : Computable g) : Computable (fun a => pairCode (f a) (g a)) :=
  Computable.comp (f := fun z : BitString × BitString => pairCode z.1 z.2)
    pairCode_computable (hf.pair hg)

theorem gridToCellWord_computable : Computable gridToCellWord := by
  have hdec (j : Fin 2) : Computable (fun p : BitString × ℕ =>
      natBits (ratDyadicFloor (rationalEuclideanVectorDecode 2 p.1 j) p.2)) := by
    have hv : Computable (fun p : BitString × ℕ => rationalEuclideanVectorDecode 2 p.1 j) :=
      Computable.fin_app.comp ((rationalEuclideanVectorDecode_computable 2).comp
        Computable.fst) (Computable.const j)
    exact natBits_computable.comp (computable_ratDyadicFloor.comp hv Computable.snd)
  have hn : Computable (fun p : BitString × ℕ => natBits p.2) :=
    natBits_computable.comp Computable.snd
  exact computable_pairCode_of _ _ hn (computable_pairCode_of _ _ (hdec 0) (hdec 1))

/-- For nonnegative cells the grid code and the precision determine the cell word. -/
theorem gridToCellWord_grid (r : ℕ) (z : PlanePoint) :
    gridToCellWord (planeGridCode z r, r) =
      dyadicCellWord r (FrostmanDyadic.coord r z) := by
  have hj (j : Fin 2) : ratDyadicFloor (rationalEuclideanVectorDecode 2 (planeGridCode z r) j) r =
      (FrostmanDyadic.coord r z j).toNat := by
    rw [planeGridCode, rationalEuclideanVectorDecode_code, realDyadicGrid_eq_coord,
      ratDyadicFloor_eq_floor]
    have h2 : ((2:ℚ)^r) ≠ 0 := by positivity
    have : (FrostmanDyadic.coord r z j : ℚ) / (2:ℚ)^r * ((2^r : ℕ) : ℚ) =
        ((FrostmanDyadic.coord r z j : ℤ) : ℚ) := by
      push_cast
      field_simp
    rw [this, ← Int.floor_toNat, Int.floor_intCast]
  simp only [gridToCellWord, dyadicCellWord, hj]

/-! ## Complexity transfer -/

/-- The grid code costs no more than the cell word. -/
theorem grid_le_cellWord (A : Set ℕ) :
    ∃ c : ℕ, ∀ (r : ℕ) (z : PlanePoint) (y : BitString),
      (∀ j, 0 ≤ FrostmanDyadic.coord r z j) →
      oraclePrefixComplexityNat A (planeGridCode z r) y ≤
        oraclePrefixComplexityNat A (dyadicCellWord r (FrostmanDyadic.coord r z)) y + c := by
  obtain ⟨c, hc⟩ := oracle_output_map_le A cellWordToGrid cellWordToGrid_computable
  refine ⟨c, fun r z y hz => ?_⟩
  have h := hc (dyadicCellWord r (FrostmanDyadic.coord r z)) y
  rwa [cellWordToGrid_cellWord r z hz] at h

/-- The cell word costs no more than the grid code and the precision. -/
theorem cellWord_le_grid (A : Set ℕ) :
    ∃ c : ℝ, ∀ (r : ℕ) (z : PlanePoint) (y : BitString),
      (oraclePrefixComplexityNat A (dyadicCellWord r (FrostmanDyadic.coord r z)) y : ℝ) ≤
        (oraclePrefixComplexityNat A (planeGridCode z r) y : ℝ) +
          2 * Real.logb 2 ((r:ℝ) + 1) + c := by
  obtain ⟨c, hc⟩ := oracle_precision_parameter_conditional_cost A gridToCellWord
    gridToCellWord_computable
  refine ⟨c, fun r z y => ?_⟩
  have h := hc (planeGridCode z r) y r
  rwa [gridToCellWord_grid r z] at h

/-- Conditioning on the grid code instead of the cell word costs the precision. -/
theorem cond_grid_le_cond_cellWord (A : Set ℕ) :
    ∃ c : ℝ, ∀ (u : BitString) (r : ℕ) (z : PlanePoint),
      (oraclePrefixComplexityNat A u (planeGridCode z r) : ℝ) ≤
        (oraclePrefixComplexityNat A u (dyadicCellWord r (FrostmanDyadic.coord r z)) : ℝ) +
          2 * Real.logb 2 ((r:ℝ) + 1) + c := by
  obtain ⟨c₁, h₁⟩ := oracle_conditional_remove_short_info A
  let f : BitString → BitString := fun y => gridToCellWord (decodeFirst y, decodeBits (decodeSecond y))
  have hf : Computable f := gridToCellWord_computable.comp
    (decodeFirst_computable.pair (decodeBits_computable.comp decodeSecond_computable))
  obtain ⟨c₂, h₂⟩ := oracle_condition_map_le A f hf
  obtain ⟨c₃, h₃⟩ := oracleNatComplexity_log_bound A
  refine ⟨c₁ + c₂ + c₃, fun u r z => ?_⟩
  have ha := h₁ u (planeGridCode z r) (natBits r)
  have hb := h₂ u (pairCode (planeGridCode z r) (natBits r))
  have hfe : f (pairCode (planeGridCode z r) (natBits r)) =
      dyadicCellWord r (FrostmanDyadic.coord r z) := by
    have hb' (t : ℕ) : decodeBits (natBits t) = t := decodeBits_natBits t
    simp only [f, decodeFirst_pairCode, decodeSecond_pairCode, hb']
    exact gridToCellWord_grid r z
  rw [hfe] at hb
  have hc := h₃ r
  have hab : (oraclePrefixComplexityNat A u (planeGridCode z r) : ℝ) ≤
      (oraclePrefixComplexityNat A u (dyadicCellWord r (FrostmanDyadic.coord r z)) : ℝ) +
        (oracleComplexity A (natBits r) : ℝ) + c₁ + c₂ := by
    have : oraclePrefixComplexityNat A u (planeGridCode z r) ≤
        oraclePrefixComplexityNat A u (dyadicCellWord r (FrostmanDyadic.coord r z)) +
          oracleComplexity A (natBits r) + c₁ + c₂ := by omega
    exact_mod_cast this
  change (oracleComplexity A (natBits r) : ℝ) ≤ _ at hc
  linarith

/-- Removing the complexity budget from the tube advice costs its logarithm. -/
theorem cond_cellWord_le_lineTubeAdvice (A : Set ℕ) :
    ∃ c : ℝ, ∀ (u : BitString) (a n : ℕ) (Q : DyadicCellCode),
      (oraclePrefixComplexityNat A u (dyadicCellWord n Q) : ℝ) ≤
        (oraclePrefixComplexityNat A u (lineTubeAdvice a n Q) : ℝ) +
          2 * Real.logb 2 ((a:ℝ) + 1) + c := by
  obtain ⟨c₁, h₁⟩ := oracle_conditional_remove_short_info A
  let f : BitString → BitString := fun y => pairCode (decodeSecond y) (decodeFirst y)
  have hf : Computable f := computable_pairCode_of _ _ decodeSecond_computable
    decodeFirst_computable
  obtain ⟨c₂, h₂⟩ := oracle_condition_map_le A f hf
  obtain ⟨c₃, h₃⟩ := oracleNatComplexity_log_bound A
  refine ⟨c₁ + c₂ + c₃, fun u a n Q => ?_⟩
  have ha := h₁ u (dyadicCellWord n Q) (natBits a)
  have hb := h₂ u (pairCode (dyadicCellWord n Q) (natBits a))
  have hfe : f (pairCode (dyadicCellWord n Q) (natBits a)) = lineTubeAdvice a n Q := by
    simp only [f, decodeFirst_pairCode, decodeSecond_pairCode, lineTubeAdvice]
  rw [hfe] at hb
  have hc := h₃ a
  have hab : (oraclePrefixComplexityNat A u (dyadicCellWord n Q) : ℝ) ≤
      (oraclePrefixComplexityNat A u (lineTubeAdvice a n Q) : ℝ) +
        (oracleComplexity A (natBits a) : ℝ) + c₁ + c₂ := by
    have : oraclePrefixComplexityNat A u (dyadicCellWord n Q) ≤
        oraclePrefixComplexityNat A u (lineTubeAdvice a n Q) +
          oracleComplexity A (natBits a) + c₁ + c₂ := by omega
    exact_mod_cast this
  change (oracleComplexity A (natBits a) : ℝ) ≤ _ at hc
  linarith

/-- A lower bound on every scale of the window bounds the window slope. -/
theorem le_dyadicCondWindowSlope {A : Set ℕ} {w : BitString} {z : PlanePoint}
    {θ : ℝ} {n : ℕ} {a : ℝ} (hθ : θ ≤ 1) (hn : 0 < n)
    (h : ∀ m ∈ dyadicComplexityWindow θ n,
      a * (m:ℝ) ≤ (oraclePrefixComplexityNat A (dyadicCellWord m (FrostmanDyadic.coord m z)) w:ℝ)) :
    a ≤ dyadicCondWindowSlope A w z θ n := by
  obtain ⟨m, hm, he⟩ := dyadicCondWindowSlope_eq_ratio A w z hθ hn
  rw [he, le_div_iff₀ (by exact_mod_cast (mem_dyadicComplexityWindow.mp hm).1)]
  exact h m hm

/-! ## Theorem 3.7 on grid codes -/

/-- **Csörnyei–Stull, Theorem 3.7, on grid codes in the unit square**, assuming
the Ren–Wang incidence estimate. If the point `x` lies on the line `ℓ`, both in
the unit square, the grid codes of `x` have complexity at least `t m` and those
of `ℓ` given `x` at scale `n` have complexity at least `s m` on the window
`θ n ≤ m ≤ n`, then
`K(ℓ_n) ≥ K(ℓ_n | x_n) + (min{t,(s+t)/2,1} - ε) n - c log n`. -/
theorem lineIncidence_grid_gain (A : Set ℕ) (hRW : RenWangIncidenceEstimate)
    (s t ε : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) (ht : 0 < t) (ht₂ : t ≤ 2) (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∃ c : ℝ, 0 ≤ c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ x ℓ : PlanePoint, InUnitSquare x → InUnitSquare ℓ → x 1 = ℓ 0 * x 0 + ℓ 1 →
      (∀ m : ℕ, θ * (n:ℝ) ≤ m → m ≤ n →
        t * (m:ℝ) ≤ (oracleComplexity A (planeGridCode x m) : ℝ)) →
      (∀ m : ℕ, θ * (n:ℝ) ≤ m → m ≤ n →
        s * (m:ℝ) ≤ (oraclePrefixComplexityNat A (planeGridCode ℓ m) (planeGridCode x n) : ℝ)) →
      (oraclePrefixComplexityNat A (planeGridCode ℓ n) (planeGridCode x n) : ℝ) +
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
  obtain ⟨θ, hθ, hθ₁, c₀, hc₀, N₀, hgain⟩ := lineIncidence_complexity_gain A hRW
    (s - μs) (t - μt) (ε/2) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  obtain ⟨ca, hca⟩ := grid_le_cellWord A
  obtain ⟨cb, hcb⟩ := cellWord_le_grid A
  obtain ⟨cd, hcd⟩ := cond_grid_le_cond_cellWord A
  obtain ⟨ce, hce⟩ := cond_cellWord_le_lineTubeAdvice A
  obtain ⟨B, hB1, hBlin⟩ := dyadicCell_conditional_complexity_linear A
  set K₀ : ℝ := |(ca:ℝ)| + |cd| + |ce| + 2 * Real.logb 2 (B + 1) with hK₀
  have hlB : 0 ≤ Real.logb 2 (B + 1) := Real.logb_nonneg (by norm_num) (by linarith)
  have hK₀0 : 0 ≤ K₀ := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_log_add_le 4 K₀ (μs * θ) (by norm_num) (by positivity)
  obtain ⟨N₂, hN₂⟩ := eventually_log_add_le 0 ca (μt * θ) le_rfl (by positivity)
  refine ⟨θ, hθ, hθ₁, c₀ + 6 + K₀ + |cb|, by positivity, max (max N₀ 1) (max N₁ N₂), ?_⟩
  intro n hn x ℓ hx hℓ hon hxt hℓs
  simp only [max_le_iff] at hn
  obtain ⟨⟨hn₀, hn1⟩, hn₁, hn₂⟩ := hn
  have hn0 : 0 < n := hn1
  set L := Real.logb 2 ((n:ℝ) + 2) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have : (1:ℝ) ≤ n := by exact_mod_cast hn1
    simp only [Real.rpow_one]
    linarith
  have hlogr (r : ℕ) (hr : r ≤ n) : Real.logb 2 ((r:ℝ) + 1) ≤ L := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    have : (r:ℝ) ≤ n := by exact_mod_cast hr
    linarith
  have hx' := coord_normalized_of_unit hx
  have hℓ' := coord_normalized_of_unit hℓ
  set Qx := FrostmanDyadic.coord n x with hQx
  set aℓ := oracleComplexity A (dyadicCellWord n (FrostmanDyadic.coord n ℓ)) with haℓ
  set wT := lineTubeAdvice aℓ n Qx with hwT
  -- the logarithm of the budget
  have hlogA : Real.logb 2 ((aℓ:ℝ) + 1) ≤ Real.logb 2 (B + 1) + L := by
    have hb : (aℓ:ℝ) ≤ B * ((n:ℝ) + 2) := hBlin n _ [] (hℓ' n)
    rw [hL, ← Real.logb_mul (by positivity) (by positivity)]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have he : (B+1)*((n:ℝ)+2) = B*((n:ℝ)+2) + n + 2 := by ring
    linarith
  -- conditioning on the grid code of `x` versus the tube advice
  have hcond (u : BitString) :
      (oraclePrefixComplexityNat A u (planeGridCode x n) : ℝ) ≤
        (oraclePrefixComplexityNat A u wT : ℝ) + 4 * L + K₀ - (ca:ℝ) := by
    have h1 := hcd u n x
    have h2 := hce u aℓ n Qx
    have h3 := hlogr n le_rfl
    have : cd ≤ |cd| := le_abs_self _
    have : ce ≤ |ce| := le_abs_self _
    have hca0 : (0:ℝ) ≤ ca := Nat.cast_nonneg _
    have : |(ca:ℝ)| = ca := abs_of_nonneg hca0
    rw [hK₀]
    linarith
  -- the window hypotheses on cell words
  have hxslope : t - μt ≤ dyadicCondWindowSlope A [] x θ n := by
    apply le_dyadicCondWindowSlope hθ₁ hn0
    intro m hm
    obtain ⟨hm0, hθm, hmn⟩ := mem_dyadicComplexityWindow.mp hm
    have h1 := hxt m hθm hmn
    have h2 : (oracleComplexity A (planeGridCode x m) : ℝ) ≤
        (oraclePrefixComplexityNat A (dyadicCellWord m (FrostmanDyadic.coord m x)) [] : ℝ) + ca := by
      exact_mod_cast hca m x [] (fun j => (hx' m j).1)
    have h3 := hN₂ n hn₂
    have h4 : μt * θ * (n:ℝ) ≤ μt * (m:ℝ) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hθm hμt0.le
    have he : (t - μt) * (m:ℝ) = t * m - μt * m := by ring
    have hz : 0 * Real.logb 2 ((n:ℝ) + 2) = 0 := zero_mul _
    linarith
  have hℓslope : s - μs ≤ dyadicCondWindowSlope A wT ℓ θ n := by
    apply le_dyadicCondWindowSlope hθ₁ hn0
    intro m hm
    obtain ⟨hm0, hθm, hmn⟩ := mem_dyadicComplexityWindow.mp hm
    have h1 := hℓs m hθm hmn
    have h2 : (oraclePrefixComplexityNat A (planeGridCode ℓ m) (planeGridCode x n) : ℝ) ≤
        (oraclePrefixComplexityNat A (dyadicCellWord m (FrostmanDyadic.coord m ℓ))
          (planeGridCode x n) : ℝ) + ca := by
      exact_mod_cast hca m ℓ _ (fun j => (hℓ' m j).1)
    have h3 := hcond (dyadicCellWord m (FrostmanDyadic.coord m ℓ))
    have h4 := hN₁ n hn₁
    have h5 : μs * θ * (n:ℝ) ≤ μs * (m:ℝ) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hθm hμs0.le
    have he : (s - μs) * (m:ℝ) = s * m - μs * m := by ring
    rw [← hL] at h4
    linarith
  -- the gain on cell words
  have hG := hgain n hn₀ x ℓ hx hℓ hon hxslope hℓslope
  -- back to grid codes
  have hfin1 := hcond (dyadicCellWord n (FrostmanDyadic.coord n ℓ))
  have hfin2 : (oraclePrefixComplexityNat A (planeGridCode ℓ n) (planeGridCode x n) : ℝ) ≤
      (oraclePrefixComplexityNat A (dyadicCellWord n (FrostmanDyadic.coord n ℓ))
        (planeGridCode x n) : ℝ) + ca := by
    exact_mod_cast hca n ℓ _ (fun j => (hℓ' n j).1)
  have hfin3 : (aℓ:ℝ) ≤ (oracleComplexity A (planeGridCode ℓ n) : ℝ) + 2 * L + cb := by
    have h := hcb n ℓ []
    have := hlogr n le_rfl
    change (aℓ:ℝ) ≤ (oracleComplexity A (planeGridCode ℓ n) : ℝ) + _ + cb at h
    linarith
  have hcb' : cb ≤ |cb| := le_abs_self _
  have hnR : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hRWn : (renWangExponent s t - ε) * (n:ℝ) ≤
      (renWangExponent (s - μs) (t - μt) - ε/2) * (n:ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hnR
  have hK₀L : K₀ + |cb| ≤ (K₀ + |cb|) * L :=
    le_mul_of_one_le_right (by positivity) hL1
  have hcL : (c₀ + 6 + K₀ + |cb|) * L = c₀ * L + 6 * L + (K₀ + |cb|) * L := by ring
  rw [← hL] at hG
  linarith

end Kolmogorov.PointToSet
