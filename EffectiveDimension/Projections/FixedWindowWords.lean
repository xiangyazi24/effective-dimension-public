/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.LineIncidenceGrid
import EffectiveDimension.Projections.DyadicProfileCardinality
import EffectiveDimension.Oracle.ConditionalSymmetry
import EffectiveDimension.Euclidean.ConditionalInputMap

namespace Kolmogorov.PointToSet
open scoped Computability
noncomputable section

/-- The scale-tagged dyadic cell word of a point in the half-open unit-square
chart `[0,1)²`. More generally, the word faithfully encodes the scale and cell
address whenever both signed floor addresses are nonnegative. The definition
is total on the plane: `dyadicCellWord` applies `Int.toNat` to each address,
clamping negative addresses to zero and hence not faithfully encoding signed
cells in general. Csörnyei–Stull (2025), §2.2 and Proposition 3.4. -/
def fwWord (z : PlanePoint) (n : ℕ) : BitString :=
  dyadicCellWord n (FrostmanDyadic.coord n z)

/-- Unconditional oracle-relative prefix complexity of the normalized cell
word `fwWord`. On the half-open unit-square chart (and more generally for
nonnegative addresses) this is the complexity of a faithful scale-tagged
dyadic cell description. For arbitrary `PlanePoint` it is the complexity of
the total, possibly clamped word, not a signed-grid complexity.
Csörnyei–Stull (2025), §2.2 and equation (14). -/
def fwK (A : Set ℕ) (z : PlanePoint) (n : ℕ) : ℝ :=
  (oracleComplexity A (fwWord z n) : ℝ)

/-- Mixed-scale oracle-relative conditional prefix complexity of the output
word `fwWord z m` given the finite condition `fwWord x n`. When both points
are in the half-open unit-square chart, these words faithfully represent their
respective dyadic cells at the indicated scales. Outside that chart this
remains a well-defined conditional complexity of finite words, but negative
addresses in either word are clamped and may not faithfully represent the
signed cell. Csörnyei–Stull (2025), §2.2 and equation (14). -/
def fwC (A : Set ℕ) (z x : PlanePoint) (m n : ℕ) : ℝ :=
  (oraclePrefixComplexityNat A (fwWord z m) (fwWord x n) : ℝ)

/-- The unpadded binary numeral of the naturalized dyadic floor address of
the first graph-parameter coordinate at precision `m`. On the normalized
half-open unit-square parameter chart this is the actual nonnegative slope
address. Negative slope addresses are clamped to zero by `Int.toNat`.
The numeral does not itself encode its precision, which may be supplied
separately. Csörnyei–Stull (2025), Theorem 3.7. -/
def fwSlopeWord (ell : PlanePoint) (m : ℕ) : BitString :=
  natBits ((FrostmanDyadic.coord m ell 0).toNat)

/-- Oracle-relative conditional prefix complexity of the normalized graph-slope
numeral `fwSlopeWord ell m` given the finite point word `fwWord x n`. Its
geometric interpretation uses the half-open unit-square charts for line
parameters and point coordinates; outside them the word encodings may clamp
negative addresses. The definition allows arbitrary precisions `m` and `n`,
without requiring `m ≤ n`. This is not literally the oriented-direction
precision complexity in Csörnyei–Stull (2025), Theorem 3.7: transfer from that
paper's direction convention requires the subsequent chart and precision
comparisons. -/
def fwSlopeC (A : Set ℕ) (ell x : PlanePoint) (m n : ℕ) : ℝ :=
  (oraclePrefixComplexityNat A (fwSlopeWord ell m) (fwWord x n) : ℝ)

private theorem log_one_le (n : ℕ) : 1 ≤ windowLog n := by
  unfold windowLog
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem coord_cube_eq (n : ℕ) (z : PlanePoint) :
    FrostmanDyadic.coord n z = dyadicCubeAddress n z := by
  funext i
  rw [coord_eq_floor_mul]
  unfold dyadicCubeAddress
  rw [mul_comm]

private theorem coarse_word (m n : ℕ) (z : PlanePoint) (hmn : m ≤ n) :
    dyadicCoarseWordDecoder (pairCode (natBits m) (fwWord z n)) =
      fwWord z m := by
  unfold fwWord
  rw [dyadicCoarseWordDecoder_cell, coord_cube_eq n z,
    dyadicAncestorAddress_cubeAddress hmn z, ← coord_cube_eq m z]

private def ancestorPair (m : ℕ) (u : BitString) (_ : BitString) :
    BitString :=
  pairCode (dyadicCoarseWordDecoder (pairCode (natBits m) u)) u

private theorem ancestorPair_computable :
    Computable (fun p : (ℕ × BitString) × BitString =>
      ancestorPair p.1.1 p.1.2 p.2) := by
  have hm : Computable (fun p : (ℕ × BitString) × BitString => p.1.1) :=
    Computable.fst.comp Computable.fst
  have hu : Computable (fun p : (ℕ × BitString) × BitString => p.1.2) :=
    Computable.snd.comp Computable.fst
  have hkey := pairCode_computable.comp ((natBits_computable.comp hm).pair hu)
  exact (pairCode_computable.comp
    ((dyadicCoarseWordDecoder_computable.comp hkey).pair hu)).of_eq
      (fun _ => rfl)

/-- Conditional symmetry of information for a cell and its ancestor,
with a logarithmic loss uniform in the arbitrary finite condition.
This is the chain estimate needed for the sampled profiles in
Csörnyei–Stull (2025), Propositions 3.4 and 3.6. -/
theorem fw_ancestor_conditional_chain (A : Set ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (m n : ℕ) (z : PlanePoint) (w : BitString),
      m ≤ n → InUnitSquare z →
      (oraclePrefixComplexityNat A (fwWord z n)
        (pairCode w (fwWord z m)) : ℝ) +
      (oraclePrefixComplexityNat A (fwWord z m) w : ℝ) ≤
        (oraclePrefixComplexityNat A (fwWord z n) w : ℝ) +
          c * windowLog n := by
  obtain ⟨c₁, hchain⟩ := oracle_string_chain_in_context A
  obtain ⟨c₂, hc₂, hmap⟩ :=
    oracle_output_parameter_condition_map_le A ancestorPair
      ancestorPair_computable
  obtain ⟨B, hB, hlinear⟩ := dyadicCell_conditional_complexity_linear A
  have hBpos : 0 < B + 1 := by linarith
  have hlogB : 0 ≤ Real.logb 2 (B + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  let D : ℝ := max c₁ 0 + c₂ + 2 * Real.logb 2 (B + 1)
  have hD : 0 ≤ D := by
    dsimp [D]
    linarith only [le_max_right c₁ 0, hc₂, hlogB]
  refine ⟨4 + D, by linarith only [hD], ?_⟩
  intro m n z w hmn hz
  have hpair := hmap m (fwWord z n) w
  simp only [ancestorPair, coarse_word m n z hmn] at hpair
  change
    (oraclePrefixComplexityNat A (pairCode (fwWord z m) (fwWord z n)) w : ℝ) ≤
      (oraclePrefixComplexityNat A (fwWord z n) w : ℝ) +
        2 * windowLog m + c₂ at hpair
  have hsym := (hchain w (fwWord z m) (fwWord z n)).2
  have hK := hlinear m (FrostmanDyadic.coord m z) w
    (coord_normalized_of_unit hz m)
  change (oraclePrefixComplexityNat A (fwWord z m) w : ℝ) ≤
    B * ((m : ℝ) + 2) at hK
  have hmR : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hBn : B * ((m : ℝ) + 2) ≤ B * ((n : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hnR : (2 : ℝ) ≤ (n : ℝ) + 2 := by
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hlog :
      Real.logb 2 ((oraclePrefixComplexityNat A (fwWord z m) w : ℝ) + 1) ≤
        Real.logb 2 (B + 1) + windowLog n := by
    calc
      Real.logb 2 ((oraclePrefixComplexityNat A (fwWord z m) w : ℝ) + 1)
          ≤ Real.logb 2 ((B + 1) * ((n : ℝ) + 2)) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
        nlinarith only [hK, hBn, hnR]
      _ = Real.logb 2 (B + 1) + windowLog n := by
        unfold windowLog
        rw [Real.logb_mul hBpos.ne' (by positivity)]
  have hmono := windowLog_mono hmn
  have hconst : c₁ + c₂ + 2 * Real.logb 2 (B + 1) ≤ D := by
    dsimp [D]
    linarith only [le_max_left c₁ 0]
  have hDcost : D ≤ D * windowLog n := by
    calc
      D = D * 1 := by ring
      _ ≤ D * windowLog n := mul_le_mul_of_nonneg_left (log_one_le n) hD
  have htotal : 4 * windowLog n + D * windowLog n =
      (4 + D) * windowLog n := by ring
  linarith only [hsym, hpair, hlog, hmono, hconst, hDcost, htotal]

/-! Nonnegative slope and point addresses allow a particularly short
intercept decoder: the true intercept index is the vertical point
index minus the rounded product of the slope and horizontal indices,
minus a correction of at most three. The point is coarsened first. -/

private def coordNat (z : PlanePoint) (m : ℕ) (i : Fin 2) : ℕ :=
  (FrostmanDyadic.coord m z i).toNat

private theorem coord_nat_bounds {z : PlanePoint} (hz : InUnitSquare z)
    (m : ℕ) (i : Fin 2) :
    (coordNat z m i : ℝ) ≤ z i * (2 : ℝ)^m ∧
      z i * (2 : ℝ)^m < (coordNat z m i : ℝ) + 1 := by
  have hc : (coordNat z m i : ℝ) =
      (FrostmanDyadic.coord m z i : ℝ) := by
    dsimp [coordNat]
    exact_mod_cast Int.toNat_of_nonneg (coord_normalized_of_unit hz m i).1
  rw [hc, coord_eq_floor_mul]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

-- Prove the two decoder identities on abstract numerals first, so that
-- neither the index decision nor the pair decoding has to unfold real floors.
private theorem cell_pair_coord_zero (r a b : ℕ) :
    cellWordCoord (pairCode (natBits r) (pairCode (natBits a) (natBits b))) 0 = a := by
  have hproj (w : BitString) :
      cellWordCoord w 0 = decodeBits (decodeFirst (decodeSecond w)) := by
    simp [cellWordCoord]
  calc
    _ = decodeBits (natBits a) := by
      rw [hproj, decodeSecond_pairCode, decodeFirst_pairCode]
    _ = a := decodeBits_natBits a

private theorem cell_pair_coord_one (r a b : ℕ) :
    cellWordCoord (pairCode (natBits r) (pairCode (natBits a) (natBits b))) 1 = b := by
  have hproj (w : BitString) :
      cellWordCoord w 1 = decodeBits (decodeSecond (decodeSecond w)) := by
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [cellWordCoord, hne, ite_false]
  calc
    _ = decodeBits (natBits b) := by
      rw [hproj, decodeSecond_pairCode, decodeSecond_pairCode]
    _ = b := decodeBits_natBits b

private theorem word_coord_zero (z : PlanePoint) (m : ℕ) :
    cellWordCoord (fwWord z m) 0 = coordNat z m 0 := by
  unfold fwWord dyadicCellWord coordNat
  exact cell_pair_coord_zero m
    (FrostmanDyadic.coord m z 0).toNat (FrostmanDyadic.coord m z 1).toNat

private theorem word_coord_one (z : PlanePoint) (m : ℕ) :
    cellWordCoord (fwWord z m) 1 = coordNat z m 1 := by
  unfold fwWord dyadicCellWord coordNat
  exact cell_pair_coord_one m
    (FrostmanDyadic.coord m z 0).toNat (FrostmanDyadic.coord m z 1).toNat

private theorem nat_div_bounds (v p : ℕ) (hp : 0 < p) :
    ((v / p : ℕ) : ℝ) ≤ (v : ℝ) / (p : ℝ) ∧
      (v : ℝ) / (p : ℝ) < ((v / p : ℕ) : ℝ) + 1 := by
  have heq : ((v / p : ℕ) : ℝ) * (p : ℝ) + ((v % p : ℕ) : ℝ) =
      (v : ℝ) := by
    have h : (v / p) * p + v % p = v := by
      rw [Nat.mul_comm (v / p) p]
      exact Nat.div_add_mod v p
    exact_mod_cast h
  have hmod : ((v % p : ℕ) : ℝ) < (p : ℝ) := by
    exact_mod_cast Nat.mod_lt v hp
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  constructor
  · apply (le_div_iff₀ hpR).2
    linarith only [heq, Nat.cast_nonneg (α := ℝ) (v % p)]
  · apply (div_lt_iff₀ hpR).2
    have he : (((v / p : ℕ) : ℝ) + 1) * (p : ℝ) =
        ((v / p : ℕ) : ℝ) * (p : ℝ) + (p : ℝ) := by ring
    linarith only [heq, hmod, he]

private theorem intercept_offset (x ell : PlanePoint) (m : ℕ)
    (hx : InUnitSquare x) (hl : InUnitSquare ell)
    (hi : x 1 = ell 0 * x 0 + ell 1) :
    ∃ j : ℕ, j < 4 ∧
      coordNat x m 1 -
        (coordNat ell m 0 * coordNat x m 0 / 2^m) - j =
          coordNat ell m 1 := by
  let a := coordNat ell m 0
  let b := coordNat ell m 1
  let u := coordNat x m 0
  let v := coordNat x m 1
  let q : ℕ := a * u / 2^m
  let P : ℝ := (2 : ℝ)^m
  have hP : 0 < P := by dsimp [P]; positivity
  have ha : (a : ℝ) ≤ ell 0 * P ∧ ell 0 * P < (a : ℝ) + 1 :=
    coord_nat_bounds hl m 0
  have hb : (b : ℝ) ≤ ell 1 * P ∧ ell 1 * P < (b : ℝ) + 1 :=
    coord_nat_bounds hl m 1
  have hu : (u : ℝ) ≤ x 0 * P ∧ x 0 * P < (u : ℝ) + 1 :=
    coord_nat_bounds hx m 0
  have hv : (v : ℝ) ≤ x 1 * P ∧ x 1 * P < (v : ℝ) + 1 :=
    coord_nat_bounds hx m 1
  have hq : (q : ℝ) ≤ (a : ℝ) * (u : ℝ) / P ∧
      (a : ℝ) * (u : ℝ) / P < (q : ℝ) + 1 := by
    simpa only [q, P, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      nat_div_bounds (a * u) (2^m) (by positivity)
  have hA0 : 0 ≤ (a : ℝ) / P := by positivity
  have hA1 : (a : ℝ) / P ≤ 1 := by
    apply (div_le_iff₀ hP).2
    rw [one_mul]
    exact ha.1.trans (by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hl 0).2.le hP.le)
  have hE0 : 0 ≤ (ell 0 * P - (a : ℝ)) * x 0 :=
    mul_nonneg (sub_nonneg.mpr ha.1) (hx 0).1
  have hE1 : (ell 0 * P - (a : ℝ)) * x 0 ≤ 1 := by
    calc
      (ell 0 * P - (a : ℝ)) * x 0 ≤ 1 * x 0 :=
        mul_le_mul_of_nonneg_right (by linarith only [ha.2]) (hx 0).1
      _ ≤ 1 := by simpa only [one_mul] using (hx 0).2.le
  have hF0 : 0 ≤ ((a : ℝ) / P) * (x 0 * P - (u : ℝ)) :=
    mul_nonneg hA0 (sub_nonneg.mpr hu.1)
  have hF1 : ((a : ℝ) / P) * (x 0 * P - (u : ℝ)) ≤ 1 := by
    calc
      ((a : ℝ) / P) * (x 0 * P - (u : ℝ)) ≤
          1 * (x 0 * P - (u : ℝ)) :=
        mul_le_mul_of_nonneg_right hA1 (sub_nonneg.mpr hu.1)
      _ ≤ 1 := by linarith only [hu.2]
  have heq : ell 0 * x 0 * P =
      (a : ℝ) * (u : ℝ) / P +
        (ell 0 * P - (a : ℝ)) * x 0 +
        ((a : ℝ) / P) * (x 0 * P - (u : ℝ)) := by
    field_simp [hP.ne']; ring
  have hprodlo : (q : ℝ) ≤ ell 0 * x 0 * P := by
    linarith only [hq.1, hE0, hF0, heq]
  have hprodhi : ell 0 * x 0 * P < (q : ℝ) + 3 := by
    linarith only [hq.2, hE1, hF1, heq]
  have hiP : x 1 * P = ell 0 * x 0 * P + ell 1 * P := by
    rw [hi]
    ring
  have hlo : (b : ℝ) + (q : ℝ) < (v : ℝ) + 1 := by
    linarith only [hb.1, hprodlo, hiP, hv.2]
  have hhi : (v : ℝ) < (b : ℝ) + (q : ℝ) + 4 := by
    linarith only [hb.2, hprodhi, hiP, hv.1]
  have hloN : b + q < v + 1 := by exact_mod_cast hlo
  have hhiN : v < b + q + 4 := by exact_mod_cast hhi
  change ∃ j : ℕ, j < 4 ∧ v - q - j = b
  exact ⟨v - (b + q), by omega, by omega⟩

private def slopeLineDecoder (r : ℕ) (s w : BitString) : BitString :=
  let m := r / 4
  let j := r % 4
  let p := dyadicCoarseWordDecoder (pairCode (natBits m) w)
  let u := cellWordCoord p 0
  let v := cellWordCoord p 1
  let b := v - (decodeBits s * u / 2^m) - j
  pairCode (natBits m) (pairCode s (natBits b))

private theorem cellCoord_computable (i : Fin 2) :
    Computable (fun w : BitString => cellWordCoord w i) := by
  by_cases hi : i = 0
  · exact (decodeBits_computable.comp
        (decodeFirst_computable.comp decodeSecond_computable)).of_eq
      (fun w => by simp [cellWordCoord, hi])
  · exact (decodeBits_computable.comp
        (decodeSecond_computable.comp decodeSecond_computable)).of_eq
      (fun w => by simp [cellWordCoord, hi])

private theorem slopeLineDecoder_computable :
    Computable (fun p : (ℕ × BitString) × BitString =>
      slopeLineDecoder p.1.1 p.1.2 p.2) := by
  have hr : Computable (fun p : (ℕ × BitString) × BitString => p.1.1) :=
    Computable.fst.comp Computable.fst
  have hs : Computable (fun p : (ℕ × BitString) × BitString => p.1.2) :=
    Computable.snd.comp Computable.fst
  have hw : Computable (@Prod.snd (ℕ × BitString) BitString) :=
    Computable.snd
  have hm := Computable₂.comp Primrec.nat_div.to_comp hr (Computable.const 4)
  have hj := Computable₂.comp Primrec.nat_mod.to_comp hr (Computable.const 4)
  have hp := dyadicCoarseWordDecoder_computable.comp
    (pairCode_computable.comp ((natBits_computable.comp hm).pair hw))
  have hu := (cellCoord_computable 0).comp hp
  have hv := (cellCoord_computable 1).comp hp
  have ha := decodeBits_computable.comp hs
  have hmul := Computable₂.comp Primrec.nat_mul.to_comp ha hu
  have hdiv := Computable₂.comp Primrec.nat_div.to_comp hmul
    (Kolmogorov.comp_pow.comp hm)
  have hsub := Computable₂.comp Primrec.nat_sub.to_comp hv hdiv
  have hb := Computable₂.comp Primrec.nat_sub.to_comp hsub hj
  have hcoords := pairCode_computable.comp
    (hs.pair (natBits_computable.comp hb))
  exact (pairCode_computable.comp
    ((natBits_computable.comp hm).pair hcoords)).of_eq (fun _ => rfl)

private theorem slopeLineDecoder_spec (x ell : PlanePoint) (m n : ℕ)
    (hx : InUnitSquare x) (hl : InUnitSquare ell)
    (hi : x 1 = ell 0 * x 0 + ell 1) (hmn : m ≤ n) :
    ∃ j : ℕ, j < 4 ∧
      slopeLineDecoder (4*m+j) (fwSlopeWord ell m) (fwWord x n) =
        fwWord ell m := by
  obtain ⟨j, hj, hcor⟩ := intercept_offset x ell m hx hl hi
  have hm : (4*m+j)/4 = m := by omega
  have hj' : (4*m+j)%4 = j := by omega
  refine ⟨j, hj, ?_⟩
  unfold slopeLineDecoder
  simp only [hm, hj', coarse_word m n x hmn, word_coord_zero, word_coord_one]
  have ha : decodeBits (fwSlopeWord ell m) = coordNat ell m 0 :=
    decodeBits_natBits (coordNat ell m 0)
  calc
    _ = pairCode (natBits m)
        (pairCode (fwSlopeWord ell m) (natBits (coordNat ell m 1))) := by
      rw [ha, hcor]
    _ = fwWord ell m := rfl

/-- For an incident point and graph line in the unit square, the point
cell at precision n and the slope numeral at precision m ≤ n determine
the full line cell up to a scale header and bounded intercept advice.
Csörnyei–Stull (2025), Theorem 3.7, equation (14). -/
theorem fw_line_slope_cost (A : Set ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (x ell : PlanePoint) (m n : ℕ),
      InUnitSquare x → InUnitSquare ell →
      x 1 = ell 0 * x 0 + ell 1 → m ≤ n →
      fwC A ell x m n ≤ fwSlopeC A ell x m n + c * windowLog n := by
  obtain ⟨C, hC, hmap⟩ :=
    oracle_output_parameter_condition_map_le A slopeLineDecoder
      slopeLineDecoder_computable
  refine ⟨C + 6, by positivity, ?_⟩
  intro x ell m n hx hl hi hmn
  obtain ⟨j, hj, hd⟩ := slopeLineDecoder_spec x ell m n hx hl hi hmn
  have h := hmap (4*m+j) (fwSlopeWord ell m) (fwWord x n)
  rw [hd] at h
  change fwC A ell x m n ≤ fwSlopeC A ell x m n +
    2 * Real.logb 2 (((4*m+j : ℕ) : ℝ) + 2) + C at h
  have hr : (((4*m+j : ℕ) : ℝ) + 2) ≤ 4 * ((n : ℝ) + 2) := by
    exact_mod_cast (show 4*m+j+2 ≤ 4*(n+2) by omega)
  have hlog : Real.logb 2 (((4*m+j : ℕ) : ℝ) + 2) ≤
      2 + windowLog n := by
    calc
      Real.logb 2 (((4*m+j : ℕ) : ℝ) + 2) ≤
          Real.logb 2 (4 * ((n : ℝ) + 2)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hr
      _ = 2 + windowLog n := by
        have hfour : Real.logb 2 (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ)^2 by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; norm_num
        rw [Real.logb_mul (by norm_num) (by positivity), hfour, windowLog]
  have hcost : C + 4 ≤ (C + 4) * windowLog n := by
    calc
      C + 4 = (C + 4) * 1 := by ring
      _ ≤ (C + 4) * windowLog n :=
        mul_le_mul_of_nonneg_left (log_one_le n) (by positivity)
  have he : (C + 6) * windowLog n =
      (C + 4) * windowLog n + 2 * windowLog n := by ring
  linarith only [h, hlog, hcost, he]

/-- The slope numeral is a computable projection of the line word, so its
conditional prefix complexity is at most the conditional line-word complexity
plus a constant. The unit-square premise records the normalized chart used
in the fixed-window formalization of Theorem 3.7; the word projection itself
works for every line word of the specified form, without that premise.
Csörnyei–Stull (2025), equation (14). -/
theorem fw_slope_le_line (A : Set ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (x ell : PlanePoint) (m n : ℕ),
      InUnitSquare ell →
      fwSlopeC A ell x m n ≤ fwC A ell x m n + c := by
  obtain ⟨c, hc⟩ := oracle_output_map_le A
    (fun w => decodeFirst (decodeSecond w))
    (decodeFirst_computable.comp decodeSecond_computable)
  refine ⟨(c : ℝ), Nat.cast_nonneg _, ?_⟩
  intro x ell m n hl
  have hcoord : ((cellWordCoord (fwWord ell m) 0 : ℕ) : ℤ) =
      FrostmanDyadic.coord m ell 0 := by
    rw [word_coord_zero]
    exact Int.toNat_of_nonneg (coord_normalized_of_unit hl m 0).1
  have hproj : decodeFirst (decodeSecond (fwWord ell m)) =
      fwSlopeWord ell m := by
    have h := congrArg Int.toNat hcoord
    simp only [Int.toNat_natCast] at h
    calc
      decodeFirst (decodeSecond (fwWord ell m)) =
          natBits (cellWordCoord (fwWord ell m) 0) := by
        rw [word_coord_zero]
        simp only [fwWord, dyadicCellWord, decodeFirst_pairCode,
          decodeSecond_pairCode, coordNat]
      _ = fwSlopeWord ell m := congrArg natBits h
  have h := hc (fwWord ell m) (fwWord x n)
  rw [hproj] at h
  unfold fwSlopeC fwC
  exact_mod_cast h

/-- A finite point condition can be ignored at constant cost.
Csörnyei–Stull (2025), §2.2 and Theorem 3.7. -/
theorem fw_ignore_condition (A : Set ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (x ell : PlanePoint) (m n : ℕ),
      fwC A ell x m n ≤ fwK A ell m + c := by
  obtain ⟨c, hc⟩ := oracle_condition_map_le A
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  refine ⟨(c : ℝ), Nat.cast_nonneg _, ?_⟩
  intro x ell m n
  unfold fwC fwK oracleComplexity
  exact_mod_cast hc (fwWord ell m) (fwWord x n)

/-- At scale zero the slope of a unit-square line has the zero address,
whose complexity is uniformly bounded under all finite conditions.
Csörnyei–Stull (2025), Theorem 3.7, window normalization. -/
theorem fw_slope_zero (A : Set ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (x ell : PlanePoint) (n : ℕ),
      InUnitSquare ell → fwSlopeC A ell x 0 n ≤ c := by
  obtain ⟨c, hc⟩ := oracle_condition_map_le A
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  refine ⟨(oracleComplexity A (natBits 0) : ℝ) + (c : ℝ), by positivity, ?_⟩
  intro x ell n hl
  have hzero : FrostmanDyadic.coord 0 ell 0 = 0 := by
    have h := coord_normalized_of_unit hl 0 0
    simp only [pow_zero] at h
    omega
  have hs : fwSlopeWord ell 0 = natBits 0 :=
    congrArg (fun q : ℤ => natBits q.toNat) hzero
  unfold fwSlopeC
  rw [hs]
  unfold oracleComplexity
  exact_mod_cast hc (natBits 0) (fwWord x n)

end
end Kolmogorov.PointToSet
