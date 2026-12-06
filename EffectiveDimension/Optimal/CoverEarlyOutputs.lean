/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.CoverDimensionLower
import EffectiveDimension.Optimal.CoverDimensionUpper
import EffectiveDimension.Optimal.CoverLoss
import EffectiveDimension.Optimal.CHNonoptimalSetOracle
import EffectiveDimension.Optimal.CHNonoptimalSetBounds
import EffectiveDimension.Optimal.CoverSplice
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Early outputs of finite-word hitting tables

At every matching row the initial word of the given stream can be
decoded from two literal table coordinates and the table-bit oracle.
The cost of supplying these coordinates is logarithmic in the table
endpoint. The cumulative table length is bounded by the Stull
endpoint, which is linearly comparable with the block length on all
sufficiently late rows. Along infinitely many matching rows the
resulting prefix complexity is therefore sublinear.

The comparison with Euclidean precision complexity uses the canonical
binary expansion convention. All constants in the description bound
are chosen before the matching row.

Reference: D. M. Stull, Optimal Oracles for Point-to-Set Principles,
Lemmas 18--20 and the finite-word table argument.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

/-- Recover a finite table substring by supplying its endpoints.
Stull, Lemmas 18--20. -/
private def coverEarlyOutputDecoder
    (W : ℕ → Bool) (xs : List BitString) : BitString :=
  (binaryPrefix W (decodeBits (xs.getD 1 []))).drop
    (decodeBits (xs.getD 0 []))

/-- Dropping a supplied initial segment from a finite word is
computable. Stull, Lemma 20. -/
private def coverEarlyOutputDrop (z : ℕ × BitString) : BitString :=
  z.2.drop z.1

/-- The substring decoder is computable relative to every oracle
computing the bit oracle of the table. Stull, Lemmas 18--20. -/
private theorem coverEarlyOutputDecoder_computableIn
    (W : ℕ → Bool) (B : Set ℕ)
    (hW : charOracle (stullBitOracle W) ≤ᵀ charOracle B) :
    ComputableIn {charOracle B} (coverEarlyOutputDecoder W) := by
  have hfirst := ((Primrec.list_getD ([] : BitString)).comp
    Primrec.id (Primrec.const 0)).to_comp
  have hlast := ((Primrec.list_getD ([] : BitString)).comp
    Primrec.id (Primrec.const 1)).to_comp
  have hstart := decodeBits_computable.comp hfirst
  have hend := decodeBits_computable.comp hlast
  have hWprefix := (stullBitOracle_prefix_computableIn W B hW).comp
    hend.computableIn
  have hdrop : Computable coverEarlyOutputDrop := by
    have h := Primrec.list_drop.to_comp.comp
      (Computable.fst : Computable (@Prod.fst ℕ BitString))
      (Computable.snd : Computable (@Prod.snd ℕ BitString))
    exact h.of_eq fun _ => rfl
  have hresult := hdrop.computableIn.comp
    (hstart.computableIn.pair hWprefix)
  exact hresult.of_eq fun _ => rfl

/-- A list of the values of a function on the first n natural
numbers agrees with its finite-indexed representation.
Stull, Lemma 18, finite-word convention. -/
private theorem coverEarlyOfFn_eq_map_range
    {α : Type*} (n : ℕ) (f : ℕ → α) :
    List.ofFn (fun i : Fin n => f i.val) =
      (List.range n).map f := by
  apply List.ext_getElem <;> simp

/-- A binary prefix splits into the first a digits and the following
b-a digits. Stull, Lemma 18. -/
private theorem coverEarlyPrefix_range_split
    (w : ℕ → Bool) (a b : ℕ) (hab : a ≤ b) :
    binaryPrefix w b =
      binaryPrefix w a ++
        (List.range (b - a)).map (fun i => w (a + i)) := by
  unfold binaryPrefix
  calc
    (List.range b).map w =
        (List.range (a + (b - a))).map w := by
          rw [Nat.add_sub_of_le hab]
    _ = (List.range a).map w ++
        (List.range (b - a)).map (fun i => w (a + i)) := by
          rw [List.range_add, List.map_append, List.map_map]
          rfl

/-- If row n matches the initial word of y, the table substring
between its literal coordinates is exactly that initial word.
Stull, Lemma 18. -/
private theorem coverEarlyOutputDecoder_hit
    (s : ℝ) (W y : ℕ → Bool) (n : ℕ)
    (hhit :
      tableBlock (coverBlockLength s) W n =
        tableInitialWord y (coverBlockLength s n)) :
    coverEarlyOutputDecoder W
      [natBits (tableBlockStart (coverBlockLength s) n),
       natBits (tableBlockStart (coverBlockLength s) (n + 1))] =
      binaryPrefix y (coverBlockLength s n) := by
  let a : ℕ := tableBlockStart (coverBlockLength s) n
  let b : ℕ := tableBlockStart (coverBlockLength s) (n + 1)
  have hba : b = a + coverBlockLength s n := rfl
  have hab : a ≤ b := by omega
  have hsplit := coverEarlyPrefix_range_split W a b hab
  have hlength : b - a = coverBlockLength s n := by omega
  have hdrop :
      (binaryPrefix W b).drop a =
        (List.range (coverBlockLength s n)).map
          (fun i => W (a + i)) := by
    rw [hsplit]
    rw [List.drop_left' (by simp only [binaryPrefix_length])]
    rw [hlength]
  have htableW :
      tableBlock (coverBlockLength s) W n =
        (List.range (coverBlockLength s n)).map
          (fun i => W (a + i)) := by
    simpa only [tableBlock, a] using
      (coverEarlyOfFn_eq_map_range
        (coverBlockLength s n) (fun i => W (a + i)))
  have htableY :
      tableInitialWord y (coverBlockLength s n) =
        binaryPrefix y (coverBlockLength s n) := by
    simpa only [tableInitialWord, binaryPrefix] using
      (coverEarlyOfFn_eq_map_range (coverBlockLength s n) y)
  have htable :
      (List.range (coverBlockLength s n)).map
          (fun i => W (a + i)) =
        binaryPrefix y (coverBlockLength s n) := by
    calc
      _ = tableBlock (coverBlockLength s) W n :=
        htableW.symm
      _ = tableInitialWord y (coverBlockLength s n) := hhit
      _ = binaryPrefix y (coverBlockLength s n) := htableY
  have hdecoder :
      coverEarlyOutputDecoder W [natBits a, natBits b] =
        (binaryPrefix W b).drop a := by
    have h0 : decodeBits ([natBits a, natBits b].getD 0 []) = a := by
      exact decodeBits_natBits a
    have h1 : decodeBits ([natBits a, natBits b].getD 1 []) = b := by
      exact decodeBits_natBits b
    unfold coverEarlyOutputDecoder
    rw [h0, h1]
  simpa only [a, b] using hdecoder.trans (hdrop.trans htable)

/-- The cumulative number of table coordinates preceding block n
does not exceed the left endpoint of the Stull interval.
Stull, Lemma 18, disjoint intervals. -/
private theorem coverTableStart_le_stullStart
    {s : ℝ} (hs : 0 < s) (hsone : s < 1) (n : ℕ) :
    tableBlockStart (coverBlockLength s) n ≤
      stullBlockStart s n := by
  induction n with
  | zero =>
      simp [tableBlockStart, stullBlockStart]
  | succ n ih =>
      have hab : stullBlockStart s n ≤ stullBlockEnd s n :=
        stullBlockStart_le_end hs hsone n
      have hlen :
          coverBlockLength s n =
            stullBlockEnd s n - stullBlockStart s n := rfl
      have hsum :
          tableBlockStart (coverBlockLength s) n +
              coverBlockLength s n ≤ stullBlockEnd s n := by
        rw [hlen]
        omega
      calc
        tableBlockStart (coverBlockLength s) (n + 1) =
            tableBlockStart (coverBlockLength s) n +
              coverBlockLength s n := rfl
        _ ≤ stullBlockEnd s n := hsum
        _ ≤ stullBlockStart s (n + 1) :=
          (stullBlockEnd_lt_start_succ hs hsone n).le

/-- The table-coordinate endpoint of row n is at most the right
endpoint of Stull's corresponding copying interval.
Stull, Lemma 18. -/
private theorem coverTableEnd_le_stullEnd
    {s : ℝ} (hs : 0 < s) (hsone : s < 1) (n : ℕ) :
    tableBlockStart (coverBlockLength s) (n + 1) ≤
      stullBlockEnd s n := by
  have hstart := coverTableStart_le_stullStart hs hsone n
  have hab := stullBlockStart_le_end hs hsone n
  have hlen :
      coverBlockLength s n =
        stullBlockEnd s n - stullBlockStart s n := rfl
  have hsum :
      tableBlockStart (coverBlockLength s) n +
        coverBlockLength s n ≤ stullBlockEnd s n := by
    rw [hlen]
    omega
  calc
    tableBlockStart (coverBlockLength s) (n + 1) =
        tableBlockStart (coverBlockLength s) n +
          coverBlockLength s n := rfl
    _ ≤ stullBlockEnd s n := hsum

/-- At every matching row the initial donor word has a logarithmic
description from the table oracle and the two integer endpoints.
The coefficient and additive constant are independent of the row.
Stull, Lemmas 18--20. -/
private theorem coverEarlyOutput_prefix_complexity_at_hit
    {s : ℝ} (B : Set ℕ) (W y : ℕ → Bool)
    (hW : charOracle (stullBitOracle W) ≤ᵀ charOracle B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      tableBlock (coverBlockLength s) W n =
        tableInitialWord y (coverBlockLength s n) →
      (oracleComplexity B
        (binaryPrefix y (coverBlockLength s n)) : ℝ) ≤
        C * Real.logb 2
          ((tableBlockStart (coverBlockLength s) (n + 1) : ℝ) + 2) + C := by
  obtain ⟨cDecode, hDecode⟩ :=
    oracle_tuple_bounds_composition B 2
      (fun xs => Part.some (coverEarlyOutputDecoder W xs))
      (coverEarlyOutputDecoder_computableIn W B hW).partrecIn
  obtain ⟨cNat, hNat⟩ := oracleNatComplexity_log_bound B
  let C : ℝ := 6 + 2 * |cNat| + (cDecode : ℝ)
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hCoeff : (4 : ℝ) ≤ C := by
    dsimp only [C]
    have hdecodeNonneg : (0 : ℝ) ≤ (cDecode : ℝ) :=
      Nat.cast_nonneg _
    linarith only [abs_nonneg cNat, hdecodeNonneg]
  have hConst : 2 * cNat + (cDecode : ℝ) ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self cNat]
  refine ⟨C, hC, ?_⟩
  intro n hmatch
  let a : ℕ := tableBlockStart (coverBlockLength s) n
  let b : ℕ := tableBlockStart (coverBlockLength s) (n + 1)
  have hword :
      coverEarlyOutputDecoder W [natBits a, natBits b] =
        binaryPrefix y (coverBlockLength s n) :=
    coverEarlyOutputDecoder_hit s W y n hmatch
  have hout :
      binaryPrefix y (coverBlockLength s n) ∈
        Part.some (coverEarlyOutputDecoder W [natBits a, natBits b]) := by
    rw [hword]
    exact Part.mem_some _
  have hcode := hDecode [natBits a, natBits b]
    (binaryPrefix y (coverBlockLength s n)) (by simp) hout
  simp only [List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero] at hcode
  have hba : b = a + coverBlockLength s n := rfl
  have hab : a ≤ b := by omega
  have hNatA := hNat a
  have hNatB := hNat b
  have hlogA :
      Real.logb 2 ((a : ℝ) + 1) ≤
        Real.logb 2 ((b : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast (show a + 1 ≤ b + 2 by omega)
  have hlogB :
      Real.logb 2 ((b : ℝ) + 1) ≤
        Real.logb 2 ((b : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    linarith
  have hlogNonneg :
      0 ≤ Real.logb 2 ((b : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num)
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
    linarith
  have hcodeReal :
      (oracleComplexity B
        (binaryPrefix y (coverBlockLength s n)) : ℝ) ≤
        (oracleNatComplexity B a : ℝ) +
          (oracleNatComplexity B b : ℝ) + (cDecode : ℝ) := by
    exact_mod_cast hcode
  have hA :
      (oracleNatComplexity B a : ℝ) ≤
        2 * Real.logb 2 ((a : ℝ) + 1) + cNat := by
    simpa only [oracleNatComplexity] using hNatA
  have hB :
      (oracleNatComplexity B b : ℝ) ≤
        2 * Real.logb 2 ((b : ℝ) + 1) + cNat := by
    simpa only [oracleNatComplexity] using hNatB
  have hPrefix :
      (oracleComplexity B
        (binaryPrefix y (coverBlockLength s n)) : ℝ) ≤
        4 * Real.logb 2 ((b : ℝ) + 2) +
          2 * cNat + (cDecode : ℝ) := by
    linarith only [hcodeReal, hA, hB, hlogA, hlogB]
  have hScale :
      4 * Real.logb 2 ((b : ℝ) + 2) ≤
        C * Real.logb 2 ((b : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right hCoeff hlogNonneg
  have hTotal :
      (oracleComplexity B
        (binaryPrefix y (coverBlockLength s n)) : ℝ) ≤
        C * Real.logb 2 ((b : ℝ) + 2) + C := by
    linarith only [hPrefix, hScale, hConst]
  simpa only [b] using hTotal

/-- An unbounded sequence of prefixes with logarithmic complexity
forces the lower Euclidean point dimension to vanish, for a
canonical binary expansion. Stull, Lemma 19. -/
theorem coverStream_dimension_zero_of_prefix_sublinear
    (B : Set ℕ) (y : ℕ → Bool)
    (hy : HasCanonicalBinaryExpansion y)
    (length : ℕ → ℕ) (hlength : Tendsto length atTop atTop)
    (hcost : ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ,
        (oracleComplexity B (binaryPrefix y (length n)) : ℝ) ≤
          C * Real.logb 2 ((length n : ℝ) + 2) + C) :
    (staticPointDimensions (euclideanPresentation 1) B
      (coverBinaryPoint y)).1 = 0 := by
  obtain ⟨C, hC, hprefix⟩ := hcost
  obtain ⟨C₁, hC₁, hEquiv⟩ := stullBinaryPrefix_precision_equiv B
  let D : ℝ := C + C₁ + 1
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hrate :
      Tendsto (fun n : ℕ =>
        (D * Real.logb 2 ((length n : ℝ) + 2) + D) /
          (length n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (coverLogarithmicQuotient_tendsto_zero D D).comp hlength
  have hnorm :
      ∀ᶠ n : ℕ in atTop,
        normalizedPrecisionComplexity (euclideanPresentation 1) B
          (coverBinaryPoint y) (dyadicRadius (length n)) ≤
        ENNReal.ofReal
          ((D * Real.logb 2 ((length n : ℝ) + 2) + D) /
            (length n : ℝ)) := by
    filter_upwards [hlength.eventually (eventually_ge_atTop 1)] with n hn
    rw [normalizedPrecisionComplexity_dyadicRadius_eq_ofReal_div
      (euclideanPresentation 1) B (coverBinaryPoint y)
      (length n) hn]
    have hEq := (abs_le.mp (hEquiv y hy (length n) hn)).1
    have hUpper :
        (precisionComplexityNat (euclideanPresentation 1) B
          (coverBinaryPoint y) (dyadicRadius (length n)) : ℝ) ≤
          D * Real.logb 2 ((length n : ℝ) + 2) + D := by
      dsimp only [coverBinaryPoint] at hEq ⊢
      have hp := hprefix n
      have hlogNonneg :
          0 ≤ Real.logb 2 ((length n : ℝ) + 2) := by
        apply Real.logb_nonneg (by norm_num)
        have hn0 : (0 : ℝ) ≤ (length n : ℝ) := Nat.cast_nonneg _
        linarith
      have hCD : C + C₁ ≤ D := by
        dsimp only [D]
        linarith
      have hScale :=
        mul_le_mul_of_nonneg_right hCD hlogNonneg
      linarith only [hEq, hp, hScale, hCD]
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right hUpper
      (Nat.cast_nonneg (length n))
  have hdim :
      (staticPointDimensions (euclideanPresentation 1) B
        (coverBinaryPoint y)).1 ≤ 0 := by
    rw [dimension_along_scales
      (euclideanPresentation 1) B (coverBinaryPoint y)
      dyadicRadius dyadicRadius_pos
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num))
      tendsto_log_dyadicRadius_succ_div]
    calc
      _ ≤ liminf (fun n : ℕ =>
          normalizedPrecisionComplexity (euclideanPresentation 1) B
            (coverBinaryPoint y) (dyadicRadius (length n))) atTop :=
        hlength.liminf_le_liminf_comp
      _ ≤ liminf (fun n : ℕ =>
          ENNReal.ofReal
            ((D * Real.logb 2 ((length n : ℝ) + 2) + D) /
              (length n : ℝ))) atTop :=
        liminf_le_liminf hnorm
      _ = 0 := by
        simpa only [ENNReal.ofReal_zero] using
          (ENNReal.tendsto_ofReal hrate).liminf_eq
  exact le_antisymm hdim bot_le

/-- A selected hitting row strictly exceeds its search threshold.
Stull, Lemma 18. -/
noncomputable def coverEarlyHitIndex
    (s : ℝ) (W y : ℕ → Bool)
    (hhit : ∀ N : ℕ, ∃ n > N,
      tableBlock (coverBlockLength s) W n =
        tableInitialWord y (coverBlockLength s n))
    (m : ℕ) : ℕ :=
  Classical.choose (hhit m)

/-- Every chosen hitting index strictly exceeds its selection
threshold. Stull, Lemma 18. -/
theorem coverEarlyHitIndex_gt
    (s : ℝ) (W y : ℕ → Bool)
    (hhit : ∀ N : ℕ, ∃ n > N,
      tableBlock (coverBlockLength s) W n =
        tableInitialWord y (coverBlockLength s n))
    (m : ℕ) :
    m < coverEarlyHitIndex s W y hhit m :=
  (Classical.choose_spec (hhit m)).1

/-- A table hitting arbitrarily late prefixes of a canonical binary
stream makes the associated point have lower dimension zero
relative to the base oracle joined with the table-bit oracle.
Stull, Lemmas 18--20. -/
theorem coverStream_dimension_zero_of_hit
    (s : ℝ) (hs : 0 < s) (hsone : s < 1)
    (A : Set ℕ) (W y : ℕ → Bool)
    (hy : HasCanonicalBinaryExpansion y)
    (hhit : ∀ N : ℕ, ∃ n > N,
      tableBlock (coverBlockLength s) W n =
        tableInitialWord y (coverBlockLength s n)) :
    (staticPointDimensions (euclideanPresentation 1)
      (oracleJoin A (stullBitOracle W))
      (coverBinaryPoint y)).1 = 0 := by
  let B : Set ℕ := oracleJoin A (stullBitOracle W)
  have hden : 0 < 1 - s := by linarith
  have hthreshold :
      ∀ᶠ n : ℕ in atTop,
        (2 / (1 - s) : ℝ) ≤ (stullBlockEnd s n : ℝ) :=
    (stullBlockEnd_real_tendsto_atTop hs hsone).eventually_ge_atTop
      (2 / (1 - s))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hthreshold
  let k : ℕ → ℕ :=
    fun m => coverEarlyHitIndex s W y hhit (m + N₀)
  let length : ℕ → ℕ := fun m => coverBlockLength s (k m)
  have hkLower (m : ℕ) : m + N₀ < k m := by
    simpa only [k] using
      (coverEarlyHitIndex_gt s W y hhit (m + N₀))
  have hk : Tendsto k atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop N] with m hm
    have hkm := hkLower m
    omega
  have hlength : Tendsto length atTop atTop :=
    (coverBlockLength_tendsto_atTop hs hsone).comp hk
  have hW :
      charOracle (stullBitOracle W) ≤ᵀ charOracle B :=
    oracle_joins_right A (stullBitOracle W)
  obtain ⟨C, hC, hprefix⟩ :=
    coverEarlyOutput_prefix_complexity_at_hit (s := s) B W y hW
  have hratioNonneg : (0 : ℝ) ≤ 2 / (1 - s) :=
    div_nonneg (by norm_num) hden.le
  have hKone : (1 : ℝ) ≤ 2 / (1 - s) + 2 := by
    linarith only [hratioNonneg]
  have hlogConstant :
      0 ≤ Real.logb 2 (2 / (1 - s) + 2) :=
    Real.logb_nonneg (by norm_num) hKone
  have hcost :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ m : ℕ,
        (oracleComplexity B (binaryPrefix y (length m)) : ℝ) ≤
          D * Real.logb 2 ((length m : ℝ) + 2) + D := by
    let D : ℝ :=
      C * (Real.logb 2 (2 / (1 - s) + 2) + 2) + 1
    have hD : 0 ≤ D := by
      dsimp only [D]
      nlinarith only [hC, hlogConstant, mul_nonneg hC hlogConstant]
    refine ⟨D, hD, ?_⟩
    intro m
    have hmatch :
        tableBlock (coverBlockLength s) W (k m) =
          tableInitialWord y (coverBlockLength s (k m)) := by
      simpa only [k, coverEarlyHitIndex] using
        (Classical.choose_spec (hhit (m + N₀))).2
    have hp := hprefix (k m) hmatch
    have htableEnd := coverTableEnd_le_stullEnd hs hsone (k m)
    have hlogMono :
        Real.logb 2
          ((tableBlockStart (coverBlockLength s) (k m + 1) : ℝ) + 2) ≤
        Real.logb 2 ((stullBlockEnd s (k m) : ℝ) + 2) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      exact_mod_cast (show
        tableBlockStart (coverBlockLength s) (k m + 1) + 2 ≤
          stullBlockEnd s (k m) + 2 by omega)
    have hLenLower :
        (1 - s) * (stullBlockEnd s (k m) : ℝ) - 1 ≤
          (coverBlockLength s (k m) : ℝ) := by
      have hab := stullBlockStart_le_end hs hsone (k m)
      have hfloor := stullBlock_floor_bounds hs (k m)
      have hLenEq :
          (coverBlockLength s (k m) : ℝ) =
            (stullBlockEnd s (k m) : ℝ) -
              (stullBlockStart s (k m) : ℝ) := by
        dsimp only [coverBlockLength]
        exact Nat.cast_sub hab
      rw [hLenEq]
      nlinarith only [hfloor.2, hsone]
    have hlarge :
        2 / (1 - s) ≤ (stullBlockEnd s (k m) : ℝ) :=
      hN₀ (k m) (by have hkm := hkLower m; omega)
    have hmul :
        2 ≤ (1 - s) * (stullBlockEnd s (k m) : ℝ) := by
      have hraw := (div_le_iff₀ hden).mp hlarge
      nlinarith only [hraw]
    have hdouble :
        (1 - s) * (stullBlockEnd s (k m) : ℝ) ≤
          2 * (coverBlockLength s (k m) : ℝ) := by
      linarith only [hLenLower, hmul]
    have hEndOverLength :
        (stullBlockEnd s (k m) : ℝ) ≤
          (2 / (1 - s)) * (coverBlockLength s (k m) : ℝ) := by
      calc
        (stullBlockEnd s (k m) : ℝ) ≤
            (2 * (coverBlockLength s (k m) : ℝ)) / (1 - s) := by
              apply (le_div_iff₀ hden).2
              nlinarith only [hdouble]
        _ = (2 / (1 - s)) *
              (coverBlockLength s (k m) : ℝ) := by ring
    have hscale :
        (stullBlockEnd s (k m) : ℝ) + 2 ≤
          (2 / (1 - s) + 2) *
            ((coverBlockLength s (k m) : ℝ) + 2) := by
      have hbnd :
          (stullBlockEnd s (k m) : ℝ) + 2 ≤
            (2 / (1 - s)) * (coverBlockLength s (k m) : ℝ) + 2 :=
        add_le_add hEndOverLength (le_refl (2 : ℝ))
      have hroom :
          (2 / (1 - s)) * (coverBlockLength s (k m) : ℝ) + 2 ≤
            (2 / (1 - s) + 2) *
              ((coverBlockLength s (k m) : ℝ) + 2) := by
        have hℓ : (0 : ℝ) ≤
            (coverBlockLength s (k m) : ℝ) := Nat.cast_nonneg _
        nlinarith only [hratioNonneg, hℓ]
      exact hbnd.trans hroom
    have hlogScale :
        Real.logb 2 ((stullBlockEnd s (k m) : ℝ) + 2) ≤
          Real.logb 2 ((coverBlockLength s (k m) : ℝ) + 2) +
            Real.logb 2 (2 / (1 - s) + 2) := by
      calc
        _ ≤ Real.logb 2
            ((2 / (1 - s) + 2) *
              ((coverBlockLength s (k m) : ℝ) + 2)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hscale
        _ = _ := by
          rw [Real.logb_mul (by positivity) (by positivity)]
          ring
    have hlogLength :
        0 ≤ Real.logb 2 ((coverBlockLength s (k m) : ℝ) + 2) := by
      apply Real.logb_nonneg (by norm_num)
      have hℓ : (0 : ℝ) ≤ (coverBlockLength s (k m) : ℝ) :=
        Nat.cast_nonneg _
      linarith
    have hMain :
        (oracleComplexity B
          (binaryPrefix y (coverBlockLength s (k m))) : ℝ) ≤
          C * Real.logb 2
            ((coverBlockLength s (k m) : ℝ) + 2) +
            C * Real.logb 2 (2 / (1 - s) + 2) + C := by
      calc
        _ ≤ C * Real.logb 2
            ((tableBlockStart (coverBlockLength s) (k m + 1) : ℝ) + 2) +
              C := hp
        _ ≤ C * Real.logb 2
            ((stullBlockEnd s (k m) : ℝ) + 2) + C :=
          add_le_add
            (mul_le_mul_of_nonneg_left hlogMono hC) (le_refl C)
        _ ≤ C * (Real.logb 2
              ((coverBlockLength s (k m) : ℝ) + 2) +
              Real.logb 2 (2 / (1 - s) + 2)) + C :=
          add_le_add
            (mul_le_mul_of_nonneg_left hlogScale hC) (le_refl C)
        _ = _ := by ring
    have hCoeff : C ≤ D := by
      dsimp only [D]
      nlinarith only [hC, hlogConstant, mul_nonneg hC hlogConstant]
    have hConst :
        C * Real.logb 2 (2 / (1 - s) + 2) + C ≤ D := by
      dsimp only [D]
      linarith only [hC]
    have hScaleCost := mul_le_mul_of_nonneg_right hCoeff hlogLength
    dsimp only [length]
    linarith only [hMain, hConst, hScaleCost]
  exact coverStream_dimension_zero_of_prefix_sublinear B y hy
    length hlength hcost

/-- For any family of canonical streams hit by one table, the
supremum of their lower point dimensions relative to an oracle
containing the table bits equals zero. Stull, Lemma 20. -/
theorem coverEarlyOutputs_dimension_zero
    (s : ℝ) (hs : 0 < s) (hsone : s < 1)
    (A : Set ℕ) (W : ℕ → Bool) (Y : Set (ℕ → Bool))
    (hcanonical : ∀ y ∈ Y, HasCanonicalBinaryExpansion y)
    (hhit : ∀ y ∈ Y, ∀ N : ℕ, ∃ n > N,
      tableBlock (coverBlockLength s) W n =
        tableInitialWord y (coverBlockLength s n)) :
    (⨆ y ∈ Y,
      (staticPointDimensions (euclideanPresentation 1)
        (oracleJoin A (stullBitOracle W))
        (coverBinaryPoint y)).1) = 0 := by
  apply le_antisymm
  · apply iSup₂_le
    intro y hy
    exact (coverStream_dimension_zero_of_hit
      s hs hsone A W y (hcanonical y hy) (hhit y hy)).le
  · exact bot_le

end Kolmogorov.PointToSet
