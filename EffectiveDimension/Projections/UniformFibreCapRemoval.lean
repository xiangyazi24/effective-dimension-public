/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformFirstHitRank
import EffectiveDimension.Euclidean.ConditionalOutputMap
import EffectiveDimension.Euclidean.PointChainTheorem
import EffectiveDimension.Line.AdvisedCap
import EffectiveDimension.Line.AdvisedChain
import EffectiveDimension.Line.CompetingLines
import EffectiveDimension.Oracle.LiteralLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-cap word removal for planar projection fibres

The cap advice is a finite condition string, not a new oracle.
This module proves the uniform bound for dropping it from
four-precision conditional complexity in Stull, Theorem 13, (3.4).
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability RealInnerProductSpace

noncomputable section

/-- Removing a finite advice string from an oracle-relative
conditional program costs its literal length, two logarithmic
length bits, and a machine constant independent of the context.
Stull, Theorem 13, equation (3.4); Lutz–Lutz (2018),
conditional chain rule and literal prefix coding. -/
theorem fibreCapWordRemoval_string (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u v σ : BitString,
        (oraclePrefixComplexityNat A u v : ℝ) ≤
          (oraclePrefixComplexityNat A u (pairCode v σ) : ℝ) +
          (σ.length : ℝ) +
          2 * Real.logb 2 ((σ.length : ℝ) + 1) + C := by
  obtain ⟨cRec, hRec⟩ := oracle_recover_advice A
  obtain ⟨cLit, hLit⟩ :=
    oraclePrefixComplexityNat_le_length_add_log A
  refine ⟨(cRec : ℝ) + |cLit|, ?_, ?_⟩
  · positivity
  intro u v σ
  have hRecNat := hRec σ u v
  have hRecReal :
      (oraclePrefixComplexityNat A u v : ℝ) ≤
        (oraclePrefixComplexityNat A u (pairCode v σ) : ℝ) +
        (oraclePrefixComplexityNat A σ v : ℝ) +
        (cRec : ℝ) := by
    exact_mod_cast hRecNat
  have hLiteral := hLit σ v
  have hAbs : cLit ≤ |cLit| := le_abs_self _
  linarith only [hRecReal, hLiteral, hAbs]


/-- An upper bound at every pair of rational condition centres
bounds the maximum-over-conditions, minimum-over-outputs
four-precision complexity. Stull, Theorem 13, (3.4). -/
private theorem fibreConditionalComplexityNat_le_of_centres
    (A : Set ℕ) (z e : PlanePoint) (r a B : ℕ)
    (h : ∀ (j : ℕ),
      dist ((euclideanPresentation 3).ι j)
        (euclideanAppend
          (euclideanOne (projectionScalar e z)) e) < dyadicRadius r →
      ∀ (k : ℕ),
        dist ((euclideanPresentation 2).ι k) z < dyadicRadius a →
        ∃ i : ℕ,
          dist ((euclideanPresentation 2).ι i) z < dyadicRadius r ∧
          oraclePrefixComplexityNat A
            (natBits (euclideanCanonicalIndex 2 i))
            (pairCode
              (natBits (euclideanCanonicalIndex 3 j))
              (natBits (euclideanCanonicalIndex 2 k))) ≤ B) :
    fibreConditionalComplexityNat A z e r a ≤ B := by
  have hBound : fibreConditionalComplexity A z e r a ≤ (B : ENat) := by
    unfold fibreConditionalComplexity
    refine iSup_le fun j => iSup_le fun hj =>
      iSup_le fun k => iSup_le fun hk => ?_
    obtain ⟨i, hi, hcost⟩ := h j hj k hk
    exact (iInf_le_of_le i (iInf_le_of_le hi le_rfl)).trans
      (by exact_mod_cast hcost)
  change (fibreConditionalComplexity A z e r a).toNat ≤ B
  have hFinite : fibreConditionalComplexity A z e r a ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top B) hBound
  apply ENat.natCast_le_natCast.mp
  rw [ENat.natCast_toNat hFinite]
  exact hBound

/-- The advised four-precision conditional complexity is finite
because a single admissible rational output centre has a
finite oracle prefix description in every condition.
Stull, Theorem 13, (3.4)--(3.5). -/
private theorem fibreAdvisedConditionalComplexity_finite
    (A : Set ℕ) (z e : PlanePoint) (r a : ℕ)
    (σ : BitString) :
    advisedFibreConditionalComplexity A z e r a σ ≠ ⊤ := by
  obtain ⟨c, hc⟩ :=
    oracle_condition_map_le A
      (fun _ : BitString => ([] : BitString)) (Computable.const [])
  let i := euclideanPointIndex z r
  have hi :
      dist ((euclideanPresentation 2).ι i) z < dyadicRadius r :=
    euclideanPointIndex_spec z r
  let B := oracleNatComplexity A (euclideanCanonicalIndex 2 i) + c
  have hcost (j k : ℕ) :
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex 2 i))
        (pairCode
          (pairCode
            (natBits (euclideanCanonicalIndex 3 j))
            (natBits (euclideanCanonicalIndex 2 k))) σ) ≤ B := by
    simpa [B, oracleNatComplexity, oracleComplexity] using
      hc (natBits (euclideanCanonicalIndex 2 i))
        (pairCode
          (pairCode
            (natBits (euclideanCanonicalIndex 3 j))
            (natBits (euclideanCanonicalIndex 2 k))) σ)
  have hBound :
      advisedFibreConditionalComplexity A z e r a σ ≤
        (B : ENat) := by
    unfold advisedFibreConditionalComplexity
    refine iSup_le fun j => iSup_le fun _hj =>
      iSup_le fun k => iSup_le fun _hk => ?_
    exact (iInf_le_of_le i (iInf_le_of_le hi le_rfl)).trans
      (by exact_mod_cast hcost j k)
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top B) hBound

/-- At every legal pair of rational condition centres, an
admissible output centre realizes a cost no greater than
the advised four-precision maximum of minima.
Stull, Theorem 13, (3.4)--(3.5). -/
private theorem fibreAdvisedConditionalComplexity_output
    (A : Set ℕ) (z e : PlanePoint) (r a : ℕ)
    (σ : BitString) (j k : ℕ)
    (hj : dist ((euclideanPresentation 3).ι j)
      (euclideanAppend (euclideanOne (projectionScalar e z)) e) <
        dyadicRadius r)
    (hk : dist ((euclideanPresentation 2).ι k) z <
      dyadicRadius a) :
    ∃ i : ℕ,
      dist ((euclideanPresentation 2).ι i) z < dyadicRadius r ∧
      oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex 2 i))
        (pairCode
          (pairCode
            (natBits (euclideanCanonicalIndex 3 j))
            (natBits (euclideanCanonicalIndex 2 k))) σ) ≤
        advisedFibreConditionalComplexityNat A z e r a σ := by
  classical
  let B := advisedFibreConditionalComplexityNat A z e r a σ
  have hFinite :=
    fibreAdvisedConditionalComplexity_finite A z e r a σ
  by_contra hNone
  have hLower (i : ℕ)
      (hi : dist ((euclideanPresentation 2).ι i) z <
        dyadicRadius r) :
      B + 1 ≤ oraclePrefixComplexityNat A
        (natBits (euclideanCanonicalIndex 2 i))
        (pairCode
          (pairCode
            (natBits (euclideanCanonicalIndex 3 j))
            (natBits (euclideanCanonicalIndex 2 k))) σ) := by
    have hNot :
        ¬ oraclePrefixComplexityNat A
          (natBits (euclideanCanonicalIndex 2 i))
          (pairCode
            (pairCode
              (natBits (euclideanCanonicalIndex 3 j))
              (natBits (euclideanCanonicalIndex 2 k))) σ) ≤ B := by
      intro hcost
      exact hNone ⟨i, hi, hcost⟩
    omega
  have hInner :
      (B + 1 : ENat) ≤
        (⨅ i : ℕ, ⨅ (_hi :
          dist ((euclideanPresentation 2).ι i) z < dyadicRadius r),
          (oraclePrefixComplexityNat A
            (natBits (euclideanCanonicalIndex 2 i))
            (pairCode
              (pairCode
                (natBits (euclideanCanonicalIndex 3 j))
                (natBits (euclideanCanonicalIndex 2 k))) σ) : ENat)) := by
    refine le_iInf fun i => le_iInf fun hi => ?_
    exact_mod_cast hLower i hi
  have hTotal :
      (B + 1 : ENat) ≤
        advisedFibreConditionalComplexity A z e r a σ := by
    unfold advisedFibreConditionalComplexity
    exact le_iSup_of_le j (le_iSup_of_le hj
      (le_iSup_of_le k (le_iSup_of_le hk hInner)))
  have hEq :
      advisedFibreConditionalComplexity A z e r a σ =
        (B : ENat) := by
    dsimp only [B, advisedFibreConditionalComplexityNat]
    exact (ENat.natCast_toNat hFinite).symm
  rw [hEq] at hTotal
  have hImpossible : B + 1 ≤ B := ENat.natCast_le_natCast.mp hTotal
  omega

/-- A uniform cost for removing one finite condition word from
ordinary conditional strings transfers to the max-over-two-centres,
min-over-outputs four-precision complexities.
Stull, Theorem 13, equation (3.4). -/
theorem fibreCapWordRemoval_of_string_bound
    (A : Set ℕ) (z e : PlanePoint)
    (r a : ℕ) (σ : BitString) (B : ℕ)
    (hB : ∀ u v : BitString,
      oraclePrefixComplexityNat A u v ≤
        oraclePrefixComplexityNat A u (pairCode v σ) + B) :
    fibreConditionalComplexityNat A z e r a ≤
      advisedFibreConditionalComplexityNat A z e r a σ + B := by
  apply fibreConditionalComplexityNat_le_of_centres A z e r a
    (advisedFibreConditionalComplexityNat A z e r a σ + B)
  intro j hj k hk
  obtain ⟨i, hi, hcost⟩ :=
    fibreAdvisedConditionalComplexity_output A z e r a σ
      j k hj hk
  refine ⟨i, hi, ?_⟩
  exact (hB _ _).trans (add_le_add hcost le_rfl)

/-- Every nonnegative real cost has a natural coding budget
within one unit. Lutz–Lutz (2018), finite program lengths. -/
private theorem fibreNaturalCodingBudget
    (E : ℝ) (hE : 0 ≤ E) :
    ∃ B : ℕ, E ≤ (B : ℝ) ∧ (B : ℝ) ≤ E + 1 := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_gt E
  let Q : ℕ → Prop := fun B => E ≤ (B : ℝ)
  have hex : ∃ B : ℕ, Q B := ⟨k, hk.le⟩
  let B : ℕ := Nat.find hex
  have hB : E ≤ (B : ℝ) := Nat.find_spec hex
  refine ⟨B, hB, ?_⟩
  by_cases hz : B = 0
  · rw [hz] at hB ⊢
    simp only [Nat.cast_zero] at hB ⊢
    linarith only [hE, hB]
  · have hpos : 0 < B := Nat.pos_of_ne_zero hz
    have hpred : B - 1 + 1 = B := by omega
    have hnot : ¬ Q (B - 1) := by
      intro hb
      have hle : B ≤ B - 1 := Nat.find_min' hex hb
      omega
    have hlt : ((B - 1 : ℕ) : ℝ) < E := lt_of_not_ge hnot
    have hcast : ((B - 1 : ℕ) : ℝ) + 1 = (B : ℝ) := by
      exact_mod_cast hpred
    linarith only [hlt, hcast]

/-- Dropping a finite word from both rational conditions costs
the word length, twice its logarithm, and a universal
oracle-dependent constant, with no dependence on the projection
direction or the condition centres.
Stull, Theorem 13, equation (3.4). -/
theorem fibreCapWordRemoval_fourPrecision_length (A : Set ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (z e : PlanePoint) (r a : ℕ) (σ : BitString),
        (fibreConditionalComplexityNat A z e r a : ℝ) ≤
          (advisedFibreConditionalComplexityNat A z e r a σ : ℝ) +
            (σ.length : ℝ) +
            2 * Real.logb 2 ((σ.length : ℝ) + 1) + C := by
  obtain ⟨c, hc, hString⟩ := fibreCapWordRemoval_string A
  refine ⟨c + 1, by linarith only [hc], ?_⟩
  intro z e r a σ
  let E : ℝ :=
    (σ.length : ℝ) +
      2 * Real.logb 2 ((σ.length : ℝ) + 1) + c
  have hArgument : 1 ≤ (σ.length : ℝ) + 1 := by
    have hn : (0 : ℝ) ≤ (σ.length : ℝ) := Nat.cast_nonneg _
    linarith only [hn]
  have hLog : 0 ≤ Real.logb 2 ((σ.length : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hArgument
  have hE : 0 ≤ E := by
    dsimp [E]
    positivity
  obtain ⟨B, hBE, hBUpper⟩ := fibreNaturalCodingBudget E hE
  have hCost (u v : BitString) :
      oraclePrefixComplexityNat A u v ≤
        oraclePrefixComplexityNat A u (pairCode v σ) + B := by
    have hRaw := hString u v σ
    have hReal :
        (oraclePrefixComplexityNat A u v : ℝ) ≤
          (oraclePrefixComplexityNat A u (pairCode v σ) : ℝ) +
            (B : ℝ) := by
      dsimp [E] at hBE
      linarith only [hRaw, hBE]
    exact_mod_cast hReal
  have hNat :=
    fibreCapWordRemoval_of_string_bound A z e r a σ B hCost
  have hNatReal :
      (fibreConditionalComplexityNat A z e r a : ℝ) ≤
        (advisedFibreConditionalComplexityNat A z e r a σ : ℝ) +
          (B : ℝ) := by
    exact_mod_cast hNat
  dsimp [E] at hBUpper
  linarith only [hNatReal, hBUpper]



/-- The threshold advice has a uniform literal-length bound by
the positive part of the uncapped information excess.
Stull, Theorem 13, equation (3.4);
Lutz–Stull (2020), Lemma 3.3. -/
theorem fibreCapWord_length_uniform
    (A : Set ℕ) (z : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (η : ℝ), 0 ≤ η → ∀ r : ℕ,
        ((advisedCapAdvice 2 (by norm_num) A z η r).length : ℝ) ≤
          max 0
            ((precisionComplexityNat (euclideanPresentation 2) A z
              (dyadicRadius r) : ℝ) - η * (r : ℝ)) +
            C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨C, hC, hProfile⟩ :=
    advisedCapAdvice_profile_uniform 2 (by norm_num) A z
  exact ⟨C, hC, fun η hη r => (hProfile η hη r).1⟩

/-- The natural precision r is bounded by the power 2^r,
as used to control self-delimiting parameter descriptions.
Lutz–Lutz (2018), Appendix A. -/
private theorem fibrePrecision_le_twoPow (r : ℕ) :
    r ≤ 2 ^ r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
      have hp : 0 < 2 ^ r := by positivity
      calc
        r + 1 ≤ 2 ^ r + 1 := Nat.add_le_add_right ih 1
        _ ≤ 2 ^ (r + 1) := by
          rw [pow_succ]
          omega

/-- The binary logarithm of a precision parameter is
bounded by that parameter plus two.
Lutz–Lutz (2018), Appendix A. -/
private theorem fibrePrecision_log_le (r : ℕ) :
    Real.logb 2 ((r : ℝ) + 2) ≤ (r : ℝ) + 2 := by
  have hpow :
      (r : ℝ) + 2 ≤ (2 : ℝ) ^ (r + 2) := by
    exact_mod_cast (fibrePrecision_le_twoPow (r + 2))
  calc
    Real.logb 2 ((r : ℝ) + 2) ≤
        Real.logb 2 ((2 : ℝ) ^ (r + 2)) :=
      Real.logb_le_logb_of_le
        (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    _ = (r : ℝ) + 2 := by
      rw [Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      push_cast
      ring

/-- For a fixed planar point, the logarithm of the length
of its threshold cap word is at most a uniform logarithm
of the precision. This remains true for every cap level η≥0.
Stull, Theorem 13, equation (3.4);
Lutz–Stull (2020), Lemma 3.3. -/
theorem fibreCapWord_loglength_uniform
    (A : Set ℕ) (z : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (η : ℝ), 0 ≤ η → ∀ r : ℕ,
        2 * Real.logb 2
          (((advisedCapAdvice 2 (by norm_num) A z η r).length : ℝ) + 1) ≤
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  classical
  let S : ℝ := ∑ j : Fin 2, |z j|
  obtain ⟨R, hR⟩ := exists_nat_gt S
  have hzbound : ∀ j : Fin 2, |z j| ≤ (R : ℝ) := by
    intro j
    have hsum : |z j| ≤ ∑ i : Fin 2, |z i| :=
      Finset.single_le_sum
        (fun i hi => abs_nonneg (z i)) (Finset.mem_univ j)
    dsimp [S] at hR
    exact hsum.trans hR.le
  obtain ⟨M₀, hM₀, hShell⟩ :=
    euclideanPrecisionComplexity_linear_shell A 2 R
  obtain ⟨Ccap, hCcap, hLength⟩ :=
    fibreCapWord_length_uniform A z
  let M : ℝ := M₀ + 2 * Ccap + 2
  have hM : 0 < M := by
    dsimp [M]
    linarith only [hM₀, hCcap]
  have hLinear (η : ℝ) (hη : 0 ≤ η) (r : ℕ) :
      (((advisedCapAdvice 2 (by norm_num) A z η r).length : ℝ) + 1) ≤
        M * ((r : ℝ) + 2) := by
    let σ := advisedCapAdvice 2 (by norm_num) A z η r
    let X : ℝ := (r : ℝ) + 2
    let L : ℝ := Real.logb 2 X
    have hX : 1 ≤ X := by
      dsimp [X]
      have hnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith only [hnn]
    have hLogUpper : L ≤ X := by
      dsimp [L, X]
      exact fibrePrecision_log_le r
    have hCapLog : Ccap * L ≤ Ccap * X :=
      mul_le_mul_of_nonneg_left hLogUpper hCcap
    have hCapConst : Ccap + 1 ≤ (Ccap + 1) * X := by
      have hc : 0 ≤ Ccap + 1 := by linarith only [hCcap]
      have hmul := mul_le_mul_of_nonneg_left hX hc
      nlinarith only [hmul]
    have hPoint :
        (precisionComplexityNat (euclideanPresentation 2) A z
          (dyadicRadius r) : ℝ) ≤ M₀ * X := by
      have hShellBound := hShell z hzbound r
      dsimp only [X]
      linarith only [hShellBound]
    have hNonneg :
        0 ≤ (precisionComplexityNat (euclideanPresentation 2) A z
          (dyadicRadius r) : ℝ) := Nat.cast_nonneg _
    have hEtaR : 0 ≤ η * (r : ℝ) :=
      mul_nonneg hη (Nat.cast_nonneg r)
    have hMax :
        max 0
          ((precisionComplexityNat (euclideanPresentation 2) A z
            (dyadicRadius r) : ℝ) - η * (r : ℝ)) ≤
        (precisionComplexityNat (euclideanPresentation 2) A z
          (dyadicRadius r) : ℝ) :=
      max_le hNonneg (sub_le_self _ hEtaR)
    have hWord :
        (σ.length : ℝ) ≤
          max 0
            ((precisionComplexityNat (euclideanPresentation 2) A z
              (dyadicRadius r) : ℝ) - η * (r : ℝ)) +
            Ccap * L + Ccap := by
      simpa only [σ, L, X] using hLength η hη r
    change (σ.length : ℝ) + 1 ≤ M * X
    dsimp only [M]
    nlinarith only [hPoint, hMax, hWord, hCapLog, hCapConst, hX]
  let C : ℝ := 2 + 2 * |Real.logb 2 M|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro η hη r
  let σ := advisedCapAdvice 2 (by norm_num) A z η r
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := by
    dsimp [L]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hnn]
  have hArgPos : 0 < (σ.length : ℝ) + 1 := by
    have hn : (0 : ℝ) ≤ (σ.length : ℝ) := Nat.cast_nonneg _
    linarith only [hn]
  have hLogArg :
      Real.logb 2 ((σ.length : ℝ) + 1) ≤
        Real.logb 2 M + L := by
    calc
      Real.logb 2 ((σ.length : ℝ) + 1) ≤
          Real.logb 2 (M * ((r : ℝ) + 2)) :=
        Real.logb_le_logb_of_le
          (by norm_num : (1 : ℝ) < 2) hArgPos
          (by simpa only [σ] using hLinear η hη r)
      _ = Real.logb 2 M + L := by
        rw [Real.logb_mul (ne_of_gt hM)
          (by positivity : ((r : ℝ) + 2) ≠ 0)]
  have hCoeff : 2 ≤ C := by
    dsimp [C]
    have habs := abs_nonneg (Real.logb 2 M)
    linarith only [habs]
  have hConstant : 2 * Real.logb 2 M ≤ C := by
    dsimp [C]
    linarith only [le_abs_self (Real.logb 2 M)]
  have hScale := mul_le_mul_of_nonneg_right hCoeff hL
  change 2 * Real.logb 2 ((σ.length : ℝ) + 1) ≤
    C * L + C
  linarith only [hLogArg, hScale, hConstant]

/-- The four-precision cap-word removal inequality has one
logarithmic coefficient fixed before the cap, direction,
precision, and rational condition centres:
K^A_{r,r,r,a}(z|π_e z,e,z) ≤
K^{A,σ}_{r,r,r,a}(z|π_e z,e,z)
+ (K^A_r(z)-ηr)_+ + C log₂(r+2)+C,
where σ is the threshold cap word.
Stull, Theorem 13, equation (3.4). -/
theorem fibreCapWordRemoval_fourPrecision_uniform
    (A : Set ℕ) (z : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (η : ℝ), 0 ≤ η →
        ∀ (e : PlanePoint) (r a : ℕ),
          (fibreConditionalComplexityNat A z e r a : ℝ) ≤
            (advisedFibreConditionalComplexityNat A z e r a
              (advisedCapAdvice 2 (by norm_num) A z η r) : ℝ) +
            max 0
              ((precisionComplexityNat (euclideanPresentation 2) A z
                (dyadicRadius r) : ℝ) - η * (r : ℝ)) +
            C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨Cword, hCword, hWord⟩ :=
    fibreCapWordRemoval_fourPrecision_length A
  obtain ⟨Clength, hClength, hLength⟩ :=
    fibreCapWord_length_uniform A z
  obtain ⟨Clog, hClog, hLog⟩ :=
    fibreCapWord_loglength_uniform A z
  let C := Cword + Clength + Clog
  have hC : 0 ≤ C := by
    dsimp [C]
    linarith only [hCword, hClength, hClog]
  refine ⟨C, hC, ?_⟩
  intro η hη e r a
  let σ := advisedCapAdvice 2 (by norm_num) A z η r
  let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := by
    dsimp [L]
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hn]
  have hRaw :
      (fibreConditionalComplexityNat A z e r a : ℝ) ≤
        (advisedFibreConditionalComplexityNat A z e r a σ : ℝ) +
          (σ.length : ℝ) +
          2 * Real.logb 2 ((σ.length : ℝ) + 1) + Cword := by
    exact hWord z e r a σ
  have hLength' :
      (σ.length : ℝ) ≤
        max 0
          ((precisionComplexityNat (euclideanPresentation 2) A z
            (dyadicRadius r) : ℝ) - η * (r : ℝ)) +
          Clength * L + Clength := by
    simpa only [σ, L] using hLength η hη r
  have hLog' :
      2 * Real.logb 2 ((σ.length : ℝ) + 1) ≤
        Clog * L + Clog := by
    simpa only [σ, L] using hLog η hη r
  have hTotal :
      (fibreConditionalComplexityNat A z e r a : ℝ) ≤
        (advisedFibreConditionalComplexityNat A z e r a σ : ℝ) +
          max 0
            ((precisionComplexityNat (euclideanPresentation 2) A z
              (dyadicRadius r) : ℝ) - η * (r : ℝ)) +
          (Clength + Clog) * L + (Cword + Clength + Clog) := by
    linarith only [hRaw, hLength', hLog']
  have hCoeff : Clength + Clog ≤ C := by
    dsimp only [C]
    linarith only [hCword]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hL
  have hTotalC :
      (fibreConditionalComplexityNat A z e r a : ℝ) ≤
        (advisedFibreConditionalComplexityNat A z e r a σ : ℝ) +
          max 0
            ((precisionComplexityNat (euclideanPresentation 2) A z
              (dyadicRadius r) : ℝ) - η * (r : ℝ)) +
          (Clength + Clog) * L + C := by
    simpa only [C] using hTotal
  change (fibreConditionalComplexityNat A z e r a : ℝ) ≤
    (advisedFibreConditionalComplexityNat A z e r a σ : ℝ) +
      max 0
        ((precisionComplexityNat (euclideanPresentation 2) A z
          (dyadicRadius r) : ℝ) - η * (r : ℝ)) +
      C * L + C
  linarith only [hTotalC, hScaled]

end

end Kolmogorov.PointToSet
