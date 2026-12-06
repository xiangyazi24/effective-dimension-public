/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Line.LineEnumerationCompatiblePool
import EffectiveDimension.Line.LineEnumerationEffectiveCoding
import EffectiveDimension.Line.LineEnumerationEffectiveHitting
import EffectiveDimension.Line.LineEnumerationHittingCosts
import EffectiveDimension.Line.LineEnumerationQueries

/-!
# Short descriptions from effective hitting sets

Lutz–Stull, *Bounding the dimension of points on a line*, arXiv:1612.00143v3,
Lemma 6. A frequency threshold within a factor of two of the number of
compatible short words saves the binary logarithm of that number in the
description of one compatible word. The decoder uses the precision, the
program budget and the threshold. The code need not specify the query.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

private def lineHitPrecision (a : BitString) : ℕ := decodeBits (decodeFirst a)
private def lineHitBudget (a : BitString) : ℕ := decodeBits (decodeFirst (decodeSecond a))
private def lineHitLogThreshold (a : BitString) : ℕ :=
  min (decodeBits (decodeSecond (decodeSecond a))) (lineHitBudget a + 1)

private theorem lineHitPrecision_computable : Computable lineHitPrecision :=
  decodeBits_computable.comp decodeFirst_computable

private theorem lineHitBudget_computable : Computable lineHitBudget :=
  decodeBits_computable.comp (decodeFirst_computable.comp decodeSecond_computable)

private theorem lineHitLogThreshold_computable : Computable lineHitLogThreshold := by
  have hx := decodeBits_computable.comp (decodeSecond_computable.comp decodeSecond_computable)
  have hy := Computable.succ.comp lineHitBudget_computable
  have htest := Primrec.nat_le.decide.to_comp.comp hx hy
  exact (Computable.cond htest hx hy).of_eq fun a => by
    simp only [lineHitLogThreshold, cond_eq_ite, decide_eq_true_eq, min_def]

private theorem lineHitHeader_decode (r k ell : ℕ) (hell : ell ≤ k + 1) :
    lineHitPrecision (lineEffectiveHeader r k ell) = r ∧
      lineHitBudget (lineEffectiveHeader r k ell) = k ∧
      lineHitLogThreshold (lineEffectiveHeader r k ell) = ell := by
  simp only [lineHitPrecision, lineHitBudget, lineHitLogThreshold, lineEffectiveHeader,
    decodeFirst_pairCode, decodeSecond_pairCode]
  refine ⟨decodeBits_natBits r, decodeBits_natBits k, ?_⟩
  exact (congrArg₂ (min : ℕ → ℕ → ℕ) (decodeBits_natBits ell)
    (congrArg (fun t : ℕ => t + 1) (decodeBits_natBits k))).trans (min_eq_left hell)

private theorem lineEnumerationHittingRounds_computable (B : ℕ) : Computable (lineEnumerationHittingRounds B) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id) (Computable.const _)

/-- A single compatible word from the bounded unrelativized program pool
has complexity at most the program budget minus the logarithm of the pool
size, up to logarithmic overhead in the precision. The constant is uniform
in the precision, the particular query and the pool size. Lutz–Stull,
arXiv:1612.00143v3, Lemma 6. -/
theorem lineCompatiblePool_exists_hitting_description (p₀ : Fin 2 → ℚ) (M : ℚ)
    (B D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r k : ℕ) (query : BitString),
      k ≤ D * (r + 2) → query ∈ lineEnumerationQueries B r →
      0 < (lineCompatiblePool p₀ M k query).card →
      ∃ w ∈ lineCompatiblePool p₀ M k query,
        (oraclePrefixComplexityNat ∅ w [] : ℝ) +
          Real.logb 2 ((lineCompatiblePool p₀ M k query).card : ℝ) ≤
          (k : ℝ) + C * (Real.logb 2 ((r : ℝ) + 2) + 1) := by
  classical
  let T := lineEnumerationTest p₀ M
  let source (z : BitString × ℕ) := lineBudgetProgramPrefix (lineHitBudget z.1, z.2)
  let queries (a : BitString) := lineEnumerationQueries B (lineHitPrecision a)
  let K (a : BitString) := lineHitBudget a + 1
  let ell := lineHitLogThreshold
  let L (a : BitString) := lineEnumerationHittingRounds B (lineHitPrecision a)
  let emit := lineEffectiveHittingEmit T source queries K ell L
  have hSourceParams : Computable (fun z : BitString × ℕ => (lineHitBudget z.1, z.2)) :=
    (lineHitBudget_computable.comp Computable.fst).pair Computable.snd
  have hsource : Computable source := lineBudgetProgramPrefix_computable.comp hSourceParams
  have hEmit : Computable emit :=
    lineEffectiveHittingEmit_computable T (lineEnumerationTest_computable p₀ M) source queries K ell L
      hsource ((lineEnumerationQueries_computable B).comp lineHitPrecision_computable)
      (Computable.succ.comp lineHitBudget_computable) lineHitLogThreshold_computable
      ((lineEnumerationHittingRounds_computable B).comp lineHitPrecision_computable)
  have hStable (a : BitString) :
      ∃ t : ℕ, ∀ s, source (a, s) <+: source (a, t) := by
    obtain ⟨t, ht, _⟩ := lineBudgetProgramPrefix_stabilizes (lineHitBudget a)
    exact ⟨t, ht⟩
  choose stableTime hStable using hStable
  have hQueryCount (a : BitString) : (queries a).length < 2 ^ L a := by
    simpa only [queries, L, lineEnumerationQueries_length] using
      lineEnumerationHittingRounds_bound B (lineHitPrecision a)
  have hLength (a : BitString) : (source (a, stableTime a)).length ≤ 2 ^ K a :=
    (lineBudgetProgramPrefix_length_lt (lineHitBudget a) (stableTime a)).le
  have hThreshold (a : BitString) : ell a ≤ K a := min_le_right _ _
  have hSets (a : BitString) :
      ∃ U : Finset BitString,
        (∀ w, w ∈ U ↔ lineEffectiveEmits emit a w) ∧
        U.card ≤ 2 * L a * (K a + 1) ^ 2 * 2 ^ (K a - ell a) ∧
        (∀ w ∈ U, w ∈ source (a, stableTime a)) ∧
        ∀ q ∈ queries a, 2 ^ (ell a) ≤ ((source (a, stableTime a)).filter (T q)).length →
          ∃ w ∈ U, T q w = true :=
    lineEffectiveHitting_covering_set T source queries K ell L a (stableTime a) (hStable a)
      (hLength a) (hThreshold a) (hQueryCount a)
  choose S hS using hSets
  obtain ⟨C, hC, hCoding⟩ := lineEffectiveEmission_complexity ∅ emit hEmit
  obtain ⟨E, hE, hCost⟩ := lineEnumerationHitting_total_cost B D C hC
    (fun r k ell => (lineEffectiveHeader r k ell).length) lineEffectiveHeader_length_le
  refine ⟨E, hE, ?_⟩
  intro r k query hk hQuery hPoolPos
  let F := (lineCompatiblePool p₀ M k query).card
  let e := Nat.log 2 F
  have hFpos : 0 < F := hPoolPos
  have hFreq : 2 ^ e ≤ F := Nat.pow_log_le_self 2 hFpos.ne'
  have hFupper : F < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num) F
  have hFsmall : F < 2 ^ (k + 1) := lineCompatiblePool_card_lt p₀ M k query
  have he : e ≤ k + 1 := by
    by_contra h
    have hPow : 2 ^ (k + 1) ≤ 2 ^ e :=
      Nat.pow_le_pow_right (by norm_num) (lt_of_not_ge h).le
    exact (not_lt_of_ge hPow) (hFreq.trans_lt hFsmall)
  let a := lineEffectiveHeader r k e
  obtain ⟨hrA, hkA, heA⟩ :
      lineHitPrecision a = r ∧ lineHitBudget a = k ∧ lineHitLogThreshold a = e :=
    lineHitHeader_decode r k e he
  have hqa : query ∈ queries a := by simpa only [queries, hrA] using hQuery
  have hpref : ∀ s, lineBudgetProgramPrefix (k, s) <+: lineBudgetProgramPrefix (k, stableTime a) := by
    simpa only [source, hkA] using hStable a
  have hfreqA : 2 ^ ell a ≤ ((source (a, stableTime a)).filter (T query)).length := by
    simpa only [ell, source, heA, hkA, T] using
      hFreq.trans (lineCompatiblePool_card_le_stage p₀ M k (stableTime a) query hpref)
  obtain ⟨hEmits, hCard, hInSource, hCover⟩ := hS a
  obtain ⟨w, hw, hTest⟩ := hCover query hqa hfreqA
  have hIn : w ∈ lineBudgetProgramPrefix (k, stableTime a) := by
    simpa only [source, hkA] using hInSource w hw
  have hComplexity : oracleComplexity ∅ w ≤ k :=
    lineBudgetProgramPrefix_complexity_le k (stableTime a) hIn
  have hMember : w ∈ lineCompatiblePool p₀ M k query :=
    (lineCompatiblePool_mem_iff p₀ M k query w).mpr ⟨hComplexity, hTest⟩
  have hN : 0 < (S a).card := Finset.card_pos.mpr ⟨w, hw⟩
  have hCard' : (S a).card ≤ 2 * lineEnumerationHittingRounds B r * (k + 1 + 1) ^ 2 * 2 ^ (k + 1 - e) := by
    simpa only [K, L, ell, hrA, hkA, heA] using hCard
  have hAllEmitted (b z : BitString) (hz : lineEffectiveEmits emit b z) : z ∈ S b :=
    ((hS b).1 z).mpr hz
  have hCode := hCoding a w ((hEmits w).mp hw) S hAllEmitted
  have hBound := hCost r k e (S a).card F hk he hN hFpos hCard' hFupper
  refine ⟨w, hMember, ?_⟩
  change (oracleComplexity ∅ w : ℝ) + Real.logb 2 (F : ℝ) ≤ _
  exact (add_le_add hCode (le_rfl : Real.logb 2 (F : ℝ) ≤ _)).trans hBound

end Kolmogorov.PointToSet
