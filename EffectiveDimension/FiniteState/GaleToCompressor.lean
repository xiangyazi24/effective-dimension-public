/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.FiniteState.BlockEncoder
import EffectiveDimension.FiniteState.ShannonLength
import EffectiveDimension.FiniteState.BlockMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-state gales and information-lossless compression

A finite-state gambler determines a probability distribution on blocks at
each state. Prefix codes for the mixed Shannon distributions yield an
information-lossless block transducer. Its output length on profitable
prefixes gives the compression inequalities.

Reference: Dai–Lathrop–Lutz–Mayordomo (2004), Section 7.
-/

namespace Kolmogorov.Gale

open Filter
open scoped BigOperators ENNReal

/-- The distribution assigned to a block by a finite-state gambler in a
specified state. See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
noncomputable def blockProb {k K : ℕ} (G : FiniteStateGambler k)
    (q : Fin k) : (Fin K → Bool) → ℝ :=
  fun u => (G.weightFrom q (List.ofFn u)).toReal

/-- Every block probability is nonnegative.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem blockProb_nonneg {k K : ℕ} (G : FiniteStateGambler k)
    (q : Fin k) (u : Fin K → Bool) : 0 ≤ blockProb G q u := by
  exact ENNReal.toReal_nonneg

/-- The block probabilities at every state sum to one.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem blockProb_sum {k K : ℕ} (G : FiniteStateGambler k)
    (q : Fin k) :
    ∑ u : Fin K → Bool, blockProb G q u = 1 := by
  simpa only [blockProb] using G.sum_weightFrom_ofFn_toReal q K

/-- There are exactly 2^K Boolean blocks of length K.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem blockAlphabet_card (K : ℕ) :
    Fintype.card (Fin K → Bool) = 2 ^ K := by
  simp

private theorem exists_block_shannon_code {k K : ℕ}
    (G : FiniteStateGambler k) (q : Fin k) :
    ∃ code : (Fin K → Bool) → BitString,
      Function.Injective code ∧
      Kolmogorov.IsPrefixFree (Set.range code) ∧
      ∀ u, (code u).length = shannonLength K (blockProb G q) u :=
  exists_shannon_code K (blockProb G q)
    (blockProb_nonneg G q) (blockProb_sum G q) (blockAlphabet_card K)

/-- A state-dependent blockWord code with mixed Shannon lengths.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
noncomputable def shannonBlockCode {k : ℕ} (G : FiniteStateGambler k)
    (K : ℕ) (q : Fin k) : (Fin K → Bool) → BitString :=
  Classical.choose (exists_block_shannon_code (K := K) G q)

/-- The mixed Shannon code is injective at every gambler state.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem shannonBlockCode_injective {k : ℕ} (G : FiniteStateGambler k)
    (K : ℕ) (q : Fin k) :
    Function.Injective (shannonBlockCode G K q) := by
  simpa only [shannonBlockCode] using
    (Classical.choose_spec (exists_block_shannon_code (K := K) G q)).1

/-- The mixed Shannon code is blockWord-free at every gambler state.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem shannonBlockCode_prefixFree {k : ℕ} (G : FiniteStateGambler k)
    (K : ℕ) (q : Fin k) :
    Kolmogorov.IsPrefixFree (Set.range (shannonBlockCode G K q)) := by
  simpa only [shannonBlockCode] using
    (Classical.choose_spec (exists_block_shannon_code (K := K) G q)).2.1

/-- Codeword lengths equal the mixed Shannon lengths.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem shannonBlockCode_length {k : ℕ} (G : FiniteStateGambler k)
    (K : ℕ) (q : Fin k) (u : Fin K → Bool) :
    (shannonBlockCode G K q u).length =
      shannonLength K (blockProb G q) u := by
  simpa only [shannonBlockCode] using
    (Classical.choose_spec (exists_block_shannon_code (K := K) G q)).2.2 u

/-- The block encoder using the state-dependent mixed Shannon codebooks.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
noncomputable def shannonBlockEncoder {k : ℕ}
    (G : FiniteStateGambler k) (K : ℕ) (hK : 0 < K) :
    FiniteStateTransducer (Fintype.card (BlockState k K)) :=
  blockEncoder G K hK (shannonBlockCode G K)

/-- The Shannon block encoder is information-lossless even on blocks to
which the gambler assigns probability zero.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem shannonBlockEncoder_isInformationLossless {k : ℕ}
    (G : FiniteStateGambler k) (K : ℕ) (hK : 0 < K) :
    IsInformationLossless (shannonBlockEncoder G K hK) := by
  unfold shannonBlockEncoder
  exact blockEncoder_isInformationLossless G K hK (shannonBlockCode G K)
    (shannonBlockCode_injective G K)
    (shannonBlockCode_prefixFree G K)

private theorem exists_block_decomposition (K : ℕ) (hK : 0 < K) :
    ∀ w : BitString,
      ∃ us : List (Fin K → Bool), ∃ r : BitString,
        r.length < K ∧ w = (us.map List.ofFn).flatten ++ r := by
  have h : ∀ n : ℕ, ∀ w : BitString, w.length = n →
      ∃ us : List (Fin K → Bool), ∃ r : BitString,
        r.length < K ∧ w = (us.map List.ofFn).flatten ++ r := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hw
      by_cases hsmall : w.length < K
      · refine ⟨[], w, hsmall, ?_⟩
        simp
      · have hle : K ≤ w.length := Nat.le_of_not_gt hsmall
        have hdrop : (w.drop K).length < n := by
          simp only [List.length_drop]
          omega
        obtain ⟨us, r, hr, hrest⟩ :=
          ih _ hdrop (w.drop K) rfl
        have ht : (w.take K).length = K := by
          simp [List.length_take, Nat.min_eq_left hle]
        let u : Fin K → Bool :=
          fun i => (w.take K).get (Fin.cast ht.symm i)
        have hword : List.ofFn u = w.take K := by
          calc
            List.ofFn u =
                List.ofFn (fun i : Fin K =>
                  (w.take K).get (Fin.cast ht.symm i)) := rfl
            _ = List.ofFn ((w.take K).get) :=
              (List.ofFn_congr ht (w.take K).get).symm
            _ = w.take K := List.ofFn_get (w.take K)
        refine ⟨u :: us, r, hr, ?_⟩
        calc
          w = w.take K ++ w.drop K := (List.take_append_drop K w).symm
          _ = List.ofFn u ++ ((us.map List.ofFn).flatten ++ r) := by
            rw [hword, hrest]
          _ = ((u :: us).map List.ofFn).flatten ++ r := by
            simp [List.append_assoc]
  intro w
  exact h w.length w rfl

private theorem shannon_blockEncoded_length_le_log {k K : ℕ}
    (G : FiniteStateGambler k) :
    ∀ (us : List (Fin K → Bool)) (q : Fin k),
      0 < (G.weightFrom q (us.map List.ofFn).flatten).toReal →
      ((blockEncoded G (shannonBlockCode G K) q us).length : ℝ) ≤
        -Real.logb 2 (G.weightFrom q (us.map List.ofFn).flatten).toReal +
          2 * (us.length : ℝ) := by
  intro us
  induction us with
  | nil =>
      intro q hp
      simp [blockEncoded, FiniteStateGambler.weightFrom]
  | cons u us ih =>
      intro q hp
      have hsplit :
          (G.weightFrom q ((u :: us).map List.ofFn).flatten).toReal =
            blockProb G q u *
              (G.weightFrom (G.runFrom q (List.ofFn u))
                (us.map List.ofFn).flatten).toReal := by
        change
          (G.weightFrom q (List.ofFn u ++ (us.map List.ofFn).flatten)).toReal =
            blockProb G q u *
              (G.weightFrom (G.runFrom q (List.ofFn u))
                (us.map List.ofFn).flatten).toReal
        rw [G.weightFrom_append, ENNReal.toReal_mul]
        rfl
      have hpositive :
          0 < blockProb G q u *
            (G.weightFrom (G.runFrom q (List.ofFn u))
              (us.map List.ofFn).flatten).toReal := by
        simpa only [hsplit] using hp
      have hpPair :
          0 < blockProb G q u ∧
          0 < (G.weightFrom (G.runFrom q (List.ofFn u))
            (us.map List.ofFn).flatten).toReal := by
        rcases mul_pos_iff.mp hpositive with h | h
        · exact h
        · exact False.elim
            ((not_lt_of_ge (blockProb_nonneg G q u)) h.1)
      have hfirst :
          ((shannonBlockCode G K q u).length : ℝ) ≤
            -Real.logb 2 (blockProb G q u) + 2 := by
        rw [shannonBlockCode_length G K q u]
        exact shannonLength_le_log K (blockProb G q)
          (blockProb_nonneg G q) (blockProb_sum G q)
          (blockAlphabet_card K) u hpPair.1
      have hrest := ih (G.runFrom q (List.ofFn u)) hpPair.2
      calc
        ((blockEncoded G (shannonBlockCode G K) q (u :: us)).length : ℝ) =
            ((shannonBlockCode G K q u).length : ℝ) +
              ((blockEncoded G (shannonBlockCode G K)
                (G.runFrom q (List.ofFn u)) us).length : ℝ) := by
          simp [blockEncoded]
        _ ≤ (-Real.logb 2 (blockProb G q u) + 2) +
              (-Real.logb 2
                (G.weightFrom (G.runFrom q (List.ofFn u))
                  (us.map List.ofFn).flatten).toReal +
                2 * (us.length : ℝ)) :=
          add_le_add hfirst hrest
        _ = -Real.logb 2
              (G.weightFrom q ((u :: us).map List.ofFn).flatten).toReal +
              2 * ((u :: us).length : ℝ) := by
          rw [hsplit, Real.logb_mul hpPair.1.ne' hpPair.2.ne']
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring

/-- On a positive-probability input, the Shannon block output is at
most the negative base-two log probability plus two bits per full block.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem shannonBlockEncoder_length_le_log {k : ℕ}
    (G : FiniteStateGambler k) (K : ℕ) (hK : 0 < K)
    (w : BitString) (hw0 : G.weightFrom G.initial w ≠ 0) :
    (((shannonBlockEncoder G K hK).output w).length : ℝ) ≤
      -Real.logb 2 (G.weightFrom G.initial w).toReal +
        2 * (((w.length / K : ℕ) : ℝ)) := by
  obtain ⟨us, r, hr, hw⟩ := exists_block_decomposition K hK w
  let blockWord : BitString := (us.map List.ofFn).flatten
  have hcount : us.length = w.length / K :=
    (blockDecomposition_length K hK w us r hr hw).1
  have hprod :
      G.weightFrom G.initial w =
        G.weightFrom G.initial blockWord *
          G.weightFrom (G.runFrom G.initial blockWord) r := by
    rw [hw]
    exact G.weightFrom_append G.initial blockWord r
  have hprob_le :
      G.weightFrom G.initial w ≤ G.weightFrom G.initial blockWord := by
    rw [hprod]
    calc
      G.weightFrom G.initial blockWord *
          G.weightFrom (G.runFrom G.initial blockWord) r ≤
          G.weightFrom G.initial blockWord * 1 :=
        mul_le_mul_right
          (G.weightFrom_le_one (G.runFrom G.initial blockWord) r)
          (G.weightFrom G.initial blockWord)
      _ = G.weightFrom G.initial blockWord := by simp
  have hmono :
      (G.weightFrom G.initial w).toReal ≤
        (G.weightFrom G.initial blockWord).toReal :=
    ENNReal.toReal_mono
      (G.weightFrom_ne_top G.initial blockWord) hprob_le
  have hposw : 0 < (G.weightFrom G.initial w).toReal :=
    ENNReal.toReal_pos hw0 (G.weightFrom_ne_top G.initial w)
  have hposprefix :
      0 < (G.weightFrom G.initial blockWord).toReal :=
    lt_of_lt_of_le hposw hmono
  have hlog :
      Real.logb 2 (G.weightFrom G.initial w).toReal ≤
        Real.logb 2 (G.weightFrom G.initial blockWord).toReal :=
    Real.logb_le_logb_of_le (by norm_num) hposw hmono
  have hout :
      (shannonBlockEncoder G K hK).output w =
        blockEncoded G (shannonBlockCode G K) G.initial us := by
    change (blockEncoder G K hK (shannonBlockCode G K)).output w =
      blockEncoded G (shannonBlockCode G K) G.initial us
    rw [hw, blockEncoder_output_blocks_tail G K hK
      (shannonBlockCode G K) us r hr]
    exact (blockEncoded_eq_flatten_states G
      (shannonBlockCode G K) G.initial us).symm
  have hlen :
      (((shannonBlockEncoder G K hK).output w).length : ℝ) ≤
        -Real.logb 2 (G.weightFrom G.initial blockWord).toReal +
          2 * (us.length : ℝ) := by
    rw [hout]
    exact shannon_blockEncoded_length_le_log G us G.initial hposprefix
  have hbound :
      (((shannonBlockEncoder G K hK).output w).length : ℝ) ≤
        -Real.logb 2 (G.weightFrom G.initial w).toReal +
          2 * (us.length : ℝ) := by
    linarith
  rw [hcount] at hbound
  exact hbound

private theorem scale_toReal_pow (s : ℝ) (n : ℕ) :
    (scale s n).toReal = (2 : ℝ) ^ (s * (n : ℝ)) := by
  change (ENNReal.ofReal ((2 : ℝ) ^ s) ^ n).toReal =
    (2 : ℝ) ^ (s * (n : ℝ))
  rw [ENNReal.toReal_pow,
    ENNReal.toReal_ofReal
      (Real.rpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) s)]
  exact (Real.rpow_mul_natCast
    (by norm_num : 0 ≤ (2 : ℝ)) s n).symm

/-- Capital at least one forces word probability at least 2^(-s|w|).
See Dai–Lathrop–Lutz–Mayordomo (2004), Sections 3 and 7. -/
theorem weightFrom_lower_of_gale_one {k : ℕ}
    (G : FiniteStateGambler k) (s : ℝ) (w : BitString)
    (hcapital : 1 ≤ G.gale s w) :
    (2 : ℝ) ^ (-(s * (w.length : ℝ))) ≤
      (G.weightFrom G.initial w).toReal := by
  have hfinite : G.gale s w ≠ ⊤ := by
    rw [FiniteStateGambler.gale_eq]
    exact ENNReal.mul_ne_top
      (by simp [scale]) (G.weightFrom_ne_top G.initial w)
  have hreal :
      (1 : ℝ) ≤
        (scale s w.length).toReal *
          (G.weightFrom G.initial w).toReal := by
    have h := ENNReal.toReal_mono hfinite hcapital
    simpa [FiniteStateGambler.gale_eq] using h
  rw [scale_toReal_pow] at hreal
  have hpowpos :
      0 < (2 : ℝ) ^ (s * (w.length : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  calc
    (2 : ℝ) ^ (-(s * (w.length : ℝ))) =
        1 / ((2 : ℝ) ^ (s * (w.length : ℝ))) := by
      rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
      simp only [one_div]
    _ ≤ (G.weightFrom G.initial w).toReal := by
      apply (div_le_iff₀ hpowpos).2
      nlinarith [hreal]

/-- On a word where an s-gale has capital at least one, the encoder
outputs at most (s + 2/K) bits per input bit.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem shannonBlockEncoder_length_of_gale_one {k : ℕ}
    (G : FiniteStateGambler k) (K : ℕ) (hK : 0 < K)
    (s : ℝ) (w : BitString) (hcapital : 1 ≤ G.gale s w) :
    (((shannonBlockEncoder G K hK).output w).length : ℝ) ≤
      (s + 2 / (K : ℝ)) * (w.length : ℝ) := by
  have hprob := weightFrom_lower_of_gale_one G s w hcapital
  have hpos :
      0 < (G.weightFrom G.initial w).toReal :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hprob
  have hnonzero : G.weightFrom G.initial w ≠ 0 := by
    intro hz
    simp [hz] at hpos
  have hlen := shannonBlockEncoder_length_le_log G K hK w hnonzero
  have hlog :
      -Real.logb 2 (G.weightFrom G.initial w).toReal ≤
        s * (w.length : ℝ) := by
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) hprob
    rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)] at hh
    linarith
  have hKreal : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hdiv :
      (((w.length / K : ℕ) : ℝ)) ≤
        (w.length : ℝ) / (K : ℝ) := by
    exact Nat.cast_div_le
  calc
    (((shannonBlockEncoder G K hK).output w).length : ℝ) ≤
        -Real.logb 2 (G.weightFrom G.initial w).toReal +
          2 * (((w.length / K : ℕ) : ℝ)) := hlen
    _ ≤ s * (w.length : ℝ) +
          2 * ((w.length : ℝ) / (K : ℝ)) := by
      linarith
    _ = (s + 2 / (K : ℝ)) * (w.length : ℝ) := by
      ring

private theorem exists_shannon_block_length (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ 2 / (K : ℝ) < ε := by
  obtain ⟨K, hlarge⟩ := exists_nat_gt (2 / ε)
  have hpositive : (0 : ℝ) < 2 / ε := by positivity
  have hKreal : (0 : ℝ) < (K : ℝ) :=
    lt_trans hpositive hlarge
  have hK : 0 < K := by exact_mod_cast hKreal
  refine ⟨K, hK, ?_⟩
  have hmul := (div_lt_iff₀ hε).mp hlarge
  exact (div_lt_iff₀ hKreal).2 (by nlinarith [hmul])

private theorem shannonBlockEncoder_ratio_of_gale_one {k : ℕ}
    (G : FiniteStateGambler k) (K : ℕ) (hK : 0 < K)
    (s ε : ℝ) (hεK : 2 / (K : ℝ) ≤ ε)
    (w : BitString) (hn : 0 < w.length)
    (hcapital : 1 ≤ G.gale s w) :
    (((shannonBlockEncoder G K hK).output w).length : Capital) /
        (w.length : Capital) ≤ ENNReal.ofReal (s + ε) := by
  have hlen := shannonBlockEncoder_length_of_gale_one
    G K hK s w hcapital
  have hnreal : (0 : ℝ) < (w.length : ℝ) := by
    exact_mod_cast hn
  have hratio :
      (((shannonBlockEncoder G K hK).output w).length : ℝ) /
        (w.length : ℝ) ≤ s + ε := by
    apply (div_le_iff₀ hnreal).2
    calc
      (((shannonBlockEncoder G K hK).output w).length : ℝ) ≤
          (s + 2 / (K : ℝ)) * (w.length : ℝ) := hlen
      _ ≤ (s + ε) * (w.length : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hnreal.le
  have hcast :
      (((shannonBlockEncoder G K hK).output w).length : Capital) /
          (w.length : Capital) =
        ENNReal.ofReal
          ((((shannonBlockEncoder G K hK).output w).length : ℝ) /
            (w.length : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos hnreal]
    simp
  rw [hcast]
  exact ENNReal.ofReal_le_ofReal hratio

/-- A finite-state s-gale succeeding on a sequence yields an
information-lossless compressor of lower ratio at most s + ε.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem exists_compressor_of_gale_succeeds {k : ℕ}
    (G : FiniteStateGambler k) (S : CantorSeq)
    (s ε : ℝ) (hε : 0 < ε)
    (h : Succeeds (G.gale s) S) :
    ∃ j, ∃ C : FiniteStateTransducer j,
      IsInformationLossless C ∧
        lowerCompressionRatio C S ≤ ENNReal.ofReal (s + ε) := by
  obtain ⟨K, hK, hεK⟩ := exists_shannon_block_length ε hε
  refine ⟨Fintype.card (BlockState k K),
    shannonBlockEncoder G K hK,
    shannonBlockEncoder_isInformationLossless G K hK, ?_⟩
  unfold lowerCompressionRatio
  apply Filter.liminf_le_of_frequently_le'
  apply Filter.frequently_atTop.2
  intro N
  obtain ⟨n, hn, hcapital⟩ := h 1 (max N 1)
  have hpos : 0 < n := by omega
  refine ⟨n, (le_max_left N 1).trans hn, ?_⟩
  have hr := shannonBlockEncoder_ratio_of_gale_one
    G K hK s ε hεK.le (cantorPrefix S n)
    (by simpa only [cantorPrefix_length] using hpos) (by exact_mod_cast hcapital)
  simpa only [cantorPrefix_length] using hr

/-- Strong success of a finite-state s-gale gives an
information-lossless compressor of upper ratio at most s + ε.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem exists_compressor_of_gale_stronglySucceeds {k : ℕ}
    (G : FiniteStateGambler k) (S : CantorSeq)
    (s ε : ℝ) (hε : 0 < ε)
    (h : StronglySucceeds (G.gale s) S) :
    ∃ j, ∃ C : FiniteStateTransducer j,
      IsInformationLossless C ∧
        upperCompressionRatio C S ≤ ENNReal.ofReal (s + ε) := by
  obtain ⟨K, hK, hεK⟩ := exists_shannon_block_length ε hε
  refine ⟨Fintype.card (BlockState k K),
    shannonBlockEncoder G K hK,
    shannonBlockEncoder_isInformationLossless G K hK, ?_⟩
  obtain ⟨N, hN⟩ := h 1
  unfold upperCompressionRatio
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  apply Filter.eventually_atTop.2
  refine ⟨max N 1, ?_⟩
  intro n hn
  have hpos : 0 < n := by omega
  have hcapital : 1 ≤ G.gale s (cantorPrefix S n) := by
    exact_mod_cast hN n ((le_max_left N 1).trans hn)
  have hr := shannonBlockEncoder_ratio_of_gale_one
    G K hK s ε hεK.le (cantorPrefix S n)
    (by simpa only [cantorPrefix_length] using hpos) hcapital
  simpa only [cantorPrefix_length] using hr

private theorem le_ofReal_of_approximation {x : Capital} {s : ℝ}
    (hx : x ≠ ⊤) (hs : 0 ≤ s)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ENNReal.ofReal (s + ε)) :
    x ≤ ENNReal.ofReal s := by
  apply (ENNReal.le_ofReal_iff_toReal_le hx hs).2
  by_contra hn
  have hstrict : s < x.toReal := lt_of_not_ge hn
  let ε : ℝ := (x.toReal - s) / 2
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  have hbound := ENNReal.toReal_mono (by simp) (h ε hε)
  have hsε : 0 ≤ s + ε := add_nonneg hs hε.le
  rw [ENNReal.toReal_ofReal hsε] at hbound
  dsimp [ε] at hbound
  linarith

/-- Finite-state lower compression ratio does not exceed finite-state
dimension. See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem finiteStateCompressionRatio_le_finiteStateDimension (S : CantorSeq) :
    finiteStateCompressionRatio S ≤ finiteStateDimension S := by
  have hfinite : finiteStateCompressionRatio S ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (finiteStateCompressionRatio_le_one S)
      (by norm_num : (1 : Capital) < ⊤))
  unfold finiteStateDimension
  refine le_iInf fun k => ?_
  refine le_iInf fun G => ?_
  refine le_iInf fun s => ?_
  refine le_iInf fun hs => ?_
  refine le_iInf fun h => ?_
  apply le_ofReal_of_approximation hfinite hs
  intro ε hε
  obtain ⟨j, C, hC, hbound⟩ :=
    exists_compressor_of_gale_succeeds G S s ε hε h
  calc
    finiteStateCompressionRatio S ≤ lowerCompressionRatio C S := by
      unfold finiteStateCompressionRatio
      exact iInf_le_of_le j
        (iInf_le_of_le C (iInf_le _ hC))
    _ ≤ ENNReal.ofReal (s + ε) := hbound

/-- Finite-state upper compression ratio does not exceed finite-state
strong dimension. See Dai–Lathrop–Lutz–Mayordomo (2004),
Section 7. -/
theorem finiteStateStrongCompressionRatio_le_finiteStateStrongDimension
    (S : CantorSeq) :
    finiteStateStrongCompressionRatio S ≤ finiteStateStrongDimension S := by
  have hfinite : finiteStateStrongCompressionRatio S ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (finiteStateStrongCompressionRatio_le_one S)
      (by norm_num : (1 : Capital) < ⊤))
  unfold finiteStateStrongDimension
  refine le_iInf fun k => ?_
  refine le_iInf fun G => ?_
  refine le_iInf fun s => ?_
  refine le_iInf fun hs => ?_
  refine le_iInf fun h => ?_
  apply le_ofReal_of_approximation hfinite hs
  intro ε hε
  obtain ⟨j, C, hC, hbound⟩ :=
    exists_compressor_of_gale_stronglySucceeds G S s ε hε h
  calc
    finiteStateStrongCompressionRatio S ≤ upperCompressionRatio C S := by
      unfold finiteStateStrongCompressionRatio
      exact iInf_le_of_le j
        (iInf_le_of_le C (iInf_le _ hC))
    _ ≤ ENNReal.ofReal (s + ε) := hbound

end Kolmogorov.Gale
