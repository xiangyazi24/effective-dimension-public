/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.FiniteState.OutputPotential
import EffectiveDimension.FiniteState.BlockMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.ENNReal


/-!
# From information-lossless compressors to finite-state gales

If an information-lossless finite-state compressor has lower compression ratio below `s` on a
sequence, some finite-state `s`-gale succeeds on it
(`exists_gambler_succeeds_of_lowerCompressionRatio_lt`); an upper ratio below `s` gives strong
success. The gambler has the compressor's states and transitions and bets the fraction
`2^{-|ν(q,1)|} h(δ(q,1)) / (γ h(q))` on `1`, where `h` is the rational output potential and
`γ > 1`; its probabilities telescope to `2^{-|C(w)|} / (γ^{|w|} h(q₀))`, so its `s`-capital grows
like `(2^{s-s₀}/γ)^n` along prefixes with `|C(S↾n)| ≤ s₀ n`. Consequently
`finiteStateDimension S ≤ finiteStateCompressionRatio S` and the strong counterpart.

References: Dai–Lathrop–Lutz–Mayordomo, Finite-state dimension, Theoret. Comput. Sci. 310
(2004), Section 7; Athreya–Hitchcock–Lutz–Mayordomo (2007), Section 6.
-/

namespace Kolmogorov.Gale

open Filter
open scoped BigOperators

private def potentialTransitionFactor {k : ℕ}
    (C : FiniteStateTransducer k) (γ : ℚ) (N : ℕ)
    (q : Fin k) (b : Bool) : ℚ :=
  (1 / 2 : ℚ) ^ (C.emit q b).length *
    FiniteStateTransducer.potential C γ N (C.next q b) /
      (γ * FiniteStateTransducer.potential C γ N q)

private def potentialOutputFactor {k : ℕ}
    (C : FiniteStateTransducer k) (γ : ℚ) (N : ℕ)
    (q : Fin k) (w : BitString) : ℚ :=
  (1 / 2 : ℚ) ^ (FiniteStateTransducer.outputFrom C q w).length /
    (γ ^ w.length * FiniteStateTransducer.potential C γ N q)

/-- The potential betting strategy associated with a finite-state compressor.
Its state and transition functions are those of the compressor; the bet on 1 is
the truncated potential transition ratio. See Dai–Lathrop–Lutz–Mayordomo (2004),
Section 7. -/
noncomputable def potentialGambler {k : ℕ}
    (C : FiniteStateTransducer k) (γ : ℚ) (N : ℕ) :
    FiniteStateGambler k where
  initial := C.initial
  next := C.next
  bet := fun q =>
    max (0 : ℚ) (min 1 (potentialTransitionFactor C γ N q true))
  bet_nonneg := by
    intro q
    exact le_max_left _ _
  bet_le_one := by
    intro q
    exact max_le (by norm_num) (min_le_left _ _)

private theorem potentialTransitionFactor_pos {k : ℕ}
    (C : FiniteStateTransducer k) (γ : ℚ) (hγ : 0 < γ)
    (N : ℕ) (q : Fin k) (b : Bool) :
    0 < potentialTransitionFactor C γ N q b := by
  have hq : 0 < FiniteStateTransducer.potential C γ N q :=
    lt_of_lt_of_le zero_lt_one
      (FiniteStateTransducer.one_le_potential C γ hγ N q)
  have hnext :
      0 < FiniteStateTransducer.potential C γ N (C.next q b) :=
    lt_of_lt_of_le zero_lt_one
      (FiniteStateTransducer.one_le_potential C γ hγ N (C.next q b))
  unfold potentialTransitionFactor
  exact div_pos (mul_pos (by positivity) hnext) (mul_pos hγ hq)

private theorem potentialTransitionFactor_sum_le_one {k : ℕ}
    (C : FiniteStateTransducer k) (γ : ℚ) (hγ : 0 < γ)
    (N : ℕ)
    (hstep : ∀ (p : BitString) (q : Fin k),
      FiniteStateTransducer.runFrom C C.initial p = q →
        (∑ b : Bool,
          (1 / 2 : ℚ) ^ (C.emit q b).length *
            FiniteStateTransducer.potential C γ N (C.next q b)) ≤
          γ * FiniteStateTransducer.potential C γ N q)
    (p : BitString) (q : Fin k)
    (hp : FiniteStateTransducer.runFrom C C.initial p = q) :
    potentialTransitionFactor C γ N q false +
      potentialTransitionFactor C γ N q true ≤ 1 := by
  have hq : 0 < FiniteStateTransducer.potential C γ N q :=
    lt_of_lt_of_le zero_lt_one
      (FiniteStateTransducer.one_le_potential C γ hγ N q)
  have hden :
      0 < γ * FiniteStateTransducer.potential C γ N q := mul_pos hγ hq
  have hraw :
      (1 / 2 : ℚ) ^ (C.emit q false).length *
          FiniteStateTransducer.potential C γ N (C.next q false) +
        (1 / 2 : ℚ) ^ (C.emit q true).length *
          FiniteStateTransducer.potential C γ N (C.next q true) ≤
        γ * FiniteStateTransducer.potential C γ N q := by
    simpa [Fintype.sum_bool, add_comm] using hstep p q hp
  unfold potentialTransitionFactor
  rw [← add_div, div_le_iff₀ hden]
  simpa using hraw

private theorem potentialGambler_bet_eq {k : ℕ}
    (C : FiniteStateTransducer k) (γ : ℚ) (hγ : 0 < γ)
    (N : ℕ)
    (hstep : ∀ (p : BitString) (q : Fin k),
      FiniteStateTransducer.runFrom C C.initial p = q →
        (∑ b : Bool,
          (1 / 2 : ℚ) ^ (C.emit q b).length *
            FiniteStateTransducer.potential C γ N (C.next q b)) ≤
          γ * FiniteStateTransducer.potential C γ N q)
    (p : BitString) (q : Fin k)
    (hp : FiniteStateTransducer.runFrom C C.initial p = q) :
    (potentialGambler C γ N).bet q =
      potentialTransitionFactor C γ N q true := by
  have hsum :=
    potentialTransitionFactor_sum_le_one C γ hγ N hstep p q hp
  have htrue :
      0 ≤ potentialTransitionFactor C γ N q true :=
    (potentialTransitionFactor_pos C γ hγ N q true).le
  have hfalse :
      0 ≤ potentialTransitionFactor C γ N q false :=
    (potentialTransitionFactor_pos C γ hγ N q false).le
  have htrue_le :
      potentialTransitionFactor C γ N q true ≤ 1 := by
    linarith
  change max 0 (min 1 (potentialTransitionFactor C γ N q true)) = _
  rw [min_eq_right htrue_le, max_eq_right htrue]

/-- At every reachable compressor state, each bit weight of the potential
gambler dominates the corresponding normalized output-potential transition
factor. See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem potentialGambler_weightBit_ge_transitionFactor {k : ℕ}
    (C : FiniteStateTransducer k) (γ : ℚ) (hγ : 0 < γ)
    (N : ℕ)
    (hstep : ∀ (p : BitString) (q : Fin k),
      FiniteStateTransducer.runFrom C C.initial p = q →
        (∑ b : Bool,
          (1 / 2 : ℚ) ^ (C.emit q b).length *
            FiniteStateTransducer.potential C γ N (C.next q b)) ≤
          γ * FiniteStateTransducer.potential C γ N q)
    (p : BitString) (q : Fin k)
    (hp : FiniteStateTransducer.runFrom C C.initial p = q)
    (b : Bool) :
    ENNReal.ofReal ((potentialTransitionFactor C γ N q b : ℚ) : ℝ) ≤
      FiniteStateGambler.weightBit (potentialGambler C γ N) q b := by
  cases b with
  | false =>
      change ENNReal.ofReal
          ((potentialTransitionFactor C γ N q false : ℚ) : ℝ) ≤
        ENNReal.ofReal (1 - ((potentialGambler C γ N).bet q : ℝ))
      apply ENNReal.ofReal_le_ofReal
      have hbet :=
        potentialGambler_bet_eq C γ hγ N hstep p q hp
      have hsum :=
        potentialTransitionFactor_sum_le_one C γ hγ N hstep p q hp
      have hineq :
          potentialTransitionFactor C γ N q false ≤
            1 - (potentialGambler C γ N).bet q := by
        rw [hbet]
        linarith
      exact_mod_cast hineq
  | true =>
      change ENNReal.ofReal
          ((potentialTransitionFactor C γ N q true : ℚ) : ℝ) ≤
        ENNReal.ofReal ((potentialGambler C γ N).bet q : ℝ)
      apply ENNReal.ofReal_le_ofReal
      have hbet :=
        potentialGambler_bet_eq C γ hγ N hstep p q hp
      rw [← hbet]

/-- The output-potential betting rule exists for every information-lossless
finite-state transducer when the potential parameter exceeds one.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem exists_potentialGambler_weightBit_ge_transitionFactor {k : ℕ}
    (C : FiniteStateTransducer k)
    (hC : IsInformationLossless C)
    (γ : ℚ) (hγ : 1 < γ) :
    ∃ N : ℕ, ∀ (p : BitString) (q : Fin k),
      FiniteStateTransducer.runFrom C C.initial p = q →
        ∀ b : Bool,
          ENNReal.ofReal
              ((potentialTransitionFactor C γ N q b : ℚ) : ℝ) ≤
            FiniteStateGambler.weightBit (potentialGambler C γ N) q b := by
  obtain ⟨N, hN⟩ :=
    FiniteStateTransducer.exists_potential_step C hC γ hγ
  refine ⟨N, ?_⟩
  intro p q hp b
  exact potentialGambler_weightBit_ge_transitionFactor
    C γ (lt_trans zero_lt_one hγ) N hN p q hp b

private theorem potentialTransitionFactor_mul_outputFactor {k : ℕ}
    (C : FiniteStateTransducer k) (γ : ℚ) (hγ : 0 < γ)
    (N : ℕ) (q : Fin k) (b : Bool) (w : BitString)
    (hq : 0 < FiniteStateTransducer.potential C γ N q)
    (hnext : 0 < FiniteStateTransducer.potential C γ N (C.next q b)) :
    potentialTransitionFactor C γ N q b *
        potentialOutputFactor C γ N (C.next q b) w =
      potentialOutputFactor C γ N q (b :: w) := by
  have hout :
      (FiniteStateTransducer.outputFrom C q (b :: w)).length =
        (C.emit q b).length +
          (FiniteStateTransducer.outputFrom C (C.next q b) w).length := by
    simp [FiniteStateTransducer.outputFrom]
  unfold potentialTransitionFactor potentialOutputFactor
  rw [hout]
  simp only [List.length_cons, pow_succ, pow_add]
  field_simp [ne_of_gt hγ, ne_of_gt hq, ne_of_gt hnext]

private theorem potentialGambler_weightFrom_ge_outputFactor {k : ℕ}
    (C : FiniteStateTransducer k) (γ : ℚ) (hγ : 0 < γ)
    (N : ℕ)
    (hstep : ∀ (p : BitString) (q : Fin k),
      FiniteStateTransducer.runFrom C C.initial p = q →
        (∑ b : Bool,
          (1 / 2 : ℚ) ^ (C.emit q b).length *
            FiniteStateTransducer.potential C γ N (C.next q b)) ≤
          γ * FiniteStateTransducer.potential C γ N q) :
    ∀ (p : BitString) (q : Fin k),
      FiniteStateTransducer.runFrom C C.initial p = q →
        ∀ w : BitString,
          ENNReal.ofReal
              ((potentialOutputFactor C γ N q w : ℚ) : ℝ) ≤
            FiniteStateGambler.weightFrom (potentialGambler C γ N) q w := by
  intro p q hp w
  induction w generalizing p q with
  | nil =>
      have hV := FiniteStateTransducer.one_le_potential C γ hγ N q
      have hVpos : 0 < FiniteStateTransducer.potential C γ N q :=
        lt_of_lt_of_le zero_lt_one hV
      have hratio : (1 : ℚ) / FiniteStateTransducer.potential C γ N q ≤ 1 := by
        rw [div_le_iff₀ hVpos]
        simpa using hV
      have hratioReal :
          (((1 : ℚ) / FiniteStateTransducer.potential C γ N q) : ℝ) ≤ 1 := by
        exact_mod_cast hratio
      simpa [potentialOutputFactor, FiniteStateTransducer.outputFrom,
        FiniteStateGambler.weightFrom] using
        (ENNReal.ofReal_le_ofReal hratioReal)
  | cons b w ih =>
      have hbit :=
        potentialGambler_weightBit_ge_transitionFactor
          C γ hγ N hstep p q hp b
      have htail :=
        ih (p ++ [b]) (C.next q b)
          (FiniteStateTransducer.reachable_next C p q b hp)
      have hq : 0 < FiniteStateTransducer.potential C γ N q :=
        lt_of_lt_of_le zero_lt_one
          (FiniteStateTransducer.one_le_potential C γ hγ N q)
      have hnext :
          0 < FiniteStateTransducer.potential C γ N (C.next q b) :=
        lt_of_lt_of_le zero_lt_one
          (FiniteStateTransducer.one_le_potential C γ hγ N (C.next q b))
      have hfactor :=
        potentialTransitionFactor_mul_outputFactor
          C γ hγ N q b w hq hnext
      rw [FiniteStateGambler.weightFrom_cons]
      calc
        ENNReal.ofReal
            ((potentialOutputFactor C γ N q (b :: w) : ℚ) : ℝ)
            = ENNReal.ofReal
                ((potentialTransitionFactor C γ N q b *
                    potentialOutputFactor C γ N (C.next q b) w : ℚ) : ℝ) := by
                  rw [← hfactor]
        _ = ENNReal.ofReal
              ((potentialTransitionFactor C γ N q b : ℚ) : ℝ) *
            ENNReal.ofReal
              ((potentialOutputFactor C γ N (C.next q b) w : ℚ) : ℝ) := by
                push_cast
                rw [ENNReal.ofReal_mul (by
                  exact_mod_cast
                    (potentialTransitionFactor_pos C γ hγ N q b).le)]
        _ ≤ FiniteStateGambler.weightBit
              (potentialGambler C γ N) q b *
            FiniteStateGambler.weightFrom
              (potentialGambler C γ N) (C.next q b) w :=
          mul_le_mul' hbit htail

/-- The potential gambler assigns at least the output-length weight divided by
the initial potential and the geometric factor to every input word.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem potentialGambler_weightFrom_lower_bound {k : ℕ}
    (C : FiniteStateTransducer k) (γ : ℚ) (hγ : 0 < γ)
    (N : ℕ)
    (hstep : ∀ (p : BitString) (q : Fin k),
      FiniteStateTransducer.runFrom C C.initial p = q →
        (∑ b : Bool,
          (1 / 2 : ℚ) ^ (C.emit q b).length *
            FiniteStateTransducer.potential C γ N (C.next q b)) ≤
          γ * FiniteStateTransducer.potential C γ N q)
    (w : BitString) :
    ENNReal.ofReal
        (((1 / 2 : ℚ) ^ (FiniteStateTransducer.output C w).length /
          (γ ^ w.length * FiniteStateTransducer.potential C γ N C.initial) : ℚ) : ℝ) ≤
      FiniteStateGambler.weightFrom
        (potentialGambler C γ N) C.initial w := by
  simpa [potentialOutputFactor, FiniteStateTransducer.output] using
    (potentialGambler_weightFrom_ge_outputFactor
      C γ hγ N hstep [] C.initial rfl w)

/-- The finite-state gale of the potential gambler dominates the exponential
capital bound determined by the compressor's output length.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem potentialGambler_gale_lower_bound {k : ℕ}
    (C : FiniteStateTransducer k) (γ : ℚ) (hγ : 0 < γ)
    (N : ℕ)
    (hstep : ∀ (p : BitString) (q : Fin k),
      FiniteStateTransducer.runFrom C C.initial p = q →
        (∑ b : Bool,
          (1 / 2 : ℚ) ^ (C.emit q b).length *
            FiniteStateTransducer.potential C γ N (C.next q b)) ≤
          γ * FiniteStateTransducer.potential C γ N q)
    (s : ℝ) (w : BitString) :
    ENNReal.ofReal
        (((2 : ℝ) ^ (s * (w.length : ℝ)) *
          (1 / 2 : ℝ) ^ (FiniteStateTransducer.output C w).length) /
          ((γ ^ w.length *
            FiniteStateTransducer.potential C γ N C.initial : ℚ) : ℝ)) ≤
      (potentialGambler C γ N).gale s w := by
  have hweight :=
    potentialGambler_weightFrom_lower_bound C γ hγ N hstep w
  have hcast :
      ((potentialOutputFactor C γ N C.initial w : ℚ) : ℝ) =
        (1 / 2 : ℝ) ^ (FiniteStateTransducer.output C w).length /
          ((γ ^ w.length *
            FiniteStateTransducer.potential C γ N C.initial : ℚ) : ℝ) := by
    simp [potentialOutputFactor, FiniteStateTransducer.output]
  have hscale :
      scale s w.length =
        ENNReal.ofReal ((2 : ℝ) ^ (s * (w.length : ℝ))) := by
    unfold scale
    rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ (2 : ℝ) ^ s)]
    apply congrArg ENNReal.ofReal
    rw [← Real.rpow_natCast, Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
  calc
    ENNReal.ofReal
        (((2 : ℝ) ^ (s * (w.length : ℝ)) *
          (1 / 2 : ℝ) ^ (FiniteStateTransducer.output C w).length) /
          ((γ ^ w.length *
            FiniteStateTransducer.potential C γ N C.initial : ℚ) : ℝ))
        =
      ENNReal.ofReal ((2 : ℝ) ^ (s * (w.length : ℝ))) *
        ENNReal.ofReal
          ((1 / 2 : ℝ) ^ (FiniteStateTransducer.output C w).length /
            ((γ ^ w.length *
              FiniteStateTransducer.potential C γ N C.initial : ℚ) : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤
            (2 : ℝ) ^ (s * (w.length : ℝ)))]
          congr 1
          ring
    _ ≤ scale s w.length *
        FiniteStateGambler.weightFrom
          (potentialGambler C γ N) C.initial w := by
          rw [← hscale, ← hcast]
          exact mul_le_mul' le_rfl hweight
    _ = (potentialGambler C γ N).gale s w := by
          rfl

/-- An information-lossless finite-state compressor admits a potential gambler
whose gale satisfies the output-length capital bound.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem exists_potentialGambler_gale_lower_bound {k : ℕ}
    (C : FiniteStateTransducer k)
    (hC : IsInformationLossless C)
    (γ : ℚ) (hγ : 1 < γ) :
    ∃ N : ℕ, ∀ (s : ℝ) (w : BitString),
      ENNReal.ofReal
          (((2 : ℝ) ^ (s * (w.length : ℝ)) *
            (1 / 2 : ℝ) ^ (FiniteStateTransducer.output C w).length) /
            ((γ ^ w.length *
              FiniteStateTransducer.potential C γ N C.initial : ℚ) : ℝ)) ≤
        (potentialGambler C γ N).gale s w := by
  obtain ⟨N, hN⟩ :=
    FiniteStateTransducer.exists_potential_step C hC γ hγ
  refine ⟨N, ?_⟩
  intro s w
  exact potentialGambler_gale_lower_bound
    C γ (lt_trans zero_lt_one hγ) N hN s w

private noncomputable def transducerOutputRate {k : ℕ}
    (C : FiniteStateTransducer k) (S : CantorSeq) (n : ℕ) : Capital :=
  ((C.output (cantorPrefix S n)).length : Capital) / (n : Capital)

private theorem outputLength_le_of_outputRate_lt {k : ℕ}
    (C : FiniteStateTransducer k) (S : CantorSeq) (s₀ : ℝ)
    {n : ℕ} (hn : 0 < n)
    (hrate : transducerOutputRate C S n < ENNReal.ofReal s₀) :
    ((C.output (cantorPrefix S n)).length : ℝ) ≤ s₀ * (n : ℝ) := by
  have hreal := ENNReal.toReal_lt_of_lt_ofReal hrate
  have hreal' :
      ((C.output (cantorPrefix S n)).length : ℝ) / (n : ℝ) < s₀ := by
    simpa [transducerOutputRate, ENNReal.toReal_div] using hreal
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  exact le_of_lt ((div_lt_iff₀ hnR).mp hreal')

private theorem half_pow_eq_two_neg (n : ℕ) :
    (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
  have hbase : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  calc
    (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n : ℝ) := by
      rw [← Real.rpow_natCast]
    _ = ((2 : ℝ) ^ (-1 : ℝ)) ^ (n : ℝ) := by rw [hbase]
    _ = (2 : ℝ) ^ ((-1 : ℝ) * (n : ℝ)) := by
      rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
    _ = (2 : ℝ) ^ (-(n : ℝ)) := by congr 1; ring

private theorem potentialGambler_capital_lower_bound_of_rate {k : ℕ}
    (C : FiniteStateTransducer k) (S : CantorSeq)
    (s s₀ : ℝ)
    (γ : ℚ) (hγ : 1 < γ)
    (N : ℕ)
    (hstep : ∀ (p : BitString) (q : Fin k),
      FiniteStateTransducer.runFrom C C.initial p = q →
        (∑ b : Bool,
          (1 / 2 : ℚ) ^ (C.emit q b).length *
            FiniteStateTransducer.potential C γ N (C.next q b)) ≤
          γ * FiniteStateTransducer.potential C γ N q)
    (B n : ℕ) (hn : 0 < n)
    (hrate : transducerOutputRate C S n < ENNReal.ofReal s₀)
    (hgrowth :
      (B : ℝ) * (FiniteStateTransducer.potential C γ N C.initial : ℝ) ≤
        ((2 : ℝ) ^ (s - s₀) / (γ : ℝ)) ^ n) :
    (B : Capital) ≤
      (potentialGambler C γ N).gale s (cantorPrefix S n) := by
  let Vq : ℚ := FiniteStateTransducer.potential C γ N C.initial
  let V : ℝ := (Vq : ℝ)
  let ρ : ℝ := (2 : ℝ) ^ (s - s₀) / (γ : ℝ)
  have hγR : 1 < (γ : ℝ) := by exact_mod_cast hγ
  have hVq : 1 ≤ Vq :=
    FiniteStateTransducer.one_le_potential C γ
      (lt_trans zero_lt_one hγ) N C.initial
  have hVpos : 0 < V := by
    dsimp [V, Vq]
    exact_mod_cast (lt_of_lt_of_le zero_lt_one hVq)
  let ell : ℕ := (C.output (cantorPrefix S n)).length
  have hlen : (ell : ℝ) ≤ s₀ * (n : ℝ) := by
    dsimp [ell]
    exact outputLength_le_of_outputRate_lt C S s₀ hn hrate
  have hpowHalf :
      (2 : ℝ) ^ (-(s₀ * (n : ℝ))) ≤ (1 / 2 : ℝ) ^ ell := by
    rw [half_pow_eq_two_neg]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    nlinarith [hlen]
  have hnum :
      (2 : ℝ) ^ ((s - s₀) * (n : ℝ)) ≤
        (2 : ℝ) ^ (s * (n : ℝ)) * (1 / 2 : ℝ) ^ ell := by
    calc
      (2 : ℝ) ^ ((s - s₀) * (n : ℝ)) =
          (2 : ℝ) ^ (s * (n : ℝ)) *
            (2 : ℝ) ^ (-(s₀ * (n : ℝ))) := by
              rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
              congr 1
              ring
      _ ≤ (2 : ℝ) ^ (s * (n : ℝ)) * (1 / 2 : ℝ) ^ ell :=
        mul_le_mul_of_nonneg_left hpowHalf (by positivity)
  have hρpow :
      ρ ^ n =
        (2 : ℝ) ^ ((s - s₀) * (n : ℝ)) / (γ : ℝ) ^ n := by
    dsimp [ρ]
    calc
      ((2 : ℝ) ^ (s - s₀) / (γ : ℝ)) ^ n =
          ((2 : ℝ) ^ (s - s₀)) ^ n / (γ : ℝ) ^ n := by
            rw [div_pow]
      _ = (2 : ℝ) ^ ((s - s₀) * (n : ℝ)) / (γ : ℝ) ^ n := by
            rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ)) (s - s₀) n]
  have hdenCast :
      ((γ ^ n * Vq : ℚ) : ℝ) = (γ : ℝ) ^ n * V := by
    dsimp [V]
    push_cast
    rfl
  have hdenpos : 0 < (γ : ℝ) ^ n * V :=
    mul_pos (pow_pos (lt_trans zero_lt_one hγR) n) hVpos
  have hdiv :
      (2 : ℝ) ^ ((s - s₀) * (n : ℝ)) /
          ((γ : ℝ) ^ n * V) ≤
        ((2 : ℝ) ^ (s * (n : ℝ)) * (1 / 2 : ℝ) ^ ell) /
          ((γ : ℝ) ^ n * V) :=
    div_le_div_of_nonneg_right hnum hdenpos.le
  have hlowReal :
      ρ ^ n / V ≤
        ((2 : ℝ) ^ (s * (n : ℝ)) * (1 / 2 : ℝ) ^ ell) /
          ((γ ^ n * Vq : ℚ) : ℝ) := by
    rw [hdenCast]
    calc
      ρ ^ n / V =
          (2 : ℝ) ^ ((s - s₀) * (n : ℝ)) /
            ((γ : ℝ) ^ n * V) := by
              rw [hρpow, div_div]
      _ ≤
          ((2 : ℝ) ^ (s * (n : ℝ)) * (1 / 2 : ℝ) ^ ell) /
            ((γ : ℝ) ^ n * V) := hdiv
  have hBreal : (B : ℝ) ≤ ρ ^ n / V := by
    apply (le_div_iff₀ hVpos).2
    simpa [ρ, V, Vq] using hgrowth
  have hBcapital :
      (B : Capital) ≤ ENNReal.ofReal (ρ ^ n / V) := by
    simpa using ENNReal.ofReal_le_ofReal hBreal
  have hGale := potentialGambler_gale_lower_bound C γ
    (lt_trans zero_lt_one hγ) N hstep s (cantorPrefix S n)
  have hGale' :
      ENNReal.ofReal
          (((2 : ℝ) ^ (s * (n : ℝ)) * (1 / 2 : ℝ) ^ ell) /
            ((γ ^ n * Vq : ℚ) : ℝ)) ≤
        (potentialGambler C γ N).gale s (cantorPrefix S n) := by
    simpa [cantorPrefix_length, ell, Vq] using hGale
  exact hBcapital.trans
    ((ENNReal.ofReal_le_ofReal hlowReal).trans hGale')

/-- An information-lossless compressor with lower compression ratio below
an exponent yields a finite-state gale that succeeds at that exponent.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem exists_gambler_succeeds_of_lowerCompressionRatio_lt {k : ℕ}
    (C : FiniteStateTransducer k) (hC : IsInformationLossless C)
    (S : CantorSeq) (s : ℝ)
    (h : lowerCompressionRatio C S < ENNReal.ofReal s) :
    ∃ j : ℕ, ∃ G : FiniteStateGambler j, Succeeds (G.gale s) S := by
  have hs : 0 < s := by
    have hpos : (0 : Capital) < ENNReal.ofReal s :=
      lt_of_le_of_lt bot_le h
    simpa using hpos
  obtain ⟨s₀, _, hlow, hhigh⟩ :=
    (ENNReal.lt_iff_exists_real_btwn).1 h
  have hs₀s : s₀ < s :=
    (ENNReal.ofReal_lt_ofReal_iff hs).1 hhigh
  have hδ : 0 < s - s₀ := sub_pos.mpr hs₀s
  have hbase : (1 : ℝ) < (2 : ℝ) ^ (s - s₀) :=
    Real.one_lt_rpow (by norm_num) hδ
  obtain ⟨γ, hγ₁, hγ₂⟩ := exists_rat_btwn hbase
  have hγ : 1 < γ := by exact_mod_cast hγ₁
  obtain ⟨N, hstep⟩ :=
    FiniteStateTransducer.exists_potential_step C hC γ hγ
  have hfreq :
      ∃ᶠ n : ℕ in atTop,
        transducerOutputRate C S n < ENNReal.ofReal s₀ := by
    have hh := frequently_lt_of_liminf_lt
      (u := fun n : ℕ =>
        ((C.output (cantorPrefix S n)).length : Capital) / (n : Capital))
      (by isBoundedDefault) hlow
    simpa [transducerOutputRate, lowerCompressionRatio] using hh
  let V : ℝ := (FiniteStateTransducer.potential C γ N C.initial : ℝ)
  let ρ : ℝ := (2 : ℝ) ^ (s - s₀) / (γ : ℝ)
  have hρ : 1 < ρ := by
    dsimp [ρ]
    apply (lt_div_iff₀ (by exact_mod_cast (lt_trans zero_lt_one hγ))).2
    simpa using hγ₂
  have hVpos : 0 < V := by
    dsimp [V]
    exact_mod_cast
      (lt_of_lt_of_le zero_lt_one
        (FiniteStateTransducer.one_le_potential C γ
          (lt_trans zero_lt_one hγ) N C.initial))
  have hpow : Tendsto (fun n : ℕ => ρ ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hρ
  refine ⟨k, potentialGambler C γ N, ?_⟩
  intro B M
  have hlarge : ∀ᶠ n : ℕ in atTop, (B : ℝ) * V ≤ ρ ^ n :=
    hpow.eventually (eventually_ge_atTop ((B : ℝ) * V))
  obtain ⟨Nlarge, hlargePow⟩ := Filter.eventually_atTop.mp hlarge
  have hfar : ∀ᶠ n : ℕ in atTop, max M (max 1 Nlarge) ≤ n :=
    Filter.eventually_atTop.2
      ⟨max M (max 1 Nlarge), fun n hn => hn⟩
  obtain ⟨n, hrate, hnfar⟩ := (hfreq.and_eventually hfar).exists
  have hn : 0 < n := by omega
  have hM : M ≤ n := by omega
  have hnlarge : Nlarge ≤ n := by omega
  have hgrowth :
      (B : ℝ) * (FiniteStateTransducer.potential C γ N C.initial : ℝ) ≤
        ((2 : ℝ) ^ (s - s₀) / (γ : ℝ)) ^ n := by
    simpa [V, ρ] using hlargePow n hnlarge
  refine ⟨n, hM, ?_⟩
  exact potentialGambler_capital_lower_bound_of_rate
    C S s s₀ γ hγ N hstep B n hn hrate hgrowth

/-- An information-lossless compressor with upper compression ratio below
an exponent yields a finite-state gale that strongly succeeds at that exponent.
See Athreya–Hitchcock–Lutz–Mayordomo (2007), Section 6. -/
theorem exists_gambler_stronglySucceeds_of_upperCompressionRatio_lt {k : ℕ}
    (C : FiniteStateTransducer k) (hC : IsInformationLossless C)
    (S : CantorSeq) (s : ℝ)
    (h : upperCompressionRatio C S < ENNReal.ofReal s) :
    ∃ j : ℕ, ∃ G : FiniteStateGambler j, StronglySucceeds (G.gale s) S := by
  have hs : 0 < s := by
    have hpos : (0 : Capital) < ENNReal.ofReal s :=
      lt_of_le_of_lt bot_le h
    simpa using hpos
  obtain ⟨s₀, _, hlow, hhigh⟩ :=
    (ENNReal.lt_iff_exists_real_btwn).1 h
  have hs₀s : s₀ < s :=
    (ENNReal.ofReal_lt_ofReal_iff hs).1 hhigh
  have hδ : 0 < s - s₀ := sub_pos.mpr hs₀s
  have hbase : (1 : ℝ) < (2 : ℝ) ^ (s - s₀) :=
    Real.one_lt_rpow (by norm_num) hδ
  obtain ⟨γ, hγ₁, hγ₂⟩ := exists_rat_btwn hbase
  have hγ : 1 < γ := by exact_mod_cast hγ₁
  obtain ⟨N, hstep⟩ :=
    FiniteStateTransducer.exists_potential_step C hC γ hγ
  have hevent :
      ∀ᶠ n : ℕ in atTop,
        transducerOutputRate C S n < ENNReal.ofReal s₀ := by
    have hh := eventually_lt_of_limsup_lt
      (u := fun n : ℕ =>
        ((C.output (cantorPrefix S n)).length : Capital) / (n : Capital))
      hlow
    simpa [transducerOutputRate, upperCompressionRatio] using hh
  let V : ℝ := (FiniteStateTransducer.potential C γ N C.initial : ℝ)
  let ρ : ℝ := (2 : ℝ) ^ (s - s₀) / (γ : ℝ)
  have hρ : 1 < ρ := by
    dsimp [ρ]
    apply (lt_div_iff₀ (by exact_mod_cast (lt_trans zero_lt_one hγ))).2
    simpa using hγ₂
  have hpow : Tendsto (fun n : ℕ => ρ ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hρ
  refine ⟨k, potentialGambler C γ N, ?_⟩
  intro B
  have hlarge : ∀ᶠ n : ℕ in atTop, (B : ℝ) * V ≤ ρ ^ n :=
    hpow.eventually (eventually_ge_atTop ((B : ℝ) * V))
  obtain ⟨Nlarge, hlargePow⟩ := Filter.eventually_atTop.mp hlarge
  obtain ⟨Nrate, hNrate⟩ := Filter.eventually_atTop.mp hevent
  refine ⟨max 1 (max Nrate Nlarge), ?_⟩
  intro n hn
  have hnpos : 0 < n := by omega
  have hrate := hNrate n (by omega)
  have hgrowth :
      (B : ℝ) * (FiniteStateTransducer.potential C γ N C.initial : ℝ) ≤
        ((2 : ℝ) ^ (s - s₀) / (γ : ℝ)) ^ n := by
    simpa [V, ρ] using hlargePow n (by omega)
  exact potentialGambler_capital_lower_bound_of_rate
    C S s s₀ γ hγ N hstep B n hnpos hrate hgrowth

private theorem finiteStateDimension_le_lowerCompressionRatio {k : ℕ}
    (C : FiniteStateTransducer k) (hC : IsInformationLossless C)
    (S : CantorSeq) :
    finiteStateDimension S ≤ lowerCompressionRatio C S := by
  refine ENNReal.le_of_forall_pos_le_add ?_
  intro ε hε hfinite
  let r := lowerCompressionRatio C S
  have hrfinite : r ≠ ⊤ := ne_of_lt hfinite
  have hεpos : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hspos : 0 < r.toReal + (ε : ℝ) :=
    add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hεpos
  have hsum :
      ENNReal.ofReal (r.toReal + (ε : ℝ)) =
        r + (ε : Capital) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg
      (by exact_mod_cast (le_of_lt hε))]
    rw [ENNReal.ofReal_toReal hrfinite]
    simp
  have hrlt : r < ENNReal.ofReal (r.toReal + (ε : ℝ)) := by
    calc
      r = ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hrfinite).symm
      _ < ENNReal.ofReal (r.toReal + (ε : ℝ)) :=
        (ENNReal.ofReal_lt_ofReal_iff hspos).2 (lt_add_of_pos_right _ hεpos)
  obtain ⟨j, G, hG⟩ :=
    exists_gambler_succeeds_of_lowerCompressionRatio_lt
      C hC S (r.toReal + (ε : ℝ)) hrlt
  have hdim :
      finiteStateDimension S ≤
        ENNReal.ofReal (r.toReal + (ε : ℝ)) := by
    unfold finiteStateDimension
    exact iInf_le_of_le j
      (iInf_le_of_le G
        (iInf_le_of_le (r.toReal + (ε : ℝ))
          (iInf_le_of_le hspos.le (iInf_le_of_le hG le_rfl))))
  rw [hsum] at hdim
  exact hdim

private theorem finiteStateStrongDimension_le_upperCompressionRatio
    {k : ℕ} (C : FiniteStateTransducer k) (hC : IsInformationLossless C)
    (S : CantorSeq) :
    finiteStateStrongDimension S ≤ upperCompressionRatio C S := by
  refine ENNReal.le_of_forall_pos_le_add ?_
  intro ε hε hfinite
  let r := upperCompressionRatio C S
  have hrfinite : r ≠ ⊤ := ne_of_lt hfinite
  have hεpos : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hspos : 0 < r.toReal + (ε : ℝ) :=
    add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hεpos
  have hsum :
      ENNReal.ofReal (r.toReal + (ε : ℝ)) =
        r + (ε : Capital) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg
      (by exact_mod_cast (le_of_lt hε))]
    rw [ENNReal.ofReal_toReal hrfinite]
    simp
  have hrlt : r < ENNReal.ofReal (r.toReal + (ε : ℝ)) := by
    calc
      r = ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hrfinite).symm
      _ < ENNReal.ofReal (r.toReal + (ε : ℝ)) :=
        (ENNReal.ofReal_lt_ofReal_iff hspos).2 (lt_add_of_pos_right _ hεpos)
  obtain ⟨j, G, hG⟩ :=
    exists_gambler_stronglySucceeds_of_upperCompressionRatio_lt
      C hC S (r.toReal + (ε : ℝ)) hrlt
  have hdim :
      finiteStateStrongDimension S ≤
        ENNReal.ofReal (r.toReal + (ε : ℝ)) := by
    unfold finiteStateStrongDimension
    exact iInf_le_of_le j
      (iInf_le_of_le G
        (iInf_le_of_le (r.toReal + (ε : ℝ))
          (iInf_le_of_le hspos.le (iInf_le_of_le hG le_rfl))))
  rw [hsum] at hdim
  exact hdim

/-- Finite-state dimension is bounded above by the infimum of lower
compression ratios of information-lossless transducers.
See Dai–Lathrop–Lutz–Mayordomo (2004), Section 7. -/
theorem finiteStateDimension_le_finiteStateCompressionRatio (S : CantorSeq) :
    finiteStateDimension S ≤ finiteStateCompressionRatio S := by
  unfold finiteStateCompressionRatio
  apply le_iInf
  intro k
  apply le_iInf
  intro C
  apply le_iInf
  intro hC
  exact finiteStateDimension_le_lowerCompressionRatio C hC S

/-- Finite-state strong dimension is bounded above by the infimum of upper
compression ratios of information-lossless transducers.
See Athreya–Hitchcock–Lutz–Mayordomo (2007), Section 6. -/
theorem finiteStateStrongDimension_le_finiteStateStrongCompressionRatio
    (S : CantorSeq) :
    finiteStateStrongDimension S ≤ finiteStateStrongCompressionRatio S := by
  unfold finiteStateStrongCompressionRatio
  apply le_iInf
  intro k
  apply le_iInf
  intro C
  apply le_iInf
  intro hC
  exact finiteStateStrongDimension_le_upperCompressionRatio C hC S

end Kolmogorov.Gale
