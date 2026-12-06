/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.MaskedReal
import EffectiveDimension.Spectrum.DilutedReal

/-!
# Epoch masks with two alternating copy rates

Positions are grouped into epochs `[2^(2^j), 2^(2^(j+1)))`. In even epochs the
mask copies at the dyadic-block rate `α`, in odd epochs at the rate `β`. The
mask restricted to `[0, r)` is determined by one natural number of logarithmic
size, built from `r` and the integer parts of `α 2^k` and `β 2^k` at the stage
`k` of `r`.

Reference: D. M. Stull (2022), Lemma 37, construction of points with
prescribed lower and upper dimensions.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

/-- The epoch of a position: the double binary logarithm.
Stull (2022), Lemma 37. -/
def epoch (n : ℕ) : ℕ := Nat.log2 (Nat.log2 n)

/-- The first position of an epoch.
Stull (2022), Lemma 37. -/
def epochStart (j : ℕ) : ℕ := 2 ^ (2 ^ j)

/-- The epoch as a natural-number logarithm.
Stull (2022), Lemma 37. -/
theorem epoch_eq (n : ℕ) : epoch n = Nat.log 2 (Nat.log 2 n) := by
  simp [epoch, Nat.log2_eq_log_two]

/-- The epoch is monotone in the position.
Stull (2022), Lemma 37. -/
theorem epoch_mono {n m : ℕ} (h : n ≤ m) : epoch n ≤ epoch m := by
  rw [epoch_eq, epoch_eq]
  exact Nat.log_mono_right (Nat.log_mono_right h)

/-- The first position of an epoch lies in that epoch.
Stull (2022), Lemma 37. -/
theorem epoch_epochStart (j : ℕ) : epoch (epochStart j) = j := by
  rw [epoch_eq]
  unfold epochStart
  rw [Nat.log_pow (by norm_num), Nat.log_pow (by norm_num)]

/-- Positions before the start of epoch `j+1` have epoch at most `j`.
Stull (2022), Lemma 37. -/
theorem epoch_le_of_lt_epochStart {n j : ℕ} (h : n < epochStart (j + 1)) :
    epoch n ≤ j := by
  by_contra hj
  have hj' : j + 1 ≤ epoch n := not_le.mp hj
  rw [epoch_eq] at hj'
  have hlog : Nat.log 2 n ≠ 0 := by
    intro h0
    rw [h0] at hj'
    simp at hj'
  have h1 : 2 ^ (j + 1) ≤ Nat.log 2 n := Nat.pow_le_of_le_log hlog hj'
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    simp at hlog
  have h2 : 2 ^ (2 ^ (j + 1)) ≤ n :=
    (Nat.pow_le_pow_right (by norm_num) h1).trans
      (Nat.pow_log_le_self 2 hn0)
  exact absurd h (not_lt.mpr h2)

/-- Every position lies before the start of the epoch after its own.
Stull (2022), Lemma 37. -/
theorem lt_epochStart_epoch_succ (n : ℕ) : n < epochStart (epoch n + 1) := by
  have h1 : n < 2 ^ (Nat.log 2 n + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : Nat.log 2 n < 2 ^ (Nat.log 2 (Nat.log 2 n) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  unfold epochStart
  rw [epoch_eq]
  exact lt_of_lt_of_le h1
    (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt h2))

/-- The epoch of a position is at most the dyadic stage of the position.
Stull (2022), Lemma 37. -/
theorem epoch_le_stage (n : ℕ) : epoch n ≤ dilutionStage n := by
  rw [epoch_eq]
  unfold dilutionStage
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_le_self 2 (Nat.log 2 n)).trans
    (Nat.log_mono_right (Nat.le_succ n))

/-- The epoch is at most the logarithm of the position.
Stull (2022), Lemma 37. -/
theorem epoch_le_logb (n : ℕ) :
    (epoch n : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) :=
  (by exact_mod_cast epoch_le_stage n : (epoch n : ℝ) ≤ dilutionStage n).trans
    (dilutionStage_logarithmic n)

/-- Epoch starts exceed their index.
Stull (2022), Lemma 37. -/
theorem lt_epochStart (j : ℕ) : j < epochStart j :=
  lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self

/-- Epoch starts are monotone.
Stull (2022), Lemma 37. -/
theorem epochStart_mono {i j : ℕ} (h : i ≤ j) : epochStart i ≤ epochStart j :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

/-- Each epoch start is the square of the previous one.
Stull (2022), Lemma 37. -/
theorem epochStart_succ (j : ℕ) : epochStart (j + 1) = epochStart j ^ 2 := by
  unfold epochStart
  rw [pow_succ, pow_mul]

/-- The positions of an epoch have that epoch.
Stull (2022), Lemma 37. -/
theorem epoch_eq_of_mem {n j : ℕ} (h1 : epochStart j ≤ n)
    (h2 : n < epochStart (j + 1)) : epoch n = j :=
  le_antisymm (epoch_le_of_lt_epochStart h2)
    (by simpa only [epoch_epochStart] using epoch_mono h1)

/-- The copy rate of an epoch.
Stull (2022), Lemma 37. -/
noncomputable def epochRate (α β : ℝ) (j : ℕ) : ℝ :=
  if j % 2 = 0 then α else β

/-- The alternating mask.
Stull (2022), Lemma 37. -/
noncomputable def epochMask (α β : ℝ) (n : ℕ) : Bool :=
  cond (decide (epoch n % 2 = 0)) (dilutionCopyPosition α n)
    (dilutionCopyPosition β n)

/-- The mask on an epoch is the copy predicate of the epoch rate.
Stull (2022), Lemma 37. -/
theorem epochMask_eq_of_epoch {α β : ℝ} {n j : ℕ} (hn : epoch n = j) :
    epochMask α β n = dilutionCopyPosition (epochRate α β j) n := by
  unfold epochMask epochRate
  subst hn
  by_cases h : epoch n % 2 = 0 <;> simp [h]

/-- The mask read from a code: the precision and the two numerators.
Stull (2022), Lemma 37. -/
def epochMaskCode (c n : ℕ) : Bool :=
  cond (decide (epoch n % 2 = 0))
    (dilutionCopyFromNumerator c.unpair.1 c.unpair.2.unpair.1 n)
    (dilutionCopyFromNumerator c.unpair.1 c.unpair.2.unpair.2 n)

/-- The code of the mask below the precision `r`.
Stull (2022), Lemma 37. -/
noncomputable def epochCode (α β : ℝ) (r : ℕ) : ℕ :=
  Nat.pair r (Nat.pair (dilutionBlockNumerator α (dilutionStage r))
    (dilutionBlockNumerator β (dilutionStage r)))

/-- The code reproduces the mask below the precision.
Stull (2022), Lemma 37. -/
theorem epochMaskCode_eq (α β : ℝ) (r n : ℕ) (hn : n ≤ r) :
    epochMaskCode (epochCode α β r) n = epochMask α β n := by
  unfold epochMaskCode epochCode epochMask
  simp only [Nat.unpair_pair]
  rw [dilutionCopyFromNumerator_eq α n r hn,
    dilutionCopyFromNumerator_eq β n r hn]

/-- The epoch is primitive recursive.
Stull (2022), Lemma 37. -/
theorem epoch_primrec : Primrec epoch :=
  Kolmogorov.NatLog.nat_log2_primrec.comp Kolmogorov.NatLog.nat_log2_primrec

/-- The coded mask is primitive recursive.
Stull (2022), Lemma 37. -/
theorem epochMaskCode_primrec :
    Primrec (fun z : ℕ × ℕ => epochMaskCode z.1 z.2) := by
  let T := ℕ × ℕ
  have hc : Primrec (fun z : T => z.1) := Primrec.fst
  have hn : Primrec (fun z : T => z.2) := Primrec.snd
  have hu : Primrec (fun z : T => z.1.unpair) :=
    Primrec.unpair.comp hc
  have hr : Primrec (fun z : T => z.1.unpair.1) := Primrec.fst.comp hu
  have hrest : Primrec (fun z : T => z.1.unpair.2) := Primrec.snd.comp hu
  have hurest : Primrec (fun z : T => z.1.unpair.2.unpair) :=
    Primrec.unpair.comp hrest
  have ha : Primrec (fun z : T => z.1.unpair.2.unpair.1) :=
    Primrec.fst.comp hurest
  have hb : Primrec (fun z : T => z.1.unpair.2.unpair.2) :=
    Primrec.snd.comp hurest
  have hA : Primrec (fun z : T =>
      dilutionCopyFromNumerator z.1.unpair.1 z.1.unpair.2.unpair.1 z.2) :=
    dilutionCopyFromNumerator_primrec.comp ((hr.pair ha).pair hn)
  have hB : Primrec (fun z : T =>
      dilutionCopyFromNumerator z.1.unpair.1 z.1.unpair.2.unpair.2 z.2) :=
    dilutionCopyFromNumerator_primrec.comp ((hr.pair hb).pair hn)
  have hep : Primrec (fun z : T => epoch z.2) := epoch_primrec.comp hn
  have hmod : Primrec (fun z : T => epoch z.2 % 2) :=
    Primrec.nat_mod.comp hep (Primrec.const 2)
  have hpar : Primrec (fun z : T => decide (epoch z.2 % 2 = 0)) :=
    PrimrecPred.decide (Primrec.eq.comp hmod (Primrec.const 0))
  exact Primrec.cond hpar hA hB

/-- The coded mask has logarithmic size.
Stull (2022), Lemma 37. -/
theorem epochCode_logb (α β : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (r : ℕ) :
    Real.logb 2 ((epochCode α β r : ℝ) + 2) ≤
      4 * Real.logb 2 ((r : ℝ) + 2) + 4 := by
  have hpow : 2 ^ dilutionStage r ≤ r + 1 := by
    simpa only [dilutionStage, Nat.log2_eq_log_two] using
      (Nat.pow_log_le_self 2 (Nat.add_one_ne_zero r))
  have hnum (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
      dilutionBlockNumerator s (dilutionStage r) ≤ r + 1 := by
    have : dilutionBlockNumerator s (dilutionStage r) ≤
        2 ^ dilutionStage r := by
      unfold dilutionBlockNumerator
      apply Nat.floor_le_of_le
      push_cast
      have hp : (0 : ℝ) ≤ (2 : ℝ) ^ dilutionStage r := by positivity
      nlinarith only [h1, hp]
    omega
  have ha := hnum α hα0 hα1
  have hb := hnum β hβ0 hβ1
  set a := dilutionBlockNumerator α (dilutionStage r)
  set b := dilutionBlockNumerator β (dilutionStage r)
  have hp1 := Nat.pair_lt_max_add_one_sq a b
  have hmax : max a b + 1 ≤ r + 2 := by omega
  have hsq : (max a b + 1) ^ 2 ≤ (r + 2) ^ 2 := Nat.pow_le_pow_left hmax 2
  have hp : Nat.pair a b + 1 ≤ (r + 2) ^ 2 := by omega
  have hr1 : r + 1 ≤ (r + 2) ^ 2 := by nlinarith only
  have hp2 := Nat.pair_lt_max_add_one_sq r (Nat.pair a b)
  have hmax2 : max r (Nat.pair a b) + 1 ≤ (r + 2) ^ 2 := by omega
  have hsq2 : (max r (Nat.pair a b) + 1) ^ 2 ≤ ((r + 2) ^ 2) ^ 2 :=
    Nat.pow_le_pow_left hmax2 2
  have hlt : ((r + 2) ^ 2) ^ 2 < (r + 3) ^ 4 := by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_left (by omega) (by norm_num)
  have hdef : epochCode α β r = Nat.pair r (Nat.pair a b) := rfl
  have hnat : epochCode α β r + 2 ≤ (r + 3) ^ 4 := by
    rw [hdef]
    omega
  have hcast : (epochCode α β r : ℝ) + 2 ≤ ((r : ℝ) + 3) ^ 4 := by
    exact_mod_cast hnat
  have hlog : Real.logb 2 ((epochCode α β r : ℝ) + 2) ≤
      4 * Real.logb 2 ((r : ℝ) + 3) := by
    calc Real.logb 2 ((epochCode α β r : ℝ) + 2)
        ≤ Real.logb 2 (((r : ℝ) + 3) ^ 4) :=
          Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
            (by positivity) hcast
      _ = 4 * Real.logb 2 ((r : ℝ) + 3) := by
          rw [Real.logb_pow]
          norm_num
  have hShift : Real.logb 2 ((r : ℝ) + 3) ≤
      Real.logb 2 ((r : ℝ) + 2) + 1 := by
    have hle : (r : ℝ) + 3 ≤ 2 * ((r : ℝ) + 2) := by
      have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith only [this]
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity) hle
    rw [Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hl
    linarith only [hl]
  linarith only [hlog, hShift]

end Kolmogorov.PointToSet
