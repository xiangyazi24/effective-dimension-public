/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.BinaryCoding
import EffectiveDimension.Spectrum.SparseScales
import EffectiveDimension.Euclidean.RelativeRandomReal
import EffectiveDimension.Line.Intersection
import EffectiveDimension.Line.Basic
import EffectiveDimension.Line.ConditionalProjection
import EffectiveDimension.Euclidean.PointChainGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary slope insertion along separated sparse scales

The fractional slope digits are copied into dyadic blocks of an
abscissa. The copied digits are recovered from the exact dyadic
abscissa grid under the canonical-expansion hypothesis.
Stull (2022), Section 4.2 and Lemma 10.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability

/-- The beginning of the slope-copy region at stage j.
Stull (2022), Section 4.2. -/
noncomputable def slopeCopyCut (s : ℝ) (h : ℕ → ℕ)
    (j : ℕ) : ℕ :=
  ⌊s * (h j : ℝ)⌋₊

/-- The copy regions are nonempty and separated by fresh regions.
Stull (2022), Section 4.2. -/
def IsSeparatedSlopeBlockSchedule (s : ℝ) (h : ℕ → ℕ)
    (J₀ : ℕ) : Prop :=
  ∀ j : ℕ, J₀ ≤ j →
    h j < slopeCopyCut s h (j + 1) ∧
    slopeCopyCut s h j < h j

/-- The zero-based position n lies in the stage-j slope-copy region.
Stull (2022), Section 4.2. -/
def IsSlopeCopyPosition (s : ℝ) (h : ℕ → ℕ)
    (J₀ n j : ℕ) : Prop :=
  J₀ ≤ j ∧ slopeCopyCut s h j < n + 1 ∧ n + 1 ≤ h j

/-- Beyond the initial stage, the copy cuts are nondecreasing.
Stull (2022), Section 4.2, separation of the sparse stages. -/
theorem slopeCopyCut_mono_of_separation
    (s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ)
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀)
    {j k : ℕ} (hj : J₀ ≤ j) (hjk : j ≤ k) :
    slopeCopyCut s h j ≤ slopeCopyCut s h k := by
  induction k, hjk using Nat.le_induction with
  | base =>
      exact le_rfl
  | succ k hle ih =>
      have hk : J₀ ≤ k := le_trans hj hle
      have hstep := hsep k hk
      omega

/-- At most one separated copy block contains a given bit position.
Stull (2022), Section 4.2, disjointness of copy intervals. -/
theorem slopeCopyPosition_unique
    (s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ)
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀)
    {n j k : ℕ}
    (hj : IsSlopeCopyPosition s h J₀ n j)
    (hk : IsSlopeCopyPosition s h J₀ n k) : j = k := by
  rcases hj with ⟨hjstart, hjlow, hjhigh⟩
  rcases hk with ⟨hkstart, hklow, hkhig⟩
  rcases lt_trichotomy j k with hlt | heq | hgt
  · have hcut : slopeCopyCut s h (j + 1) ≤
        slopeCopyCut s h k :=
      slopeCopyCut_mono_of_separation s h J₀ hsep
        (by omega) (by omega)
    have hgap := (hsep j hjstart).1
    omega
  · exact heq
  · have hcut : slopeCopyCut s h (k + 1) ≤
        slopeCopyCut s h j :=
      slopeCopyCut_mono_of_separation s h J₀ hsep
        (by omega) (by omega)
    have hgap := (hsep k hkstart).1
    omega

open Classical in
/-- Insert the initial fractional digits of the slope into each
copy region; use the digits of y outside those regions.
Stull (2022), Section 4.2, construction of the abscissa. -/
noncomputable def slopeInsertedBits
    (a y s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ) (n : ℕ) : Bool :=
  if hc : ∃ j : ℕ, IsSlopeCopyPosition s h J₀ n j then
    signedBinaryBit a (n - slopeCopyCut s h (Nat.find hc))
  else
    signedBinaryBit y n

/-- The real abscissa represented by the inserted binary stream.
Stull (2022), Section 4.2. -/
noncomputable def slopeInsertedAbscissa
    (a y s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ) : ℝ :=
  binaryReal (slopeInsertedBits a y s h J₀)

/-- A bit in a separated stage-j copy region is the corresponding
initial fractional digit of the slope.
Stull (2022), Section 4.2, copying rule. -/
theorem slopeInsertedBits_copy
    (a y s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ)
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀)
    (n j : ℕ) (hj : IsSlopeCopyPosition s h J₀ n j) :
    slopeInsertedBits a y s h J₀ n =
      signedBinaryBit a (n - slopeCopyCut s h j) := by
  classical
  unfold slopeInsertedBits
  split_ifs with hc
  · have hfound : IsSlopeCopyPosition s h J₀ n (Nat.find hc) :=
      Nat.find_spec hc
    have heq : Nat.find hc = j :=
      slopeCopyPosition_unique s h J₀ hsep hfound hj
    simp only [heq]
  · exact (hc ⟨j, hj⟩).elim

/-- Outside every copy region, the inserted stream retains the
original bit of y.
Stull (2022), Section 4.2, fresh-random regions. -/
theorem slopeInsertedBits_fresh
    (a y s : ℝ) (h : ℕ → ℕ) (J₀ n : ℕ)
    (hn : ¬ ∃ j : ℕ, IsSlopeCopyPosition s h J₀ n j) :
    slopeInsertedBits a y s h J₀ n = signedBinaryBit y n := by
  classical
  unfold slopeInsertedBits
  exact dite_eq_right hn

/-- At any precision within a copy block, its k-th available
fractional digit is exactly the k-th digit of the slope.
Stull (2022), Section 4.2 and Lemma 10. -/
theorem slopeInsertedBits_window
    (a y s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ)
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀)
    (j r k : ℕ) (hj : J₀ ≤ j)
    (hqr : slopeCopyCut s h j < r) (hr : r ≤ h j)
    (hk : k < r - slopeCopyCut s h j) :
    slopeInsertedBits a y s h J₀ (slopeCopyCut s h j + k) =
      signedBinaryBit a k := by
  have hpos : IsSlopeCopyPosition s h J₀
      (slopeCopyCut s h j + k) j := by
    dsimp only [IsSlopeCopyPosition]
    omega
  have hh := slopeInsertedBits_copy a y s h J₀ hsep
    (slopeCopyCut s h j + k) j hpos
  simpa only [Nat.add_sub_cancel_left] using hh

/-- Dropping the first q_j digits of the length-r inserted prefix
recovers exactly the first r-q_j fractional slope digits.
Stull (2022), Section 4.2 and Lemma 10. -/
theorem slopeInsertedBits_prefix_drop
    (a y s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ)
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀)
    (j r : ℕ) (hj : J₀ ≤ j)
    (hqr : slopeCopyCut s h j < r) (hr : r ≤ h j) :
    (binaryPrefix (slopeInsertedBits a y s h J₀) r).drop
        (slopeCopyCut s h j) =
      binaryPrefix (signedBinaryBit a) (r - slopeCopyCut s h j) := by
  have hle : slopeCopyCut s h j ≤ r := hqr.le
  have hsum : slopeCopyCut s h j +
      (r - slopeCopyCut s h j) = r :=
    Nat.add_sub_of_le hle
  calc
    (binaryPrefix (slopeInsertedBits a y s h J₀) r).drop
        (slopeCopyCut s h j) =
        ((List.range (slopeCopyCut s h j +
          (r - slopeCopyCut s h j))).map
            (slopeInsertedBits a y s h J₀)).drop
              (slopeCopyCut s h j) := by
          rw [binaryPrefix, hsum]
    _ = (List.range (r - slopeCopyCut s h j)).map
          (fun k => slopeInsertedBits a y s h J₀
            (slopeCopyCut s h j + k)) := by
          rw [List.range_add, List.map_append,
            List.drop_left' (by simp), List.map_map]
          rfl
    _ = binaryPrefix (signedBinaryBit a)
          (r - slopeCopyCut s h j) := by
          unfold binaryPrefix
          apply List.map_congr_left
          intro k hk
          exact slopeInsertedBits_window a y s h J₀ hsep
            j r k hj hqr hr (List.mem_range.mp hk)

/-- A binary inserted abscissa is nonnegative without any
canonicality or randomness hypothesis.
Stull (2022), Section 4.2. -/
theorem slopeInsertedAbscissa_nonneg
    (a y s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ) :
    0 ≤ slopeInsertedAbscissa a y s h J₀ := by
  change (0 : ℝ) ≤ ∑' n : ℕ,
    (if slopeInsertedBits a y s h J₀ n then (1 : ℝ) else 0) /
      2 ^ (n + 1)
  apply tsum_nonneg
  intro n
  split_ifs <;> positivity

/-- Appending one signed fractional digit to a binary prefix.
Stull (2022), Lemma 3, signed expansion. -/
theorem signedBinaryPrefix_succ (a : ℝ) (k : ℕ) :
    binaryPrefix (signedBinaryBit a) (k + 1) =
      binaryPrefix (signedBinaryBit a) k ++ [signedBinaryBit a k] := by
  simp [binaryPrefix, List.range_succ]

/-- The signed dyadic floor is the integer part followed by
the finite initial binary digits of the fractional part.
Stull (2022), Lemma 3 and Section 4.2. -/
theorem signedBinaryPrefix_floor_num (a : ℝ) (k : ℕ) :
    ⌊(2 : ℝ) ^ k * a⌋ =
      (2 : ℤ) ^ k * ⌊a⌋ +
        (Kolmogorov.bitsNum (binaryPrefix (signedBinaryBit a) k) : ℤ) := by
  induction k with
  | zero =>
      simp [binaryPrefix, Kolmogorov.bitsNum]
  | succ k ih =>
      have hstep := signedBinaryBit_floor_identity a k
      rw [hstep, signedBinaryPrefix_succ,
        Kolmogorov.bitsNum_append_singleton, ih]
      push_cast
      rw [pow_succ]
      ring

/-- Add the one hardwired signed integer part to a finite
fractional slope prefix.
Stull (2022), Section 4.2 and Lemma 10. -/
noncomputable def slopeFractionalApproximation
    (a : ℝ) (w : BitString) : ℚ :=
  (⌊a⌋ : ℚ) + Kolmogorov.bitsValue w

/-- For a fixed slope, the signed-integer-part reconstruction is
a computable function of the fractional bit string.
Stull (2022), Lemma 10, description of the slope. -/
theorem slopeFractionalApproximation_computable (a : ℝ) :
    Computable (slopeFractionalApproximation a) := by
  have hbase : Computable (fun _ : BitString => (⌊a⌋ : ℚ)) :=
    Computable.const _
  have hbits : Computable (fun w : BitString =>
      Kolmogorov.bitsValue w) :=
    Kolmogorov.computable_bitsValue
  have h := computable₂_ratAdd.comp hbase hbits
  exact h

/-- The signed integer part and length-k fractional digits
produce exactly the signed scale-k dyadic floor of a.
Stull (2022), Lemma 3 and Lemma 10. -/
theorem slopeFractionalApproximation_eq_floor (a : ℝ) (k : ℕ) :
    slopeFractionalApproximation a
      (binaryPrefix (signedBinaryBit a) k) =
        realDyadicFloor a k := by
  have hnum := signedBinaryPrefix_floor_num a k
  rw [mul_comm ((2 : ℝ) ^ k) a] at hnum
  have hrat :
      (⌊a * (2 : ℝ) ^ k⌋ : ℚ) =
        (2 : ℚ) ^ k * (⌊a⌋ : ℚ) +
          (Kolmogorov.bitsNum
            (binaryPrefix (signedBinaryBit a) k) : ℚ) := by
    exact_mod_cast hnum
  unfold slopeFractionalApproximation realDyadicFloor
    Kolmogorov.bitsValue
  rw [binaryPrefix_length, hrat]
  have hpow : (2 : ℚ) ^ k ≠ 0 := by positivity
  field_simp [hpow]

/-- Recovering the first k signed fractional digits approximates
the slope from below with error strictly below 2^(-k).
Stull (2022), Lemma 10, slope-recovery geometry. -/
theorem slopeFractionalApproximation_error (a : ℝ) (k : ℕ) :
    0 ≤ a - (slopeFractionalApproximation a
      (binaryPrefix (signedBinaryBit a) k) : ℝ) ∧
    a - (slopeFractionalApproximation a
      (binaryPrefix (signedBinaryBit a) k) : ℝ) <
      dyadicRadius k := by
  rw [slopeFractionalApproximation_eq_floor]
  exact realDyadicFloor_error a k

/-- Decode the length-r binary grid word and discard its first
q positions, leaving the embedded slope-prefix digits.
Stull (2022), Lemma 10, finite-prefix reconstruction. -/
def slopeGridPrefixTail (z : (BitString × ℕ) × ℕ) : BitString :=
  (binaryGridCodeToPrefix z.1).drop z.2

/-- Extraction of a prescribed tail of a dyadic grid prefix
is a computable transformation of finite codes and integers.
Stull (2022), Lemma 10. -/
theorem slopeGridPrefixTail_computable :
    Computable slopeGridPrefixTail := by
  have hfst : Computable (@Prod.fst (BitString × ℕ) ℕ) :=
    Computable.fst
  have hsnd : Computable (@Prod.snd (BitString × ℕ) ℕ) :=
    Computable.snd
  have hbits : Computable (fun z : (BitString × ℕ) × ℕ =>
      binaryGridCodeToPrefix z.1) := by
    have h := binaryGridCodeToPrefix_computable.comp hfst
    exact h
  have h := Primrec.list_drop.to_comp.comp hsnd hbits
  exact h

/-- Under canonical expansion, the exact r-grid of the
constructed abscissa determines the length-(r-q_j)
fractional slope prefix.
Stull (2022), Lemma 10, binary-grid recovery. -/
theorem slopeInsertion_grid_recovers_fractional_prefix
    (a y s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ)
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀)
    (hcan : HasCanonicalBinaryExpansion
      (slopeInsertedBits a y s h J₀))
    (j r : ℕ) (hj : J₀ ≤ j)
    (hqr : slopeCopyCut s h j < r) (hr : r ≤ h j) :
    slopeGridPrefixTail
      ((rationalEuclideanVectorCode 1
        (realDyadicGrid
          (euclideanOne (slopeInsertedAbscissa a y s h J₀)) r),
          r), slopeCopyCut s h j) =
      binaryPrefix (signedBinaryBit a)
        (r - slopeCopyCut s h j) := by
  dsimp only [slopeGridPrefixTail, slopeInsertedAbscissa]
  rw [binaryGridCodeToPrefix_eq_prefix _ hcan r]
  exact slopeInsertedBits_prefix_drop a y s h J₀ hsep
    j r hj hqr hr

/-- Decode the copied fractional slope bits and add its fixed
signed integer part to obtain a rational slope approximation.
Stull (2022), Lemma 10. -/
noncomputable def slopeGridApproximation
    (a : ℝ) (z : (BitString × ℕ) × ℕ) : ℚ :=
  slopeFractionalApproximation a (slopeGridPrefixTail z)

/-- The rational slope approximation is computable from the
grid code, scale and copy cut when the slope is fixed.
Stull (2022), Lemma 10. -/
theorem slopeGridApproximation_computable (a : ℝ) :
    Computable (slopeGridApproximation a) := by
  have h := (slopeFractionalApproximation_computable a).comp
    slopeGridPrefixTail_computable
  exact h

/-- The exact r-grid of the abscissa reconstructs the signed
scale-(r-q_j) dyadic floor of the slope.
Stull (2022), Lemma 10, slope-recovery estimate. -/
theorem slopeInsertion_grid_approximation_error
    (a y s : ℝ) (h : ℕ → ℕ) (J₀ : ℕ)
    (hsep : IsSeparatedSlopeBlockSchedule s h J₀)
    (hcan : HasCanonicalBinaryExpansion
      (slopeInsertedBits a y s h J₀))
    (j r : ℕ) (hj : J₀ ≤ j)
    (hqr : slopeCopyCut s h j < r) (hr : r ≤ h j) :
    0 ≤ a - (slopeGridApproximation a
      ((rationalEuclideanVectorCode 1
        (realDyadicGrid
          (euclideanOne (slopeInsertedAbscissa a y s h J₀)) r),
          r), slopeCopyCut s h j) : ℝ) ∧
    a - (slopeGridApproximation a
      ((rationalEuclideanVectorCode 1
        (realDyadicGrid
          (euclideanOne (slopeInsertedAbscissa a y s h J₀)) r),
          r), slopeCopyCut s h j) : ℝ) <
      dyadicRadius (r - slopeCopyCut s h j) := by
  dsimp only [slopeGridApproximation]
  rw [slopeInsertion_grid_recovers_fractional_prefix
    a y s h J₀ hsep hcan j r hj hqr hr]
  exact slopeFractionalApproximation_error a
    (r - slopeCopyCut s h j)

/-- The intercept recovered by subtracting an approximate
slope-times-abscissa from an approximate ordinate has three
explicit error contributions.
Stull (2022), Lemma 10, reconstruction of the intercept. -/
theorem slopeInsertion_intercept_error
    (a b x a₀ x₀ y₀ : ℝ) :
    |b - (y₀ - a₀ * x₀)| ≤
      |a * x + b - y₀| +
        |a - a₀| * |x| + |a₀| * |x - x₀| := by
  have tri : ∀ u v : ℝ, |u - v| ≤ |u| + |v| := by
    intro u v
    have h1 := le_abs_self u
    have h2 := neg_abs_le u
    have h3 := le_abs_self v
    have h4 := neg_abs_le v
    rw [abs_le]
    constructor <;> linarith
  have heq : b - (y₀ - a₀ * x₀) =
      ((a * x + b - y₀) - (a - a₀) * x) - a₀ * (x - x₀) := by ring
  rw [heq]
  calc
    |((a * x + b - y₀) - (a - a₀) * x) - a₀ * (x - x₀)|
        ≤ |(a * x + b - y₀) - (a - a₀) * x| + |a₀ * (x - x₀)| := tri _ _
    _ ≤ (|a * x + b - y₀| + |(a - a₀) * x|) + |a₀ * (x - x₀)| := by
        have := tri (a * x + b - y₀) ((a - a₀) * x)
        linarith
    _ = |a * x + b - y₀| + |a - a₀| * |x| + |a₀| * |x - x₀| := by
        rw [abs_mul, abs_mul]

/-- On the unit interval, the slope error contributes at most
its absolute magnitude to the intercept error.
Stull (2022), Lemma 10, bounded-abscissa estimate. -/
theorem slopeInsertion_intercept_error_unit
    (a b x a₀ x₀ y₀ : ℝ)
    (hx : |x| ≤ 1) :
    |b - (y₀ - a₀ * x₀)| ≤
      |a * x + b - y₀| + |a - a₀| +
        |a₀| * |x - x₀| := by
  have hbound := slopeInsertion_intercept_error a b x a₀ x₀ y₀
  have hmul : |a - a₀| * |x| ≤ |a - a₀| * 1 :=
    mul_le_mul_of_nonneg_left hx (abs_nonneg (a - a₀))
  linarith only [hbound, hmul]

end Kolmogorov.PointToSet
