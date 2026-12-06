/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.StullReciprocalEstimates

/-!
# The raw reciprocal shift for slopes in the unit interval

Stull, *The Dimension Spectrum Conjecture for Planar Lines*, arXiv:2102.00134v3,
Section 5.2, equation (22). With `m = h_j - ⌊s h_j⌋` and the base point `x`
whose binary expansion is the prefix `w` of length `h_j - m` followed by zeros,
the printed points are `x_n = x + 2^(-h_j+n) / a` for `n ≤ m`, and equation (22)
asserts that `x_n` has the prefix `w` followed by the word `x_n`. The shift
`2^(-h_j+n) / a` is at least one cell width `2^(-(h_j-m))` as soon as
`a ≤ 2^(-(m-n))`. For every slope `0 < a < 1` this happens at the endpoint
`n = m`, so `x_m` leaves the dyadic cell of the prefix `w` and cannot have it as
a prefix. The statements use the same cell as the negative-slope obstruction
`stull2102_rawReciprocalShift_not_mem_prefixCell`.
-/

namespace Kolmogorov.PointToSet

/-- Stull, arXiv:2102.00134v3, equation (22), for a slope with
`a ≤ 2^(-(m-n))`. The raw shift `2^(-H+n) / a` of the prefix value `w`, of length
`H - m`, lies at or beyond the right endpoint of the dyadic cell of `w`. -/
theorem stull2102_rawReciprocalShift_not_mem_prefixCell_of_le_pow
    (a : ℝ) (ha0 : 0 < a) (w : BitString) (H m n : ℕ)
    (hnm : n ≤ m) (hmH : m ≤ H) (hw : w.length = H - m)
    (hpow : a ≤ dyadicRadius (m - n)) :
    ((Kolmogorov.bitsValue w : ℚ) : ℝ) + dyadicRadius (H - n) / a ∉
      Set.Ico ((Kolmogorov.bitsValue w : ℚ) : ℝ)
        (((Kolmogorov.bitsValue w : ℚ) : ℝ) + dyadicRadius w.length) := by
  intro h
  have hidx : H - n = w.length + (m - n) := by omega
  have hrad : dyadicRadius (H - n) = dyadicRadius w.length * dyadicRadius (m - n) := by
    rw [hidx]
    simp only [dyadicRadius, pow_add]
  have hpos := dyadicRadius_pos w.length
  have hge : dyadicRadius w.length ≤ dyadicRadius (H - n) / a := by
    rw [hrad, le_div_iff₀ ha0]
    exact mul_le_mul_of_nonneg_left hpow hpos.le
  linarith only [h.2, hge]

/-- Stull, arXiv:2102.00134v3, equation (22), at the endpoint `n = m` of the
printed family, for every slope `0 < a < 1`. The point
`x_m = x + 2^(-(h_j-m)) / a` lies strictly to the right of the dyadic cell of the
prefix `w` of length `h_j - m` that it is claimed to extend. -/
theorem stull2102_rawReciprocalShift_not_mem_prefixCell_of_lt_one
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (w : BitString) (H m : ℕ)
    (hmH : m ≤ H) (hw : w.length = H - m) :
    ((Kolmogorov.bitsValue w : ℚ) : ℝ) + dyadicRadius (H - m) / a ∉
      Set.Ico ((Kolmogorov.bitsValue w : ℚ) : ℝ)
        (((Kolmogorov.bitsValue w : ℚ) : ℝ) + dyadicRadius w.length) := by
  have h0 : dyadicRadius (m - m) = 1 := by
    simp [dyadicRadius]
  exact stull2102_rawReciprocalShift_not_mem_prefixCell_of_le_pow a ha0 w H m m le_rfl hmH hw
    (by rw [h0]; exact ha1.le)

/-- Stull, arXiv:2102.00134v3, equation (22) with its printed quantifiers
(every `n ≤ m`), for every slope `0 < a < 1`: the claim that all the points
`x_n = x + 2^(-h_j+n) / a` stay in the dyadic cell of the prefix of `x` fails. -/
theorem stull2102_rawReciprocalShift_not_forall_mem_prefixCell_of_lt_one
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (w : BitString) (H m : ℕ)
    (hmH : m ≤ H) (hw : w.length = H - m) :
    ¬ ∀ n : ℕ, n ≤ m →
      ((Kolmogorov.bitsValue w : ℚ) : ℝ) + dyadicRadius (H - n) / a ∈
        Set.Ico ((Kolmogorov.bitsValue w : ℚ) : ℝ)
          (((Kolmogorov.bitsValue w : ℚ) : ℝ) + dyadicRadius w.length) :=
  fun h => stull2102_rawReciprocalShift_not_mem_prefixCell_of_lt_one a ha0 ha1 w H m hmH hw
    (h m le_rfl)

end Kolmogorov.PointToSet
