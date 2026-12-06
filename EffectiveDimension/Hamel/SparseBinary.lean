/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.BinaryCoding
import Mathlib.Data.Finset.Card

/-!
# Alternating sparse binary masks

The two masks are unions of alternating half-open blocks
[m_k,m_{k+1}), with the repaired schedule m_k = 2^(k^2)-1.
Their binary images are the real numbers obtained by retaining the
digits in one mask and setting all other binary digits to zero.

References: Lutz–Qi–Yu, “The Point-to-Set Principle and the
Dimensions of Hamel Bases” (2024), Theorem 1 and the sparse
binary construction in §§2–3, with the repaired schedule
m_k = 2^(k^2)-1.
-/

namespace Kolmogorov.PointToSet

open Classical

noncomputable section

/-- The repaired endpoint m_k = 2^(k^2)-1 for the alternating
binary blocks. Lutz–Qi–Yu (2024), sparse binary construction. -/
def hamelBlockEndpoint (k : ℕ) : ℕ := 2 ^ (k ^ 2) - 1

/-- The j-th alternating binary mask: it consists of all positions
in blocks [m_k,m_{k+1}) for which k has parity j. The endpoint
schedule is the repaired one given above.
Lutz–Qi–Yu (2024), Theorem 1, sparse spanning construction. -/
def hamelMask (j : Fin 2) : Set ℕ :=
  {i | ∃ k : ℕ,
    hamelBlockEndpoint k ≤ i ∧
    i < hamelBlockEndpoint (k + 1) ∧
    k % 2 = j.val}

/-- The binary image supported on M. A sequence supplies a binary
digit at every natural position, but digits outside M are suppressed.
The series convention agrees with the repository's binaryReal.
Lutz–Qi–Yu (2024), Theorem 1, sparse binary construction. -/
def binaryImage (M : Set ℕ) : Set ℝ :=
  Set.range fun b : ℕ → Bool =>
    binaryReal (fun i => if i ∈ M then b i else false)

/-- Zero belongs to every sparse binary image, by taking the
identically-zero binary sequence.
Lutz–Qi–Yu (2024), Theorem 1, binary-image construction. -/
theorem zero_mem_binaryImage (M : Set ℕ) :
    0 ∈ binaryImage M := by
  refine ⟨fun _ => false, ?_⟩
  simp [binaryReal]

/-- Membership in a sparse binary image is witnessed by a binary
sequence whose digits are suppressed outside the mask.
Lutz–Qi–Yu (2024), Theorem 1, binary-image construction. -/
theorem mem_binaryImage_iff (M : Set ℕ) (x : ℝ) :
    x ∈ binaryImage M ↔
      ∃ b : ℕ → Bool,
        binaryReal (fun i => if i ∈ M then b i else false) = x := by
  rfl

end

end Kolmogorov.PointToSet
