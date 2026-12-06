/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Data.List.Range

/-!
# Prefixes of infinite k-ary sequences

The length-m prefix of an infinite word over `Fin k`, shared by the
k-ary Mayordomo characterization and the self-similar coding addresses
(Mayordomo 2002; Lutz–Mayordomo 2008).
-/

namespace Kolmogorov.PointToSet

/-- The length-m prefix of an infinite k-letter word. -/
def kAryPrefix {k : ℕ} (T : ℕ → Fin k) (m : ℕ) : List (Fin k) :=
  (List.range m).map T

/-- The empty prefix has no letters. -/
@[simp] theorem kAryPrefix_zero {k : ℕ} (T : ℕ → Fin k) : kAryPrefix T 0 = [] := by
  simp [kAryPrefix]

/-- The prefix contains exactly the first m symbols. -/
@[simp] theorem kAryPrefix_length {k : ℕ} (T : ℕ → Fin k) (m : ℕ) :
    (kAryPrefix T m).length = m := by
  simp [kAryPrefix]

end Kolmogorov.PointToSet
