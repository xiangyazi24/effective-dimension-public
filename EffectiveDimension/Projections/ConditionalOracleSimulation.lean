/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainRule
import KolmogorovMathlib.Oracle.PrefixComplexity.Basic
import KolmogorovMathlib.Oracle.Universal.Optimal
import Mathlib.Data.ENat.Lattice

/-!
# Conditional complexity under simulation of fixed oracles

If the characteristic oracle of B is Turing-reducible to that of C,
every B-relative conditional prefix decompressor is C-relative.
Optimality of the C-relative prefix machine gives one additive
constant independent of the output and condition.

The same constant bounds canonical rational-center complexities and
their maximum-over-conditions, minimum-over-outputs precision variant.

References: Lutz–Lutz (2018), Section 4 and Theorem 3;
Lutz–Stull (2020), projection information estimates.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

noncomputable section

/-- Conditional oracle-prefix complexity decreases, up to one
constant independent of both strings, when the oracle is strengthened.
The constant comes from optimality among conditional prefix machines.
Lutz–Lutz (2018), Section 4. -/
theorem oraclePrefixComplexity_mono_oracle_conditional
    (B C : Set ℕ) (hBC : charOracle B ≤ᵀ charOracle C) :
    ∃ c : ℕ, ∀ x y : BitString,
      oraclePrefixComplexity C x y ≤
        oraclePrefixComplexity B x y + (c : ENat) := by
  have hB := exists_optimalOraclePrefix_spec B
  have hC := exists_optimalOraclePrefix_spec C
  have hBdecompressor :
      IsDecompressorIn (charOracle C) (optimalOraclePrefix B) := by
    unfold IsDecompressorIn
    apply RecursiveIn.subst hB.1
    intro g hg
    simp only [Set.mem_singleton_iff] at hg
    subst hg
    exact hBC
  obtain ⟨c, hc⟩ :=
    hC.2.2 (optimalOraclePrefix B) hBdecompressor hB.2.1
  refine ⟨c, ?_⟩
  intro x y
  change KP (optimalOraclePrefix C) x y ≤
    KP (optimalOraclePrefix B) x y + (c : ENat)
  exact hc x y

/-- The natural-valued conditional complexity of a finite word
is monotone under strengthening the fixed oracle, up to a
constant chosen before the output and condition.
Lutz–Lutz (2018), Section 4. -/
theorem oraclePrefixComplexityNat_mono_oracle_conditional
    (B C : Set ℕ) (hBC : charOracle B ≤ᵀ charOracle C) :
    ∃ c : ℕ, ∀ x y : BitString,
      oraclePrefixComplexityNat C x y ≤
        oraclePrefixComplexityNat B x y + c := by
  obtain ⟨c, hc⟩ :=
    oraclePrefixComplexity_mono_oracle_conditional B C hBC
  refine ⟨c, ?_⟩
  intro x y
  have hcast :
      (oraclePrefixComplexityNat C x y : ENat) ≤
        (oraclePrefixComplexityNat B x y : ENat) + (c : ENat) := by
    rw [oraclePrefixComplexity_coe C x y,
      oraclePrefixComplexity_coe B x y]
    exact hc x y
  exact ENat.natCast_le_natCast.mp
    (by simpa only [Nat.cast_add] using hcast)

/-- The complexity of one canonical rational Euclidean center
conditioned on another obeys the fixed-pair oracle simulation
bound, uniformly over both center indices.
Lutz–Lutz (2018), Section 4, rational-center coding. -/
theorem oracleConditionalIndexComplexity_mono_oracle
    (B C : Set ℕ) (hBC : charOracle B ≤ᵀ charOracle C) :
    ∃ c : ℕ, ∀ i j : ℕ,
      oracleConditionalIndexComplexity C i j ≤
        oracleConditionalIndexComplexity B i j + c := by
  obtain ⟨c, hc⟩ :=
    oraclePrefixComplexityNat_mono_oracle_conditional B C hBC
  refine ⟨c, ?_⟩
  intro i j
  exact hc (natBits i) (natBits j)

/-- A pointwise additive bound survives a maximum over
conditional centers and a minimum over output centers.
This uses the infimum identity for extended natural addition.
Lutz–Lutz (2018), Section 4, mixed-precision complexity. -/
private theorem precisionSupInf_le_add
    {α β : Type*} (P : α → Prop) (Q : β → Prop)
    (f g : α → β → ENat) (c : ENat)
    (h : ∀ a b, f a b ≤ g a b + c) :
    (⨆ a : α, ⨆ (_ : P a),
      ⨅ b : β, ⨅ (_ : Q b), f a b) ≤
    (⨆ a : α, ⨆ (_ : P a),
      ⨅ b : β, ⨅ (_ : Q b), g a b) + c := by
  refine iSup_le fun a => iSup_le fun ha => ?_
  calc
    (⨅ b : β, ⨅ (_ : Q b), f a b) ≤
        (⨅ b : β, ⨅ (_ : Q b), g a b + c) := by
      apply iInf_mono
      intro b
      apply iInf_mono
      intro _
      exact h a b
    _ = (⨅ b : β, ⨅ (_ : Q b), g a b) + c :=
      (ENat.iInf₂_add (fun b (_ : Q b) => g a b)).symm
    _ ≤ (⨆ a : α, ⨆ (_ : P a),
          ⨅ b : β, ⨅ (_ : Q b), g a b) + c := by
      exact add_le_add
        (le_iSup_of_le a (le_iSup_of_le ha le_rfl)) le_rfl

/-- Fixed-pair oracle simulation holds for mixed-precision
Euclidean conditional complexity, with one constant independent
of the dimensions, the two precisions and both points.
Lutz–Lutz (2018), Section 4 and Theorem 3. -/
theorem conditionalPrecisionComplexity_mono_oracle
    (B C : Set ℕ) (hBC : charOracle B ≤ᵀ charOracle C) :
    ∃ c : ℕ, ∀ (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
      (r s : ℕ) (x : EuclideanSpace ℝ (Fin m))
      (y : EuclideanSpace ℝ (Fin n)),
      conditionalPrecisionComplexity m n hm hn C x y r s ≤
        conditionalPrecisionComplexity m n hm hn B x y r s +
          (c : ENat) := by
  obtain ⟨c, hc⟩ :=
    oracleConditionalIndexComplexity_mono_oracle B C hBC
  refine ⟨c, ?_⟩
  intro m n hm hn r s x y
  let P : ℕ → Prop :=
    fun j => dist ((euclideanPresentation n).ι j) y < dyadicRadius s
  let Q : ℕ → Prop :=
    fun i => dist ((euclideanPresentation m).ι i) x < dyadicRadius r
  let f : ℕ → ℕ → ENat :=
    fun j i => (oracleConditionalIndexComplexity C
      (euclideanCanonicalIndex m i)
      (euclideanCanonicalIndex n j) : ENat)
  let g : ℕ → ℕ → ENat :=
    fun j i => (oracleConditionalIndexComplexity B
      (euclideanCanonicalIndex m i)
      (euclideanCanonicalIndex n j) : ENat)
  have hfg : ∀ j i, f j i ≤ g j i + (c : ENat) := by
    intro j i
    change
      (oracleConditionalIndexComplexity C
        (euclideanCanonicalIndex m i)
        (euclideanCanonicalIndex n j) : ENat) ≤
      (oracleConditionalIndexComplexity B
        (euclideanCanonicalIndex m i)
        (euclideanCanonicalIndex n j) : ENat) + (c : ENat)
    have hnat := hc (euclideanCanonicalIndex m i)
      (euclideanCanonicalIndex n j)
    exact_mod_cast hnat
  change
    (⨆ j : ℕ, ⨆ (_ : P j),
      ⨅ i : ℕ, ⨅ (_ : Q i), f j i) ≤
    (⨆ j : ℕ, ⨆ (_ : P j),
      ⨅ i : ℕ, ⨅ (_ : Q i), g j i) + (c : ENat)
  exact precisionSupInf_le_add P Q f g (c : ENat) hfg

/-- The natural-valued mixed-precision conditional complexity
is monotone under a fixed Turing oracle reduction, with a single
additive constant independent of dimension, precision and points.
Lutz–Lutz (2018), Section 4; Lutz–Stull (2020). -/
theorem conditionalPrecisionComplexityNat_mono_oracle
    (B C : Set ℕ) (hBC : charOracle B ≤ᵀ charOracle C) :
    ∃ c : ℕ, ∀ (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
      (r s : ℕ) (x : EuclideanSpace ℝ (Fin m))
      (y : EuclideanSpace ℝ (Fin n)),
      conditionalPrecisionComplexityNat m n hm hn C x y r s ≤
        conditionalPrecisionComplexityNat m n hm hn B x y r s + c := by
  obtain ⟨c, hc⟩ :=
    conditionalPrecisionComplexity_mono_oracle B C hBC
  refine ⟨c, ?_⟩
  intro m n hm hn r s x y
  have hfiniteC :=
    conditionalPrecisionComplexity_finite m n hm hn C x y r s
  have hfiniteB :=
    conditionalPrecisionComplexity_finite m n hm hn B x y r s
  have hcast :
      (conditionalPrecisionComplexityNat m n hm hn C x y r s : ENat) ≤
        (conditionalPrecisionComplexityNat m n hm hn B x y r s : ENat) +
          (c : ENat) := by
    dsimp only [conditionalPrecisionComplexityNat]
    rw [ENat.natCast_toNat hfiniteC, ENat.natCast_toNat hfiniteB]
    exact hc m n hm hn r s x y
  exact ENat.natCast_le_natCast.mp
    (by simpa only [Nat.cast_add] using hcast)

end

end Kolmogorov.PointToSet
