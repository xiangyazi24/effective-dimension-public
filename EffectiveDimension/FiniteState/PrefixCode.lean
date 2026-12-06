/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.Gale
import KolmogorovMathlib.Prefix.KraftConverse
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn


/-!
# Finite prefix codes

Kraft's finite converse on `Fin m`-indexed length vectors: lengths with Kraft sum at most
one are realized by an injective prefix-free binary code
(`exists_finite_prefix_code_of_kraft`, from `Kolmogorov.exists_prefixFree_code_of_kraft_le_one`),
and a concatenation that starts with a codeword parses uniquely (`prefix_code_parse`). These
codes are the block codebooks of the finite-state compressors built from finite-state gales
(Dai–Lathrop–Lutz–Mayordomo 2004, Section 7).
-/

namespace Kolmogorov.Gale

/-- Kraft's finite converse realizes every finite vector of nonnegative integer
lengths with Kraft sum at most one as an injective prefix-free binary code.
See Kraft's theorem, SUV Section 7.1.4, p. 214. -/
theorem exists_finite_prefix_code_of_kraft
    {m : ℕ} (ℓ : Fin m → ℕ)
    (hK : ∑ i : Fin m, (1 / 2 : ℝ) ^ ℓ i ≤ 1) :
    ∃ code : Fin m → BitString,
      (∀ i, (code i).length = ℓ i) ∧
      Function.Injective code ∧
      Kolmogorov.IsPrefixFree (Set.range code) := by
  let lengths : List ℕ := List.ofFn ℓ
  have hK' : (lengths.map (fun n => (1 / 2 : ℝ) ^ n)).sum ≤ 1 := by
    simpa [lengths, List.map_ofFn, List.sum_ofFn] using hK
  obtain ⟨f, hlen, hinj, hpf⟩ :=
    Kolmogorov.exists_prefixFree_code_of_kraft_le_one lengths hK'
  let cast : Fin m → Fin lengths.length := fun i =>
    ⟨i.val, by simp [lengths]⟩
  let code : Fin m → BitString := fun i => f (cast i)
  refine ⟨code, ?_, ?_, ?_⟩
  · intro i
    simpa [code, cast, lengths, List.get_ofFn] using hlen (cast i)
  · intro i j hij
    apply Fin.ext
    have hcast : cast i = cast j := hinj (by simpa [code] using hij)
    simpa [cast] using congrArg Fin.val hcast
  · intro a ha b hb hab
    rcases ha with ⟨i, rfl⟩
    rcases hb with ⟨j, rfl⟩
    exact hpf (Set.mem_range_self (cast i))
      (Set.mem_range_self (cast j)) hab

/-- An injective prefix-free binary code has unique parsing of a concatenation
of two codewords: both first codewords are prefixes of the same word, hence
comparable, and prefix-freeness forces equality. See the prefix-code property,
SUV Theorem 137, p. 213. -/
theorem prefix_code_parse
    {m : ℕ} {code : Fin m → BitString}
    (hinj : Function.Injective code)
    (hpf : Kolmogorov.IsPrefixFree (Set.range code))
    (i j : Fin m) (x y : BitString)
    (hxy : code i ++ x = code j ++ y) :
    i = j ∧ x = y := by
  have hi : code i <+: code i ++ x := List.prefix_append _ _
  have hj : code j <+: code i ++ x := by
    rw [hxy]
    exact List.prefix_append _ _
  have hcode : code i = code j := by
    rcases List.prefix_or_prefix_of_prefix hi hj with hij | hji
    · exact hpf (Set.mem_range_self i) (Set.mem_range_self j) hij
    · exact (hpf (Set.mem_range_self j) (Set.mem_range_self i) hji).symm
  have htail : code i ++ x = code i ++ y := by
    simpa only [hcode.symm] using hxy
  exact ⟨hinj hcode, List.append_cancel_left htail⟩

end Kolmogorov.Gale
