/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PointChainComparison
import EffectiveDimension.Oracle.LiteralLength

/-!
# Stull (pinned distance sets), Lemma 2: the Case–Lutz refinement bound

D. M. Stull, *Pinned distance sets using effective dimension*, arXiv:2207.12501v2, Lemma 2
(attributed to Case and J. Lutz):

> There is a constant c ∈ ℕ such that for all n, r, s ∈ ℕ and x ∈ ℝⁿ,
> K_r(x) ≤ K_{r+s}(x) ≤ K_r(x) + K(r) + ns + a_s + c, where
> a_s = K(s) + 2 log(⌈½ log n⌉ + s + 3) + (⌈½ log n⌉ + 3)n + K(n) + 2 log n.

`stull_pinned_lemma2` states this with one constant for every dimension n, every precision pair
and every point, relative to an arbitrary oracle `A` (the printed statement is `A = ∅`).
Logarithms are base 2 and ⌈½ log n⌉ is the natural-number ceiling.

The proof uses a single decoder that works for every
dimension: rational vectors are handled as lists, and the refinement offsets are packed as the
base-`2^L` digits of one natural number.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

/-! ### Rational vectors as lists, uniformly in the dimension -/

/-- Decoding a natural number as a list of rationals. -/
def ratListDecode (i : ℕ) : Option (List ℚ) :=
  @Encodable.decode (List ℚ) Primcodable.toEncodable i

/-- Encoding a list of rationals as a natural number. -/
def ratListEncode (l : List ℚ) : ℕ :=
  @Encodable.encode (List ℚ) Primcodable.toEncodable l

/-- The coordinates of the `i`-th rational point of `ℝⁿ`, as a list of length `n`. -/
def caseLutzCoords (n i : ℕ) : List ℚ :=
  ((ratListDecode i).bind fun l => bif decide (l.length = n) then some l else none).getD
    ((List.range n).map fun _ => 0)

theorem caseLutzCoords_length (n i : ℕ) : (caseLutzCoords n i).length = n := by
  unfold caseLutzCoords
  cases ratListDecode i with
  | none => simp
  | some l =>
      by_cases hl : l.length = n
      · simp [hl]
      · simp [hl]

theorem finArrow_rat_encode (n : ℕ) (p : Fin n → ℚ) :
    @Encodable.encode (Fin n → ℚ) Primcodable.toEncodable p = ratListEncode (List.ofFn p) := by
  show @Encodable.encode _ (@Primcodable.toEncodable _ Primcodable.vector)
    ((Equiv.vectorEquivFin ℚ n).symm p) = _
  exact congrArg _ (List.Vector.toList_ofFn p)

theorem finArrow_rat_decode_apply (n i : ℕ) (j : Fin n) :
    ((@Encodable.decode (Fin n → ℚ) Primcodable.toEncodable i).getD 0) j =
      (caseLutzCoords n i).getD j 0 := by
  have hv : @Encodable.decode _ (@Primcodable.toEncodable _ Primcodable.vector) i =
      ((ratListDecode i).bind fun l =>
        if h : l.length = n then some (⟨l, h⟩ : List.Vector ℚ n) else none) := rfl
  have hd : @Encodable.decode (Fin n → ℚ) Primcodable.toEncodable i =
      (@Encodable.decode _ (@Primcodable.toEncodable _ Primcodable.vector) i).map
        (Equiv.vectorEquivFin ℚ n) :=
    @Encodable.decode_ofEquiv _ _ (@Primcodable.toEncodable _ Primcodable.vector)
      (Equiv.vectorEquivFin ℚ n).symm i
  rw [hd, hv]
  unfold caseLutzCoords
  cases ratListDecode i with
  | none => simp; rfl
  | some l =>
      by_cases hl : l.length = n
      · subst hl
        simp [Equiv.vectorEquivFin]
        rfl
      · simp [hl]; rfl

theorem caseLutz_presentation_apply (n i : ℕ) (j : Fin n) :
    (euclideanPresentation n).ι i j = ((caseLutzCoords n i).getD j 0 : ℝ) := by
  simp [euclideanPresentation, finArrow_rat_decode_apply]

theorem caseLutz_presentation_encode (n : ℕ) (p : Fin n → ℚ) :
    (euclideanPresentation n).ι (@Encodable.encode (Fin n → ℚ) Primcodable.toEncodable p) =
      rationalEuclideanPoint p := by
  apply (EuclideanSpace.equiv (Fin n) ℝ).injective
  funext j
  simp [euclideanPresentation, rationalEuclideanPoint]

/-! ### The block length -/

/-- The least `m` with `n ≤ 4^m`; it satisfies `2^m ≥ √n`. -/
def caseLutzM (n : ℕ) : ℕ := (List.range (n + 1)).findIdx fun m => decide (n ≤ 4 ^ m)

private theorem natPow_primrec₂ : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec.nat_iff.mpr Nat.Primrec.pow

theorem caseLutzM_primrec : Primrec caseLutzM := by
  have hp : Primrec₂ (fun n m : ℕ => decide (n ≤ 4 ^ m)) :=
    (Primrec.nat_le.comp Primrec.fst
      (natPow_primrec₂.comp (Primrec.const 4) Primrec.snd)).decide
  exact Primrec.list_findIdx (Primrec.list_range.comp Primrec.succ) hp

theorem caseLutzM_lt (n : ℕ) : caseLutzM n < n + 1 := by
  have h := List.findIdx_lt_length_of_exists (p := fun m => decide (n ≤ 4 ^ m))
    (xs := List.range (n + 1)) ⟨n, by simp, by
      simpa using (Nat.lt_pow_self (by norm_num : 1 < 4)).le⟩
  simpa [caseLutzM] using h

theorem caseLutzM_spec (n : ℕ) : n ≤ 4 ^ caseLutzM n := by
  have hlt : caseLutzM n < (List.range (n + 1)).length := by
    simpa using caseLutzM_lt n
  have h := List.findIdx_getElem (p := fun m => decide (n ≤ 4 ^ m))
    (xs := List.range (n + 1)) (w := hlt)
  have key : ∀ k (hk : k < (List.range (n + 1)).length),
      decide (n ≤ 4 ^ (List.range (n + 1))[k]) = true → n ≤ 4 ^ k := by
    intro k hk hh
    simpa using hh
  exact key _ hlt h

theorem caseLutzM_le (n k : ℕ) (h : n ≤ 4 ^ k) : caseLutzM n ≤ k := by
  by_contra hk
  push Not at hk
  have hkn : k < (List.range (n + 1)).length := by
    have := caseLutzM_lt n
    simp only [List.length_range]
    omega
  have h' := List.not_of_lt_findIdx (p := fun m => decide (n ≤ 4 ^ m))
    (xs := List.range (n + 1)) (i := k) hk
  simp [List.getElem_range] at h'
  omega

/-- `n ≤ 4^{⌈½ log₂ n⌉}`. -/
theorem le_four_pow_ceil_half_logb (n : ℕ) :
    n ≤ 4 ^ ⌈(1 / 2 : ℝ) * Real.logb 2 n⌉₊ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hk := Nat.le_ceil ((1 / 2 : ℝ) * Real.logb 2 n)
  set k := ⌈(1 / 2 : ℝ) * Real.logb 2 n⌉₊
  have hlog : Real.logb 2 n ≤ 2 * k := by linarith
  have h1 : (n : ℝ) ≤ (2 : ℝ) ^ (2 * (k : ℝ)) := by
    calc (n : ℝ) = (2 : ℝ) ^ (Real.logb 2 n) := (Real.rpow_logb (by norm_num) (by norm_num) hnR).symm
      _ ≤ (2 : ℝ) ^ (2 * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
  have h2 : (2 : ℝ) ^ (2 * (k : ℝ)) = ((4 ^ k : ℕ) : ℝ) := by
    rw [Real.rpow_mul (by norm_num)]
    norm_num
  exact_mod_cast h1.trans h2.le

theorem caseLutzM_le_ceil (n : ℕ) : caseLutzM n ≤ ⌈(1 / 2 : ℝ) * Real.logb 2 n⌉₊ :=
  caseLutzM_le n _ (le_four_pow_ceil_half_logb n)

/-! ### Digits in base `2^L` -/

theorem ofDigits_div_pow_mod {B : ℕ} (hB : 0 < B) (l : List ℕ) (hl : ∀ x ∈ l, x < B) (j : ℕ) :
    Nat.ofDigits B l / B ^ j % B = l.getD j 0 := by
  induction l generalizing j with
  | nil => simp [Nat.ofDigits_nil]
  | cons a l ih =>
      have ha : a < B := hl a (by simp)
      have hl' : ∀ x ∈ l, x < B := fun x hx => hl x (by simp [hx])
      rw [Nat.ofDigits_cons]
      cases j with
      | zero =>
          simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      | succ j =>
          have hdiv : (a + B * Nat.ofDigits B l) / B = Nat.ofDigits B l := by
            rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt ha, zero_add]
          rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv, ih hl' j]
          simp

/-! ### The decoder -/

/-- The refined rational point decoded from the coarse index `i`, the precisions `r, s`,
the dimension `n` and the packed offsets `E`. -/
def caseLutzOut (i r s n E : ℕ) : List ℚ :=
  (List.range n).map fun j =>
    (caseLutzCoords n i).getD j 0 +
      ((((E / 2 ^ ((s + caseLutzM n + 2) * j)) % 2 ^ (s + caseLutzM n + 2) : ℕ) : ℚ) -
          ((2 ^ (s + caseLutzM n) : ℕ) : ℚ)) *
        ((2 : ℚ) ^ (r + s + caseLutzM n))⁻¹

private theorem caseLutzCoords_computable :
    Computable (fun a : ℕ × ℕ => caseLutzCoords a.1 a.2) := by
  have hdec : Computable (fun a : ℕ × ℕ => ratListDecode a.2) :=
    Computable.decode.comp Computable.snd
  have hstep : Computable₂ (fun (a : ℕ × ℕ) (l : List ℚ) =>
      bif decide (l.length = a.1) then some l else none) := by
    have hc : Computable (fun p : (ℕ × ℕ) × List ℚ => decide (p.2.length = p.1.1)) :=
      (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.fst.comp Primrec.fst)).decide.to_comp
    exact (Computable.cond hc (Computable.option_some.comp Computable.snd)
      (Computable.const none)).to₂
  have hbind : Computable (fun a : ℕ × ℕ => (ratListDecode a.2).bind fun l =>
      bif decide (l.length = a.1) then some l else none) :=
    Computable.option_bind hdec hstep
  have hdef : Computable (fun a : ℕ × ℕ => (List.range a.1).map fun _ => (0 : ℚ)) :=
    Computable.list_map (Primrec.list_range.to_comp.comp Computable.fst)
      (Computable.const (0 : ℚ)).to₂
  exact Computable.option_getD hbind hdef

/-- One coordinate of the decoder's output, as a function of the inputs and the index. -/
def caseLutzEntry (p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) : ℚ :=
  (caseLutzCoords p.1.1.2 p.1.1.1.1.1).getD p.2 0 +
    ((((p.1.2 / 2 ^ ((p.1.1.1.2 + caseLutzM p.1.1.2 + 2) * p.2)) %
        2 ^ (p.1.1.1.2 + caseLutzM p.1.1.2 + 2) : ℕ) : ℚ) -
      ((2 ^ (p.1.1.1.2 + caseLutzM p.1.1.2) : ℕ) : ℚ)) *
    ((2 : ℚ) ^ (p.1.1.1.1.2 + p.1.1.1.2 + caseLutzM p.1.1.2))⁻¹

private theorem caseLutzDigit_computable :
    Computable (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
      (p.1.2 / 2 ^ ((p.1.1.1.2 + caseLutzM p.1.1.2 + 2) * p.2)) %
        2 ^ (p.1.1.1.2 + caseLutzM p.1.1.2 + 2)) := by
  have hs : Computable (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
  have hnn : Computable (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hE : Computable (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => p.1.2) :=
    Computable.snd.comp Computable.fst
  have hm : Computable (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => caseLutzM p.1.1.2) :=
    caseLutzM_primrec.to_comp.comp hnn
  have hpow : Computable₂ (fun a b : ℕ => a ^ b) := natPow_primrec₂.to_comp
  have hL : Computable (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
      p.1.1.1.2 + caseLutzM p.1.1.2 + 2) :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hs hm) (Computable.const 2)
  exact Primrec.nat_mod.to_comp.comp
    (Primrec.nat_div.to_comp.comp hE (hpow.comp (Computable.const 2)
      (Primrec.nat_mul.to_comp.comp hL Computable.snd)))
    (hpow.comp (Computable.const 2) hL)

private theorem caseLutzEntry_computable : Computable caseLutzEntry := by
  have hi : Computable (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp
      Computable.fst)))
  have hr : Computable (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp
      Computable.fst)))
  have hs : Computable (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
  have hnn : Computable (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hm : Computable (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => caseLutzM p.1.1.2) :=
    caseLutzM_primrec.to_comp.comp hnn
  have hpow : Computable₂ (fun a b : ℕ => a ^ b) := natPow_primrec₂.to_comp
  have hshift : Computable (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
      2 ^ (p.1.1.1.2 + caseLutzM p.1.1.2)) :=
    hpow.comp (Computable.const 2) (Primrec.nat_add.to_comp.comp hs hm)
  have hunit : Computable (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
      ((2 : ℚ) ^ (p.1.1.1.1.2 + p.1.1.1.2 + caseLutzM p.1.1.2))⁻¹) :=
    computable_rational_dyadic_unit.comp
      (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hr hs) hm)
  have hcoord : Computable (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
      (caseLutzCoords p.1.1.2 p.1.1.1.1.1).getD p.2 0) :=
    have hc2 : Computable (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        caseLutzCoords p.1.1.2 p.1.1.1.1.1) :=
      (show Computable₂ caseLutzCoords from caseLutzCoords_computable).comp hnn hi
    have hg : Computable₂ (fun (l : List ℚ) (k : ℕ) => l.getD k 0) :=
      (Primrec.list_getD (0 : ℚ)).to_comp
    hg.comp hc2 Computable.snd
  have hd := computable_nat_to_rat.comp caseLutzDigit_computable
  have hsh := computable_nat_to_rat.comp hshift
  have hsub := computable₂_ratSub.comp hd hsh
  have hmul := computable₂_ratMul.comp hsub hunit
  have hadd := computable₂_ratAdd.comp hcoord hmul
  refine hadd.of_eq fun p => ?_
  simp only [caseLutzEntry]

private theorem caseLutzOut_computable :
    Computable (fun a : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
      caseLutzOut a.1.1.1.1 a.1.1.1.2 a.1.1.2 a.1.2 a.2) := by
  have hlist : Computable (fun a : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => List.range a.1.2) :=
    Primrec.list_range.to_comp.comp (Computable.snd.comp Computable.fst)
  have hmap := Computable.list_map hlist
    (caseLutzEntry_computable.comp (Computable.fst.pair Computable.snd)).to₂
  exact hmap.of_eq fun a => rfl

/-- The five-field decoder: coarse index, `r`, `s`, `n` and packed offsets. -/
def caseLutzDecoder (fs : List BitString) : BitString :=
  natBits (ratListEncode (caseLutzOut (decodeBits (fs.getD 0 [])) (decodeBits (fs.getD 1 []))
    (decodeBits (fs.getD 2 [])) (decodeBits (fs.getD 3 [])) (decodeBits (fs.getD 4 []))))

theorem caseLutzDecoder_computable : Computable caseLutzDecoder := by
  have hf : ∀ k : ℕ, Computable (fun fs : List BitString => decodeBits (fs.getD k [])) :=
    fun k => decodeBits_computable.comp
      ((Primrec.list_getD ([] : BitString)).to_comp.comp Computable.id (Computable.const k))
  have h := caseLutzOut_computable.comp
    (((((hf 0).pair (hf 1)).pair (hf 2)).pair (hf 3)).pair (hf 4))
  exact (natBits_computable.comp (Computable.encode.comp h)).of_eq fun fs => rfl


/-! ### The refinement step -/

theorem caseLutzOut_length (i r s n E : ℕ) : (caseLutzOut i r s n E).length = n := by
  simp [caseLutzOut]

theorem abs_sub_le_dist_euclidean {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |a j - b j| ≤ dist a b := by
  rw [EuclideanSpace.dist_eq, ← Real.dist_eq]
  calc dist (a j) (b j) = Real.sqrt (dist (a j) (b j) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ Real.sqrt (∑ k, dist (a k) (b k) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => dist (a k) (b k) ^ 2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ j))

theorem dist_euclidean_le_of_coord {n m : ℕ} (hn : n ≤ 4 ^ m) (a b : EuclideanSpace ℝ (Fin n))
    (e : ℝ) (he : 0 ≤ e) (h : ∀ j, |a j - b j| ≤ e) : dist a b ≤ 2 ^ m * e := by
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ k, dist (a k) (b k) ^ 2 ≤ (2 ^ m * e) ^ 2 := by
    calc ∑ k, dist (a k) (b k) ^ 2 ≤ ∑ _k : Fin n, e ^ 2 := by
          apply Finset.sum_le_sum
          intro k _
          rw [Real.dist_eq]
          exact pow_le_pow_left₀ (abs_nonneg _) (h k) 2
      _ = (n : ℝ) * e ^ 2 := by simp
      _ ≤ (4 ^ m : ℕ) * e ^ 2 := by
          gcongr
      _ = (2 ^ m * e) ^ 2 := by
          push_cast
          rw [mul_pow, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm m 2]
  calc Real.sqrt (∑ k, dist (a k) (b k) ^ 2) ≤ Real.sqrt ((2 ^ m * e) ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = 2 ^ m * e := Real.sqrt_sq (by positivity)

/-- One refinement step: from a coarse rational point within `2^{-r}` of `x`, packed offsets `E`
with fewer than `(s + m + 2) n` bits make the decoder output a point within `2^{-(r+s)}` of `x`. -/
theorem caseLutz_refine (n r s : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : ℕ)
    (hi : dist ((euclideanPresentation n).ι i) x < dyadicRadius r) :
    ∃ E : ℕ, E < 2 ^ ((s + caseLutzM n + 2) * n) ∧ ∃ p : Fin n → ℚ,
      List.ofFn p = caseLutzOut i r s n E ∧
      dist (rationalEuclideanPoint p) x < dyadicRadius (r + s) := by
  set m := caseLutzM n with hm
  set L := s + m + 2 with hL
  set H : ℝ := ((2 : ℝ) ^ (r + s + m))⁻¹ with hH
  have hHpos : 0 < H := by positivity
  set T : ℤ := 2 ^ (s + m) with hT
  have hTR : ((T : ℤ) : ℝ) = (2 : ℝ) ^ (s + m) := by simp [hT]
  have hrad : dyadicRadius r = (T : ℝ) * H := by
    rw [hTR, hH, dyadicRadius, inv_pow, ← div_eq_mul_inv,
      show r + s + m = r + (s + m) by ring, pow_add]
    field_simp
    ring
  let q : Fin n → ℚ := fun j => (caseLutzCoords n i).getD j 0
  have hq : ∀ j, |(q j : ℝ) - x j| < dyadicRadius r := by
    intro j
    have h := abs_sub_le_dist_euclidean ((euclideanPresentation n).ι i) x j
    rw [caseLutz_presentation_apply] at h
    exact lt_of_le_of_lt h hi
  let k : Fin n → ℤ := fun j => ⌊(x j - q j) / H + 1 / 2⌋
  have hk : ∀ j, -T ≤ k j ∧ k j ≤ T ∧ |(k j : ℝ) * H - (x j - q j)| ≤ H / 2 := by
    intro j
    have ht : |(x j - q j) / H| < T := by
      rw [abs_div, abs_of_pos hHpos, div_lt_iff₀ hHpos, ← hrad, abs_sub_comm]
      exact hq j
    obtain ⟨ht1, ht2⟩ := abs_lt.mp ht
    have hf1 := Int.floor_le ((x j - q j) / H + 1 / 2)
    have hf2 := Int.lt_floor_add_one ((x j - q j) / H + 1 / 2)
    refine ⟨?_, ?_, ?_⟩
    · have : ((-T : ℤ) : ℝ) < (k j : ℝ) + 1 := by push_cast; simp only [k]; linarith
      have : -T < k j + 1 := by exact_mod_cast this
      omega
    · have : (k j : ℝ) < (T : ℝ) + 1 := by simp only [k]; linarith
      have : k j < T + 1 := by exact_mod_cast this
      omega
    · have e1 : (k j : ℝ) * H - (x j - q j) = H * ((k j : ℝ) - (x j - q j) / H) := by
        field_simp
      rw [e1, abs_mul, abs_of_pos hHpos]
      have : |(k j : ℝ) - (x j - q j) / H| ≤ 1 / 2 := by
        rw [abs_le]; simp only [k]; constructor <;> linarith
      nlinarith
  let e : Fin n → ℕ := fun j => (k j + T).toNat
  have he : ∀ j, ((e j : ℕ) : ℤ) = k j + T := fun j => Int.toNat_of_nonneg (by linarith [(hk j).1])
  have hTpow : T = 2 ^ (s + m) := rfl
  have he_lt : ∀ j, e j < 2 ^ L := by
    intro j
    have h1 : ((e j : ℕ) : ℤ) ≤ 2 * T := by rw [he]; linarith [(hk j).2.1]
    have h2 : (2 : ℤ) * T < 2 ^ L := by
      rw [hTpow, hL, show s + m + 2 = (s + m) + 1 + 1 by ring, pow_succ, pow_succ]
      have : (0 : ℤ) < 2 ^ (s + m) := by positivity
      nlinarith
    have : ((e j : ℕ) : ℤ) < ((2 ^ L : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  let D : List ℕ := List.ofFn e
  have hD : ∀ y ∈ D, y < 2 ^ L := by
    intro y hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact he_lt j
  refine ⟨Nat.ofDigits (2 ^ L) D, ?_, ?_⟩
  · have h := Nat.ofDigits_lt_base_pow_length (b := 2 ^ L) (Nat.one_lt_two_pow (by omega)) hD
    simpa [D, ← pow_mul] using h
  let p : Fin n → ℚ := fun j => q j + ((e j : ℚ) - ((2 ^ (s + m) : ℕ) : ℚ)) * ((2 : ℚ) ^ (r + s + m))⁻¹
  refine ⟨p, ?_, ?_⟩
  · apply List.ext_getElem
    · simp [caseLutzOut_length]
    · intro j h1 h2
      have hj : j < n := by simpa using h1
      have hdig : Nat.ofDigits (2 ^ L) D / 2 ^ (L * j) % 2 ^ L = e ⟨j, hj⟩ := by
        rw [pow_mul, ofDigits_div_pow_mod (by positivity) D hD j]
        simp [D, hj]
      simp only [List.getElem_ofFn, caseLutzOut, List.getElem_map, List.getElem_range]
      rw [← hm, ← hL, hdig]
  · have hcoord : ∀ j, |rationalEuclideanPoint p j - x j| ≤ H / 2 := by
      intro j
      have hk' := (hk j).2.2
      have hcast : ((((e j : ℚ) - ((2 ^ (s + m) : ℕ) : ℚ)) : ℚ) : ℝ) = (k j : ℝ) := by
        have : ((e j : ℤ) : ℝ) = (k j : ℝ) + (T : ℝ) := by exact_mod_cast he j
        push_cast at this ⊢
        rw [hTR] at this
        linarith
      have hp : rationalEuclideanPoint p j - x j = (k j : ℝ) * H - (x j - q j) := by
        simp only [rationalEuclideanPoint_apply, p]
        push_cast
        push_cast at hcast
        rw [hcast, hH]
        ring
      rw [hp]
      exact hk'
    have hle := dist_euclidean_le_of_coord (caseLutzM_spec n) (rationalEuclideanPoint p) x
      (H / 2) (by positivity) hcoord
    have hmH : (2 : ℝ) ^ m * H = dyadicRadius (r + s) := by
      rw [hH, dyadicRadius, inv_pow, pow_add 2 (r + s) m]
      field_simp
    have hpos : 0 < dyadicRadius (r + s) := by unfold dyadicRadius; positivity
    calc dist (rationalEuclideanPoint p) x ≤ 2 ^ m * (H / 2) := hle
      _ = dyadicRadius (r + s) / 2 := by rw [← hmH]; ring
      _ < dyadicRadius (r + s) := by linarith

/-! ### Lemma 2 -/

private theorem caseLutz_log_bound (n s m c' ℓ : ℕ) (hm : m ≤ c') (hℓ : ℓ ≤ (s + m + 2) * n) :
    (ℓ : ℝ) + 2 * Real.logb 2 ((ℓ : ℝ) + 1) ≤
      (n : ℝ) * s + ((c' : ℝ) + 3) * n + 2 * Real.logb 2 ((c' : ℝ) + s + 3) +
        2 * Real.logb 2 n := by
  have hℓR : (ℓ : ℝ) ≤ ((s + m + 2) * n : ℕ) := by exact_mod_cast hℓ
  have hmR : (m : ℝ) ≤ c' := by exact_mod_cast hm
  push_cast at hℓR
  have hlin : (ℓ : ℝ) ≤ (n : ℝ) * s + ((c' : ℝ) + 3) * n := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hc3 : 0 ≤ Real.logb 2 ((c' : ℝ) + s + 3) :=
    Real.logb_nonneg (by norm_num) (by linarith [(Nat.cast_nonneg c' : (0 : ℝ) ≤ c'),
      (Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : ℓ = 0 := by simpa using hℓ
    subst this
    simp
    linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : Real.logb 2 ((ℓ : ℝ) + 1) ≤ Real.logb 2 n + Real.logb 2 ((c' : ℝ) + s + 3) := by
    rw [← Real.logb_mul (by positivity) (by positivity)]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    nlinarith
  linarith

/-- **Stull (pinned distance sets), Lemma 2 (Case–Lutz).** There is a constant `c ∈ ℕ` such that
for all `n, r, s ∈ ℕ` and `x ∈ ℝⁿ`,
`K_r(x) ≤ K_{r+s}(x) ≤ K_r(x) + K(r) + ns + a_s + c`, where
`a_s = K(s) + 2 log(⌈½ log n⌉ + s + 3) + (⌈½ log n⌉ + 3)n + K(n) + 2 log n`.
The constant does not depend on the dimension. Stated relative to an arbitrary oracle `A`. -/
theorem stull_pinned_lemma2 (A : Set ℕ) :
    ∃ c : ℕ, ∀ (n r s : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      (precisionComplexityNat (euclideanPresentation n) A x (dyadicRadius r) : ℝ) ≤
          precisionComplexityNat (euclideanPresentation n) A x (dyadicRadius (r + s)) ∧
      (precisionComplexityNat (euclideanPresentation n) A x (dyadicRadius (r + s)) : ℝ) ≤
          precisionComplexityNat (euclideanPresentation n) A x (dyadicRadius r) +
            oracleNatComplexity A r + n * s +
            ((oracleNatComplexity A s : ℝ) +
              2 * Real.logb 2 ((⌈(1 / 2 : ℝ) * Real.logb 2 n⌉₊ : ℝ) + s + 3) +
              ((⌈(1 / 2 : ℝ) * Real.logb 2 n⌉₊ : ℝ) + 3) * n +
              oracleNatComplexity A n + 2 * Real.logb 2 n) + c := by
  obtain ⟨c0, hc0⟩ := oracle_tuple_bounds_composition A 5
    (fun fs => Part.some (caseLutzDecoder fs)) caseLutzDecoder_computable.computableIn.partrecIn
  obtain ⟨c1, hc1⟩ := oracleComplexity_le_length_add_log A
  refine ⟨⌈(c0 : ℝ) + c1⌉₊, fun n r s x => ?_⟩
  have hceil := Nat.le_ceil ((c0 : ℝ) + c1)
  have hδ : 0 < dyadicRadius r := by unfold dyadicRadius; positivity
  have hδ' : 0 < dyadicRadius (r + s) := by unfold dyadicRadius; positivity
  have hmono : dyadicRadius (r + s) ≤ dyadicRadius r := by
    unfold dyadicRadius
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  obtain ⟨i, hi, hKi⟩ := staticPointDimensions_attained (euclideanPresentation n) A x _ hδ
  obtain ⟨i2, hi2, hKi2⟩ := staticPointDimensions_attained (euclideanPresentation n) A x _ hδ'
  have hPr : precisionComplexityNat (euclideanPresentation n) A x (dyadicRadius r) =
      oracleNatComplexity A i := by simp [precisionComplexityNat, hKi]
  have hPrs : precisionComplexityNat (euclideanPresentation n) A x (dyadicRadius (r + s)) =
      oracleNatComplexity A i2 := by simp [precisionComplexityNat, hKi2]
  rw [hPr, hPrs]
  constructor
  · have h : precisionComplexity (euclideanPresentation n) A x (dyadicRadius r) ≤
        (oracleNatComplexity A i2 : ENat) := by
      unfold precisionComplexity
      exact iInf_le_of_le i2 (iInf_le_of_le (lt_of_lt_of_le hi2 hmono) le_rfl)
    rw [hKi] at h
    exact_mod_cast h
  obtain ⟨E, hE, p, hp, hdist⟩ := caseLutz_refine n r s x i hi
  have hle : oracleNatComplexity A i2 ≤
      oracleNatComplexity A (@Encodable.encode (Fin n → ℚ) Primcodable.toEncodable p) := by
    have h : precisionComplexity (euclideanPresentation n) A x (dyadicRadius (r + s)) ≤
        (oracleNatComplexity A (@Encodable.encode (Fin n → ℚ) Primcodable.toEncodable p) :
          ENat) :=
      by
        unfold precisionComplexity
        exact iInf_le_of_le _ (iInf_le_of_le (by rw [caseLutz_presentation_encode]; exact hdist) le_rfl)
    rw [hKi2] at h
    exact_mod_cast h
  have henc : oracleNatComplexity A (@Encodable.encode (Fin n → ℚ) Primcodable.toEncodable p) =
      oracleComplexity A
        (caseLutzDecoder [natBits i, natBits r, natBits s, natBits n, natBits E]) := by
    simp only [oracleNatComplexity, caseLutzDecoder, finArrow_rat_encode, hp, natBits,
      decodeBits_natBits, List.getD_cons_zero, List.getD_cons_succ]
  have hcomp := hc0 [natBits i, natBits r, natBits s, natBits n, natBits E] _ rfl
    (Part.mem_some _)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hcomp
  have hlen : (natBits E).length ≤ (s + caseLutzM n + 2) * n := by
    rw [natBits, Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hE
  have hlog := caseLutz_log_bound n s (caseLutzM n) _ _ (caseLutzM_le_ceil n) hlen
  have hE1 := hc1 (natBits E)
  have hcompR : (oracleComplexity A
      (caseLutzDecoder [natBits i, natBits r, natBits s, natBits n, natBits E]) : ℝ) ≤
      (oracleComplexity A (natBits i) : ℝ) + oracleComplexity A (natBits r) +
        oracleComplexity A (natBits s) + oracleComplexity A (natBits n) +
        oracleComplexity A (natBits E) + c0 := by
    have h : (oracleComplexity A
        (caseLutzDecoder [natBits i, natBits r, natBits s, natBits n, natBits E]) : ℝ) ≤
        ((oracleComplexity A (natBits i) + (oracleComplexity A (natBits r) +
          (oracleComplexity A (natBits s) + (oracleComplexity A (natBits n) +
            (oracleComplexity A (natBits E) + 0)))) + c0 : ℕ) : ℝ) := by
      exact_mod_cast hcomp
    push_cast at h
    linarith
  have hleR : (oracleNatComplexity A i2 : ℝ) ≤
      oracleNatComplexity A (@Encodable.encode (Fin n → ℚ) Primcodable.toEncodable p) := by
    exact_mod_cast hle
  rw [henc] at hleR
  simp only [oracleNatComplexity] at hleR ⊢
  linarith

end Kolmogorov.PointToSet
