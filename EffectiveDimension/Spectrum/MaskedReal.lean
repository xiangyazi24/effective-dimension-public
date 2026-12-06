/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.BinaryPrefixTransfer

/-!
# Masked binary reals

For a mask `m : ℕ → Bool` and a bit stream `y`, the masked stream keeps the
digits of `y` at the positions where `m` holds and is zero elsewhere. When the
mask restricted to `[0, r)` is given by a short code, the precision complexity
of the masked real at precision `r` is at most the number of kept positions
plus a logarithmic overhead, and the precision complexity of `y` at precision
`r` is at most that of the masked real plus the number of dropped positions
plus a logarithmic overhead.

Reference: D. M. Stull (2022), Lemma 37, construction of points with
prescribed lower and upper dimensions.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

/-- The stream that keeps the digits of `y` on the positions of the mask.
Stull (2022), Lemma 37. -/
def maskedBits (m y : ℕ → Bool) (n : ℕ) : Bool := m n && y n

/-- The number of mask positions below `r`.
Stull (2022), Lemma 37. -/
def maskOnCount (m : ℕ → Bool) (r : ℕ) : ℕ :=
  ((List.range r).filter m).length

/-- The number of non-mask positions below `r`.
Stull (2022), Lemma 37. -/
def maskOffCount (m : ℕ → Bool) (r : ℕ) : ℕ :=
  ((List.range r).filter (fun n => !m n)).length

/-- The mask positions and the non-mask positions below `r` together number `r`.
Stull (2022), Lemma 37. -/
theorem maskOnCount_add_maskOffCount (m : ℕ → Bool) (r : ℕ) :
    maskOnCount m r + maskOffCount m r = r := by
  have h := List.length_eq_length_filter_add (l := List.range r) m
  rw [List.length_range] at h
  unfold maskOnCount maskOffCount
  omega

/-- Reading the filtered list at the number of earlier kept positions returns
the value at the position itself.
Stull (2022), Lemma 37. -/
theorem filterMap_getD (p f : ℕ → Bool) : ∀ r n : ℕ, n < r → p n = true →
    ((List.range n).filter p).length <
        (((List.range r).filter p).map f).length ∧
      (((List.range r).filter p).map f).getD
        (((List.range n).filter p).length) false = f n := by
  intro r
  induction r with
  | zero => intro n hn; omega
  | succ r ih =>
    intro n hn hp
    rw [List.range_succ, List.filter_append, List.map_append]
    by_cases hnr : n = r
    · subst hnr
      have hsingle : List.filter p [n] = [n] := by simp [hp]
      rw [hsingle]
      refine ⟨by simp, ?_⟩
      rw [List.getD_append_right _ _ _ _ (by simp)]
      simp
    · have hlt : n < r := by omega
      obtain ⟨h1, h2⟩ := ih n hlt hp
      refine ⟨?_, ?_⟩
      · rw [List.length_append]
        omega
      · rw [List.getD_append _ _ _ _ h1]
        exact h2

/-- Reading a binary prefix inside its range returns the stream digit.
Stull (2022), Lemma 37. -/
theorem binaryPrefix_getD_lt (w : ℕ → Bool) (r n : ℕ) (hn : n < r) :
    (binaryPrefix w r).getD n false = w n := by
  simp [binaryPrefix, hn]

/-- Decoder for the upper bound: place the literal on-bits at the mask positions
given by a code. Stull (2022), Lemma 37. -/
def maskUpperDecode (mk : ℕ → ℕ → Bool)
    (z : (BitString × BitString) × ℕ) : BitString :=
  (List.range z.1.1.length).map (fun n =>
    cond (mk z.2 n)
      (z.1.2.getD (((List.range n).filter (mk z.2)).length) false) false)

/-- Decoder for the lower bound: keep the masked prefix on the mask positions
and fill the others with literal off-bits.
Stull (2022), Lemma 37. -/
def maskLowerDecode (mk : ℕ → ℕ → Bool)
    (z : (BitString × BitString) × ℕ) : BitString :=
  (List.range z.1.1.length).map (fun n =>
    cond (mk z.2 n) (z.1.1.getD n false)
      (z.1.2.getD
        (((List.range n).filter (fun k => !mk z.2 k)).length) false))

/-- The upper decoder is computable when the coded mask is primitive recursive.
Stull (2022), Lemma 37. -/
theorem maskUpperDecode_computable (mk : ℕ → ℕ → Bool)
    (hmk : Primrec (fun z : ℕ × ℕ => mk z.1 z.2)) :
    Computable (maskUpperDecode mk) := by
  let T := (BitString × BitString) × ℕ
  have hw : Primrec (fun z : T => z.1.1) := Primrec.fst.comp Primrec.fst
  have hlit : Primrec (fun z : T => z.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hc : Primrec (fun z : T => z.2) := Primrec.snd
  have hlen : Primrec (fun z : T => z.1.1.length) :=
    Primrec.list_length.comp hw
  have hrange : Primrec (fun z : T => List.range z.1.1.length) :=
    Primrec.list_range.comp hlen
  have hz : Primrec (fun p : T × ℕ => p.1) := Primrec.fst
  have hn : Primrec (fun p : T × ℕ => p.2) := Primrec.snd
  have hcopy : Primrec (fun p : T × ℕ => mk p.1.2 p.2) :=
    hmk.comp ((hc.comp hz).pair hn)
  have hp : Primrec₂ (fun (p : T × ℕ) (k : ℕ) => mk p.1.2 k) := by
    have h1 : Primrec (fun q : (T × ℕ) × ℕ => q.1.1.2) :=
      hc.comp (Primrec.fst.comp Primrec.fst)
    have h2 : Primrec (fun q : (T × ℕ) × ℕ => q.2) := Primrec.snd
    exact (hmk.comp (h1.pair h2)).to₂
  have hfilt : Primrec (fun p : T × ℕ =>
      (List.range p.2).filter (mk p.1.2)) :=
    Primrec.list_filter (Primrec.list_range.comp hn) hp
  have hcount : Primrec (fun p : T × ℕ =>
      ((List.range p.2).filter (mk p.1.2)).length) :=
    Primrec.list_length.comp hfilt
  have hread : Primrec (fun p : T × ℕ =>
      p.1.1.2.getD (((List.range p.2).filter (mk p.1.2)).length) false) :=
    (Primrec.list_getD false).comp (hlit.comp hz) hcount
  have hbody : Primrec (fun p : T × ℕ =>
      cond (mk p.1.2 p.2)
        (p.1.1.2.getD (((List.range p.2).filter (mk p.1.2)).length) false)
        false) :=
    Primrec.cond hcopy hread (Primrec.const false)
  exact (Primrec.list_map hrange hbody.to₂).to_comp

/-- The lower decoder is computable when the coded mask is primitive recursive.
Stull (2022), Lemma 37. -/
theorem maskLowerDecode_computable (mk : ℕ → ℕ → Bool)
    (hmk : Primrec (fun z : ℕ × ℕ => mk z.1 z.2)) :
    Computable (maskLowerDecode mk) := by
  let T := (BitString × BitString) × ℕ
  have hw : Primrec (fun z : T => z.1.1) := Primrec.fst.comp Primrec.fst
  have hc : Primrec (fun z : T => z.2) := Primrec.snd
  have hlen : Primrec (fun z : T => z.1.1.length) :=
    Primrec.list_length.comp hw
  have hrange : Primrec (fun z : T => List.range z.1.1.length) :=
    Primrec.list_range.comp hlen
  have hz : Primrec (fun p : T × ℕ => p.1) := Primrec.fst
  have hn : Primrec (fun p : T × ℕ => p.2) := Primrec.snd
  have hcopy : Primrec (fun p : T × ℕ => mk p.1.2 p.2) :=
    hmk.comp ((hc.comp hz).pair hn)
  have hp : Primrec₂ (fun (p : T × ℕ) (k : ℕ) => !mk p.1.2 k) := by
    have h1 : Primrec (fun q : (T × ℕ) × ℕ => q.1.1.2) :=
      hc.comp (Primrec.fst.comp Primrec.fst)
    have h2 : Primrec (fun q : (T × ℕ) × ℕ => q.2) := Primrec.snd
    exact (Primrec.not.comp (hmk.comp (h1.pair h2))).to₂
  have hfilt : Primrec (fun p : T × ℕ =>
      (List.range p.2).filter (fun k => !mk p.1.2 k)) :=
    Primrec.list_filter (Primrec.list_range.comp hn) hp
  have hcount : Primrec (fun p : T × ℕ =>
      ((List.range p.2).filter (fun k => !mk p.1.2 k)).length) :=
    Primrec.list_length.comp hfilt
  have hreadOff : Primrec (fun p : T × ℕ =>
      p.1.1.2.getD
        (((List.range p.2).filter (fun k => !mk p.1.2 k)).length) false) :=
    (Primrec.list_getD false).comp
      ((Primrec.snd.comp (Primrec.fst.comp hz))) hcount
  have hreadOn : Primrec (fun p : T × ℕ => p.1.1.1.getD p.2 false) :=
    (Primrec.list_getD false).comp
      ((Primrec.fst.comp (Primrec.fst.comp hz))) hn
  have hbody : Primrec (fun p : T × ℕ =>
      cond (mk p.1.2 p.2) (p.1.1.1.getD p.2 false)
        (p.1.1.2.getD
          (((List.range p.2).filter (fun k => !mk p.1.2 k)).length)
          false)) :=
    Primrec.cond hcopy hreadOn hreadOff
  exact (Primrec.list_map hrange hbody.to₂).to_comp

/-- The upper decoder reproduces the masked prefix from the on-bits.
Stull (2022), Lemma 37. -/
theorem maskUpperDecode_eq (mk : ℕ → ℕ → Bool) (m y : ℕ → Bool)
    (c r : ℕ) (hmask : ∀ n, n < r → mk c n = m n) :
    maskUpperDecode mk
        ((binaryPrefix (fun _ => false) r,
          ((List.range r).filter m).map y), c) =
      binaryPrefix (maskedBits m y) r := by
  unfold maskUpperDecode binaryPrefix
  simp only [List.length_map, List.length_range]
  apply List.map_congr_left
  intro n hn
  have hnr : n < r := List.mem_range.mp hn
  have hfilter : (List.range n).filter (mk c) = (List.range n).filter m := by
    apply List.filter_congr
    intro k hk
    exact hmask k (lt_trans (List.mem_range.mp hk) hnr)
  rw [hmask n hnr, hfilter]
  cases hm : m n
  · simp [maskedBits, hm]
  · simp only [Bool.cond_true, maskedBits, hm, Bool.true_and]
    exact (filterMap_getD m y r n hnr hm).2

/-- The lower decoder reproduces the stream prefix from the masked prefix and
the off-bits. Stull (2022), Lemma 37. -/
theorem maskLowerDecode_eq (mk : ℕ → ℕ → Bool) (m y : ℕ → Bool)
    (c r : ℕ) (hmask : ∀ n, n < r → mk c n = m n) :
    maskLowerDecode mk
        ((binaryPrefix (maskedBits m y) r,
          ((List.range r).filter (fun n => !m n)).map y), c) =
      binaryPrefix y r := by
  unfold maskLowerDecode
  rw [binaryPrefix_length]
  unfold binaryPrefix
  apply List.map_congr_left
  intro n hn
  have hnr : n < r := List.mem_range.mp hn
  have hfilter : (List.range n).filter (fun k => !mk c k) =
      (List.range n).filter (fun k => !m k) := by
    apply List.filter_congr
    intro k hk
    rw [hmask k (lt_trans (List.mem_range.mp hk) hnr)]
  rw [hmask n hnr, hfilter]
  cases hm : m n
  · simp only [Bool.cond_false]
    have hp : (fun k => !m k) n = true := by simp [hm]
    exact (filterMap_getD (fun k => !m k) y r n hnr hp).2
  · simp only [Bool.cond_true]
    have := binaryPrefix_getD_lt (maskedBits m y) r n hnr
    unfold binaryPrefix at this
    rw [this]
    simp [maskedBits, hm]

/-- A masked stream of a canonical stream is canonical.
Stull (2022), Lemma 37. -/
theorem maskedBits_canonical (m y : ℕ → Bool)
    (hy : HasCanonicalBinaryExpansion y) :
    HasCanonicalBinaryExpansion (maskedBits m y) := by
  intro N
  obtain ⟨n, hn, hyn⟩ := hy N
  exact ⟨n, hn, by simp [maskedBits, hyn]⟩

/-- The real with all digits zero is zero.
Stull (2022), Lemma 37. -/
theorem binaryReal_false : binaryReal (fun _ => false) = 0 := by
  simp [binaryReal]

/-- The all-zero stream is canonical.
Stull (2022), Lemma 37. -/
theorem canonical_false : HasCanonicalBinaryExpansion (fun _ : ℕ => false) :=
  fun N => ⟨N, le_rfl, rfl⟩

/-- Under every oracle, the real zero has bounded precision complexity.
Stull (2022), Lemma 37. -/
theorem precisionComplexity_zero_le (A : Set ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ r : ℕ,
      (precisionComplexityNat (euclideanPresentation 1) A
        (euclideanOne 0) (dyadicRadius r) : ℝ) ≤ c := by
  let q : Fin 1 → ℚ := fun _ => 0
  have hpoint : rationalEuclideanPoint q = euclideanOne 0 := by
    apply PiLp.ext
    intro j
    simp [q, euclideanOne]
  refine ⟨(oracleComplexity A (rationalEuclideanVectorCode 1 q) : ℝ),
    Nat.cast_nonneg _, ?_⟩
  intro r
  have hnear : dist (rationalEuclideanPoint q) (euclideanOne 0) <
      dyadicRadius r := by
    rw [hpoint, dist_self]
    exact dyadicRadius_pos r
  exact_mod_cast
    euclideanPrecisionComplexity_le_rationalVectorCode A 1
      (euclideanOne 0) r q hnear

/-- The precision complexity of a masked real is at most the number of mask
positions plus a logarithmic overhead in the precision and the mask code.
Stull (2022), Lemma 37, upper estimate. -/
theorem masked_precision_upper (A : Set ℕ) (mk : ℕ → ℕ → Bool)
    (hmk : Primrec (fun z : ℕ × ℕ => mk z.1 z.2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m y : ℕ → Bool) (c r : ℕ),
      HasCanonicalBinaryExpansion y → (∀ n, n < r → mk c n = m n) →
      (precisionComplexityNat (euclideanPresentation 1) A
        (euclideanOne (binaryReal (maskedBits m y))) (dyadicRadius r) : ℝ) ≤
      (maskOnCount m r : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) +
        C * Real.logb 2 ((c : ℝ) + 2) + C := by
  obtain ⟨C1, hC1, hD⟩ := precisionComplexity_le_of_prefix_decoder A
    (maskUpperDecode mk) (maskUpperDecode_computable mk hmk)
  obtain ⟨c0, hc0, hzero⟩ := precisionComplexity_zero_le A
  refine ⟨C1 + c0, add_nonneg hC1 hc0, ?_⟩
  intro m y c r hy hmask
  have hdec := hD (maskedBits m y) (fun _ => false)
    (maskedBits_canonical m y hy) canonical_false r
    (((List.range r).filter m).map y) c
    (by
      rw [maskUpperDecode_eq mk m y c r hmask])
  rw [binaryReal_false] at hdec
  have hz := hzero r
  have hLr : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have := (Nat.cast_nonneg r : (0 : ℝ) ≤ r); linarith)
  have hLc : 0 ≤ Real.logb 2 ((c : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by have := (Nat.cast_nonneg c : (0 : ℝ) ≤ c); linarith)
  have hlen : ((((List.range r).filter m).map y).length : ℝ) =
      (maskOnCount m r : ℝ) := by
    simp [maskOnCount]
  rw [hlen] at hdec
  have h1 := mul_nonneg hc0 hLr
  have h2 := mul_nonneg hc0 hLc
  nlinarith only [hdec, hz, h1, h2]

/-- The precision complexity of the source stream is at most that of the masked
real plus the number of non-mask positions plus a logarithmic overhead.
Stull (2022), Lemma 37, lower estimate. -/
theorem masked_precision_lower (A : Set ℕ) (mk : ℕ → ℕ → Bool)
    (hmk : Primrec (fun z : ℕ × ℕ => mk z.1 z.2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m y : ℕ → Bool) (c r : ℕ),
      HasCanonicalBinaryExpansion y → (∀ n, n < r → mk c n = m n) →
      (precisionComplexityNat (euclideanPresentation 1) A
        (euclideanOne (binaryReal y)) (dyadicRadius r) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) A
        (euclideanOne (binaryReal (maskedBits m y))) (dyadicRadius r) : ℝ) +
      (maskOffCount m r : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) +
        C * Real.logb 2 ((c : ℝ) + 2) + C := by
  obtain ⟨C1, hC1, hD⟩ := precisionComplexity_le_of_prefix_decoder A
    (maskLowerDecode mk) (maskLowerDecode_computable mk hmk)
  refine ⟨C1, hC1, ?_⟩
  intro m y c r hy hmask
  have hdec := hD y (maskedBits m y) hy (maskedBits_canonical m y hy) r
    (((List.range r).filter (fun n => !m n)).map y) c
    (by
      rw [maskLowerDecode_eq mk m y c r hmask])
  have hlen : ((((List.range r).filter (fun n => !m n)).map y).length : ℝ) =
      (maskOffCount m r : ℝ) := by
    simp [maskOffCount]
  rw [hlen] at hdec
  exact hdec

end Kolmogorov.PointToSet
