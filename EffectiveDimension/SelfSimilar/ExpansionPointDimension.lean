/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.PrecisionAddressLemma
import EffectiveDimension.Dimension.MeasureGaleComputablyClosed
import EffectiveDimension.SelfSimilar.VariableRatioRateNormalization
import EffectiveDimension.Euclidean.PointChainRule

/-!
# Lutz–Mayordomo, Theorem 4.5: point dimensions from Kolmogorov complexity

Lutz and Mayordomo, *Dimensions of points in self-similar fractals*,
Section 4 and Theorem 4.5.  For `x ∈ ℝⁿ` let `S` be the sequence obtained by
interleaving binary expansions of the fractional parts of the coordinates of
`x` (coordinate `j` at positions `n i + j`).  The dimensions of `x` are
`dim(x) = n · dim(S)` and `Dim(x) = n · Dim(S)`, where `dim(S) = cdim({S})`
and `Dim(S) = cDim({S})`.  Theorem 4.5:

  `dim(x) = liminf_r K_r(x) / r`,   `Dim(x) = limsup_r K_r(x) / r`,

where `K_r(x) = min {K(q) : q ∈ ℚⁿ, |q - x| ≤ 2^{-r}}`.

## Proof

Write `D(N) = K(S[0..N))` and `K°_r(x)` for the open-ball version of `K_r(x)`.

1. Lemma 4.4 and Observation 4.3 (`jointPrecisionComplexity_sub_address_le`,
   `precisionComplexity_joint_observation`) give
   `K°_r(x) ≤ K(⌊x⌋, S[0..nr)) + O(1)` and
   `K(⌊x⌋, S[0..nr)) ≤ K°_r(x) + K(r) + O(1)`.  As `⌊x⌋` is fixed,
   `K(⌊x⌋, w)` and `K(w)` differ by `O(1)`, and `K(r) ≤ 2 log(r+1) + O(1)`.
   Hence `K°_r(x)` and `D(nr)` differ by `O(log r)`, so
   `liminf K°_r(x)/r = liminf D(nr)/r` (and likewise for `limsup`).
2. `K_r(x) ≤ K°_r(x) ≤ K_{r+1}(x)`, so the closed and open forms give the
   same `liminf` and `limsup` of `K/r`.
3. Truncating a word to a multiple of `n`, or to one of the `n` lengths
   between `nm` and `n(m+1)`, is computable, so for `nm ≤ N < n(m+1)`
   `D(nm) ≤ D(N) + c` and `D(N) ≤ D(n(m+1)) + c`.  Therefore
   `(D(nm) - c)/(m+1) ≤ n D(N)/N ≤ (D(n(m+1)) + c)/m`, and both outer terms
   have the same `liminf` (and `limsup`) as `D(nm)/m`.  So
   `n · liminf D(N)/N = liminf D(nm)/m`.
4. By Theorem 4.1 for the uniform binary measure (`nuInfo(w) = |w|`),
   `dim(S) = liminf D(N)/N` and `Dim(S) = limsup D(N)/N`.

Combining the four steps gives the theorem.

Conventions: `K(q)` for a rational point is the prefix complexity of its index
in the project's presentation of `ℚⁿ`; any binary expansion of each fractional
part may be used (both expansions of a dyadic rational are allowed).
-/

open scoped ENNReal BigOperators Topology Computability
open Filter

namespace Kolmogorov
namespace LutzMayordomo

open Kolmogorov.LSCCalculus Kolmogorov.PointToSet

noncomputable section

/-! ### Decoding fixed-width word codes -/

section Decode

variable {k : ℕ}

theorem wordBits_primrec (k : ℕ) : Primrec (wordBits (Fin k)) := by
  have hcode : Primrec (alphabetCode (Fin k)) :=
    Primrec.dom_finite (alphabetCode (Fin k))
  have hcode₂ : Primrec₂ (fun (_ : List (Fin k)) (a : Fin k) => alphabetCode (Fin k) a) :=
    hcode.comp₂ Primrec₂.right
  exact (Primrec.list_flatMap Primrec.id hcode₂).of_eq fun w => rfl

/-- Decoder for the fixed-width code `wordBits (Fin k)`. -/
def wordBitsDecode (k : ℕ) (x : BitString) : List (Fin k) :=
  (((allWords k (x.length / alphabetWidth (Fin k))).filterMap
    (fun w => if wordBits (Fin k) w = x then some w else none)).head?).getD []

theorem wordBitsDecode_wordBits (w : List (Fin k)) :
    wordBitsDecode k (wordBits (Fin k) w) = w := by
  have hwidth : 0 < alphabetWidth (Fin k) := by simp [alphabetWidth]
  have hlen : (wordBits (Fin k) w).length / alphabetWidth (Fin k) = w.length := by
    rw [length_wordBits, Nat.mul_div_cancel _ hwidth]
  set L := (allWords k ((wordBits (Fin k) w).length / alphabetWidth (Fin k))).filterMap
    (fun v => if wordBits (Fin k) v = wordBits (Fin k) w then some v else none) with hL
  have hmem : w ∈ L := by
    rw [hL, List.mem_filterMap]
    exact ⟨w, by rw [hlen, mem_allWords_iff], by simp⟩
  have hall : ∀ v ∈ L, v = w := by
    intro v hv
    rw [hL, List.mem_filterMap] at hv
    obtain ⟨u, -, hu⟩ := hv
    by_cases h : wordBits (Fin k) u = wordBits (Fin k) w
    · rw [ite_eq_left h] at hu
      cases hu
      exact kAryWordBits_injective k h
    · simp [h] at hu
  have hne : L ≠ [] := List.ne_nil_of_mem hmem
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
  have ha : a = w := hall a (by rw [hal]; exact List.mem_cons_self)
  show (L.head?).getD [] = w
  rw [hal, List.head?_cons, Option.getD_some, ha]

theorem wordBitsDecode_primrec (k : ℕ) : Primrec (wordBitsDecode k) := by
  have hf : Primrec (fun x : BitString => allWords k (x.length / alphabetWidth (Fin k))) :=
    (allWords_primrec k).comp (Primrec.nat_div.comp Primrec.list_length
      (Primrec.const _))
  have hpred : PrimrecPred (fun p : BitString × List (Fin k) => wordBits (Fin k) p.2 = p.1) :=
    Primrec.eq.comp ((wordBits_primrec k).comp Primrec.snd) Primrec.fst
  have hg : Primrec₂ (fun (x : BitString) (w : List (Fin k)) =>
      if wordBits (Fin k) w = x then some w else none) :=
    Primrec.ite hpred (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  have hfm := Primrec.listFilterMap hf hg
  exact ((Primrec.option_getD.comp (Primrec.list_head?.comp hfm) (Primrec.const [])).of_eq
    fun x => rfl)

end Decode

/-! ### Complexity of prefixes of the binary sequence -/

section Prefix

variable {k : ℕ}

/-- A computable operation on words changes `K` by at most a constant. -/
theorem kAryWordComplexity_map_le (f : List (Fin k) → List (Fin k)) (hf : Computable f) :
    ∃ c : ℕ, ∀ w, kAryWordComplexity k ∅ (f w) ≤ kAryWordComplexity k ∅ w + c := by
  have hF : Computable (fun x : BitString => wordBits (Fin k) (f (wordBitsDecode k x))) :=
    (wordBits_computable k).comp (hf.comp (wordBitsDecode_primrec k).to_comp)
  obtain ⟨c, hc⟩ := oracle_output_map_le (∅ : Set ℕ) _ hF
  refine ⟨c, fun w => ?_⟩
  have h := hc (wordBits (Fin k) w) []
  simpa only [kAryWordComplexity, oracleComplexity, wordBitsDecode_wordBits] using h

/-- Truncation to the largest multiple of `n`. -/
theorem kAry_truncate_mul_le (n : ℕ) :
    ∃ c : ℕ, ∀ (S : ℕ → Fin k) (N : ℕ),
      kAryWordComplexity k ∅ (seqPrefix S (n * (N / n))) ≤
        kAryWordComplexity k ∅ (seqPrefix S N) + c := by
  have hf : Computable (fun w : List (Fin k) => w.take (n * (w.length / n))) :=
    (Primrec.list_take.comp (Primrec.nat_mul.comp (Primrec.const n)
      (Primrec.nat_div.comp Primrec.list_length (Primrec.const n))) Primrec.id).to_comp
  obtain ⟨c, hc⟩ := kAryWordComplexity_map_le _ hf
  refine ⟨c, fun S N => ?_⟩
  have h := hc (seqPrefix S N)
  have heq : (seqPrefix S N).take (n * ((seqPrefix S N).length / n)) =
      seqPrefix S (n * (N / n)) := by
    rw [seqPrefix_length]
    simp only [seqPrefix, ← List.map_take, List.take_range]
    congr 2
    exact min_eq_left (Nat.mul_div_le N n)
  rwa [heq] at h

/-- Truncation from `n(m+1)` to any length `nm + j`, `j < n`. -/
theorem kAry_truncate_block_le (n : ℕ) (hn : 0 < n) :
    ∃ c : ℕ, ∀ (S : ℕ → Fin k) (N : ℕ),
      kAryWordComplexity k ∅ (seqPrefix S N) ≤
        kAryWordComplexity k ∅ (seqPrefix S (n * (N / n + 1))) + c := by
  have hfam : ∀ j : Fin n, ∃ c : ℕ, ∀ w : List (Fin k),
      kAryWordComplexity k ∅ (w.take (w.length - n + j)) ≤ kAryWordComplexity k ∅ w + c := by
    intro j
    have hf : Computable (fun w : List (Fin k) => w.take (w.length - n + j)) :=
      (Primrec.list_take.comp (Primrec.nat_add.comp (Primrec.nat_sub.comp Primrec.list_length
        (Primrec.const n)) (Primrec.const (j : ℕ))) Primrec.id).to_comp
    exact kAryWordComplexity_map_le _ hf
  choose c hc using hfam
  refine ⟨Finset.univ.sup c, fun S N => ?_⟩
  set j : Fin n := ⟨N % n, Nat.mod_lt N hn⟩
  have h := hc j (seqPrefix S (n * (N / n + 1)))
  have hNeq : n * (N / n + 1) - n + N % n = N := by
    have := Nat.div_add_mod N n
    rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
    exact this
  have heq : (seqPrefix S (n * (N / n + 1))).take
      ((seqPrefix S (n * (N / n + 1))).length - n + (j : ℕ)) = seqPrefix S N := by
    rw [seqPrefix_length]
    show (seqPrefix S (n * (N / n + 1))).take (n * (N / n + 1) - n + N % n) = seqPrefix S N
    rw [hNeq]
    simp only [seqPrefix, ← List.map_take, List.take_range]
    congr 2
    apply min_eq_left
    have := Nat.lt_mul_div_succ N hn
    omega
  rw [heq] at h
  exact h.trans (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ j)) _)

end Prefix

/-! ### The interleaved binary sequence of a point -/

section Expansion

variable {n : ℕ}

/-- `true ↦ 1`, `false ↦ 0`. -/
def boolToFin2 (b : Bool) : Fin 2 := if b then 1 else 0

/-- `1 ↦ true`, `0 ↦ false`. -/
def fin2ToBool (a : Fin 2) : Bool := decide (a = 1)

theorem fin2ToBool_boolToFin2 (b : Bool) : fin2ToBool (boolToFin2 b) = b := by
  cases b <;> decide

theorem boolToFin2_primrec : Primrec boolToFin2 := Primrec.dom_finite _

theorem fin2ToBool_primrec : Primrec fin2ToBool := Primrec.dom_finite _

/-- The sequence `S ∈ {0,1}^∞` interleaving the chosen binary expansions of
the fractional parts of the coordinates of `x`: position `n i + j` holds digit
`i` of coordinate `j`.  Lutz–Mayordomo, Section 4. -/
def expansionSequence {x : EuclideanSpace ℝ (Fin n)} (hn : 0 < n)
    (E : EuclideanBinaryAddress n x) : ℕ → Fin 2 :=
  fun p => boolToFin2 (E.digits ⟨p % n, Nat.mod_lt p hn⟩ (p / n))

theorem seqPrefix_expansionSequence {x : EuclideanSpace ℝ (Fin n)} (hn : 0 < n)
    (E : EuclideanBinaryAddress n x) (r : ℕ) :
    seqPrefix (expansionSequence hn E) (n * r) =
      (euclideanFractionalPrefix hn E r).map boolToFin2 := by
  simp only [seqPrefix, euclideanFractionalPrefix, interleavedPrefix,
    List.map_map]
  exact List.map_congr_left fun p _ => rfl

/-- The prefix complexity of `S[0..nr)` and of the Lemma 4.4 address word
`⟨⌊x⌋, S[0..nr)⟩` differ by a constant (depending on `x`). -/
theorem expansion_address_compare {x : EuclideanSpace ℝ (Fin n)} (hn : 0 < n)
    (E : EuclideanBinaryAddress n x) :
    ∃ c : ℕ, ∀ r,
      kAryWordComplexity 2 ∅ (seqPrefix (expansionSequence hn E) (n * r)) ≤
          euclideanPrecisionAddressComplexity hn E r + c ∧
        euclideanPrecisionAddressComplexity hn E r ≤
          kAryWordComplexity 2 ∅ (seqPrefix (expansionSequence hn E) (n * r)) + c := by
  have hb2 : Primrec₂ (fun (_ : BitString) (b : Bool) => boolToFin2 b) :=
    boolToFin2_primrec.comp₂ Primrec₂.right
  have hf2 : Primrec₂ (fun (_ : BitString) (a : Fin 2) => fin2ToBool a) :=
    fin2ToBool_primrec.comp₂ Primrec₂.right
  have hm1 : Primrec (fun y : BitString => y.map boolToFin2) := Primrec.list_map Primrec.id hb2
  have hm2 : Primrec (fun z : BitString => (wordBitsDecode 2 z).map fin2ToBool) :=
    Primrec.list_map (wordBitsDecode_primrec 2) hf2
  have hφ : Computable (fun y : BitString =>
      wordBits (Fin 2) ((decodeSecond y).map boolToFin2)) :=
    (wordBits_primrec 2).to_comp.comp (hm1.to_comp.comp decodeSecond_computable)
  have hψu : ∀ u : BitString, Computable (fun z : BitString =>
      pairCode u ((wordBitsDecode 2 z).map fin2ToBool)) := fun u =>
    (pairCode_computable.comp ((Computable.const u).pair hm2.to_comp)).of_eq fun z => rfl
  have hψ := hψu (euclideanIntegerPartWord n x)
  obtain ⟨c₁, h₁⟩ := oracle_output_map_le (∅ : Set ℕ) _ hφ
  obtain ⟨c₂, h₂⟩ := oracle_output_map_le (∅ : Set ℕ) _ hψ
  refine ⟨max c₁ c₂, fun r => ⟨?_, ?_⟩⟩
  · have h := h₁ (euclideanPrecisionAddressWord hn E r) []
    simp only [euclideanPrecisionAddressWord, decodeSecond_pairCode] at h
    rw [kAryWordComplexity, seqPrefix_expansionSequence]
    unfold euclideanPrecisionAddressComplexity euclideanPrecisionAddressWord
    simp only [oracleComplexity]
    exact h.trans (Nat.add_le_add_left (le_max_left _ _) _)
  · have h := h₂ (wordBits (Fin 2) ((euclideanFractionalPrefix hn E r).map boolToFin2)) []
    simp only [wordBitsDecode_wordBits, List.map_map] at h
    have hid : (fin2ToBool ∘ boolToFin2) = id := funext fin2ToBool_boolToFin2
    rw [hid, List.map_id] at h
    rw [kAryWordComplexity, seqPrefix_expansionSequence]
    unfold euclideanPrecisionAddressComplexity euclideanPrecisionAddressWord
    simp only [oracleComplexity]
    exact h.trans (Nat.add_le_add_left (le_max_right _ _) _)

end Expansion

/-! ### Closed and open precision balls -/

section Closed

/-- `K_r(x) = min {K(q) : q ∈ ℚⁿ, |q - x| ≤ 2^{-r}}`, the printed (closed-ball)
precision complexity of Lutz–Mayordomo, Section 4. -/
def closedPrecisionComplexity (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (r : ℕ) : ENat :=
  ⨅ i : ℕ, ⨅ (_ : dist ((euclideanPresentation n).ι i) x ≤ dyadicRadius r),
    (oracleNatComplexity (∅ : Set ℕ) i : ENat)

/-- Natural-valued closed-ball precision complexity `K_r(x)`. -/
def closedPrecisionComplexityNat (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (r : ℕ) : ℕ :=
  (closedPrecisionComplexity n x r).toNat

theorem closedPrecisionComplexity_attained (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (r : ℕ) :
    ∃ i, dist ((euclideanPresentation n).ι i) x ≤ dyadicRadius r ∧
      closedPrecisionComplexity n x r = (oracleNatComplexity (∅ : Set ℕ) i : ENat) := by
  let P := euclideanPresentation n
  obtain ⟨i₀, hi₀⟩ := (Metric.denseRange_iff.mp P.dense) x (dyadicRadius r) (dyadicRadius_pos r)
  let T : Set ℕ := {m | ∃ i, dist (P.ι i) x ≤ dyadicRadius r ∧ oracleNatComplexity ∅ i = m}
  obtain ⟨i, hi, hmin⟩ := Nat.sInf_mem (s := T)
    ⟨_, i₀, by rw [dist_comm]; exact hi₀.le, rfl⟩
  refine ⟨i, hi, le_antisymm (iInf₂_le_of_le i hi le_rfl) (le_iInf₂ fun j hj => ?_)⟩
  rw [hmin]
  exact_mod_cast Nat.sInf_le (s := T) ⟨j, hj, rfl⟩

theorem closedPrecisionComplexityNat_le_center (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (r i : ℕ)
    (hi : dist ((euclideanPresentation n).ι i) x ≤ dyadicRadius r) :
    closedPrecisionComplexityNat n x r ≤ oracleNatComplexity (∅ : Set ℕ) i := by
  have h := ENat.toNat_le_toNat (iInf₂_le_of_le i hi le_rfl :
    closedPrecisionComplexity n x r ≤ (oracleNatComplexity (∅ : Set ℕ) i : ENat))
    (ENat.natCast_ne_top _)
  rw [ENat.toNat_natCast] at h
  exact h

theorem precisionComplexityNat_le_center' (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (r i : ℕ)
    (hi : dist ((euclideanPresentation n).ι i) x < dyadicRadius r) :
    precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) x (dyadicRadius r) ≤
      oracleNatComplexity (∅ : Set ℕ) i := by
  have h := ENat.toNat_le_toNat (iInf₂_le_of_le i hi le_rfl :
    precisionComplexity (euclideanPresentation n) (∅ : Set ℕ) x (dyadicRadius r) ≤
      (oracleNatComplexity (∅ : Set ℕ) i : ENat)) (ENat.natCast_ne_top _)
  rw [ENat.toNat_natCast] at h
  exact h

/-- `K_r(x) ≤ K°_r(x)`. -/
theorem closed_le_open (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (r : ℕ) :
    closedPrecisionComplexityNat n x r ≤
      precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) x (dyadicRadius r) := by
  obtain ⟨i, hi, heq⟩ := staticPointDimensions_attained (euclideanPresentation n) (∅ : Set ℕ) x
    (dyadicRadius r) (dyadicRadius_pos r)
  have : precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) x (dyadicRadius r) =
      oracleNatComplexity (∅ : Set ℕ) i := by
    rw [precisionComplexityNat, heq, ENat.toNat_natCast]
  rw [this]
  exact closedPrecisionComplexityNat_le_center n x r i hi.le

/-- `K°_r(x) ≤ K_{r+1}(x)`. -/
theorem open_le_closed_succ (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (r : ℕ) :
    precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) x (dyadicRadius r) ≤
      closedPrecisionComplexityNat n x (r + 1) := by
  obtain ⟨i, hi, heq⟩ := closedPrecisionComplexity_attained n x (r + 1)
  have : closedPrecisionComplexityNat n x (r + 1) = oracleNatComplexity (∅ : Set ℕ) i := by
    rw [closedPrecisionComplexityNat, heq, ENat.toNat_natCast]
  rw [this]
  apply precisionComplexityNat_le_center'
  refine lt_of_le_of_lt hi ?_
  unfold dyadicRadius
  rw [pow_succ]
  have h0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ r := by positivity
  nlinarith

/-- Step 2: the closed and open precision complexities have the same lower and
upper rates. -/
theorem closed_open_rate (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    liminf (fun r : ℕ => ENNReal.ofReal ((closedPrecisionComplexityNat n x r : ℝ) / r)) atTop =
        liminf (fun r : ℕ => ENNReal.ofReal
          ((precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) x
            (dyadicRadius r) : ℝ) / r)) atTop ∧
      limsup (fun r : ℕ => ENNReal.ofReal ((closedPrecisionComplexityNat n x r : ℝ) / r)) atTop =
        limsup (fun r : ℕ => ENNReal.ofReal
          ((precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) x
            (dyadicRadius r) : ℝ) / r)) atTop := by
  set c : ℕ → ℝ := fun r => (closedPrecisionComplexityNat n x r : ℝ)
  set o : ℕ → ℝ := fun r =>
    (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) x (dyadicRadius r) : ℝ)
  have hlog : ∀ r : ℕ, 0 ≤ 2 * Real.logb 2 ((r : ℝ) + 1) := fun r => by
    have : 0 ≤ Real.logb 2 ((r : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by have := r.cast_nonneg (α := ℝ); linarith)
    linarith
  have hshift := rate_shift_log_liminf_limsup (fun r => c (r + 1)) c 1 0
    (fun r => by simp only [add_zero]; linarith [hlog r])
    (fun r => by simp only [add_zero]; linarith [hlog r])
  have hco : ∀ r, ENNReal.ofReal (c r / r) ≤ ENNReal.ofReal (o r / r) := fun r =>
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (by simp only [c, o]; exact_mod_cast closed_le_open n x r) r.cast_nonneg)
  have hoc : ∀ r, ENNReal.ofReal (o r / r) ≤ ENNReal.ofReal (c (r + 1) / r) := fun r =>
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (by simp only [c, o]; exact_mod_cast open_le_closed_succ n x r) r.cast_nonneg)
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact liminf_le_liminf (Eventually.of_forall hco)
  · calc _ ≤ liminf (fun r : ℕ => ENNReal.ofReal (c (r + 1) / r)) atTop :=
          liminf_le_liminf (Eventually.of_forall hoc)
      _ = _ := hshift.1
  · exact limsup_le_limsup (Eventually.of_forall hco)
  · calc _ ≤ limsup (fun r : ℕ => ENNReal.ofReal (c (r + 1) / r)) atTop :=
          limsup_le_limsup (Eventually.of_forall hoc)
      _ = _ := hshift.2

end Closed

/-! ### Rates of prefixes along multiples of `n` -/

section Block

variable {k : ℕ}

/-- `K(S[0..N)) / N` as an extended real (value `0` at `N = 0`). -/
def prefixRate (S : ℕ → Fin k) (N : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((kAryWordComplexity k ∅ (seqPrefix S N) : ℝ) / N)

private theorem tendsto_block_ratio (n : ℕ) (hn : 0 < n) (j : ℕ) (hj : j ≤ 1) :
    Tendsto (fun N : ℕ => ENNReal.ofReal (((n * (N / n + j) : ℕ) : ℝ) / N)) atTop (𝓝 1) := by
  rw [← ENNReal.ofReal_one]
  apply ENNReal.tendsto_ofReal
  have hlo : Tendsto (fun N : ℕ => 1 - (n : ℝ) / N) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).const_sub 1
  have hhi : Tendsto (fun N : ℕ => 1 + (n : ℝ) / N) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : N < n * (N / n + 1) := Nat.lt_mul_div_succ N hn
    have h2 : N - n ≤ n * (N / n + j) := by
      have : n * (N / n + 1) ≤ n * (N / n + j) + n := by
        rw [Nat.mul_add, Nat.mul_add]; nlinarith
      omega
    have h3 : (N : ℝ) - n ≤ ((n * (N / n + j) : ℕ) : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr h2
      push_cast at this ⊢
      rcases le_or_gt n N with h | h
      · rw [Nat.cast_sub h] at this; linarith
      · have : (N : ℝ) < n := by exact_mod_cast h
        have : (0 : ℝ) ≤ ((n * (N / n + j) : ℕ) : ℝ) := Nat.cast_nonneg _
        push_cast at this; linarith
    have he : (1 : ℝ) - n / N = (N - n) / N := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_right h3 hNpos.le
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have h2 : n * (N / n + j) ≤ N + n := by
      have := Nat.mul_div_le N n
      rw [Nat.mul_add]
      have : n * j ≤ n := by nlinarith
      omega
    have h3 : ((n * (N / n + j) : ℕ) : ℝ) ≤ N + n := by exact_mod_cast h2
    have he : (1 : ℝ) + n / N = (N + n) / N := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_right h3 hNpos.le

private theorem tendsto_const_div_ofReal (c : ℝ) :
    Tendsto (fun N : ℕ => ENNReal.ofReal (c / N)) atTop (𝓝 0) := by
  simpa using ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat c)

/-- Step 3: the rate of `S` has the same lower and upper limits along the
multiples of `n` as along all lengths. -/
theorem prefixRate_block (n : ℕ) (hn : 0 < n) (S : ℕ → Fin k) :
    liminf (prefixRate S) atTop = liminf (fun m => prefixRate S (n * m)) atTop ∧
      limsup (prefixRate S) atTop = limsup (fun m => prefixRate S (n * m)) atTop := by
  set F := prefixRate S with hF
  set G : ℕ → ℝ≥0∞ := fun m => F (n * m) with hG
  set D : ℕ → ℝ := fun N => (kAryWordComplexity k ∅ (seqPrefix S N) : ℝ) with hD
  have hφ : Tendsto (fun m : ℕ => n * m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m hn) tendsto_id
  have hdiv : map (fun N : ℕ => N / n) atTop = atTop := map_div_atTop_eq_nat n hn
  -- the product formula `G(m) · (M/N) = D(M)/N` for `M = n m > 0`
  have hprod : ∀ N m : ℕ, 0 < N → 0 < m →
      G m * ENNReal.ofReal (((n * m : ℕ) : ℝ) / N) = ENNReal.ofReal (D (n * m) / N) := by
    intro N m hN hm
    simp only [hD]
    have hM : (0 : ℝ) < ((n * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hm
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [hG, hF, prefixRate]
    rw [← ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _) hM.le)]
    congr 1
    field_simp
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · -- subsequence
    rw [show G = F ∘ (fun m : ℕ => n * m) from rfl, liminf_comp]
    exact liminf_le_liminf_of_le hφ
  · -- lower block bound
    obtain ⟨c, hc⟩ := kAry_truncate_mul_le (k := k) n
    set V : ℕ → ℝ≥0∞ := fun N => ENNReal.ofReal (((n * (N / n + 0) : ℕ) : ℝ) / N)
    have hV : Tendsto V atTop (𝓝 1) := tendsto_block_ratio n hn 0 (Nat.zero_le _)
    have hle : ∀ᶠ N in atTop, ((G ∘ fun N : ℕ => N / n) * V) N ≤
        (F + fun N : ℕ => ENNReal.ofReal ((c : ℝ) / N)) N := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, V, Nat.add_zero]
      rcases Nat.eq_zero_or_pos (N / n) with h0 | hpos
      · simp [h0]
      · rw [hprod N (N / n) hN hpos]
        refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hNpos.le
        simp only [hD]
        exact_mod_cast hc S N
    calc liminf G atTop = liminf (G ∘ fun N : ℕ => N / n) atTop * liminf V atTop := by
          rw [liminf_comp, hdiv, hV.liminf_eq, mul_one]
      _ ≤ liminf ((G ∘ fun N : ℕ => N / n) * V) atTop := ENNReal.le_liminf_mul
      _ ≤ liminf (F + fun N : ℕ => ENNReal.ofReal ((c : ℝ) / N)) atTop :=
          liminf_le_liminf hle
      _ = liminf F atTop :=
          ENNReal.liminf_add_of_right_tendsto_zero (tendsto_const_div_ofReal c) F
  · -- upper block bound
    obtain ⟨c, hc⟩ := kAry_truncate_block_le (k := k) n hn
    set V : ℕ → ℝ≥0∞ := fun N => ENNReal.ofReal (((n * (N / n + 1) : ℕ) : ℝ) / N)
    have hV : Tendsto V atTop (𝓝 1) := tendsto_block_ratio n hn 1 le_rfl
    have hle : ∀ᶠ N in atTop, F N ≤
        (((fun m => G (m + 1)) ∘ fun N : ℕ => N / n) * V +
          fun N : ℕ => ENNReal.ofReal ((c : ℝ) / N)) N := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, V]
      rw [hprod N (N / n + 1) hN (Nat.succ_pos _)]
      refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hNpos.le
      simp only [hD]
      exact_mod_cast hc S N
    calc limsup F atTop ≤ limsup (((fun m => G (m + 1)) ∘ fun N : ℕ => N / n) * V +
          fun N : ℕ => ENNReal.ofReal ((c : ℝ) / N)) atTop := limsup_le_limsup hle
      _ = limsup (((fun m => G (m + 1)) ∘ fun N : ℕ => N / n) * V) atTop :=
          ENNReal.limsup_add_of_right_tendsto_zero (tendsto_const_div_ofReal c) _
      _ ≤ limsup ((fun m => G (m + 1)) ∘ fun N : ℕ => N / n) atTop * limsup V atTop :=
          ENNReal.limsup_mul_le' (Or.inr (by rw [hV.limsup_eq]; exact ENNReal.one_ne_top))
            (Or.inr (by rw [hV.limsup_eq]; exact one_ne_zero))
      _ = limsup G atTop := by
          rw [hV.limsup_eq, mul_one, limsup_comp, hdiv, limsup_nat_add]
  · -- subsequence
    rw [show G = F ∘ (fun m : ℕ => n * m) from rfl, limsup_comp]
    exact limsup_le_limsup_of_le hφ

end Block

/-! ### Theorem 4.5 -/

section Main

variable {n : ℕ}

/-- Step 1: the open-ball precision complexity `K°_r(x)` and `K(S[0..nr))`
have the same lower and upper rates (Lemma 4.4 and Observation 4.3). -/
theorem open_expansion_rate {x : EuclideanSpace ℝ (Fin n)} (hn : 0 < n)
    (E : EuclideanBinaryAddress n x) :
    liminf (fun r : ℕ => ENNReal.ofReal
        ((precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) x
          (dyadicRadius r) : ℝ) / r)) atTop =
        liminf (fun r : ℕ => ENNReal.ofReal
          ((kAryWordComplexity 2 ∅ (seqPrefix (expansionSequence hn E) (n * r)) : ℝ) / r))
          atTop ∧
      limsup (fun r : ℕ => ENNReal.ofReal
        ((precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) x
          (dyadicRadius r) : ℝ) / r)) atTop =
        limsup (fun r : ℕ => ENNReal.ofReal
          ((kAryWordComplexity 2 ∅ (seqPrefix (expansionSequence hn E) (n * r)) : ℝ) / r))
          atTop := by
  obtain ⟨c₀, h₀⟩ := expansion_address_compare hn E
  obtain ⟨c₄, h₄⟩ := jointPrecisionComplexity_sub_address_le n hn
  obtain ⟨a, b, hab⟩ := precisionComplexity_joint_observation n
  obtain ⟨cl, hcl⟩ := oracleNatComplexity_log_bound (∅ : Set ℕ)
  have hlog : ∀ r : ℕ, 0 ≤ 2 * Real.logb 2 ((r : ℝ) + 1) := fun r => by
    have : 0 ≤ Real.logb 2 ((r : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by have := r.cast_nonneg (α := ℝ); linarith)
    linarith
  apply rate_shift_log_liminf_limsup _ _ 0 ((c₀ + c₄ + a + b : ℕ) + |cl|)
  · intro r
    simp only [add_zero]
    have hJA := abs_le.mp (h₄ x E r)
    have h1 := (hab x r).1
    have h2 := (h₀ r).2
    have hnat : precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) x (dyadicRadius r) ≤
        kAryWordComplexity 2 ∅ (seqPrefix (expansionSequence hn E) (n * r)) +
          (c₀ + c₄ + a + b) := by
      have := (h₀ r).1
      omega
    have hreal := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast at hreal ⊢
    linarith [abs_nonneg cl, hlog r]
  · intro r
    simp only [add_zero]
    have hJA := abs_le.mp (h₄ x E r)
    have h2 := (hab x r).2
    have h3 := (h₀ r).1
    have hnat : kAryWordComplexity 2 ∅ (seqPrefix (expansionSequence hn E) (n * r)) ≤
        precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ) x (dyadicRadius r) +
          oracleNatComplexity (∅ : Set ℕ) r + (c₀ + c₄ + a + b) := by
      omega
    have hreal := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast at hreal ⊢
    linarith [le_abs_self cl, hcl r]

/-- Step 4: for the uniform binary measure, `I_ν(w) = |w|`, so the
Theorem 4.1 rate is `K(S[0..N))/N`. -/
theorem nuComplexityRate_uniform_two (S : ℕ → Fin 2) (N : ℕ) :
    nuComplexityRate (uniformMeasure 2 le_rfl).ν S N = prefixRate S N := by
  unfold nuComplexityRate prefixRate
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hinfo : nuInfo (uniformMeasure 2 le_rfl).ν (seqPrefix S N) = N := by
      rw [uniformMeasure_nu, nuInfo, uniformNu, seqPrefix_length, inv_pow, inv_inv,
        Real.logb_pow]
      simp
    simp only [hN.ne', ↓reduceIte]
    rw [hinfo, ENNReal.ofReal_div_of_pos hNpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- **Lutz–Mayordomo, Theorem 4.5** (binary expansions).  For `x ∈ ℝⁿ`, let
`S` interleave chosen binary expansions of the fractional parts of the
coordinates of `x`, so that `dim(x) = n · dim(S)` and `Dim(x) = n · Dim(S)`
with `dim(S) = cdim({S})`, `Dim(S) = cDim({S})` (uniform binary measure).
Then `dim(x) = liminf_r K_r(x)/r` and `Dim(x) = limsup_r K_r(x)/r`, where
`K_r(x) = min {K(q) : q ∈ ℚⁿ, |q - x| ≤ 2^{-r}}`. -/
theorem lutzMayordomo_theorem4_5 (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n))
    (E : EuclideanBinaryAddress n x) :
    (n : ℝ≥0∞) * cdimNu (uniformMeasure 2 le_rfl).ν {expansionSequence hn E} =
        liminf (fun r : ℕ => ENNReal.ofReal ((closedPrecisionComplexityNat n x r : ℝ) / r))
          atTop ∧
      (n : ℝ≥0∞) * cDimNu (uniformMeasure 2 le_rfl).ν {expansionSequence hn E} =
        limsup (fun r : ℕ => ENNReal.ofReal ((closedPrecisionComplexityNat n x r : ℝ) / r))
          atTop := by
  set S := expansionSequence hn E with hS
  have h41 := lutzMayordomo_theorem4_1 le_rfl (uniformMeasure 2 le_rfl)
    (uniformMeasure_computable le_rfl) S
  have hrate : nuComplexityRate (uniformMeasure 2 le_rfl).ν S = prefixRate S :=
    funext (nuComplexityRate_uniform_two S)
  rw [hrate] at h41
  have h2 := closed_open_rate n x
  have h1 := open_expansion_rate hn E
  have h3 := prefixRate_block n hn S
  -- `K(S[0..nr))/r = n · (K(S[0..nr))/(nr))`
  have hscale : (fun r : ℕ => ENNReal.ofReal
      ((kAryWordComplexity 2 ∅ (seqPrefix S (n * r)) : ℝ) / r)) =
      fun r => (n : ℝ≥0∞) * prefixRate S (n * r) := by
    funext r
    unfold prefixRate
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    congr 1
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
      push_cast
      field_simp
  rw [hscale] at h1
  have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  refine ⟨?_, ?_⟩
  · rw [h2.1, h1.1, ENNReal.liminf_const_mul_of_ne_top hntop, ← h3.1, ← h41.1]
  · rw [h2.2, h1.2, ENNReal.limsup_const_mul_of_ne_top hntop, ← h3.2, ← h41.2]

end Main

end

end LutzMayordomo
end Kolmogorov
