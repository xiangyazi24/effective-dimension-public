/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RationalDisplacementNormalization
import EffectiveDimension.Euclidean.PointChainRule

namespace Kolmogorov.PointToSet

open Kolmogorov

/-- Clamp a rational retained-coordinate approximation to the unit interval
centered at zero. -/
def directionClip (q : ℚ) : ℚ := max (-1) (min 1 q)

private theorem rat_le_const_computable (c : ℚ) : Computable (fun q : ℚ => decide (q ≤ c)) := by
  have hs : Computable (fun q : ℚ => q-c) :=
    computable₂_ratSub.comp Computable.id (Computable.const c)
  have ha : Computable (fun q : ℚ => q-c+1) :=
    computable₂_ratAdd.comp hs (Computable.const 1)
  apply (computable_ratLeOne.comp ha).of_eq
  intro q
  congr 1
  apply propext
  constructor <;> intro h <;> linarith

/-- Clipping a rational to [-1, 1] is computable. -/
theorem directionClip_computable : Computable directionClip := by
  have hi : Computable (fun q : ℚ => min 1 q) := by
    apply (Computable.cond computable_ratLeOne Computable.id (Computable.const 1)).of_eq
    intro q
    by_cases h : q ≤ 1
    · simp [h]
    · simp [h, min_eq_left (le_of_not_ge h)]
  have hc := (rat_le_const_computable (-1)).comp hi
  apply (Computable.cond hc (Computable.const (-1 : ℚ)) hi).of_eq
  intro q
  by_cases h : min 1 q ≤ -1
  · simp [h, directionClip]
  · simp [h, directionClip, max_eq_right (le_of_not_ge h)]

/-- A clipped rational lies in [-1, 1]. -/
theorem directionClip_abs_le (q : ℚ) : |(directionClip q : ℝ)| ≤ 1 := by
  have h₁ : (-1 : ℚ) ≤ directionClip q := le_max_left _ _
  have h₂ : directionClip q ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  exact abs_le.mpr ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

/-- Clipping preserves any error radius about a true point in [-1,1]. -/
theorem directionClip_error (q : ℚ) {x δ : ℝ} (hx : |x| ≤ 1) (he : |x-(q : ℝ)| ≤ δ) :
    |x-(directionClip q : ℝ)| ≤ δ := by
  obtain ⟨hxl,hxu⟩ := abs_le.mp hx
  by_cases hl : q < -1
  · have hcast : (q : ℝ) ≤ -1 := by exact_mod_cast hl.le
    have H : directionClip q = -1 := by
      rw [directionClip, min_eq_right (by linarith), max_eq_left hl.le]
    rw [H, Rat.cast_neg, Rat.cast_one, abs_of_nonneg (by linarith)]
    have h := (abs_le.mp he).2
    linarith
  by_cases hu : 1 < q
  · have hcast : 1 ≤ (q : ℝ) := by exact_mod_cast hu.le
    have H : directionClip q = 1 := by
      rw [directionClip, min_eq_left hu.le, max_eq_right (by norm_num)]
    rw [H, Rat.cast_one, abs_of_nonpos (by linarith)]
    have h := (abs_le.mp he).1
    linarith
  have H : directionClip q = q := by
    rw [directionClip, min_eq_right (le_of_not_gt hu), max_eq_right (le_of_not_gt hl)]
  rwa [H]

private theorem computable_direction_vector {α : Type*} [Primcodable α] {n : ℕ}
    (f : α → Fin n → ℚ) (hf : ∀ k, Computable (fun x => f x k)) : Computable f := by
  have hv : Computable (fun x : α => List.Vector.ofFn (f x)) := Computable.vector_ofFn hf
  exact (Primrec.vector_get'.to_comp.comp hv).of_eq (fun _ => by
    funext k
    simp only [List.Vector.get_ofFn])

/-- Format for two endpoint words, one retained-coordinate word (with
placeholders at omitted positions), and two binary-encoded precisions. -/
def directionDecoderInput (w z e : BitString) (r u : ℕ) : BitString :=
  pairCode w (pairCode z (pairCode e (pairCode (natBits r) (natBits u))))

/-- On a supplied pair of indices and branch, compute a rational two-coordinate
approximation as a bitstring. Invalid input words get the total decoding
conventions of the underlying binary and vector codecs. -/
def directionWordDecoder {n : ℕ} (i j : Fin n) (positive : Bool) (s : BitString) : BitString :=
  let w := rationalEuclideanVectorDecode n (decodeFirst s)
  let z := rationalEuclideanVectorDecode n (decodeFirst (decodeSecond s))
  let e := rationalEuclideanVectorDecode n (decodeFirst (decodeSecond (decodeSecond s)))
  let precision :=  decodeSecond (decodeSecond (decodeSecond s))
  let r := decodeBits (decodeFirst precision)
  let u := decodeBits (decodeSecond precision)
  let v := rationalDisplacementNormalization (w-z) (r+2)
  let p := rationalLineCirclePair
    (rationalLineCircleCoefficients i j v (fun k => directionClip (e k))) positive u
  rationalEuclideanVectorCode 2 (fun k => if k = 0 then p.1 else p.2)

/-- The direction-word decoder is computable for each choice of the two
transverse coordinates and the branch bit. Lutz–Stull, Lemma 3.3. -/
theorem directionWordDecoder_computable {n : ℕ} (i j : Fin n) (positive : Bool) :
    Computable (directionWordDecoder i j positive) := by
  let tail := decodeSecond_computable.comp (decodeSecond_computable.comp decodeSecond_computable)
  have hw := (rationalEuclideanVectorDecode_computable n).comp decodeFirst_computable
  have hz := (rationalEuclideanVectorDecode_computable n).comp
    (decodeFirst_computable.comp decodeSecond_computable)
  have he := (rationalEuclideanVectorDecode_computable n).comp
    (decodeFirst_computable.comp (decodeSecond_computable.comp decodeSecond_computable))
  have hr := decodeBits_computable.comp (decodeFirst_computable.comp tail)
  have hu := decodeBits_computable.comp (decodeSecond_computable.comp tail)
  have hr₂ : Computable (fun s : BitString =>
      decodeBits (decodeFirst (decodeSecond (decodeSecond (decodeSecond s))))+2) :=
    Primrec.nat_add.to_comp.comp hr (Computable.const 2)
  have hd : Computable (fun s : BitString =>
      rationalEuclideanVectorDecode n (decodeFirst s) -
        rationalEuclideanVectorDecode n (decodeFirst (decodeSecond s))) := by
    apply computable_direction_vector
    intro k
    exact computable₂_ratSub.comp
      (Computable.fin_app.comp hw (Computable.const k))
      (Computable.fin_app.comp hz (Computable.const k))
  have hclip : Computable (fun s : BitString => fun k : Fin n =>
      directionClip (rationalEuclideanVectorDecode n
        (decodeFirst (decodeSecond (decodeSecond s))) k)) := by
    apply computable_direction_vector
    intro k
    exact directionClip_computable.comp (Computable.fin_app.comp he (Computable.const k))
  have hv := (rationalDisplacementNormalization_computable n).comp (hd.pair hr₂)
  have haux := (Computable.const positive).pair hu
  have ho := (rationalOmittedPair_computable i j).comp ((hv.pair hclip).pair haux)
  let f : BitString → ℚ × ℚ := fun s =>
    let w := rationalEuclideanVectorDecode n (decodeFirst s)
    let z := rationalEuclideanVectorDecode n (decodeFirst (decodeSecond s))
    let e := rationalEuclideanVectorDecode n (decodeFirst (decodeSecond (decodeSecond s)))
    let v := rationalDisplacementNormalization (w-z)
      (decodeBits (decodeFirst (decodeSecond (decodeSecond (decodeSecond s))))+2)
    rationalLineCirclePair (rationalLineCircleCoefficients i j v
      (fun k => directionClip (e k))) positive
      (decodeBits (decodeSecond (decodeSecond (decodeSecond (decodeSecond s)))))
  have hF : Computable f := ho
  have hp : Computable (fun s : BitString => fun k : Fin 2 => if k=0 then (f s).1 else (f s).2) := by
    apply computable_direction_vector
    intro k
    by_cases h : k = 0
    · simpa only [h, ite_true] using Computable.fst.comp hF
    · simpa only [h, ite_false] using Computable.snd.comp hF
  exact ((rationalEuclideanVectorCode_computable 2).comp hp).of_eq (fun _ => rfl)

/-- On encoded grid inputs the decoder returns the clipped rational
line-circle solution for the normalized displacement. Lutz–Stull, Lemma 3.3. -/
theorem directionWordDecoder_code {n : ℕ} (i j : Fin n) (positive : Bool)
    (w z e : Fin n → ℚ) (r u : ℕ) :
    let s := directionDecoderInput (rationalEuclideanVectorCode n w)
      (rationalEuclideanVectorCode n z) (rationalEuclideanVectorCode n e) r u
    let v := rationalDisplacementNormalization (w-z) (r+2)
    let p := rationalLineCirclePair
      (rationalLineCircleCoefficients i j v (fun k => directionClip (e k))) positive u
    rationalEuclideanVectorDecode 2 (directionWordDecoder i j positive s) =
      (fun k => if k = 0 then p.1 else p.2) := by
  simp only [directionDecoderInput, directionWordDecoder, decodeFirst_pairCode,
    decodeSecond_pairCode, rationalEuclideanVectorDecode_code]
  simp only [natBits, decodeBits_natBits]

/-- Computable coded decoding incurs only an additive constant over the
packed finite input, for each fixed oracle, indices and branch. -/
theorem oracle_directionWordDecoder_le {n : ℕ} (A : Set ℕ) (i j : Fin n) (positive : Bool) :
    ∃ c : ℕ, ∀ s y : BitString,
      oraclePrefixComplexityNat A (directionWordDecoder i j positive s) y ≤
        oraclePrefixComplexityNat A s y+c :=
  oracle_output_map_le A _ (directionWordDecoder_computable i j positive)

/-- The finite index and branch options admit a common conditional prefix
cost, independent of the packed word and of its condition. -/
theorem oracle_directionWordDecoder_uniform {n : ℕ} (A : Set ℕ) :
    ∃ c : ℕ, ∀ (i j : Fin n) (positive : Bool) (s y : BitString),
      oraclePrefixComplexityNat A (directionWordDecoder i j positive s) y ≤
        oraclePrefixComplexityNat A s y+c := by
  classical
  let opts := Fin n × Fin n × Bool
  let cost : opts → ℕ := fun p =>
    Classical.choose (oracle_directionWordDecoder_le A p.1 p.2.1 p.2.2)
  refine ⟨Finset.sup Finset.univ cost,?_⟩
  intro i j positive s y
  let p : opts := (i,j,positive)
  have H : cost p ≤ Finset.sup Finset.univ cost := Finset.le_sup (Finset.mem_univ p)
  exact (Classical.choose_spec (oracle_directionWordDecoder_le A i j positive) s y).trans
    (Nat.add_le_add_left H _)

end Kolmogorov.PointToSet
