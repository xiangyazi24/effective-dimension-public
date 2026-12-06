/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Euclidean.PrecisionDisplacement

/-!
# Fixed-width payloads for dyadic displacements

A block of d * (h + s + 1) bits, with s the dyadic grid shift of the dimension d, encodes d
signed digits, each stored with offset 2^(h+s). Decoding a block and applying its digits as
dyadic displacements to a rational vector is a computable map. Every admissible tuple of
digits is realized by a block of the declared width, so a rational point within dyadic radius
a of a point is refined to one within dyadic radius a+h by a single block.

J. H. Lutz and N. Lutz, Algorithmic information, plane Kakeya sets, and conditional
dimension, supporting estimates for Lemmas A.5 and A.6.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

private def displacementRadixNat : (d B : ℕ) → (Fin d → ℕ) → ℕ
  | 0, _, _ => 0
  | d + 1, B, v =>
      v 0 + B * displacementRadixNat d B (fun j => v j.succ)

private theorem displacementRadixNat_mod
    (B a t : ℕ) (ha : a < B) :
    (a + B * t) % B = a := by
  simp [Nat.add_mod, Nat.mod_eq_of_lt ha]

private theorem displacementRadixNat_div
    (B a t : ℕ) (hB : 0 < B) (ha : a < B) :
    (a + B * t) / B = t := by
  have hm := Nat.mod_add_div (a + B * t) B
  rw [displacementRadixNat_mod B a t ha] at hm
  have hmul : B * ((a + B * t) / B) = B * t := by omega
  exact (mul_left_cancel₀ (ne_of_gt hB)) hmul

private theorem displacementRadixNat_digit
    (d B : ℕ) (hB : 0 < B) :
    ∀ (v : Fin d → ℕ), (∀ j, v j < B) →
      ∀ j : Fin d,
        (displacementRadixNat d B v / B ^ j.val) % B = v j := by
  induction d with
  | zero =>
      intro v hv j
      exact j.elim0
  | succ d ih =>
      intro v hv j
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [Fin.val_zero, pow_zero, Nat.div_one]
        exact displacementRadixNat_mod B _ _ (hv 0)
      · have htail : ∀ t : Fin d, v t.succ < B :=
          fun t => hv t.succ
        have hdiv := displacementRadixNat_div B (v 0)
          (displacementRadixNat d B (fun t => v t.succ)) hB (hv 0)
        have hdigit := ih (fun t => v t.succ) htail j
        change
          ((v 0 + B * displacementRadixNat d B (fun t => v t.succ)) /
              B ^ (j.val + 1)) % B = v j.succ
        rw [pow_succ, mul_comm (B ^ j.val) B]
        rw [← Nat.div_div_eq_div_mul, hdiv]
        exact hdigit

private theorem displacementRadixNat_lt_pow
    (d B : ℕ) (_hB : 0 < B) :
    ∀ (v : Fin d → ℕ), (∀ j, v j < B) →
      displacementRadixNat d B v < B ^ d := by
  induction d with
  | zero =>
      intro v hv
      simp [displacementRadixNat]
  | succ d ih =>
      intro v hv
      have htail : ∀ t : Fin d, v t.succ < B :=
        fun t => hv t.succ
      have ht := ih (fun t => v t.succ) htail
      have hm := Nat.mul_le_mul_left B (Nat.succ_le_of_lt ht)
      rw [Nat.mul_succ] at hm
      change
        v 0 + B * displacementRadixNat d B
          (fun t => v t.succ) < B ^ (d + 1)
      rw [pow_succ]
      nlinarith only [hm, hv 0]

private def displacementRadixBits
    (d k : ℕ) (v : Fin d → ℕ) : BitString :=
  natBits (displacementRadixNat d (2 ^ k) v)

private theorem displacementRadixBits_length
    (d k : ℕ) (v : Fin d → ℕ)
    (hv : ∀ j, v j < 2 ^ k) :
    (displacementRadixBits d k v).length ≤ d * k := by
  have h := displacementRadixNat_lt_pow d (2 ^ k)
    (by positivity) v hv
  have hpow :
      (2 ^ k) ^ d = 2 ^ (d * k) := by
    rw [← pow_mul, mul_comm]
  rw [hpow] at h
  have hs : Nat.size (displacementRadixNat d (2 ^ k) v) ≤
      d * k := Nat.size_le.mpr h
  simpa only [displacementRadixBits, natBits,
    Nat.size_eq_bits_len] using hs

private theorem displacementRadixBits_digit
    (d k : ℕ) (v : Fin d → ℕ)
    (hv : ∀ j, v j < 2 ^ k) (j : Fin d) :
    (decodeBits (displacementRadixBits d k v) /
        2 ^ (k * j.val)) % 2 ^ k = v j := by
  have h := displacementRadixNat_digit d (2 ^ k)
    (by positivity) v hv j
  have hpow :
      (2 ^ k) ^ j.val = 2 ^ (k * j.val) := by
    rw [← pow_mul]
  rw [hpow] at h
  simpa only [displacementRadixBits, natBits,
    decodeBits_natBits] using h


/-- Declared literal payload width for an increment in dimension d. -/
def precisionPayloadWidth (d h : ℕ) : ℕ := d * (h + dyadicGridShift d + 1)

private theorem decodeBits_zeroPad (w : BitString) (m : ℕ) :
    decodeBits (w ++ List.replicate m false) = decodeBits w := by
  induction w with
  | nil =>
    simp only [List.nil_append, decodeBits]
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, decodeBits, ih]
  | cons x w ih => cases x <;> simp [decodeBits, ih]

/-- An ambient signed displacement digit extracted as a rational; the
decoder is total on every bit string. -/
def precisionPayloadDigit (d h : ℕ) (w : BitString) (j : Fin d) : ℚ :=
  let k := h + dyadicGridShift d
  ((((decodeBits w / 2 ^ ((k + 1) * j.val)) % 2 ^ (k + 1) : ℕ) : ℚ) -
    ((2 ^ k : ℕ) : ℚ))

/-- Apply a decoded displacement to the rational point encoded by q. -/
def rationalPrecisionPayloadCode (d : ℕ) (q : BitString) (a h : ℕ)
    (w : BitString) : BitString :=
  rationalEuclideanVectorCode d (fun j =>
    rationalEuclideanVectorDecode d q j +
      precisionPayloadDigit d h w j * (2 : ℚ)⁻¹ ^ (a + h + dyadicGridShift d))

/-- The payload transformer is uniformly computable from all four inputs. -/
theorem rationalPrecisionPayloadCode_computable (d : ℕ) :
    Computable (fun p : BitString × ℕ × ℕ × BitString =>
      rationalPrecisionPayloadCode d p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let α := BitString × ℕ × ℕ × BitString
  have hq : Computable (fun p : α => rationalEuclideanVectorDecode d p.1) :=
    (rationalEuclideanVectorDecode_computable d).comp Computable.fst
  have ha : Computable (fun p : α => p.2.1) :=
    Computable.fst.comp Computable.snd
  have hh : Computable (fun p : α => p.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hw : Computable (fun p : α => decodeBits p.2.2.2) :=
    decodeBits_computable.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hk : Computable (fun p : α => p.2.2.1 + dyadicGridShift d) :=
    Computable₂.comp Primrec.nat_add.to_comp hh (Computable.const _)
  have hk' : Computable (fun p : α => p.2.2.1 + dyadicGridShift d + 1) :=
    Primrec.succ.to_comp.comp hk
  have hr : Computable (fun p : α => p.2.1 + p.2.2.1 + dyadicGridShift d) :=
    Computable₂.comp Primrec.nat_add.to_comp
      (Computable₂.comp Primrec.nat_add.to_comp ha hh) (Computable.const _)
  have hscale : Computable (fun p : α =>
      (2 : ℚ)⁻¹ ^ (p.2.1 + p.2.2.1 + dyadicGridShift d)) := by
    refine computable_of_num_den (N := fun _ => (1 : ℤ))
      (D := fun p => (2 : ℕ) ^ (p.2.1 + p.2.2.1 + dyadicGridShift d))
      (Computable.const _) (comp_pow.comp hr) (fun _ => by positivity) ?_
    intro p
    simp [inv_pow, one_div]
  let f : α → Fin d → ℚ := fun p j =>
    rationalEuclideanVectorDecode d p.1 j + precisionPayloadDigit d p.2.2.1 p.2.2.2 j *
      (2 : ℚ)⁻¹ ^ (p.2.1 + p.2.2.1 + dyadicGridShift d)
  have hf (j : Fin d) : Computable (fun p => f p j) := by
    have hidx : Computable (fun p : α => (p.2.2.1 + dyadicGridShift d + 1) * j.val) :=
      Computable₂.comp Primrec.nat_mul.to_comp hk' (Computable.const _)
    have hdiv := Computable₂.comp Primrec.nat_div.to_comp hw (comp_pow.comp hidx)
    have hmod := Computable₂.comp Primrec.nat_mod.to_comp hdiv (comp_pow.comp hk')
    have hdigit := computable₂_ratSub.comp
      (computable_nat_to_rat.comp hmod) (computable_nat_to_rat.comp (comp_pow.comp hk))
    exact computable₂_ratAdd.comp (Computable.fin_app.comp hq (Computable.const j))
      (computable₂_ratMul.comp hdigit hscale)
  have hv : Computable (fun p => List.Vector.ofFn (f p)) :=
    Computable.vector_ofFn hf
  have hz : Computable f :=
    (Primrec.vector_get'.to_comp.comp hv).of_eq (fun p => by
      funext j
      simp only [List.Vector.get_ofFn])
  exact (rationalEuclideanVectorCode_computable d).comp hz

/-- Every admissible signed tuple is decoded from a literal block of the
declared fixed width. -/
theorem exists_precisionPayload_roundtrip {d : ℕ} (h : ℕ)
    (b : Fin d → ℤ)
    (hb : ∀ j, -(2 : ℤ) ^ (h + dyadicGridShift d) ≤ b j ∧
      b j < (2 : ℤ) ^ (h + dyadicGridShift d)) :
    ∃ w : BitString, w.length = precisionPayloadWidth d h ∧
      ∀ j, precisionPayloadDigit d h w j = (b j : ℚ) := by
  let k := h + dyadicGridShift d
  let v : Fin d → ℕ := fun j => (b j + (2 : ℤ) ^ k).toNat
  have hvInt (j : Fin d) : (v j : ℤ) = b j + (2 : ℤ) ^ k := by
    exact Int.toNat_of_nonneg (by have he := (hb j).1; change -(2 : ℤ)^k ≤ b j at he; omega)
  have hv (j : Fin d) : v j < 2 ^ (k + 1) := by
    have hlt := (hb j).2
    change b j < (2 : ℤ) ^ k at hlt
    have ht : (v j : ℤ) < (2 : ℤ) ^ (k + 1) := by
      rw [hvInt, pow_succ]
      omega
    exact_mod_cast ht
  let u := displacementRadixBits d (k + 1) v
  have hu : u.length ≤ precisionPayloadWidth d h :=
    displacementRadixBits_length d (k + 1) v hv
  let w := u ++ List.replicate (precisionPayloadWidth d h - u.length) false
  refine ⟨w, ?_, ?_⟩
  · simp only [w, List.length_append, List.length_replicate]
    omega
  · intro j
    unfold precisionPayloadDigit
    change (((decodeBits w / 2 ^ ((k + 1) * j.val)) % 2 ^ (k + 1) : ℕ) : ℚ) -
      ((2 ^ k : ℕ) : ℚ) = (b j : ℚ)
    rw [show decodeBits w = decodeBits u from decodeBits_zeroPad _ _]
    rw [displacementRadixBits_digit d (k + 1) v hv j]
    have hi : ((v j : ℕ) : ℚ) = (b j : ℚ) + (2 : ℚ) ^ k := by
      exact_mod_cast hvInt j
    rw [hi]
    push_cast
    ring

/-- Fixed-width payloads suffice to map every coarse rational witness to
a finer one, retaining the strict Euclidean open ball. -/
theorem exists_rationalPrecisionPayload_refinement {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) (q : Fin d → ℚ) (a h : ℕ)
    (hq : dist (rationalEuclideanPoint q) z < dyadicRadius a) :
    ∃ w : BitString, w.length = precisionPayloadWidth d h ∧
      dist (rationalEuclideanPoint (rationalEuclideanVectorDecode d
        (rationalPrecisionPayloadCode d (rationalEuclideanVectorCode d q) a h w))) z <
          dyadicRadius (a + h) := by
  obtain ⟨b, hb, hz⟩ := exists_rationalDyadicTranslate_refinement z q a h hq
  obtain ⟨w, hw, hround⟩ := exists_precisionPayload_roundtrip h b hb
  refine ⟨w, hw, ?_⟩
  have heq : rationalEuclideanVectorDecode d
      (rationalPrecisionPayloadCode d (rationalEuclideanVectorCode d q) a h w) =
        rationalDyadicTranslate q (a + h + dyadicGridShift d) b := by
    unfold rationalPrecisionPayloadCode
    simp only [rationalEuclideanVectorDecode_code]
    funext j
    rw [hround j]
    rfl
  rwa [heq]

end Kolmogorov.PointToSet
