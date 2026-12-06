/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.ReciprocalCostVariation
import EffectiveDimension.Spectrum.ReciprocalRecovery

/-!
# Abscissa grids for the reciprocal continuations

Stull, *The Dimension Spectrum Conjecture for Planar Lines*,
arXiv:2102.00134v3, Lemma 20(2). Shifting a reciprocal prefix gives
explicit quotients on the visible dyadic grid. Computable rational
maps update the abscissa in both directions.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability BigOperators

/-- Quotient and remainder after shifting a reciprocal numerator by
a finite block of binary digits. Stull (2022), Lemma 20(2). -/
theorem reciprocalCost_quotient_shift
    (N e t s : ℕ) (he : e < 2 ^ t) :
    (2 ^ t * N + e) / 2 ^ s =
        2 ^ t * (N / 2 ^ s) +
          (2 ^ t * (N % 2 ^ s) + e) / 2 ^ s ∧
      (2 ^ t * (N % 2 ^ s) + e) / 2 ^ s < 2 ^ t := by
  let P : ℕ := 2 ^ t
  let Q : ℕ := 2 ^ s
  have hp : 0 < P := by dsimp [P]; positivity
  have hq : 0 < Q := by dsimp [Q]; positivity
  have hrem : N % Q < Q := Nat.mod_lt N hq
  have hsmall : P * (N % Q) + e < P * Q := by
    have hle : N % Q + 1 ≤ Q := by omega
    have hm := Nat.mul_le_mul_left P hle
    rw [mul_add, mul_one] at hm
    have heP : e < P := by simpa only [P] using he
    omega
  have hdivsmall :
      (P * (N % Q) + e) / Q < P :=
    Nat.div_lt_of_lt_mul (by
      simpa only [mul_comm] using hsmall)
  have hdecomp : N = N % Q + Q * (N / Q) :=
    (Nat.mod_add_div N Q).symm
  have hmul :
      P * N + e =
        (P * (N % Q) + e) + Q * (P * (N / Q)) := by
    calc
      P * N + e =
          P * (N % Q + Q * (N / Q)) + e := by rw [← hdecomp]
      _ = (P * (N % Q) + e) + Q * (P * (N / Q)) := by ring
  have hdiv :
      (P * N + e) / Q =
        P * (N / Q) + (P * (N % Q) + e) / Q := by
    rw [hmul, Nat.add_mul_div_left _ _ hq]
    omega
  exact ⟨by simpa only [P, Q] using hdiv,
    by simpa only [P, Q] using hdivsmall⟩

/-- At precision r the binary grid for a reciprocal continuation
consists of the already selected word and a short quotient of
the reciprocal-prefix numerator. The quotient is strictly smaller
than the available suffix range. Stull (2022), Lemma 20(2). -/
theorem reciprocalCost_grid_identity
    (β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (w : BitString) (H m n r : ℕ)
    (hnm : n ≤ m) (hmH : m ≤ H)
    (hw : w.length = H - m)
    (hvr : H - m ≤ r) (hrH : r ≤ H) :
    ⌊(2 : ℝ) ^ r *
        reciprocalContinuationAbscissa β w H n⌋ =
      ((Kolmogorov.bitsNum w * 2 ^ (r - (H - m)) +
        Nat.floor ((2 : ℝ) ^ n * β) / 2 ^ (H - r) : ℕ) : ℤ) ∧
    Nat.floor ((2 : ℝ) ^ n * β) / 2 ^ (H - r) <
      2 ^ (r - (H - m)) ∧
    (Kolmogorov.bitsNum w * 2 ^ (r - (H - m)) +
      Nat.floor ((2 : ℝ) ^ n * β) / 2 ^ (H - r)) %
        2 ^ (r - (H - m)) =
      Nat.floor ((2 : ℝ) ^ n * β) / 2 ^ (H - r) := by
  let W : ℕ := Kolmogorov.bitsNum w
  let N : ℕ := Nat.floor ((2 : ℝ) ^ n * β)
  have hsmall : N / 2 ^ (H - r) < 2 ^ (r - (H - m)) := by
    have hN : N < 2 ^ n :=
      reciprocalContinuation_numerator_lt_pow β hβ n
    have hNm : N < 2 ^ m :=
      hN.trans_le (Nat.pow_le_pow_right (by decide) hnm)
    have hexp : (H - r) + (r - (H - m)) = m := by omega
    apply Nat.div_lt_of_lt_mul
    simpa only [← pow_add, hexp] using hNm
  have hmod :
      (W * 2 ^ (r - (H - m)) + N / 2 ^ (H - r)) %
          2 ^ (r - (H - m)) = N / 2 ^ (H - r) := by
    rw [Nat.mul_add_mod_self_right]
    exact Nat.mod_eq_of_lt hsmall
  have hword :
      ((Kolmogorov.bitsValue w : ℚ) : ℝ) =
        (W : ℝ) / (2 : ℝ) ^ (H - m) := by
    dsimp only [W]
    rw [Kolmogorov.bitsValue, hw]
    push_cast
    rfl
  have hpowR :
      (2 : ℝ) ^ r =
        (2 : ℝ) ^ (r - (H - m)) * (2 : ℝ) ^ (H - m) := by
    rw [← pow_add, Nat.sub_add_cancel hvr]
  have hpowH :
      (2 : ℝ) ^ H = (2 : ℝ) ^ (H - r) * (2 : ℝ) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hrH]
  have hscaled :
      (2 : ℝ) ^ r * reciprocalContinuationAbscissa β w H n =
        (W : ℝ) * (2 : ℝ) ^ (r - (H - m)) +
          (N : ℝ) / (2 : ℝ) ^ (H - r) := by
    change (2 : ℝ) ^ r *
      (((Kolmogorov.bitsValue w : ℚ) : ℝ) +
        (N : ℝ) * dyadicRadius H) = _
    rw [hword]
    simp only [dyadicRadius, inv_pow]
    rw [hpowH, hpowR]
    have hv : (2 : ℝ) ^ (H - m) ≠ 0 := by positivity
    have hd : (2 : ℝ) ^ (r - (H - m)) ≠ 0 := by positivity
    have hs : (2 : ℝ) ^ (H - r) ≠ 0 := by positivity
    field_simp [hv, hd, hs]
  have hfloorPart :
      ⌊(N : ℝ) / (2 : ℝ) ^ (H - r)⌋ =
        ((N / 2 ^ (H - r) : ℕ) : ℤ) := by
    have hcast :
        ((2 ^ (H - r) : ℕ) : ℝ) = (2 : ℝ) ^ (H - r) := by
      norm_cast
    rw [← hcast, Int.floor_div_natCast]
    simp only [Int.floor_natCast, Int.natCast_div]
  have hfloor :
      ⌊(W : ℝ) * (2 : ℝ) ^ (r - (H - m)) +
          (N : ℝ) / (2 : ℝ) ^ (H - r)⌋ =
        ((W * 2 ^ (r - (H - m)) + N / 2 ^ (H - r) : ℕ) : ℤ) := by
    have hcast :
        (W : ℝ) * (2 : ℝ) ^ (r - (H - m)) =
          (((W * 2 ^ (r - (H - m)) : ℕ) : ℤ) : ℝ) := by
      norm_cast
    rw [hcast, add_comm, Int.floor_add_intCast, hfloorPart]
    all_goals omega
  refine ⟨?_, hsmall, ?_⟩
  · rw [hscaled]
    simpa only [W, N] using hfloor
  · simpa only [W, N] using hmod

/-- At a visible precision, the longer continuation has the
shorter grid suffix multiplied by the visible copy shift, plus
fewer than 2^min(n'-n,r) further low bits.
Stull (2022), Lemma 20(2), visible reciprocal suffix. -/
theorem reciprocalCost_visible_numerator_shift
    (β : ℝ) (hβ : 0 < β ∧ β < 1 / 8)
    (H m n n' r : ℕ)
    (hnn' : n ≤ n') (hn'm : n' ≤ m)
    (hmH : m ≤ H) (hSr : H - m ≤ r) (hrH : r ≤ H) :
    ∃ e : ℕ, e < 2 ^ min (n' - n) r ∧
      Nat.floor ((2 : ℝ) ^ n' * β) / 2 ^ (H - r) =
        2 ^ min (n' - n) r *
          (Nat.floor ((2 : ℝ) ^ n * β) / 2 ^ (H - r)) + e := by
  let N : ℕ := Nat.floor ((2 : ℝ) ^ n * β)
  let N' : ℕ := Nat.floor ((2 : ℝ) ^ n' * β)
  let t : ℕ := n' - n
  obtain ⟨e, he, hshift⟩ :=
    reciprocalContinuation_numerator_shift β hβ.1.le n n' hnn'
  by_cases htr : t ≤ r
  · let er : ℕ :=
      (2 ^ t * (N % 2 ^ (H - r)) + e) / 2 ^ (H - r)
    have hquot := reciprocalCost_quotient_shift N e t (H - r) he
    have her : er < 2 ^ t := hquot.2
    have hEq :
        N' / 2 ^ (H - r) =
          2 ^ t * (N / 2 ^ (H - r)) + er := by
      dsimp only [N', N, t, er]
      rw [hshift]
      exact hquot.1
    refine ⟨er, ?_, ?_⟩
    · simpa only [t, min_eq_left htr] using her
    · simpa only [N, N', t, min_eq_left htr] using hEq
  · have hrt : r < t := by omega
    have hnHr : n ≤ H - r := by
      dsimp only [t] at hrt
      omega
    have hNsmall : N < 2 ^ (H - r) :=
      (reciprocalContinuation_numerator_lt_pow β hβ n).trans_le
        (Nat.pow_le_pow_right (by decide) hnHr)
    have hNzero : N / 2 ^ (H - r) = 0 :=
      Nat.div_eq_of_lt hNsmall
    have hN'bound : N' < 2 ^ m :=
      (reciprocalContinuation_numerator_lt_pow β hβ n').trans_le
        (Nat.pow_le_pow_right (by decide) hn'm)
    have hexp : (H - r) + (r - (H - m)) = m := by omega
    have hsmall :
        N' / 2 ^ (H - r) < 2 ^ (r - (H - m)) := by
      apply Nat.div_lt_of_lt_mul
      simpa only [← pow_add, hexp] using hN'bound
    have hsub : r - (H - m) ≤ r := Nat.sub_le _ _
    have hsmallR :
        N' / 2 ^ (H - r) < 2 ^ r :=
      hsmall.trans_le (Nat.pow_le_pow_right (by decide) hsub)
    have hmin : min t r = r := min_eq_right hrt.le
    refine ⟨N' / 2 ^ (H - r), ?_, ?_⟩
    · simpa only [t, hmin] using hsmallR
    · change
        N' / 2 ^ (H - r) =
          2 ^ min t r * (N / 2 ^ (H - r)) +
            N' / 2 ^ (H - r)
      rw [hmin, hNzero]
      simp

namespace ReciprocalCost

/-- Removing the integer part of an exact binary numerator leaves
its lowest k bits. Stull (2022), Lemma 20(2), visible grid digits. -/
private theorem reciprocalCost_fraction_shift
    (A B k : ℕ) (hB : B < 2 ^ k) :
    reciprocalRationalFraction
        (((A * 2 ^ k + B : ℕ) : ℚ) * ((2 : ℚ) ^ k)⁻¹) =
      (B : ℚ) * ((2 : ℚ) ^ k)⁻¹ := by
  have hp : (2 : ℚ) ^ k ≠ 0 := by positivity
  have hsplit :
      ((A * 2 ^ k + B : ℕ) : ℚ) * ((2 : ℚ) ^ k)⁻¹ =
        (B : ℚ) * ((2 : ℚ) ^ k)⁻¹ + ((A : ℤ) : ℚ) := by
    have h1 :
        ((A * 2 ^ k + B : ℕ) : ℚ) * ((2 : ℚ) ^ k)⁻¹ =
          (A : ℚ) * ((2 : ℚ) ^ k * ((2 : ℚ) ^ k)⁻¹) +
            (B : ℚ) * ((2 : ℚ) ^ k)⁻¹ := by
      push_cast
      ring
    rw [h1, mul_inv_cancel₀ hp, Int.cast_natCast]
    ring
  have hlo : 0 ≤ (B : ℚ) * ((2 : ℚ) ^ k)⁻¹ := by positivity
  have hhi : (B : ℚ) * ((2 : ℚ) ^ k)⁻¹ < 1 := by
    have hBq : (B : ℚ) < (2 : ℚ) ^ k := by exact_mod_cast hB
    have hpos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
    rw [← div_eq_mul_inv, div_lt_one hpos]
    exact hBq
  have hfloor : ⌊(B : ℚ) * ((2 : ℚ) ^ k)⁻¹⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨hlo, hhi⟩
  rw [hsplit, reciprocalRationalFraction_add_int]
  change (B : ℚ) * ((2 : ℚ) ^ k)⁻¹ -
      ((⌊(B : ℚ) * ((2 : ℚ) ^ k)⁻¹⌋ : ℤ) : ℚ) = _
  rw [hfloor, Int.cast_zero, sub_zero]

/-- The lowest d binary digits of a rational grid numerator,
read as a rational number. Stull (2022), Lemma 20(2). -/
private def reciprocalCostLow (G : ℚ) (d : ℕ) : ℚ :=
  (2 : ℚ) ^ d * reciprocalRationalFraction (G * ((2 : ℚ) ^ d)⁻¹)

/-- On an exact numerator W·2^d+Q with Q<2^d the low part is Q.
Stull (2022), Lemma 20(2), visible grid digits. -/
private theorem reciprocalCostLow_eq
    (W Q d : ℕ) (hQ : Q < 2 ^ d) :
    reciprocalCostLow ((W * 2 ^ d + Q : ℕ) : ℚ) d = Q := by
  have hp : (2 : ℚ) ^ d ≠ 0 := by positivity
  unfold reciprocalCostLow
  rw [reciprocalCost_fraction_shift W Q d hQ, mul_comm ((2 : ℚ) ^ d),
    mul_assoc, inv_mul_cancel₀ hp, mul_one]

private theorem reciprocalCost_pow_computable
    {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Computable f) :
    Computable (fun z => (2 : ℚ) ^ f z) := by
  have hnat : Computable (fun z => (2 : ℕ) ^ f z) := by
    have h := comp_pow.comp hf
    exact h
  have h := computable_nat_to_rat.comp hnat
  exact h.of_eq (fun _ => by push_cast; rfl)

private theorem reciprocalCostLow_computable :
    Computable (fun z : ℚ × ℕ => reciprocalCostLow z.1 z.2) := by
  have hq : Computable (@Prod.fst ℚ ℕ) := Computable.fst
  have hd : Computable (@Prod.snd ℚ ℕ) := Computable.snd
  have hpow : Computable (fun z : ℚ × ℕ => (2 : ℚ) ^ z.2) :=
    reciprocalCost_pow_computable hd
  have hinv : Computable (fun z : ℚ × ℕ => ((2 : ℚ) ^ z.2)⁻¹) :=
    computable_rational_dyadic_unit.comp hd
  have hscaled : Computable (fun z : ℚ × ℕ =>
      z.1 * ((2 : ℚ) ^ z.2)⁻¹) := by
    have h := computable₂_ratMul.comp hq hinv
    exact h
  have hfrac : Computable (fun z : ℚ × ℕ =>
      reciprocalRationalFraction (z.1 * ((2 : ℚ) ^ z.2)⁻¹)) := by
    have h := reciprocalRationalFraction_computable.comp hscaled
    exact h
  have h := computable₂_ratMul.comp hpow hfrac
  exact h.of_eq (fun _ => rfl)

/-- The forward abscissa map on an r-grid value: the d visible low
digits are multiplied by 2^t and the literal suffix is added.
Stull (2022), Lemma 20(2), forward grid update. -/
def reciprocalCostForwardAbscissa
    (z : (ℚ × BitString) × (ℕ × ℕ × ℕ)) : ℚ :=
  (z.1.1 * (2 : ℚ) ^ z.2.1 +
      ((2 : ℚ) ^ z.2.2.2 - 1) *
        reciprocalCostLow (z.1.1 * (2 : ℚ) ^ z.2.1) z.2.2.1 +
      (Kolmogorov.bitsNum z.1.2 : ℚ)) *
    ((2 : ℚ) ^ z.2.1)⁻¹

/-- The backward abscissa map on an r-grid value: the d visible low
digits are divided by 2^t and truncated.
Stull (2022), Lemma 20(2), backward grid update. -/
def reciprocalCostBackwardAbscissa
    (z : (ℚ × BitString) × (ℕ × ℕ × ℕ)) : ℚ :=
  (z.1.1 * (2 : ℚ) ^ z.2.1 -
      reciprocalCostLow (z.1.1 * (2 : ℚ) ^ z.2.1) z.2.2.1 +
      (reciprocalCostLow (z.1.1 * (2 : ℚ) ^ z.2.1) z.2.2.1 *
          ((2 : ℚ) ^ z.2.2.2)⁻¹ -
        reciprocalRationalFraction
          (reciprocalCostLow (z.1.1 * (2 : ℚ) ^ z.2.1) z.2.2.1 *
            ((2 : ℚ) ^ z.2.2.2)⁻¹))) *
    ((2 : ℚ) ^ z.2.1)⁻¹

/-- The forward update of the rational abscissa grid is computable.
Stull, arXiv:2102.00134v3, Lemma 20(2). -/
theorem reciprocalCostForwardAbscissa_computable :
    Computable reciprocalCostForwardAbscissa := by
  let T := (ℚ × BitString) × (ℕ × ℕ × ℕ)
  have hfirst : Computable (@Prod.fst (ℚ × BitString) (ℕ × ℕ × ℕ)) :=
    Computable.fst
  have hsecond : Computable (@Prod.snd (ℚ × BitString) (ℕ × ℕ × ℕ)) :=
    Computable.snd
  have hx : Computable (fun z : T => z.1.1) :=
    (Computable.fst : Computable (@Prod.fst ℚ BitString)).comp hfirst
  have hw : Computable (fun z : T => z.1.2) :=
    (Computable.snd : Computable (@Prod.snd ℚ BitString)).comp hfirst
  have hr : Computable (fun z : T => z.2.1) :=
    (Computable.fst : Computable (@Prod.fst ℕ (ℕ × ℕ))).comp hsecond
  have htail : Computable (fun z : T => z.2.2) :=
    (Computable.snd : Computable (@Prod.snd ℕ (ℕ × ℕ))).comp hsecond
  have hd : Computable (fun z : T => z.2.2.1) :=
    (Computable.fst : Computable (@Prod.fst ℕ ℕ)).comp htail
  have ht : Computable (fun z : T => z.2.2.2) :=
    (Computable.snd : Computable (@Prod.snd ℕ ℕ)).comp htail
  have hpowR : Computable (fun z : T => (2 : ℚ) ^ z.2.1) :=
    reciprocalCost_pow_computable hr
  have hpowT : Computable (fun z : T => (2 : ℚ) ^ z.2.2.2) :=
    reciprocalCost_pow_computable ht
  have hinvR : Computable (fun z : T => ((2 : ℚ) ^ z.2.1)⁻¹) :=
    computable_rational_dyadic_unit.comp hr
  have hG : Computable (fun z : T => z.1.1 * (2 : ℚ) ^ z.2.1) := by
    have h := computable₂_ratMul.comp hx hpowR
    exact h
  have hQ : Computable (fun z : T =>
      reciprocalCostLow (z.1.1 * (2 : ℚ) ^ z.2.1) z.2.2.1) := by
    have h := reciprocalCostLow_computable.comp (hG.pair hd)
    exact h
  have hshift : Computable (fun z : T => (2 : ℚ) ^ z.2.2.2 - 1) := by
    have h := computable₂_ratSub.comp hpowT (Computable.const (1 : ℚ))
    exact h
  have hprod : Computable (fun z : T =>
      ((2 : ℚ) ^ z.2.2.2 - 1) *
        reciprocalCostLow (z.1.1 * (2 : ℚ) ^ z.2.1) z.2.2.1) := by
    have h := computable₂_ratMul.comp hshift hQ
    exact h
  have hbitsNat : Computable (fun z : T => Kolmogorov.bitsNum z.1.2) := by
    have h := Kolmogorov.primrec_bitsNum.to_comp.comp hw
    exact h
  have hbits : Computable (fun z : T =>
      (Kolmogorov.bitsNum z.1.2 : ℚ)) := by
    have h := computable_nat_to_rat.comp hbitsNat
    exact h
  have hsum : Computable (fun z : T =>
      z.1.1 * (2 : ℚ) ^ z.2.1 +
        ((2 : ℚ) ^ z.2.2.2 - 1) *
          reciprocalCostLow (z.1.1 * (2 : ℚ) ^ z.2.1) z.2.2.1) := by
    have h := computable₂_ratAdd.comp hG hprod
    exact h
  have hsum' : Computable (fun z : T =>
      z.1.1 * (2 : ℚ) ^ z.2.1 +
        ((2 : ℚ) ^ z.2.2.2 - 1) *
          reciprocalCostLow (z.1.1 * (2 : ℚ) ^ z.2.1) z.2.2.1 +
        (Kolmogorov.bitsNum z.1.2 : ℚ)) := by
    have h := computable₂_ratAdd.comp hsum hbits
    exact h
  have h := computable₂_ratMul.comp hsum' hinvR
  exact h.of_eq (fun _ => rfl)

/-- The backward update of the rational abscissa grid is computable.
Stull, arXiv:2102.00134v3, Lemma 20(2). -/
theorem reciprocalCostBackwardAbscissa_computable :
    Computable reciprocalCostBackwardAbscissa := by
  let T := (ℚ × BitString) × (ℕ × ℕ × ℕ)
  have hfirst : Computable (@Prod.fst (ℚ × BitString) (ℕ × ℕ × ℕ)) :=
    Computable.fst
  have hsecond : Computable (@Prod.snd (ℚ × BitString) (ℕ × ℕ × ℕ)) :=
    Computable.snd
  have hx : Computable (fun z : T => z.1.1) :=
    (Computable.fst : Computable (@Prod.fst ℚ BitString)).comp hfirst
  have hr : Computable (fun z : T => z.2.1) :=
    (Computable.fst : Computable (@Prod.fst ℕ (ℕ × ℕ))).comp hsecond
  have htail : Computable (fun z : T => z.2.2) :=
    (Computable.snd : Computable (@Prod.snd ℕ (ℕ × ℕ))).comp hsecond
  have hd : Computable (fun z : T => z.2.2.1) :=
    (Computable.fst : Computable (@Prod.fst ℕ ℕ)).comp htail
  have ht : Computable (fun z : T => z.2.2.2) :=
    (Computable.snd : Computable (@Prod.snd ℕ ℕ)).comp htail
  have hpowR : Computable (fun z : T => (2 : ℚ) ^ z.2.1) :=
    reciprocalCost_pow_computable hr
  have hinvR : Computable (fun z : T => ((2 : ℚ) ^ z.2.1)⁻¹) :=
    computable_rational_dyadic_unit.comp hr
  have hinvT : Computable (fun z : T => ((2 : ℚ) ^ z.2.2.2)⁻¹) :=
    computable_rational_dyadic_unit.comp ht
  have hG : Computable (fun z : T => z.1.1 * (2 : ℚ) ^ z.2.1) := by
    have h := computable₂_ratMul.comp hx hpowR
    exact h
  have hQ : Computable (fun z : T =>
      reciprocalCostLow (z.1.1 * (2 : ℚ) ^ z.2.1) z.2.2.1) := by
    have h := reciprocalCostLow_computable.comp (hG.pair hd)
    exact h
  have hdiv : Computable (fun z : T =>
      reciprocalCostLow (z.1.1 * (2 : ℚ) ^ z.2.1) z.2.2.1 *
        ((2 : ℚ) ^ z.2.2.2)⁻¹) := by
    have h := computable₂_ratMul.comp hQ hinvT
    exact h
  have hfrac : Computable (fun z : T =>
      reciprocalRationalFraction
        (reciprocalCostLow (z.1.1 * (2 : ℚ) ^ z.2.1) z.2.2.1 *
          ((2 : ℚ) ^ z.2.2.2)⁻¹)) := by
    have h := reciprocalRationalFraction_computable.comp hdiv
    exact h
  have hquot : Computable (fun z : T =>
      reciprocalCostLow (z.1.1 * (2 : ℚ) ^ z.2.1) z.2.2.1 *
          ((2 : ℚ) ^ z.2.2.2)⁻¹ -
        reciprocalRationalFraction
          (reciprocalCostLow (z.1.1 * (2 : ℚ) ^ z.2.1) z.2.2.1 *
            ((2 : ℚ) ^ z.2.2.2)⁻¹)) := by
    have h := computable₂_ratSub.comp hdiv hfrac
    exact h
  have hhigh : Computable (fun z : T =>
      z.1.1 * (2 : ℚ) ^ z.2.1 -
        reciprocalCostLow (z.1.1 * (2 : ℚ) ^ z.2.1) z.2.2.1) := by
    have h := computable₂_ratSub.comp hG hQ
    exact h
  have hsum : Computable (fun z : T =>
      z.1.1 * (2 : ℚ) ^ z.2.1 -
        reciprocalCostLow (z.1.1 * (2 : ℚ) ^ z.2.1) z.2.2.1 +
        (reciprocalCostLow (z.1.1 * (2 : ℚ) ^ z.2.1) z.2.2.1 *
            ((2 : ℚ) ^ z.2.2.2)⁻¹ -
          reciprocalRationalFraction
            (reciprocalCostLow (z.1.1 * (2 : ℚ) ^ z.2.1) z.2.2.1 *
              ((2 : ℚ) ^ z.2.2.2)⁻¹))) := by
    have h := computable₂_ratAdd.comp hhigh hquot
    exact h
  have h := computable₂_ratMul.comp hsum hinvR
  exact h.of_eq (fun _ => rfl)

/-- The forward map sends the r-grid of the shorter continuation
to the r-grid of the longer one, given the appended low digits.
Stull (2022), Lemma 20(2), forward grid identity. -/
theorem reciprocalCostForwardAbscissa_eq
    (W Q d r t e : ℕ) (lit : BitString)
    (hQ : Q < 2 ^ d) (hlit : Kolmogorov.bitsNum lit = e) :
    reciprocalCostForwardAbscissa
        ((((W * 2 ^ d + Q : ℕ) : ℚ) * ((2 : ℚ) ^ r)⁻¹, lit), (r, d, t)) =
      ((W * 2 ^ d + (2 ^ t * Q + e) : ℕ) : ℚ) * ((2 : ℚ) ^ r)⁻¹ := by
  have hp : (2 : ℚ) ^ r ≠ 0 := by positivity
  have hG := inv_mul_cancel_right₀ hp ((W * 2 ^ d + Q : ℕ) : ℚ)
  dsimp only [reciprocalCostForwardAbscissa]
  rw [hG, reciprocalCostLow_eq W Q d hQ, hlit]
  push_cast
  ring

/-- The backward map sends the r-grid of the longer continuation
to the r-grid of the shorter one. Stull (2022), Lemma 20(2),
backward grid identity. -/
theorem reciprocalCostBackwardAbscissa_eq
    (W Q d r t e : ℕ) (lit : BitString)
    (hQ : 2 ^ t * Q + e < 2 ^ d) (he : e < 2 ^ t) :
    reciprocalCostBackwardAbscissa
        ((((W * 2 ^ d + (2 ^ t * Q + e) : ℕ) : ℚ) * ((2 : ℚ) ^ r)⁻¹,
            lit), (r, d, t)) =
      ((W * 2 ^ d + Q : ℕ) : ℚ) * ((2 : ℚ) ^ r)⁻¹ := by
  have hp : (2 : ℚ) ^ r ≠ 0 := by positivity
  have hpt : (2 : ℚ) ^ t ≠ 0 := by positivity
  have hG := inv_mul_cancel_right₀ hp
    ((W * 2 ^ d + (2 ^ t * Q + e) : ℕ) : ℚ)
  have hcomm : 2 ^ t * Q + e = Q * 2 ^ t + e := by ring
  have hkey :
      ((Q : ℚ) * (2 : ℚ) ^ t + (e : ℚ)) * ((2 : ℚ) ^ t)⁻¹ -
          (e : ℚ) * ((2 : ℚ) ^ t)⁻¹ = (Q : ℚ) := by
    rw [add_mul, mul_assoc, mul_inv_cancel₀ hpt]
    ring
  dsimp only [reciprocalCostBackwardAbscissa]
  rw [hG, reciprocalCostLow_eq W (2 ^ t * Q + e) d hQ, hcomm,
    reciprocalCost_fraction_shift Q e t he]
  push_cast
  rw [hkey]
  ring

end ReciprocalCost

end Kolmogorov.PointToSet
