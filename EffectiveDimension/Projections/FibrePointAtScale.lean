/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.LutzStullLemma6
import EffectiveDimension.Oracle.LiteralLength
import EffectiveDimension.Euclidean.PointChainComparison
import EffectiveDimension.Dimension.KaryCoverSearch
import EffectiveDimension.Projections.LineIncidenceComplexity

/-! # A fibre point at every scale

For `z ∈ ℝⁿ` (`n ≥ 2`), a unit vector `e` and scales `s₀ ≤ s ≤ r`, there is a
point `w` on the fibre `{e·w = e·z}` with `2^{-s} ≤ ‖z - w‖ < 1` and

  `K_r(w) ≤ K_s(z) + (r - s) + O(log r)`.

The point is `p' + σ u_k`, where `p` is an optimal rational name of `z` at
precision `s`, `p' = p + 4·2^{-s} u_j` with `j ≠ k`, and `σ` puts `w` on the
fibre; only the coordinate `σ` has to be named to precision `r`.
This is step (c) of the proof that Lutz–Stull Lemma 6 holds with the printed
coefficient. -/

namespace Kolmogorov.PointToSet

open scoped Computability RealInnerProductSpace
open Kolmogorov.LutzMayordomo (computable_ratPowConst)

private theorem fpas_canonicalCentre {d : ℕ} (i : ℕ) :
    rationalEuclideanPoint (rationalEuclideanVectorDecode d
      (natBits (euclideanCanonicalIndex d i))) = (euclideanPresentation d).ι i := by
  simp only [rationalEuclideanVectorDecode, natBits, decodeBits_natBits,
    euclideanCanonicalIndex, Encodable.encodek, Option.getD_some,
    euclideanPresentation_center_rationalVector]

/-- The rational name of the fibre point: `p + 4·2^{-s} u_j + (m 2^{-r} - T 2^{-s}) u_k`. -/
def fibrePointName {n : ℕ} (j k : Fin n) (T : ℕ) (x : (Fin n → ℚ) × ℕ × ℕ × ℕ) :
    Fin n → ℚ :=
  fun l => x.1 l + (if l = j then 4 * (1/2 : ℚ) ^ x.2.1 else 0) +
    (if l = k then (x.2.2.2 : ℚ) * (1/2 : ℚ) ^ x.2.2.1 - (T : ℚ) * (1/2 : ℚ) ^ x.2.1 else 0)

theorem fibrePointName_computable {n : ℕ} (j k : Fin n) (T : ℕ) :
    Computable (fibrePointName j k T) := by
  apply computable_rational_coordinates
  intro l
  have hp : Computable (fun x : (Fin n → ℚ) × ℕ × ℕ × ℕ => x.1 l) :=
    Computable.fin_app.comp Computable.fst (Computable.const l)
  have hs : Computable (fun x : (Fin n → ℚ) × ℕ × ℕ × ℕ => x.2.1) :=
    Computable.fst.comp Computable.snd
  have hr : Computable (fun x : (Fin n → ℚ) × ℕ × ℕ × ℕ => x.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hm : Computable (fun x : (Fin n → ℚ) × ℕ × ℕ × ℕ => x.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hps : Computable (fun x : (Fin n → ℚ) × ℕ × ℕ × ℕ => (1/2 : ℚ) ^ x.2.1) :=
    (computable_ratPowConst (1/2)).comp hs
  have hpr : Computable (fun x : (Fin n → ℚ) × ℕ × ℕ × ℕ => (1/2 : ℚ) ^ x.2.2.1) :=
    (computable_ratPowConst (1/2)).comp hr
  have hA : Computable (fun x : (Fin n → ℚ) × ℕ × ℕ × ℕ => 4 * (1/2 : ℚ) ^ x.2.1) :=
    computable₂_ratMul.comp (Computable.const 4) hps
  have hB : Computable (fun x : (Fin n → ℚ) × ℕ × ℕ × ℕ =>
      (x.2.2.2 : ℚ) * (1/2 : ℚ) ^ x.2.2.1 - (T : ℚ) * (1/2 : ℚ) ^ x.2.1) :=
    computable₂_ratSub.comp
      (computable₂_ratMul.comp (ComputableReals.computable_natCastRat.comp hm) hpr)
      (computable₂_ratMul.comp (Computable.const (T : ℚ)) hps)
  have hA' : Computable (fun x : (Fin n → ℚ) × ℕ × ℕ × ℕ =>
      if l = j then 4 * (1/2 : ℚ) ^ x.2.1 else 0) := by
    by_cases h : l = j
    · exact hA.of_eq fun x => by simp [h]
    · exact (Computable.const (0 : ℚ)).of_eq fun x => by simp [h]
  have hB' : Computable (fun x : (Fin n → ℚ) × ℕ × ℕ × ℕ =>
      if l = k then (x.2.2.2 : ℚ) * (1/2 : ℚ) ^ x.2.2.1 - (T : ℚ) * (1/2 : ℚ) ^ x.2.1
      else 0) := by
    by_cases h : l = k
    · exact hB.of_eq fun x => by simp [h]
    · exact (Computable.const (0 : ℚ)).of_eq fun x => by simp [h]
  exact computable₂_ratAdd.comp (computable₂_ratAdd.comp hp hA') hB'

/-- Decodes `⟨index of p, ⟨s, ⟨r, m⟩⟩⟩` to the code of the fibre point name. -/
def fibrePointDecoder {n : ℕ} (j k : Fin n) (T : ℕ) (x : BitString) : BitString :=
  rationalEuclideanVectorCode n (fibrePointName j k T
    (rationalEuclideanVectorDecode n
        (natBits (euclideanCanonicalIndex n (decodeBits (decodeFirst x)))),
      decodeBits (decodeFirst (decodeSecond x)),
      decodeBits (decodeFirst (decodeSecond (decodeSecond x))),
      decodeBits (decodeSecond (decodeSecond (decodeSecond x)))))

theorem fibrePointDecoder_computable {n : ℕ} (j k : Fin n) (T : ℕ) :
    Computable (fibrePointDecoder j k T) := by
  have hP : Computable (fun x : BitString => rationalEuclideanVectorDecode n
      (natBits (euclideanCanonicalIndex n (decodeBits (decodeFirst x))))) :=
    (rationalEuclideanVectorDecode_computable n).comp (natBits_computable.comp
      ((euclideanCanonicalIndex_computable n).comp
        (decodeBits_computable.comp decodeFirst_computable)))
  have h1 : Computable (fun x : BitString => decodeBits (decodeFirst (decodeSecond x))) :=
    decodeBits_computable.comp (decodeFirst_computable.comp decodeSecond_computable)
  have h2 : Computable (fun x : BitString =>
      decodeBits (decodeFirst (decodeSecond (decodeSecond x)))) :=
    decodeBits_computable.comp (decodeFirst_computable.comp
      (decodeSecond_computable.comp decodeSecond_computable))
  have h3 : Computable (fun x : BitString =>
      decodeBits (decodeSecond (decodeSecond (decodeSecond x)))) :=
    decodeBits_computable.comp (decodeSecond_computable.comp
      (decodeSecond_computable.comp decodeSecond_computable))
  have h := (rationalEuclideanVectorCode_computable n).comp
    ((fibrePointName_computable j k T).comp (hP.pair (h1.pair (h2.pair h3))))
  exact h

theorem fibrePointDecoder_spec {n : ℕ} (j k : Fin n) (T i s r m : ℕ) :
    fibrePointDecoder j k T
      (pairCode (natBits i) (pairCode (natBits s) (pairCode (natBits r) (natBits m)))) =
      rationalEuclideanVectorCode n (fibrePointName j k T
        (rationalEuclideanVectorDecode n (natBits (euclideanCanonicalIndex n i)), s, r, m)) := by
  simp only [fibrePointDecoder, decodeFirst_pairCode, decodeSecond_pairCode, natBits,
    decodeBits_natBits]

private theorem fpas_len_le (N R : ℕ) (h : N ≤ R) :
    ((natBits N).length : ℝ) ≤ Real.logb 2 ((R : ℝ) + 2) + 1 := by
  have hb := natBits_length_le_logb_add_one N
  have hl : Real.logb 2 (N : ℝ) ≤ Real.logb 2 ((R : ℝ) + 2) := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp only [Nat.cast_zero, Real.logb_zero]
      exact Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) R])
    · have : (N : ℝ) ≤ R := by exact_mod_cast h
      exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h0) (by linarith)
  simp only [natBits]
  linarith

private theorem fpas_rad_mul_pow (r : ℕ) : dyadicRadius r * (2 : ℝ) ^ r = 1 := by
  rw [dyadicRadius, ← mul_pow]; norm_num

/-- The shift in coordinate `k` keeps the point on the fibre, and the initial shift in
coordinate `j` gives the required separation. -/
private theorem fibrePoint_displacement {n s s₀ : ℕ} {j k : Fin n}
    {e z P' w : EuclideanSpace ℝ (Fin n)} {p : Fin n → ℚ} {σ : ℝ}
    (hn : 2 ≤ n) (hjk : j ≠ k) (he : ‖e‖ = 1) (hk : (1 : ℝ) / n ≤ |e k|)
    (hs₀s : s₀ ≤ s) (hs₀ : dyadicRadius s₀ < 1 / (10 * ((n : ℝ) + 1)))
    (hpz : dist (rationalEuclideanPoint p) z < dyadicRadius s)
    (hP'def : P' = rationalEuclideanPoint p +
      (4 * dyadicRadius s) • EuclideanSpace.single j (1 : ℝ))
    (hσdef : σ = (inner ℝ e z - inner ℝ e P') / e k)
    (hwdef : w = P' + σ • EuclideanSpace.single k (1 : ℝ)) :
    inner ℝ e w = inner ℝ e z ∧ dyadicRadius s ≤ dist z w ∧ dist w z < 1 ∧
      |σ| ≤ 5 * n * dyadicRadius s := by
  have hn0 : 0 < n := by omega
  have hrs := dyadicRadius_pos s
  have hek : 0 < |e k| := lt_of_lt_of_le (by positivity) hk
  have hekne : e k ≠ 0 := abs_pos.mp hek
  let ρ := dyadicRadius s
  have hunitj : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 j
  have hunitk : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 k
  have hinner : inner ℝ e w = inner ℝ e z := by
    have hσk : σ * e k = inner ℝ e z - inner ℝ e P' := by rw [hσdef]; exact div_mul_cancel₀ _ hekne
    have hs1 : inner ℝ e (EuclideanSpace.single k (1 : ℝ)) = e k := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [hwdef, inner_add_right, real_inner_smul_right, hs1]
    linarith
  have hP'p : ‖P' - rationalEuclideanPoint p‖ = 4 * ρ := by
    rw [hP'def, add_sub_cancel_left, norm_smul, hunitj, mul_one, Real.norm_eq_abs]
    exact abs_of_nonneg (by positivity)
  have hzP' : ‖z - P'‖ < 5 * ρ := by
    have h1 : ‖z - P'‖ ≤ ‖z - rationalEuclideanPoint p‖ + ‖rationalEuclideanPoint p - P'‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev (rationalEuclideanPoint p) P', hP'p] at h1
    have h2 : ‖z - rationalEuclideanPoint p‖ < ρ := by
      rw [← dist_eq_norm, dist_comm]; exact hpz
    linarith
  have hσ : |σ| ≤ 5 * n * ρ := by
    have hin : |inner ℝ e (z - P')| ≤ 5 * ρ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [he, one_mul]; exact hzP'.le
    have hσ' : σ = inner ℝ e (z - P') / e k := by
      rw [hσdef, inner_sub_right]
    rw [hσ', abs_div, div_le_iff₀ hek]
    have : 5 * ρ ≤ 5 * n * ρ * |e k| := by
      have h1 : (1 : ℝ) ≤ n * |e k| := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)] at hk
        linarith
      nlinarith [hrs]
    linarith
  have hwz : ‖w - z‖ < 5 * (n + 1) * ρ := by
    have h1 : ‖w - z‖ ≤ ‖P' - z‖ + ‖σ • EuclideanSpace.single k (1 : ℝ)‖ := by
      have : w - z = (P' - z) + σ • EuclideanSpace.single k (1 : ℝ) := by
        rw [hwdef]; abel
      rw [this]; exact norm_add_le _ _
    rw [norm_smul, hunitk, mul_one, Real.norm_eq_abs, norm_sub_rev P' z] at h1
    linarith
  have hrs₀ : ρ ≤ dyadicRadius s₀ := dyadicRadius_antitone hs₀s
  have hdist1 : dist w z < 1 := by
    rw [dist_eq_norm]
    have h10 : 5 * ((n : ℝ) + 1) * ρ ≤ 1 / 2 := by
      have := hrs₀.trans hs₀.le
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    linarith
  have hjcoord : (z - w) j = z j - (p j : ℝ) - 4 * ρ := by
    rw [hwdef, hP'def]
    simp [hjk]
    ring
  have hpj : |(p j : ℝ) - z j| < ρ := by
    have h := PiLp.norm_apply_le (rationalEuclideanPoint p - z) j
    rw [← dist_eq_norm] at h
    simp only [PiLp.sub_apply, rationalEuclideanPoint_apply, Real.norm_eq_abs] at h
    linarith
  have hlow : ρ ≤ dist z w := by
    have h := PiLp.norm_apply_le (z - w) j
    rw [hjcoord, Real.norm_eq_abs, ← dist_eq_norm] at h
    have h2 : 3 * ρ ≤ |z j - (p j : ℝ) - 4 * ρ| := by
      have : z j - (p j : ℝ) - 4 * ρ = -(((p j : ℝ) - z j) + 4 * ρ) := by ring
      rw [this, abs_neg]
      have h4 := abs_lt.mp hpj
      rw [abs_of_pos (by linarith)]
      linarith
    linarith
  exact ⟨hinner, hlow, hdist1, hσ⟩

/-- Rounding the displacement reports only one natural number, bounded by a constant times
`2^(r-s)`. The decoded rational point is within the required precision. -/
private theorem fibrePoint_rounding {n s r T : ℕ} {j k : Fin n} {p : Fin n → ℚ}
    {P' w : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hjk : j ≠ k) (hsr : s ≤ r) (hT : (T : ℝ) = 8 * n)
    (hσ : |σ| ≤ 5 * n * dyadicRadius s)
    (hP'def : P' = rationalEuclideanPoint p +
      (4 * dyadicRadius s) • EuclideanSpace.single j (1 : ℝ))
    (hwdef : w = P' + σ • EuclideanSpace.single k (1 : ℝ)) :
    ∃ m : ℕ, dist (rationalEuclideanPoint (fibrePointName j k T (p, s, r, m))) w ≤
      1 * dyadicRadius r ∧ (m : ℝ) ≤ 13 * n * (2 : ℝ) ^ (r - s) := by
  set ρ := dyadicRadius s with hρdef
  have hσρ : |σ| ≤ 5 * n * ρ := hσ
  have hnρ : (0 : ℝ) ≤ (n : ℝ) * ρ :=
    mul_nonneg (Nat.cast_nonneg n) (dyadicRadius_pos s).le
  have hunitk : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 k
  set x : ℝ := (σ + T * ρ) * (2 : ℝ) ^ r with hxdef
  have hσT : 0 ≤ σ + T * ρ := by
    have := neg_abs_le σ
    rw [hT]; nlinarith only [this, hσρ, hnρ]
  have hx0 : 0 ≤ x := mul_nonneg hσT (by positivity)
  set m : ℕ := ⌊x⌋₊ with hmdef
  have hm1 : (m : ℝ) ≤ x := Nat.floor_le hx0
  have hm2 : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  let q := fibrePointName j k T (p, s, r, m)
  have hrr := fpas_rad_mul_pow r
  have hqw : rationalEuclideanPoint q - w =
      ((m : ℝ) * dyadicRadius r - T * ρ - σ) • EuclideanSpace.single k (1 : ℝ) := by
    ext l
    rw [hwdef, hP'def]
    simp only [q, fibrePointName, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      rationalEuclideanPoint_apply, PiLp.single_apply, smul_eq_mul, hρdef,
      dyadicRadius]
    by_cases hlj : l = j
    · subst hlj
      simp [hjk]
    · by_cases hlk : l = k
      · subst hlk
        simp [hjk.symm]
      · simp [hlj, hlk]
  have hqdist : dist (rationalEuclideanPoint q) w ≤ 1 * dyadicRadius r := by
    rw [dist_eq_norm, hqw, norm_smul, hunitk, mul_one, Real.norm_eq_abs, one_mul, abs_le]
    have hR := dyadicRadius_pos r
    have e1 : (m : ℝ) * dyadicRadius r ≤ σ + T * ρ := by
      have := mul_le_mul_of_nonneg_right hm1 hR.le
      rw [hxdef, mul_assoc, mul_comm ((2 : ℝ) ^ r), hrr, mul_one] at this
      exact this
    have e2 : σ + T * ρ < ((m : ℝ) + 1) * dyadicRadius r := by
      have := mul_lt_mul_of_pos_right hm2 hR
      rw [hxdef, mul_assoc, mul_comm ((2 : ℝ) ^ r), hrr, mul_one] at this
      exact this
    constructor <;> nlinarith only [e1, e2, hR]
  -- bound on m
  have hρpow : ρ * (2 : ℝ) ^ r = (2 : ℝ) ^ (r - s) := by
    have h2 : (2 : ℝ) ^ r = (2 : ℝ) ^ (r - s) * (2 : ℝ) ^ s := by
      rw [← pow_add, Nat.sub_add_cancel hsr]
    rw [h2, hρdef, mul_comm ((2 : ℝ) ^ (r - s)), ← mul_assoc, fpas_rad_mul_pow, one_mul]
  have hmb : (m : ℝ) ≤ 13 * n * (2 : ℝ) ^ (r - s) := by
    have h1 : σ + T * ρ ≤ 13 * n * ρ := by
      have := le_abs_self σ
      rw [hT]; linarith only [this, hσρ]
    have h2 : (σ + T * ρ) * (2 : ℝ) ^ r ≤ 13 * n * ρ * (2 : ℝ) ^ r :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : 13 * (n : ℝ) * ρ * (2 : ℝ) ^ r = 13 * n * (2 : ℝ) ^ (r - s) := by
      rw [← hρpow]; ring
    rw [← hxdef, h3] at h2
    exact hm1.trans h2
  exact ⟨m, hqdist, hmb⟩

/-- The code for the two precisions and the rounding index has one linear term `r-s`;
its length and the logarithm of its length give the literal-description cost. -/
private theorem fibrePoint_index_lengths {n s r m : ℕ} (hn : 2 ≤ n) (hsr : s ≤ r)
    (hmb : (m : ℝ) ≤ 13 * n * (2 : ℝ) ^ (r - s)) :
    let l₀ : ℝ := Real.logb 2 (13 * (n : ℝ))
    let K₀ : ℝ := 12 + |l₀|
    let L : ℝ := Real.logb 2 ((r : ℝ) + 2)
    let Y := pairCode (natBits s) (pairCode (natBits r) (natBits m))
    0 ≤ L ∧ (Y.length : ℝ) ≤ 4 * L + l₀ + ((r : ℝ) - s) + 7 ∧
      Real.logb 2 ((Y.length : ℝ) + 1) ≤ L + Real.logb 2 K₀ := by
  dsimp only
  have hn0 : 0 < n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let l₀ : ℝ := Real.logb 2 (13 * (n : ℝ))
  let K₀ : ℝ := 12 + |l₀|
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hrsR : ((r - s : ℕ) : ℝ) = (r : ℝ) - s := Nat.cast_sub hsr
  have hlen_s := fpas_len_le s r hsr
  have hlen_r := fpas_len_le r r le_rfl
  have hlen_m : ((natBits m).length : ℝ) ≤ l₀ + ((r : ℝ) - s) + 1 := by
    have hb := natBits_length_le_logb_add_one m
    have hl : Real.logb 2 (m : ℝ) ≤ l₀ + ((r : ℝ) - s) := by
      have h13 : (0 : ℝ) < 13 * n := by positivity
      have hlog13 : Real.logb 2 (13 * (n : ℝ) * (2 : ℝ) ^ (r - s)) = l₀ + ((r : ℝ) - s) := by
        rw [Real.logb_mul h13.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one
          (by norm_num), mul_one, hrsR]
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, Nat.cast_zero, Real.logb_zero]
        have : 0 ≤ l₀ := Real.logb_nonneg (by norm_num) (by nlinarith)
        have : (s : ℝ) ≤ r := by exact_mod_cast hsr
        linarith only [‹0 ≤ l₀›, ‹(s : ℝ) ≤ r›]
      · rw [← hlog13]
        exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h0) hmb
    simp only [natBits] at hb ⊢
    linarith only [hb, hl]
  let Y := pairCode (natBits s) (pairCode (natBits r) (natBits m))
  have hYlen : (Y.length : ℝ) = 2 * ((natBits s).length : ℝ) + 1 +
      (2 * ((natBits r).length : ℝ) + 1 + ((natBits m).length : ℝ)) := by
    simp only [Y, length_pairCode]; push_cast; ring
  have hYb : (Y.length : ℝ) ≤ 4 * L + l₀ + ((r : ℝ) - s) + 7 := by
    rw [hYlen]
    dsimp only [L]
    linarith only [hlen_s, hlen_r, hlen_m]
  have hLr : L ≤ (r : ℝ) + 1 := by
    have h := logb_natCast_succ_le (r + 1)
    push_cast at h
    simp only [L]
    have : (r : ℝ) + 1 + 1 = (r : ℝ) + 2 := by ring
    rw [this] at h
    exact h
  have hYlog : Real.logb 2 ((Y.length : ℝ) + 1) ≤ L + Real.logb 2 K₀ := by
    have hK0 : 0 < K₀ := by positivity
    have hle : (Y.length : ℝ) + 1 ≤ ((r : ℝ) + 2) * K₀ := by
      have hs0 : (s : ℝ) ≥ 0 := Nat.cast_nonneg s
      have h₀ : l₀ ≤ |l₀| := le_abs_self l₀
      have hprod : 0 ≤ (r : ℝ) * |l₀| := mul_nonneg (Nat.cast_nonneg r) (abs_nonneg l₀)
      simp only [K₀]
      nlinarith only [hYb, hLr, hs0, h₀, hprod, abs_nonneg l₀, Nat.cast_nonneg (α := ℝ) r]
    calc Real.logb 2 ((Y.length : ℝ) + 1) ≤ Real.logb 2 (((r : ℝ) + 2) * K₀) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
      _ = L + Real.logb 2 K₀ := by
          rw [Real.logb_mul (by positivity) hK0.ne']
  exact ⟨hL, hYb, hYlog⟩

theorem fibrePoint_at_scale {n : ℕ} (hn : 2 ≤ n) (B : Set ℕ)
    (e z : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    ∃ (s₀ : ℕ) (c : ℝ), ∀ r s : ℕ, s₀ ≤ s → s ≤ r →
      ∃ w : EuclideanSpace ℝ (Fin n), inner ℝ e w = inner ℝ e z ∧
        dyadicRadius s ≤ dist z w ∧ dist w z < 1 ∧
        (precisionComplexityNat (euclideanPresentation n) B w (dyadicRadius r) : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation n) B z (dyadicRadius s) : ℝ) +
            ((r : ℝ) - s) + c * Real.logb 2 ((r : ℝ) + 2) + c := by
  have hn0 : 0 < n := by omega
  obtain ⟨k, hk⟩ := exists_coord_ge_inv_dim e he
  let j : Fin n := ⟨if k.val = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hjk : j ≠ k := by
    intro h
    have h' := congrArg Fin.val h
    simp only [j] at h'
    split_ifs at h' <;> omega
  let T : ℕ := 8 * n
  obtain ⟨cco, hco⟩ :=
    advisedPrecisionComplexityNat_le_coarse_rationalCode n hn0 B 1
  obtain ⟨a, ha⟩ := oracle_output_map_le B (fibrePointDecoder j k T)
    (fibrePointDecoder_computable j k T)
  obtain ⟨c₁, hc₁⟩ := oraclePrefixComplexityNat_pair_chain_upper B
  obtain ⟨c₃, hc₃⟩ := oraclePrefixComplexityNat_le_length_add_log B
  have hρ : 0 < 1 / (10 * ((n : ℝ) + 1)) := by positivity
  obtain ⟨s₀, hs₀⟩ := exists_dyadicRadius_lt hρ
  let l₀ : ℝ := Real.logb 2 (13 * (n : ℝ))
  let K₀ : ℝ := 12 + |l₀|
  let c : ℝ := 7 + |cco| + |l₀| + 2 * |Real.logb 2 K₀| + |c₃| + c₁ + a
  refine ⟨s₀, c, fun r s hs₀s hsr => ?_⟩
  -- an optimal rational name of z at precision s
  have hrs : 0 < dyadicRadius s := dyadicRadius_pos s
  obtain ⟨i, hi, hpc⟩ :=
    staticPointDimensions_attained (euclideanPresentation n) B z (dyadicRadius s) hrs
  have hpcN : precisionComplexityNat (euclideanPresentation n) B z (dyadicRadius s) =
      oracleNatComplexity B i := by
    simp [precisionComplexityNat, hpc]
  let p := rationalEuclideanVectorDecode n (natBits (euclideanCanonicalIndex n i))
  have hpz : dist (rationalEuclideanPoint p) z < dyadicRadius s := by
    rw [fpas_canonicalCentre]; exact hi
  -- the fibre point
  let ρ := dyadicRadius s
  obtain ⟨P', hP'def⟩ : ∃ P' : EuclideanSpace ℝ (Fin n),
      P' = rationalEuclideanPoint p + (4 * ρ) • EuclideanSpace.single j (1 : ℝ) := ⟨_, rfl⟩
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = (inner ℝ e z - inner ℝ e P') / e k := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w : EuclideanSpace ℝ (Fin n),
      w = P' + σ • EuclideanSpace.single k (1 : ℝ) := ⟨_, rfl⟩
  obtain ⟨hinner, hlow, hdist1, hσ⟩ :=
    fibrePoint_displacement hn hjk he hk hs₀s hs₀ hpz hP'def hσdef hwdef
  have hT : (T : ℝ) = 8 * n := by simp [T]
  obtain ⟨m, hqdist, hmb⟩ := fibrePoint_rounding hjk hsr hT hσ hP'def hwdef
  let q := fibrePointName j k T (p, s, r, m)
  let L := Real.logb 2 ((r : ℝ) + 2)
  let Y := pairCode (natBits s) (pairCode (natBits r) (natBits m))
  obtain ⟨hL, hYb, hYlog⟩ : 0 ≤ L ∧ (Y.length : ℝ) ≤ 4 * L + l₀ + ((r : ℝ) - s) + 7 ∧
      Real.logb 2 ((Y.length : ℝ) + 1) ≤ L + Real.logb 2 K₀ :=
    fibrePoint_index_lengths hn hsr hmb
  -- the complexity chain
  let X := pairCode (natBits i) Y
  have hcoW := hco [] w q r r le_rfl hqdist
  rw [sub_self, mul_zero, add_zero] at hcoW
  have hplain := precisionComplexityNat_le_advisedPrecisionComplexityNat_nil n B w r
  have hdec : (oraclePrefixComplexityNat B (rationalEuclideanVectorCode n q) [] : ℝ) ≤
      (oraclePrefixComplexityNat B X [] : ℝ) + a := by
    have h := ha X []
    rw [fibrePointDecoder_spec] at h
    exact_mod_cast h
  have hch : (oraclePrefixComplexityNat B X [] : ℝ) ≤
      (oraclePrefixComplexityNat B (natBits i) [] : ℝ) +
        (oraclePrefixComplexityNat B Y (Kolmogorov.prefixCondComplexityContext [] (natBits i)
          (oraclePrefixComplexityNat B (natBits i) [])) : ℝ) + c₁ := by
    exact_mod_cast hc₁ [] (natBits i) Y
  have hlit := hc₃ Y (Kolmogorov.prefixCondComplexityContext [] (natBits i)
    (oraclePrefixComplexityNat B (natBits i) []))
  have hiK : (oraclePrefixComplexityNat B (natBits i) [] : ℝ) =
      (precisionComplexityNat (euclideanPresentation n) B z (dyadicRadius s) : ℝ) := by
    rw [hpcN]; rfl
  refine ⟨w, hinner, hlow, hdist1, ?_⟩
  have hplain' : (precisionComplexityNat (euclideanPresentation n) B w (dyadicRadius r) : ℝ) ≤
      (advisedPrecisionComplexityNat n B w r [] : ℝ) := by exact_mod_cast hplain
  have habs := le_abs_self cco
  have habs3 := le_abs_self c₃
  have habsl := le_abs_self l₀
  have habsK := le_abs_self (Real.logb 2 K₀)
  have hcL : (6 + cco) * L ≤ c * L := by
    apply mul_le_mul_of_nonneg_right _ hL
    simp only [c]
    linarith only [habs, abs_nonneg l₀, abs_nonneg c₃, abs_nonneg (Real.logb 2 K₀),
      Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) c₁]
  simp only [c, L] at hcL hYb hYlog ⊢
  linarith only [hplain', hcoW, hdec, hch, hlit, hiK, hYb, hYlog, hcL,
    habs, habs3, habsl, habsK]

end Kolmogorov.PointToSet
