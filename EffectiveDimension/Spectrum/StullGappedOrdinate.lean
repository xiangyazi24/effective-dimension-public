/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Spectrum.StullGappedParameters
import EffectiveDimension.Spectrum.StullZeroRunUpper
import EffectiveDimension.Optimal.DaviesSelector

/-!
# A cheap pair after a zero continuation

Stull (2022), Proposition 18 and Lemma 19. In a common parameter gap a
dyadic abscissa of denominator `2^S` gives a good ordinate with denominator
only `2^(8p+S)`. Refining just the ordinate preserves this saving at the
stage endpoint, uniformly over every tail of the abscissa.
-/

namespace Kolmogorov.PointToSet

open Filter

private theorem gapLog_mono {r H : ℕ} (hr : r ≤ H) :
    Real.logb 2 ((r : ℝ)+2) ≤ Real.logb 2 ((H : ℝ)+2) :=
  Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast Nat.add_le_add_right hr 2)

private theorem scalarRefinement : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : RealPoint) (r H : ℕ), r ≤ H →
    (precisionComplexityNat (euclideanPresentation 1) ∅ z (dyadicRadius H) : ℝ) ≤
      precisionComplexityNat (euclideanPresentation 1) ∅ z (dyadicRadius r) + ((H : ℝ)-r) +
        C*(Real.logb 2 ((H : ℝ)+2)+1) := by
  obtain ⟨g,hg⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv ∅ 1
  obtain ⟨c,hc⟩ := advisedPrecisionComplexity_gridCode_equiv 1 (by decide) ∅
  obtain ⟨v,hv⟩ := advisedPrecisionComplexityNat_le_coarse_rationalCode 1 (by decide) ∅ (Real.sqrt 1)
  refine ⟨8+2*|g|+|c|+|v|,by positivity,?_⟩
  intro z r H hr
  have h₁ := (hg z H).1
  have h₂ := (hg z r).2
  have h₃ := (hc [] z H).2
  have h₄ := hv [] z (realDyadicGrid z r) H r hr
    (by simpa only [Nat.cast_one] using realDyadicGrid_dist_le z r)
  simp only [Nat.cast_one,one_mul] at h₄
  unfold oracleComplexity at h₁ h₂
  have hsum : c+v ≤ |c|+|v| := add_le_add (le_abs_self _) (le_abs_self _)
  have hL := stullRandomBlock_log_nonneg H
  nlinarith only [h₁,h₂,h₃,h₄,gapLog_mono hr,hsum,le_abs_self g,
    mul_le_mul_of_nonneg_right hsum hL,mul_nonneg (abs_nonneg g) hL]

private theorem gapApprox (x : ℝ) (hx : 0 ≤ x ∧ x < 1) (t r : ℕ) (htr : t ≤ r)
    (hzero : ∀ n, t ≤ n → n < r → signedBinaryBit x n = false) :
    ∃ N : ℕ, N < 2^t ∧ 0 ≤ x-(N : ℝ)/2^t ∧ x-(N : ℝ)/2^t < dyadicRadius r := by
  let w := signedBinaryBit x
  have hw := signedBinaryBit_canonical x
  have he := binaryReal_signedBinaryBit x hx.1 hx.2
  have hfloor : realDyadicFloor (binaryReal w) t = realDyadicFloor (binaryReal w) r := by
    rw [binaryReal_realDyadicFloor_sum w hw t,binaryReal_realDyadicFloor_sum w hw r]
    apply Finset.sum_subset (Finset.range_mono htr)
    intro i hir hit
    simp [w,hzero i (by simpa using hit) (Finset.mem_range.mp hir)]
  change binaryReal w = x at he
  rw [he] at hfloor
  have h0 : 0 ≤ x * (2 : ℝ)^t := mul_nonneg hx.1 (pow_nonneg (by norm_num) t)
  let N := ⌊x * (2 : ℝ)^t⌋₊
  have hN : N < 2^t := by
    apply (Nat.floor_lt h0).2
    push_cast
    simpa only [one_mul] using mul_lt_mul_of_pos_right hx.2 (by positivity : (0 : ℝ) < 2^t)
  have hcast : (realDyadicFloor x t : ℝ) = (N : ℝ)/2^t := by
    unfold realDyadicFloor
    push_cast
    rw [← Int.natCast_floor_eq_floor h0]
    push_cast
    rfl
  have h := realDyadicFloor_error x r
  rw [← hfloor,hcast] at h
  exact ⟨N,hN,h⟩

private theorem ordinateCost (a b x : ℝ) (c : ℕ) (hc : c ≤ 1)
    (ha : 0 ≤ a - c ∧ a - c < 1) (hb : 0 ≤ b ∧ b < 1)
    (hx : 0 ≤ x ∧ x < 1) (H S p R : ℕ) (hR₁ : S+8*p+1 ≤ R) (hR₂ : R+1 ≤ 9*p) (hRH : R+1 ≤ H)
    (hag : ∀ n, 8*p ≤ n → n < R+1 → signedBinaryBit (a - c) n = false)
    (hbg : ∀ n, 8*p ≤ n → n < R+1 → signedBinaryBit b n = false)
    (hxg : ∀ n, S ≤ n → n < H → signedBinaryBit x n = false)
    (C : ℝ) (hC : ∀ (t r N : ℕ) (z : ℝ), t ≤ r → 2 ≤ r → N < 2^(t+3) →
      |z-((N : ℝ)/2^(t+1)-1)| ≤ 2/2^r → eucPrecision ∅ z r ≤ t+C*Real.logb 2 ((r : ℝ)+2)+C) :
    eucPrecision ∅ (a*x+b) R ≤ ((8*p+S : ℕ) : ℝ) + C*Real.logb 2 ((R : ℝ)+2)+C := by
  obtain ⟨A,hA,ha₁,ha₂⟩ := gapApprox (a - c) ha (8*p) (R+1) (by omega) hag
  obtain ⟨B,hB,hb₁,hb₂⟩ := gapApprox b hb (8*p) (R+1) (by omega) hbg
  obtain ⟨X,hX,hx₁,hx₂⟩ := gapApprox x hx S H (by omega) hxg
  have hcP : c * 2^(8*p) ≤ 2^(8*p) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (2^(8*p)) hc
  have hA' : c * 2^(8*p) + A < 2 * 2^(8*p) := by omega
  have hWpos : 0 < 2^S := by positivity
  have h₁ : (c * 2^(8*p) + A) * X < 2 * (2^(8*p) * 2^S) := by
    calc (c * 2^(8*p) + A) * X ≤ (c * 2^(8*p) + A) * 2^S := Nat.mul_le_mul_left _ hX.le
      _ < 2 * 2^(8*p) * 2^S := mul_lt_mul_of_pos_right hA' hWpos
      _ = 2 * (2^(8*p) * 2^S) := by ring
  have h₂ := Nat.mul_le_mul_right (2^S) hB.le
  have hpos : 0 < 2^(8*p) * 2^S := by positivity
  have hT : 2^(8*p+S+3) = 8 * (2^(8*p) * 2^S) := by ring
  let N := 2*((c * 2^(8*p) + A) * X + B*2^S + 2^(8*p)*2^S)
  have hN : N < 2^(8*p+S+3) := by
    rw [hT]
    dsimp only [N]
    omega
  let a₀ := (c : ℝ) + (A : ℝ)/2^(8*p)
  let b₀ := (B : ℝ)/2^(8*p)
  let x₀ := (X : ℝ)/2^S
  have hgrid : (N : ℝ)/2^(8*p+S+1)-1 = a₀*x₀+b₀ := by
    dsimp [N,a₀,b₀,x₀]
    push_cast
    simp only [pow_add,pow_one]
    field_simp
    ring
  have hdiff : a*x+b-(a₀*x₀+b₀) = (a-a₀)*x+a₀*(x-x₀)+(b-b₀) := by ring
  have ha' : 0 ≤ a-a₀ := by
    have : a - a₀ = (a - c) - (A : ℝ)/2^(8*p) := by dsimp [a₀]; ring
    rw [this]; exact ha₁
  have hb' : 0 ≤ b-b₀ := hb₁
  have hx' : 0 ≤ x-x₀ := hx₁
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  have ha₀ : 0 ≤ a₀ := add_nonneg hc0 (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))
  have ha₀2 : a₀ ≤ 2 := by linarith only [ha', ha.2, hc1]
  have hdiff₀ : 0 ≤ a*x+b-(a₀*x₀+b₀) := by
    rw [hdiff]
    have := mul_nonneg ha' hx.1
    have := mul_nonneg ha₀ hx'
    linarith
  have hbound : a*x+b-(a₀*x₀+b₀) ≤ 4*dyadicRadius (R+1) := by
    have h₃ := mul_le_mul_of_nonneg_left hx.2.le ha'
    have h₄ := mul_le_mul_of_nonneg_right ha₀2 hx'
    have hda : a - a₀ < dyadicRadius (R+1) := by
      have : a - a₀ = (a - c) - (A : ℝ)/2^(8*p) := by dsimp [a₀]; ring
      rw [this]; exact ha₂
    change b-b₀ < _ at hb₂
    change x-x₀ < _ at hx₂
    rw [hdiff]
    linarith only [h₃,h₄,hda,hb₂,hx₂,dyadicRadius_antitone hRH]
  apply hC (8*p+S) R N (a*x+b) (by omega) (by omega) hN
  rw [hgrid,abs_of_nonneg hdiff₀]
  apply hbound.trans
  rw [dyadicRadius,pow_succ,inv_pow]
  have hpos : 0 < (2 : ℝ)^R := by positivity
  field_simp
  norm_num

/-- Stull (2022), Proposition 18 and Lemma 19: on a pair whose line parameters
vanish on a common gap `[8p, 9p)`, any abscissa with a zero run on `[S, H)` has
a pair complexity at precision `H+1` strictly below `H` by a margin, once
`S` is a small multiple of `H` and `H` is comparable to `p`. The onset is
uniform in `p`, in the abscissa and in its tail. -/
theorem stull2102_gapped_cheap_pair (a b : ℝ) (c : ℕ) (hc : c ≤ 1)
    (ha : 0 ≤ a - c ∧ a - c < 1) (hb : 0 ≤ b ∧ b < 1) :
    ∃ N : ℕ, ∀ (p H S : ℕ), N ≤ H → 1024*S ≤ H → 89*p ≤ 10*H → H ≤ 100*p →
      (∀ n, 8*p ≤ n → n < 9*p → signedBinaryBit (a - c) n = false) →
      (∀ n, 8*p ≤ n → n < 9*p → signedBinaryBit b n = false) →
      ∀ x : ℝ, (0 ≤ x ∧ x < 1) → (∀ n, S ≤ n → n < H → signedBinaryBit x n = false) →
      (precisionComplexityNat (euclideanPresentation 2) ∅ (linePoint a b x)
        (dyadicRadius (H+1)) : ℝ) + 20 ≤ H := by
  obtain ⟨C,hC,hdy⟩ := davies_dyadic_precision_upper_two ∅
  obtain ⟨D,hD,hscalar⟩ := scalarRefinement
  obtain ⟨E,hE,hjoin⟩ := euclideanProduct_precision_subadditive 1 1 (by decide) (by decide) ∅
  obtain ⟨F,hF,hfine⟩ := precisionComplexityNat_refine_const ∅ 2 1
  obtain ⟨G,hG,hzero⟩ := stullZeroRun_precision_upper ∅
  obtain ⟨N₀,hN₀⟩ := eventually_logarithmic_precision_bound (C+D+E+F+G+20) (1/1000) (by norm_num)
  refine ⟨max 21000 N₀,?_⟩
  intro p H S hH hS hpH hHp hag hbg x hx hxg
  have hH₁ : 21000 ≤ H := (le_max_left _ _).trans hH
  have hH₂ : N₀ ≤ H := (le_max_right _ _).trans hH
  obtain ⟨q,hq₁,hq₂,hq₃,hq₄⟩ : ∃ q, S+8*p+2 ≤ q ∧ 89*p ≤ 10*q ∧ q ≤ 9*p ∧ q ≤ H :=
    ⟨min (9*p) H, by omega, by omega, by omega, by omega⟩
  have hp : 0 < p := by omega
  have hOrd := ordinateCost a b x c hc ha hb hx H S p (q-1) (by omega) (by omega) (by omega)
    (fun n hn hn' => hag n hn (by omega)) (fun n hn hn' => hbg n hn (by omega)) hxg C hdy
  unfold eucPrecision at hOrd
  have hRH : q-1 ≤ H := by omega
  have hRef := hscalar (euclideanOne (a*x+b)) (q-1) H hRH
  have hX := hzero (signedBinaryBit x) S H (signedBinaryBit_canonical x) (by omega) hxg
  rw [binaryReal_signedBinaryBit x hx.1 hx.2] at hX
  have heq : euclideanAppend (euclideanOne x) (euclideanOne (a*x+b)) = linePoint a b x := by
    change lineParameters x (a*x+b) = _
    apply PiLp.ext; intro i; fin_cases i <;> simp
  have hJ := hjoin (euclideanOne x) (euclideanOne (a*x+b)) H
  rw [heq] at hJ
  have hT : ((8*p+S : ℕ) : ℝ) = 8*(p : ℝ)+S := by push_cast; rfl
  have hRp : (((q-1 : ℕ) : ℝ)) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hS' : 1024*(S : ℝ) ≤ H := by exact_mod_cast hS
  have hp' : (H : ℝ) ≤ 100*(p : ℝ) := by exact_mod_cast hHp
  have hq' : 89*(p : ℝ) ≤ 10*(q : ℝ) := by exact_mod_cast hq₂
  have hqH' : (q : ℝ) ≤ H := by exact_mod_cast hq₄
  have hL := stullRandomBlock_log_nonneg H
  have hlog := hN₀ H hH₂
  have hH' : (21000 : ℝ) ≤ H := by exact_mod_cast hH₁
  have hfine' := hfine (linePoint a b x) H
  linarith only [hJ,hOrd,hRef,hX,hfine',hT,hRp,hS',hp',hq',hqH',
    mul_le_mul_of_nonneg_left (gapLog_mono hRH) hC,gapLog_mono (show S ≤ H by omega),
    hlog,mul_nonneg hE hL,mul_nonneg hG hL,mul_nonneg hD hL,mul_nonneg hF hL,hL,hE,hG,hD,hF,hC,hH']

end Kolmogorov.PointToSet
