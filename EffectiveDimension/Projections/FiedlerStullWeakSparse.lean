/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullWeakBlocks

/-!
# Weak regularity and direction profiles of bounded relative gaps

Fiedler--Stull, Universal Sets for Projections, Proposition 20.
For every desired projection slope strictly below the maximal one,
a positive source tolerance is chosen before the source point and
the oracles. The short regime has bounded block count; in the long
regime the missing direction information has small relative size.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology Computability

noncomputable section

/-- A qualitative version of Fiedler--Stull Proposition 20 with
quantified source tolerance. The direction has slope one outside
erased intervals whose right endpoints are bounded multiples of
their left endpoints. The source tolerance is independent of the
point, direction and oracles. The printed numerical coefficient
is not asserted. -/
theorem fiedlerStullPropositionTwenty_qualitative
    (α β : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hβμ : β < min α 1)
    (K : ℕ) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ < α ∧
      ∀ (A O : Set ℕ), charOracle A ≤ᵀ charOracle O →
        ∀ (x e : PlanePoint), ‖e‖ = 1 →
        charOracle (pointOracle e) ≤ᵀ charOracle O →
        ∀ (a b : ℕ → ℕ), StrictMono a → 1 ≤ a 0 →
          (∀ n, b n ≤ K*a n) →
          FiedlerStullSparseDirectionProfile A e 1 a b →
          (∃ N : ℕ, ∀ r : ℕ, N ≤ r →
            ((α-ℓ)*(r : ℝ) ≤ finiteFibrePointCost A x r ∧
              finiteFibrePointCost A x r ≤ (α+ℓ)*(r : ℝ)) ∧
              finiteFibrePointCost A x r-ℓ*(r : ℝ) ≤ finiteFibrePointCost O x r) →
          ENNReal.ofReal β ≤
            (staticPointDimensions realPresentation O (projectionScalar e x)).1 := by
  let s := min α 1
  have hs : 0 < s := lt_min hα zero_lt_one
  have hsα : s ≤ α := min_le_left _ _
  have hs1 : s ≤ 1 := min_le_right _ _
  obtain ⟨η,hβη,hηs⟩ := exists_between hβμ
  have hη : 0 ≤ η := hβ.trans hβη.le
  have hη1 : η < 1 := hηs.trans_le hs1
  have hηα : η < α := hηs.trans_le hsα
  let Q := 1+2/(1-η)
  have hQ : 0 < Q := by
    dsimp only [Q]
    have h := div_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hη1)
    linarith
  let γ := (η-β)/4
  have hγ : 0 < γ := div_pos (sub_pos.mpr hβη) (by norm_num)
  let δ := γ/(2*Q)
  have hδ : 0 < δ := div_pos hγ (by positivity)
  obtain ⟨M,hM⟩ := exists_nat_gt (2*(K : ℝ)/δ)
  have hMp : 0 < M := by
    have h : 0 ≤ 2*(K : ℝ)/δ := by positivity
    exact_mod_cast h.trans_lt hM
  have hK : (K : ℝ) ≤ (δ/2)*(M : ℝ) := by
    have h := (div_lt_iff₀ hδ).1 hM
    nlinarith only [h]
  let W := fiedlerStullShortLoss s M
  have hW : 0 ≤ W := by dsimp only [W,fiedlerStullShortLoss]; positivity
  let ℓ := min (δ/2) (min ((α-η)/2) (γ/(W+1)))
  have hℓ : 0 < ℓ := lt_min (by positivity)
    (lt_min (div_pos (sub_pos.mpr hηα) (by norm_num)) (div_pos hγ (by positivity)))
  have hℓη : ℓ ≤ (α-η)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hℓα : ℓ < α := by linarith only [hℓη,hηα,hη]
  have hℓδ : ℓ ≤ δ := (min_le_left _ _ : ℓ ≤ δ/2).trans (by linarith)
  have hℓW : W*ℓ ≤ γ := by
    have h := (le_div_iff₀ (show 0 < W+1 by positivity)).1
      ((min_le_right _ _).trans (min_le_right _ _) : ℓ ≤ γ/(W+1))
    nlinarith only [h,hℓ]
  refine ⟨ℓ,hℓ,hℓα,?_⟩
  intro A O hAO x e he heO a b ha ha0 hb hDir hSource
  obtain ⟨C,hC,hprof⟩ := hDir
  obtain ⟨N₀,hN₀⟩ := hSource
  let a₀ := max 1 N₀
  have ha₀ : 1 ≤ a₀ := le_max_left _ _
  have hStrip : ∀ k : ℕ, a₀ ≤ k →
      (α-ℓ)*(k : ℝ) ≤ finiteFibrePointCost A x k ∧
        finiteFibrePointCost A x k ≤ (α+ℓ)*(k : ℝ) :=
    fun k hk => (hN₀ k ((le_max_right _ _).trans hk)).1
  have hRet : ∀ k : ℕ, a₀ ≤ k →
      finiteFibrePointCost A x k-ℓ*(k : ℝ) ≤ finiteFibrePointCost O x k :=
    fun k hk => (hN₀ k ((le_max_right _ _).trans hk)).2
  obtain ⟨Ns,hShort⟩ := fiedlerStull_weakShortScale A O hAO x e he heO
    α s ℓ C γ hs hsα hℓ.le hC hγ M a₀ hMp ha₀ hStrip hRet
  have hηdim : ENNReal.ofReal η <
      (staticPointDimensions (euclideanPresentation 2) A x).1 := by
    obtain ⟨ν,hην,hνα⟩ := exists_between
      (show η < α-ℓ by linarith only [hℓη,hηα])
    have h := projectionScale_lower_dimension (euclideanPresentation 2) A x
      (a := α-ℓ) (b := ν) (C := 0) (D := 0) hνα
      ((eventually_ge_atTop a₀).mono fun r hr => by
        simpa using (hStrip r hr).1)
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hη).2 hην).trans_le h
  obtain ⟨P,hP,Np,hLong⟩ := fiedlerStull_finiteScaleProjection A O hAO e x he heO
    η 1 hη hη1 le_rfl hηdim
  obtain ⟨Nd,hNd⟩ := fiedlerStullSparseLogSmall C (δ/2) (by positivity)
  obtain ⟨Ne,hNe⟩ := fiedlerStullSparseLogSmall P γ hγ
  let T := max a₀ (max Ns (max Np (max Nd Ne)))
  have hT : ∀ q : ℕ, T ≤ q → a₀ ≤ q ∧ Ns ≤ q ∧ Np ≤ q ∧ Nd ≤ q ∧ Ne ≤ q := by
    intro q hq
    dsimp only [T] at hq
    simpa only [max_le_iff] using hq
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (ha.tendsto_atTop.eventually (eventually_ge_atTop T))
  have hcharge : Q*(δ+δ)=γ := by
    dsimp only [δ]
    have := hQ.ne'
    field_simp
    ring
  have hEvent : ∀ᶠ r : ℕ in atTop,
      (β+γ)*(r : ℝ) ≤
        (precisionComplexityNat realPresentation O
          (projectionScalar e x) (dyadicRadius r) : ℝ) := by
    filter_upwards [eventually_ge_atTop (a N)] with r hr
    obtain ⟨n,hn,hnr,hrn⟩ := fiedlerStullSparseIndex a ha N r hr
    let t := a n
    have htT : T ≤ t := hN n hn
    have hrT := htT.trans hnr
    obtain ⟨hra,hrs,hrp,hrd,hre⟩ := hT r hrT
    have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    by_cases hshort : r ≤ M*t
    · have hdir : ∀ u : ℕ, u ≤ t →
          s*(u : ℝ)-C*finiteFibreAllowance t ≤ finiteFibrePointCost A e u := by
        intro u hu
        have h := (hprof n).1 u hu
        have hh := mul_le_mul_of_nonneg_right hs1 (Nat.cast_nonneg (α := ℝ) u)
        linarith only [h,hh]
      have h := hShort r t hrs hnr hshort hdir
      change (s-W*ℓ-γ)*(r : ℝ) ≤ _ at h
      have hgap : β+γ ≤ s-W*ℓ-γ := by
        have hηs' : η < s := hηs
        have hγd : γ = (η-β)/4 := rfl
        linarith only [hℓW,hηs',hβη,hγd]
      exact (mul_le_mul_of_nonneg_right hgap hr0).trans h
    · have hrM : (M : ℝ)*(t : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast (show M*t ≤ r by omega)
      have hbR : (b n : ℝ) ≤ (K : ℝ)*(t : ℝ) := by exact_mod_cast hb n
      have hbloss : (b n : ℝ) ≤ (δ/2)*(r : ℝ) := by
        calc
          _ ≤ (K : ℝ)*(t : ℝ) := hbR
          _ ≤ ((δ/2)*(M : ℝ))*(t : ℝ) :=
            mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg t)
          _ = (δ/2)*((M : ℝ)*(t : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hrM (by positivity)
      have hdir : ∀ u : ℕ, u ≤ r →
          (1 : ℝ)*(u : ℝ)-δ*(r : ℝ) ≤ finiteFibrePointCost A e u := by
        intro u hu
        have h := fiedlerStullSparseLongDirection A e 1 C a b
          le_rfl hC hprof n r hnr hrn u hu
        linarith only [h,hbloss,hNd r hrd]
      have hRet' : finiteFibrePointCost A x r-δ*(r : ℝ) ≤ finiteFibrePointCost O x r := by
        have h := mul_le_mul_of_nonneg_right hℓδ hr0
        linarith only [h,hRet r hra]
      have h := hLong δ δ r hδ.le hδ.le hrp hdir hRet'
      change η*(r : ℝ)-Q*((δ+δ)*(r : ℝ))-(P*finiteConditionedLog r+P) ≤ _ at h
      have hE : P*finiteConditionedLog r+P ≤ γ*(r : ℝ) := by
        have hh := hNe r hre
        unfold finiteFibreAllowance at hh
        linarith only [hh]
      rw [← mul_assoc,hcharge] at h
      have hgap : β+γ ≤ η-2*γ := by dsimp only [γ]; linarith
      have hh := mul_le_mul_of_nonneg_right hgap hr0
      linarith only [h,hE,hh]
  exact projectionScale_lower_dimension realPresentation O (projectionScalar e x)
    (a := β+γ) (b := β) (C := 0) (D := 0) (by linarith)
    (hEvent.mono fun r hr => by simpa using hr)

end

end Kolmogorov.PointToSet
