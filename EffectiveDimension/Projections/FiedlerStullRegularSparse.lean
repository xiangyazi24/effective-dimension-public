/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullRegularBlocks

/-!
# Sparse directions and regular point projections

Fiedler--Stull, Universal Sets for Projections, Section 4 and
Proposition 23. The scalar projection argument needs only the
two direction-information inequalities and cofinal cutoffs.
Their existential realization by masked binary angles is a
separate statement.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal Topology Computability

noncomputable section

/-- The exponential precision sequence of Section 4, indexed from zero.
Fiedler--Stull, equations (13)--(14). -/
def fiedlerStullSparsePrecision : ℕ → ℕ
  | 0 => 2
  | n+1 => 2^(2^fiedlerStullSparsePrecision n)

/-- The end of the erased interval, with the index starting at zero.
Fiedler--Stull, equation (13). -/
def fiedlerStullSparseEnd (n : ℕ) : ℕ :=
  (n+1)*fiedlerStullSparsePrecision n

/-- The precision sequence is strictly increasing.
Fiedler--Stull, Section 4. -/
theorem fiedlerStullSparsePrecision_strictMono :
    StrictMono fiedlerStullSparsePrecision := by
  apply strictMono_nat_of_lt_succ
  intro n
  change fiedlerStullSparsePrecision n < 2^(2^fiedlerStullSparsePrecision n)
  exact (Nat.lt_two_pow_self (n := fiedlerStullSparsePrecision n)).trans
    (Nat.lt_two_pow_self (n := 2^fiedlerStullSparsePrecision n))

/-- The erased interval ends at most quadratically far from its
initial precision. Fiedler--Stull, Proposition 23. -/
theorem fiedlerStullSparseEnd_le_square (n : ℕ) :
    fiedlerStullSparseEnd n ≤ fiedlerStullSparsePrecision n^2 := by
  have h : n+1 ≤ fiedlerStullSparsePrecision n := by
    induction n with
    | zero => norm_num [fiedlerStullSparsePrecision]
    | succ n ih =>
      have h : fiedlerStullSparsePrecision n < fiedlerStullSparsePrecision (n+1) :=
        fiedlerStullSparsePrecision_strictMono (Nat.lt_succ_self n)
      omega
  unfold fiedlerStullSparseEnd
  rw [pow_two]
  exact Nat.mul_le_mul_right _ h

/-- The two ordinary direction-complexity inequalities, with an
arbitrary retained slope and a permitted erased interval.
Fiedler--Stull, Section 4, equation (13) at slope one. -/
def FiedlerStullSparseDirectionProfile
    (A : Set ℕ) (e : PlanePoint) (s : ℝ)
    (a b : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    (∀ u : ℕ, u ≤ a n →
      s*(u : ℝ)-C*finiteFibreAllowance (a n) ≤ finiteFibrePointCost A e u) ∧
    (∀ u : ℕ, b n ≤ u → u ≤ a (n+1) →
      s*(u : ℝ)-(b n : ℝ)-C*finiteFibreAllowance u ≤ finiteFibrePointCost A e u)

/-- The ordinary direction profile in the zero-density construction.
This uses the slightly larger erased-length allowance n*r_n and
the stabilized logarithm. Fiedler--Stull, Section 4, equation (13). -/
abbrev FiedlerStullZeroDensityDirection (A : Set ℕ) (e : PlanePoint) : Prop :=
  FiedlerStullSparseDirectionProfile A e 1
    fiedlerStullSparsePrecision fiedlerStullSparseEnd

/-- Locate a cofinal precision interval. Fiedler--Stull, Section 4. -/
theorem fiedlerStullSparseIndex (a : ℕ → ℕ) (ha : StrictMono a)
    (N r : ℕ) (hr : a N ≤ r) :
    ∃ n : ℕ, N ≤ n ∧ a n ≤ r ∧ r < a (n+1) := by
  have ht : Tendsto a atTop atTop := ha.tendsto_atTop
  obtain ⟨j,hj⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop r))
  have hex : ∃ n : ℕ, r < a (n+1) := ⟨j,hj (j+1) (Nat.le_succ j)⟩
  let n := Nat.find hex
  have hn : r < a (n+1) := Nat.find_spec hex
  have hN : N ≤ n := by
    by_contra! h
    have hh := ha.monotone (show n+1 ≤ N by omega)
    exact (not_lt_of_ge (hh.trans hr)) hn
  have hleft : a n ≤ r := by
    cases he : n with
    | zero =>
      have hN0 : N = 0 := by omega
      simpa only [he,hN0] using hr
    | succ k =>
      have hk : k < Nat.find hex := by change k < n; omega
      have hnot := Nat.find_min hex hk
      simpa only [he] using (le_of_not_gt hnot)
  exact ⟨n,hN,hleft,hn⟩

private theorem sparseScale_allowance_pow {r t : ℕ} (h : r ≤ t^4) :
    finiteFibreAllowance r ≤ 4*finiteFibreAllowance t := by
  have hR : (r : ℝ) ≤ (t : ℝ)^4 := by exact_mod_cast h
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have harg : (r : ℝ)+2 ≤ ((t : ℝ)+2)^4 := by
    nlinarith only [hR,ht0,sq_nonneg (t : ℝ),
      mul_nonneg (sq_nonneg (t : ℝ)) ht0]
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < (r : ℝ)+2) harg
  rw [Real.logb_pow] at hlog
  push_cast at hlog
  unfold finiteFibreAllowance finiteConditionedLog
  linarith only [hlog]

private theorem sparseScale_allowance_mono {r t : ℕ} (h : r ≤ t) :
    finiteFibreAllowance r ≤ finiteFibreAllowance t := by
  have hh := fiedlerStull_log_mono h
  unfold finiteFibreAllowance
  linarith

/-- Absorb a logarithmic error into a positive linear tolerance. Fiedler--Stull, Proposition 23. -/
theorem fiedlerStullSparseLogSmall (C δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
      C*finiteFibreAllowance r ≤ δ*(r : ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (projectionScale_log_error_eventually C C hδ)
  refine ⟨N,?_⟩
  intro r hr
  have h := hN r hr
  unfold finiteFibreAllowance finiteConditionedLog
  linarith only [h]

/-- Interpolate between the sparse direction inequalities. Fiedler--Stull, Section 5. -/
theorem fiedlerStullSparseLongDirection
    (A : Set ℕ) (e : PlanePoint) (s C : ℝ)
    (a b : ℕ → ℕ) (hs1 : s ≤ 1) (hC : 0 ≤ C)
    (hprof : ∀ n : ℕ,
      (∀ u : ℕ, u ≤ a n →
        s*(u : ℝ)-C*finiteFibreAllowance (a n) ≤ finiteFibrePointCost A e u) ∧
      (∀ u : ℕ, b n ≤ u → u ≤ a (n+1) →
        s*(u : ℝ)-(b n : ℝ)-C*finiteFibreAllowance u ≤ finiteFibrePointCost A e u))
    (n r : ℕ) (har : a n ≤ r) (hr : r < a (n+1)) :
    ∀ u : ℕ, u ≤ r →
      s*(u : ℝ)-(b n : ℝ)-C*finiteFibreAllowance r ≤ finiteFibrePointCost A e u := by
  intro u hur
  have hlogA := mul_le_mul_of_nonneg_left (sparseScale_allowance_mono har) hC
  by_cases hu : u ≤ a n
  · have h := (hprof n).1 u hu
    linarith only [h,hlogA,Nat.cast_nonneg (α := ℝ) (b n)]
  · by_cases hb : b n ≤ u
    · have h := (hprof n).2 u hb (hur.trans hr.le)
      have hh := mul_le_mul_of_nonneg_left (sparseScale_allowance_mono hur) hC
      linarith only [h,hh]
    · have hau : a n ≤ u := by omega
      have h := (hprof n).1 (a n) le_rfl
      have hmono : finiteFibrePointCost A e (a n) ≤ finiteFibrePointCost A e u := by
        exact_mod_cast euclideanPrecisionComplexityNat_scale_monotone 2 A e (a n) u hau
      have hwidth : (u : ℝ)-(a n : ℝ) ≤ (b n : ℝ) := by
        have h' : (u : ℝ) ≤ (b n : ℝ) := by
          exact_mod_cast (show u ≤ b n by omega)
        linarith only [h',Nat.cast_nonneg (α := ℝ) (a n)]
      have hpos : 0 ≤ (u : ℝ)-(a n : ℝ) := sub_nonneg.mpr (by exact_mod_cast hau)
      have hslope := mul_le_mul_of_nonneg_right hs1 hpos
      nlinarith only [h,hmono,hlogA,hwidth,hslope]

/-- The pointwise projection conclusion for the sparse profile.
At slope one this is Proposition 23 of Fiedler--Stull. More generally
the target rate is the smaller of the source and retained slopes.
No existence hypothesis on masked directions is used. -/
theorem fiedlerStull_regularSparseProjection
    (A O : Set ℕ) (hAO : charOracle A ≤ᵀ charOracle O)
    (x e : PlanePoint) (he : ‖e‖ = 1)
    (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (α D R s : ℝ) (hReg : IsADRegularPoint A x α D)
    (hα : 0 < α) (hR : 0 ≤ R) (hs : 0 < s) (hs1 : s ≤ 1)
    (hRet : ∀ r : ℕ, finiteFibrePointCost A x r-R*finiteFibreAllowance r ≤
      finiteFibrePointCost O x r)
    (a b : ℕ → ℕ) (ha : StrictMono a)
    (hb : ∀ n, b n ≤ a n^2)
    (hDir : FiedlerStullSparseDirectionProfile A e s a b) :
    ENNReal.ofReal (min α s) ≤
      (staticPointDimensions realPresentation O (projectionScalar e x)).1 := by
  obtain ⟨C,hC,hprof⟩ := hDir
  let μ := min α s
  have hμ : 0 < μ := lt_min hα hs
  have hμs : μ ≤ s := min_le_right _ _
  have hμα : μ ≤ α := min_le_left _ _
  obtain ⟨H,hH,hShort⟩ := fiedlerStull_regularShortScale
    A O hAO x e he heO α D R μ C hReg hR hμ hμα hC hRet
  by_contra! hdim
  obtain ⟨β,hβ0,hβ,hβμ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hdim
  have hβμ' : β < μ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hβ0).mp hβμ
  obtain ⟨η,hβη,hημ⟩ := exists_between hβμ'
  have hη : 0 ≤ η := hβ0.trans hβη.le
  have hηs : η < s := hημ.trans_le hμs
  have hηα : η < α := hημ.trans_le hμα
  have hηdim : ENNReal.ofReal η <
      (staticPointDimensions (euclideanPresentation 2) A x).1 := by
    rw [(adRegularPoint_dimensions_euclidean A x α D hReg).1]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hη).2 hηα
  obtain ⟨P,hP,Np,hLong⟩ := fiedlerStull_finiteScaleProjection
    A O hAO e x he heO η s hη hηs hs1 hηdim
  let Q : ℝ := 1+2/(s-η)
  have hQ : 0 < Q := by
    dsimp only [Q]
    have h := div_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hηs)
    linarith
  let γ := (η-β)/4
  have hγ : 0 < γ := div_pos (sub_pos.mpr hβη) (by norm_num)
  let δ := γ/(2*Q)
  have hδ : 0 < δ := div_pos hγ (by positivity)
  have hcharge : Q*(δ+δ)=γ := by
    dsimp only [δ]
    calc
      Q*(γ/(2*Q)+γ/(2*Q)) = (2*Q)*(γ/(2*Q)) := by ring
      _ = γ := by
        have := hQ.ne'
        field_simp
  obtain ⟨Ns,hNs⟩ := fiedlerStullSparseLogSmall (16*H) γ hγ
  obtain ⟨Nd,hNd⟩ := fiedlerStullSparseLogSmall C (δ/2) (by positivity)
  obtain ⟨Nr,hNr⟩ := fiedlerStullSparseLogSmall R δ hδ
  obtain ⟨Ne,hNe⟩ := fiedlerStullSparseLogSmall P γ hγ
  obtain ⟨Nt,hNt⟩ := exists_nat_gt (2/δ)
  let T := max 1 (max Nt (max Np (max Ns (max Nd (max Nr Ne)))))
  have hT : ∀ q : ℕ, T ≤ q →
      1 ≤ q ∧ Nt ≤ q ∧ Np ≤ q ∧ Ns ≤ q ∧ Nd ≤ q ∧ Nr ≤ q ∧ Ne ≤ q := by
    intro q hq
    dsimp only [T] at hq
    simpa only [max_le_iff] using hq
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (ha.tendsto_atTop.eventually (eventually_ge_atTop T))
  have hEvent : ∀ᶠ r : ℕ in atTop,
      (β+γ)*(r : ℝ) ≤
      (precisionComplexityNat realPresentation O
        (projectionScalar e x) (dyadicRadius r) : ℝ) := by
    filter_upwards [eventually_ge_atTop (a N)] with r hr
    obtain ⟨n,hnN,hnr,hrn⟩ := fiedlerStullSparseIndex a ha N r hr
    let t := a n
    have htT : T ≤ t := hN n hnN
    have hrT : T ≤ r := htT.trans hnr
    obtain ⟨ht,htNt,_htNp,htNs,_htNd,_htNr,_htNe⟩ := hT t htT
    obtain ⟨_hr1,_hrNt,hrNp,_hrNs,hrNd,hrNr,hrNe⟩ := hT r hrT
    have htR : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have htrR : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast hnr
    have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    by_cases hshort : r ≤ t^4
    · have hdir : ∀ u : ℕ, u ≤ t →
          μ*(u : ℝ)-C*finiteFibreAllowance t ≤ finiteFibrePointCost A e u := by
        intro u hu
        have hh := (hprof n).1 u hu
        exact (sub_le_sub_right (mul_le_mul_of_nonneg_right hμs (Nat.cast_nonneg u)) _).trans hh
      have h := hShort r t ht hnr hdir
      have hlog := sparseScale_allowance_pow hshort
      have hf : 1 ≤ (r : ℝ)/(t : ℝ) := (one_le_div htR).2 htrR
      have hFactor : (r : ℝ)/(t : ℝ)+3 ≤ 4*((r : ℝ)/(t : ℝ)) := by linarith
      have hU : 0 ≤ finiteFibreAllowance r :=
        (by norm_num : (0 : ℝ) ≤ 1).trans
          ((by
            unfold finiteFibreAllowance
            have := finiteConditionedLog_one_le r
            linarith) : 1 ≤ finiteFibreAllowance r)
      have hOne : 0 ≤ (r : ℝ)/(t : ℝ) := le_trans (by norm_num) hf
      have hError : H*((r : ℝ)/(t : ℝ)+3)*finiteFibreAllowance r ≤ γ*(r : ℝ) := by
        calc
          _ ≤ H*(4*((r : ℝ)/(t : ℝ)))*finiteFibreAllowance r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFactor hH) hU
          _ ≤ H*(4*((r : ℝ)/(t : ℝ)))*(4*finiteFibreAllowance t) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
          _ = (16*H*finiteFibreAllowance t)*((r : ℝ)/(t : ℝ)) := by ring
          _ ≤ (γ*(t : ℝ))*((r : ℝ)/(t : ℝ)) :=
            mul_le_mul_of_nonneg_right (hNs t htNs) hOne
          _ = γ*(r : ℝ) := by
            field_simp [htR.ne']
      have hgap : β+γ ≤ μ-γ := by dsimp only [γ]; linarith
      have hmul := mul_le_mul_of_nonneg_right hgap hr0
      linarith only [h,hError,hmul]
    · have hpow : (t : ℝ)^4 ≤ (r : ℝ) := by
        exact_mod_cast (show t^4 ≤ r by omega)
      have hNtR : (Nt : ℝ) ≤ (t : ℝ) := by exact_mod_cast htNt
      have hunit : 1 ≤ (δ/2)*(t : ℝ) := by
        have hh := (div_le_iff₀ hδ).1 (hNt.le.trans hNtR)
        linarith
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have htsq : (t : ℝ)^2 ≤ (t : ℝ)^3 := by
        nlinarith only [mul_nonneg (sq_nonneg (t : ℝ)) (sub_nonneg.mpr ht1)]
      have hbR : (b n : ℝ) ≤ (t : ℝ)^2 := by exact_mod_cast hb n
      have hbloss : (b n : ℝ) ≤ (δ/2)*(r : ℝ) := by
        calc
          _ ≤ (t : ℝ)^2 := hbR
          _ ≤ (t : ℝ)^3 := htsq
          _ ≤ (δ/2)*(t : ℝ)^4 := by
            have hh := mul_le_mul_of_nonneg_right hunit
              (show 0 ≤ (t : ℝ)^3 by positivity)
            nlinarith only [hh]
          _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
      have hDir' : ∀ u : ℕ, u ≤ r →
          s*(u : ℝ)-δ*(r : ℝ) ≤ finiteFibrePointCost A e u := by
        intro u hu
        have h := fiedlerStullSparseLongDirection A e s C a b hs1 hC hprof
          n r hnr hrn u hu
        linarith only [h,hbloss,hNd r hrNd]
      have hRet' : finiteFibrePointCost A x r-δ*(r : ℝ) ≤ finiteFibrePointCost O x r := by
        linarith only [hRet r,hNr r hrNr]
      have h := hLong δ δ r hδ.le hδ.le hrNp hDir' hRet'
      change η*(r : ℝ)-Q*((δ+δ)*(r : ℝ))-
        (P*finiteConditionedLog r+P) ≤ _ at h
      have hE : P*finiteConditionedLog r+P ≤ γ*(r : ℝ) := by
        have hh := hNe r hrNe
        unfold finiteFibreAllowance at hh
        linarith only [hh]
      have hC' : Q*((δ+δ)*(r : ℝ))=γ*(r : ℝ) := by rw [←mul_assoc,hcharge]
      rw [hC'] at h
      have hgap : β+γ ≤ η-2*γ := by dsimp only [γ]; linarith
      have hh := mul_le_mul_of_nonneg_right hgap hr0
      linarith only [h,hE,hh]
  have hLower := projectionScale_lower_dimension realPresentation O (projectionScalar e x)
    (a := β+γ) (b := β) (C := 0) (D := 0) (by linarith)
    (hEvent.mono fun r hr => by simpa using hr)
  exact hβ.not_ge hLower

/-- Proposition 23 for the paper's exponential precision sequence
and the two ordinary direction-information inequalities.
The auxiliary oracle can contain additional information provided
the same logarithmic retention inequality holds. -/
theorem fiedlerStullPropositionTwentyThree
    (A O : Set ℕ) (hAO : charOracle A ≤ᵀ charOracle O)
    (x e : PlanePoint) (he : ‖e‖ = 1)
    (heO : charOracle (pointOracle e) ≤ᵀ charOracle O)
    (α D R : ℝ) (hReg : IsADRegularPoint A x α D)
    (hα : 0 < α) (hR : 0 ≤ R)
    (hRet : ∀ r : ℕ, finiteFibrePointCost A x r-R*finiteFibreAllowance r ≤
      finiteFibrePointCost O x r)
    (hDir : FiedlerStullZeroDensityDirection A e) :
    ENNReal.ofReal (min α 1) ≤
      (staticPointDimensions realPresentation O (projectionScalar e x)).1 :=
  fiedlerStull_regularSparseProjection A O hAO x e he heO α D R 1 hReg hα hR
    zero_lt_one le_rfl hRet fiedlerStullSparsePrecision fiedlerStullSparseEnd
    fiedlerStullSparsePrecision_strictMono
    fiedlerStullSparseEnd_le_square hDir

end

end Kolmogorov.PointToSet
