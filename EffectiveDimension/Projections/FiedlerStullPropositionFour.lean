/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullWeakFamilies
import EffectiveDimension.Projections.FiedlerStullWeakExistence
import EffectiveDimension.Projections.PackingUniformCore

/-!
# Fiedler–Stull, Proposition 4

Fiedler and Stull, *Universal Sets for Projections* (arXiv:2411.16001v2), Proposition 4: for
`0 < s < 1` there are direction sets of packing dimension `s` and lower box dimension `0`
(respectively `ε`) that are universal for AD-regular (respectively weakly regular) planar sets
of Hausdorff dimension at most `s`.

The paper proves this only by a remark at the end of §5.2 ("Lemmas 11 and 12 only require that
the directions have complexity at least `sr`"). Here the slope-one arguments are redone at a
general retained slope `σ`:

* `fiedlerStullPropositionTwenty_slope`: Proposition 20 with direction slope `σ`.
* `fiedlerStull_restrictedWeakUniversal`: Theorem 21 for sources with `dimH E ≤ σ`.
* the direction sets thin the digits of the Theorem 21 / 24 masks to a Beatty set of density
  `s`, which gives slope `s` against every oracle and packing dimension `s`.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped ENNReal NNReal Topology Computability

noncomputable section

/-- Fiedler–Stull, Proposition 20 at retained direction slope `σ ≤ 1`. -/
theorem fiedlerStullPropositionTwenty_slope (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hβμ : β < min α σ)
    (K : ℕ) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ < α ∧
      ∀ (A O : Set ℕ), charOracle A ≤ᵀ charOracle O →
        ∀ (x e : PlanePoint), ‖e‖ = 1 →
        charOracle (pointOracle e) ≤ᵀ charOracle O →
        ∀ (a b : ℕ → ℕ), StrictMono a → 1 ≤ a 0 →
          (∀ n, b n ≤ K*a n) →
          FiedlerStullSparseDirectionProfile A e σ a b →
          (∃ N : ℕ, ∀ r : ℕ, N ≤ r →
            ((α-ℓ)*(r : ℝ) ≤ finiteFibrePointCost A x r ∧
              finiteFibrePointCost A x r ≤ (α+ℓ)*(r : ℝ)) ∧
              finiteFibrePointCost A x r-ℓ*(r : ℝ) ≤ finiteFibrePointCost O x r) →
          ENNReal.ofReal β ≤
            (staticPointDimensions realPresentation O (projectionScalar e x)).1 := by
  let s := min α σ
  have hs : 0 < s := lt_min hα hσ
  have hsα : s ≤ α := min_le_left _ _
  have hs1 : s ≤ σ := min_le_right _ _
  obtain ⟨η,hβη,hηs⟩ := exists_between hβμ
  have hη : 0 ≤ η := hβ.trans hβη.le
  have hη1 : η < σ := hηs.trans_le hs1
  have hηα : η < α := hηs.trans_le hsα
  let Q := 1+2/(σ-η)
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
    η σ hη hη1 hσ1 hηdim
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
          σ*(u : ℝ)-δ*(r : ℝ) ≤ finiteFibrePointCost A e u := by
        intro u hu
        have h := fiedlerStullSparseLongDirection A e σ C a b
          hσ1 hC hprof n r hnr hrn u hu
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

/-- Fiedler–Stull, Theorem 21 at retained direction slope `σ`: a family realizing the sparse
profile of slope `σ` with bounded relative gaps has a direction of full projection dimension
for every weakly regular planar set with `dimH E ≤ σ`. -/
theorem fiedlerStull_restrictedWeakUniversal
    (D : Set PlanePoint) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (a b : ℕ → ℕ) (K : ℕ)
    (ha : StrictMono a) (ha0 : 1 ≤ a 0)
    (hb : ∀ n, b n ≤ K*a n)
    (hFamily : FiedlerStullProfileFamily D σ a b)
    (E : Set PlanePoint) (hE : dimH E = metricPackingDimension E)
    (hcap : dimH E ≤ ENNReal.ofReal σ) :
    ∃ e ∈ D, ‖e‖ = 1 ∧ dimH (projectionImage e E) = dimH E := by
  have hdim : dimH E ≤ (2 : ℝ≥0∞) := by
    have h := dimH_mono (Set.subset_univ E)
    rw [Real.dimH_univ_eq_finrank,finrank_euclideanSpace_fin] at h
    exact_mod_cast h
  have hfin : dimH E ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hdim
  let α := (dimH E).toReal
  have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
  have hαE : ENNReal.ofReal α = dimH E := ENNReal.ofReal_toReal hfin
  by_cases hz : dimH E = 0
  · obtain ⟨e,he,heunit,_⟩ := hFamily ∅
    refine ⟨e,he,heunit,?_⟩
    rw [hz]
    exact le_antisymm ((projection_dimH_le e E heunit).trans_eq hz) zero_le
  have hα : 0 < α := by
    apply lt_of_le_of_ne hα0
    intro h
    rw [← h,ENNReal.ofReal_zero] at hαE
    exact hz hαE.symm
  have hne : E.Nonempty := by
    by_contra! h
    exact hz (by simp [h])
  obtain ⟨A₁,hA₁⟩ := hausdorffAchievingOracle (euclideanPresentation 2) E
  obtain ⟨A₂,hA₂⟩ := packingAchievingOracle (euclideanPresentation 2) E
  let A := oracleJoin A₁ A₂
  have hOpt : OptimalHausdorffOracle (euclideanPresentation 2) E A :=
    optimalHausdorffOracle_join_of_dimH_eq_packing (euclideanPresentation 2)
      E hne hfin hE A₁ A₂ hA₁ hA₂
  have hPacking : (⨆ x ∈ E, (staticPointDimensions (euclideanPresentation 2) A x).2) ≤
      metricPackingDimension E :=
    packingAchievingOracle_stable (euclideanPresentation 2) E A₂ A hA₂ (oracle_joins_right A₁ A₂)
  obtain ⟨e,he,heunit,hprof⟩ := hFamily A
  have hασ : α ≤ σ := by
    rw [← hαE] at hcap
    exact (ENNReal.ofReal_le_ofReal_iff hσ.le).mp hcap
  refine ⟨e,he,heunit,le_antisymm (projection_dimH_le e E heunit) ?_⟩
  · rw [← hαE]
    by_contra! hproj
    obtain ⟨β,hβ0,hβ,hβμ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hproj
    have hβμ' : β < min α σ := by
      rw [min_eq_left hασ]; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hβ0).mp hβμ
    obtain ⟨ℓ,hℓ,hℓα,hPoint⟩ := fiedlerStullPropositionTwenty_slope σ hσ hσ1 α β
      hα hβ0 hβμ' K
    obtain ⟨B,hB⟩ := hausdorffAchievingOracle realPresentation (projectionImage e E)
    let J := oracleJoin B (pointOracle e)
    let O := oracleJoin A J
    have hAO : charOracle A ≤ᵀ charOracle O := oracle_joins A J
    have hBO : charOracle B ≤ᵀ charOracle O :=
      (oracle_joins B (pointOracle e)).trans (oracle_joins_right A J)
    have heO : charOracle (pointOracle e) ≤ᵀ charOracle O :=
      (oracle_joins_right B (pointOracle e)).trans (oracle_joins_right A J)
    obtain ⟨x,hx,hxDim,hRet⟩ := hOpt.2 J (ℓ/4) (by positivity)
    have hxLower : ENNReal.ofReal (α-ℓ/2) <
        (staticPointDimensions (euclideanPresentation 2) O x).1 := by
      by_contra! h
      have hh := add_le_add h (le_refl (ENNReal.ofReal (ℓ/4)))
      have h' := hxDim.trans hh
      rw [← hαE,← ENNReal.ofReal_add (show 0 ≤ α-ℓ/2 by linarith)
        (show 0 ≤ ℓ/4 by positivity)] at h'
      exact not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (by linarith : 0 ≤ α-ℓ/2+ℓ/4)).2
        (by linarith : α-ℓ/2+ℓ/4 < α)) h'
    obtain ⟨N,hN⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2)
      O x hxLower
    have hxUpper : (staticPointDimensions (euclideanPresentation 2) A x).2 <
        ENNReal.ofReal (α+ℓ) := by
      have h := (le_iSup₂ (f := fun z _ => (staticPointDimensions
        (euclideanPresentation 2) A z).2) x hx).trans hPacking
      rw [← hE,← hαE] at h
      exact h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hα0).2 (by linarith))
    obtain ⟨c,hc⟩ := oracle_monotonicity A O hAO
    obtain ⟨M,hM⟩ := fiedlerStullSparseLogSmall (c : ℝ) (ℓ/2) (by positivity)
    have hSource : ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
        ((α-ℓ)*(r : ℝ) ≤ finiteFibrePointCost A x r ∧
          finiteFibrePointCost A x r ≤ (α+ℓ)*(r : ℝ)) ∧
          finiteFibrePointCost A x r-ℓ*(r : ℝ) ≤ finiteFibrePointCost O x r := by
      apply eventually_atTop.mp
      filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M,
        precisionDyadic_eventually_le_of_upperDimension_lt (euclideanPresentation 2) A x hxUpper,
        hRet] with r hrN hrM hu hret
      have hs : finiteFibrePointCost O x r ≤ finiteFibrePointCost A x r+(c : ℝ) := by
        exact_mod_cast (precisionComplexityNat_le_of_oracleNatComplexity_le
          (euclideanPresentation 2) A O c (fun i => hc (natBits i))
          x (dyadicRadius r) (dyadicRadius_pos r))
      have hU : 1 ≤ finiteFibreAllowance r := by
        unfold finiteFibreAllowance
        have h := finiteConditionedLog_one_le r
        linarith only [h]
      have hc1 : (c : ℝ)*1 ≤ (c : ℝ)*finiteFibreAllowance r :=
        mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg (α := ℝ) c)
      have hc' : (c : ℝ) ≤ (ℓ/2)*(r : ℝ) := by
        have hh := hM r hrM
        linarith only [hc1,hh]
      have hRet' : finiteFibrePointCost A x r ≤ finiteFibrePointCost O x r+(ℓ/4)*(r : ℝ) :=
        hret
      refine ⟨⟨?_,hu⟩,?_⟩
      · linarith only [hN r hrN,hs,hc']
      · linarith only [hRet',mul_nonneg hℓ.le (Nat.cast_nonneg (α := ℝ) r)]
    have hPoint' := hPoint A O hAO x e heunit heO a b ha ha0 hb hprof hSource
    have hB' := hausdorffAchievingOracle_stable realPresentation (projectionImage e E)
      B O hB hBO
    have hxProj : projectionScalar e x ∈ projectionImage e E := ⟨x,hx,rfl⟩
    exact hβ.not_ge (hPoint'.trans ((le_iSup₂
      (f := fun z _ => (staticPointDimensions realPresentation O z).1)
        (projectionScalar e x) hxProj).trans hB'))


/-! ### Direction sets of retained density `s` -/

section Directions

open Classical

/-- Beatty digit positions of density `s`: the positions where `⌊s i⌋` increases. -/
def fiedlerStullBeatty (s : ℝ) : Set ℕ := {i | ⌊s * (i : ℝ)⌋ < ⌊s * ((i : ℝ) + 1)⌋}

/-- The erased mask `M` thinned to retained density `s`: every non-Beatty digit is erased too. -/
def fiedlerStullThinMask (s : ℝ) (M : Set ℕ) : Set ℕ := M ∪ (fiedlerStullBeatty s)ᶜ

/-- Directions whose fractional parameter digits are supported on the Beatty set of density `s`
outside the erased mask `M`. -/
def fiedlerStullThinDirections (s : ℝ) (M : Set ℕ) : Set PlanePoint :=
  stullProjectionAngle '' binaryImage (fiedlerStullThinMask s M)ᶜ

theorem fiedlerStullBeatty_count (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (u : ℕ) :
    ((((Finset.range u).filter (fun i => i ∈ fiedlerStullBeatty s)).card : ℕ) : ℤ) =
      ⌊s * (u : ℝ)⌋ := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hnot : u ∉ (Finset.range u).filter (fun i => i ∈ fiedlerStullBeatty s) := by simp
    have hup : ⌊s * ((u : ℝ) + 1)⌋ ≤ ⌊s * (u : ℝ)⌋ + 1 := by
      rw [← Int.floor_add_one]
      exact Int.floor_mono (by nlinarith)
    have hlo : ⌊s * (u : ℝ)⌋ ≤ ⌊s * ((u : ℝ) + 1)⌋ := Int.floor_mono (by nlinarith)
    push_cast
    split_ifs with h
    · rw [Finset.card_insert_of_notMem hnot]
      have h' : ⌊s * (u : ℝ)⌋ < ⌊s * ((u : ℝ) + 1)⌋ := h
      push_cast
      omega
    · have h' : ¬ ⌊s * (u : ℝ)⌋ < ⌊s * ((u : ℝ) + 1)⌋ := h
      omega

/-- Thinning erases at most `(1 - s) u + 1` further digits below `u`. -/
theorem fiedlerStullThinMask_erased_le (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (M : Set ℕ)
    (u : ℕ) :
    (fiedlerStullErasedCount (fiedlerStullThinMask s M) u : ℝ) ≤
      (fiedlerStullErasedCount M u : ℝ) + (1 - s) * (u : ℝ) + 1 := by
  set B := (Finset.range u).filter (fun i => i ∈ fiedlerStullBeatty s)
  set Bc := (Finset.range u).filter (fun i => ¬ i ∈ fiedlerStullBeatty s)
  have hsub : (Finset.range u).filter (fun i => i ∈ fiedlerStullThinMask s M) ⊆
      (Finset.range u).filter (fun i => i ∈ M) ∪ Bc := by
    intro i hi
    obtain ⟨hir, him⟩ := Finset.mem_filter.mp hi
    rcases him with him | him
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hir, him⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hir, him⟩)
  have hcard : fiedlerStullErasedCount (fiedlerStullThinMask s M) u ≤
      fiedlerStullErasedCount M u + Bc.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hsplit : B.card + Bc.card = u := by
    simpa only [Finset.card_range] using
      Finset.card_filter_add_card_filter_not (s := Finset.range u)
        (fun i => i ∈ fiedlerStullBeatty s)
  have hB : (B.card : ℝ) = (⌊s * (u : ℝ)⌋ : ℝ) := by
    have h := fiedlerStullBeatty_count s hs0 hs1 u
    exact_mod_cast h
  have hfl : s * (u : ℝ) - 1 < (⌊s * (u : ℝ)⌋ : ℝ) := Int.sub_one_lt_floor _
  have hcardR : (fiedlerStullErasedCount (fiedlerStullThinMask s M) u : ℝ) ≤
      (fiedlerStullErasedCount M u : ℝ) + (Bc.card : ℝ) := by exact_mod_cast hcard
  have hsplitR : (B.card : ℝ) + (Bc.card : ℝ) = (u : ℝ) := by exact_mod_cast hsplit
  nlinarith only [hcardR, hsplitR, hB, hfl]

/-- At most `s m` digits below `m` survive the thinning. -/
theorem fiedlerStullThinMask_retained_le (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (M : Set ℕ)
    (m : ℕ) :
    ((((Finset.range m).filter (fun i => i ∈ (fiedlerStullThinMask s M)ᶜ)).card : ℕ) : ℝ) ≤
      s * (m : ℝ) := by
  have hsub : (Finset.range m).filter (fun i => i ∈ (fiedlerStullThinMask s M)ᶜ) ⊆
      (Finset.range m).filter (fun i => i ∈ fiedlerStullBeatty s) := by
    intro i hi
    obtain ⟨hir, him⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hir, ?_⟩
    by_contra h
    exact him (Or.inr h)
  have h1 : ((((Finset.range m).filter (fun i => i ∈ (fiedlerStullThinMask s M)ᶜ)).card : ℕ) : ℝ)
      ≤ (((Finset.range m).filter (fun i => i ∈ fiedlerStullBeatty s)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h2 : (((Finset.range m).filter (fun i => i ∈ fiedlerStullBeatty s)).card : ℝ) =
      (⌊s * (m : ℝ)⌋ : ℝ) := by
    have h := fiedlerStullBeatty_count s hs0 hs1 m
    exact_mod_cast h
  rw [h2] at h1
  exact h1.trans (Int.floor_le _)

theorem fiedlerStull_binaryImage_mono {N N' : Set ℕ} (h : N' ⊆ N) :
    binaryImage N' ⊆ binaryImage N := by
  rintro _ ⟨b, rfl⟩
  refine ⟨fun i => decide (i ∈ N') && b i, ?_⟩
  show binaryReal _ = binaryReal _
  congr 1
  funext i
  by_cases h1 : i ∈ N'
  · simp [h1, h h1]
  · by_cases h2 : i ∈ N <;> simp [h1, h2]

theorem fiedlerStullThinDirections_subset (s : ℝ) (M : Set ℕ) :
    fiedlerStullThinDirections s M ⊆ stullProjectionAngle '' binaryImage Mᶜ :=
  Set.image_mono (fiedlerStull_binaryImage_mono
    (Set.compl_subset_compl.mpr Set.subset_union_left))

theorem fiedlerStullThinDirections_unit (s : ℝ) (M : Set ℕ) :
    ∀ e ∈ fiedlerStullThinDirections s M, ‖e‖ = 1 := by
  rintro _ ⟨t, _ht, rfl⟩
  exact fsAngle_norm t

/-- Against every oracle the thinned family contains a direction of slope `s` up to the
erased count of `M`. -/
theorem exists_fiedlerStull_thinDirection (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (M : Set ℕ) (A : Set ℕ) :
    ∃ e ∈ fiedlerStullThinDirections s M, ‖e‖ = 1 ∧ ∀ u : ℕ,
      s * (u : ℝ) - (fiedlerStullErasedCount M u : ℝ) - 6 ≤ finiteFibrePointCost A e u := by
  obtain ⟨t, ht, hK⟩ := exists_fiedlerStull_maskedDirection (fiedlerStullThinMask s M) A
  refine ⟨stullProjectionAngle t, ⟨t, ht, rfl⟩, fsAngle_norm t, fun u => ?_⟩
  have h := hK u
  have hc := fsErasedCount_le (fiedlerStullThinMask s M) u
  have hcast :
      ((u - fiedlerStullErasedCount (fiedlerStullThinMask s M) u : ℕ) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) A (stullProjectionAngle t)
          (dyadicRadius u) : ℝ) + 5 := by
    exact_mod_cast h
  rw [Nat.cast_sub hc] at hcast
  have hthin := fiedlerStullThinMask_erased_le s hs0 hs1 M u
  change _ ≤ (precisionComplexityNat (euclideanPresentation 2) A (stullProjectionAngle t)
    (dyadicRadius u) : ℝ)
  nlinarith only [hcast, hthin]

theorem HasLowerBoxDimensionAtMost.subset {D D' : Set PlanePoint} {ε : ℝ}
    (h : HasLowerBoxDimensionAtMost D ε) (hD : D' ⊆ D) : HasLowerBoxDimensionAtMost D' ε := by
  intro δ hδ N
  obtain ⟨n, hn, S, hS, hcov⟩ := h δ hδ N
  exact ⟨n, hn, S, hS, hD.trans hcov⟩

theorem HasLowerBoxDimensionZero.subset {D D' : Set PlanePoint}
    (h : HasLowerBoxDimensionZero D) (hD : D' ⊆ D) : HasLowerBoxDimensionZero D' := by
  intro δ hδ N
  obtain ⟨n, hn, S, hS, hcov⟩ := h δ hδ N
  exact ⟨n, hn, S, hS, hD.trans hcov⟩

/-- The thinned family has covering numbers at most `2 ^ (s (k + 1))` at radius `2⁻ᵏ`. -/
theorem fiedlerStullThinDirections_covering (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (M : Set ℕ)
    (k : ℕ) :
    ((Metric.externalCoveringNumber (dyadicRadius k).toNNReal
        (fiedlerStullThinDirections s M) : ℕ∞) : ℝ≥0∞) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (s * ((k + 1 : ℕ) : ℝ))) := by
  obtain ⟨L, hL, W, hW, hcover, _hdiam⟩ :=
    binaryImage_level_cover (fiedlerStullThinMask s M)ᶜ (k + 1)
  have hL' : L ≤ 2 ^ ((Finset.range (k + 1)).filter
      (fun i => i ∈ (fiedlerStullThinMask s M)ᶜ)).card := by
    convert hL using 3
    ext i
    simp
  choose d hd using hW
  let S : Finset PlanePoint :=
    Finset.univ.image (fun j : Fin L => stullProjectionAngle (d j))
  have hcard : S.card ≤ L := by
    calc S.card ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_image_le
      _ = L := by simp
  have hret := fiedlerStullThinMask_retained_le s hs0 hs1 M (k + 1)
  have hboundR : (S.card : ℝ) ≤ (2 : ℝ) ^ (s * ((k + 1 : ℕ) : ℝ)) := by
    have h1 : (S.card : ℝ) ≤ (2 : ℝ) ^
        ((Finset.range (k + 1)).filter (fun i => i ∈ (fiedlerStullThinMask s M)ᶜ)).card := by
      exact_mod_cast hcard.trans hL'
    refine h1.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hret
  have hcov : Metric.IsCover (dyadicRadius k).toNNReal (fiedlerStullThinDirections s M)
      (S : Set PlanePoint) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover ht)
    rw [hd j] at hj
    have hdist : dist t (d j) ≤ dyadicRadius (k + 1) := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj.1)]
      change t - d j ≤ (2 : ℝ)⁻¹ ^ (k + 1)
      linarith only [hj.2]
    have hrad : dyadicRadius (k + 1) ≤ dyadicRadius k := by
      unfold dyadicRadius
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
    refine ⟨stullProjectionAngle (d j), ?_, ?_⟩
    · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    · change edist _ _ ≤ _
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal ((fsAngle_forward t (d j)).trans (hdist.trans hrad))
  have hnum : Metric.externalCoveringNumber (dyadicRadius k).toNNReal
      (fiedlerStullThinDirections s M) ≤ S.card := by
    have := hcov.externalCoveringNumber_le_encard
    simpa [Set.encard_coe_eq_coe_finsetCard] using this
  calc ((Metric.externalCoveringNumber (dyadicRadius k).toNNReal
          (fiedlerStullThinDirections s M) : ℕ∞) : ℝ≥0∞)
      ≤ ((S.card : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.mpr hnum
    _ = ENNReal.ofReal (S.card : ℝ) := by rw [ENNReal.ofReal_natCast]; rfl
    _ ≤ _ := ENNReal.ofReal_le_ofReal hboundR

/-- The thinned family has packing dimension at most `s`. -/
theorem fiedlerStullThinDirections_packing_le (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (M : Set ℕ) :
    metricPackingDimension (fiedlerStullThinDirections s M) ≤ ENNReal.ofReal s := by
  refine (metricPackingDimension_le_upperBoxDimension _).trans ?_
  rw [packingEqModifiedUpperBox_coveringNumber]
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  by_cases hat : a = ⊤
  · rw [hat]; exact le_top
  set t : ℝ≥0 := a.toNNReal
  have hta : (t : ℝ≥0∞) = a := ENNReal.coe_toNNReal hat
  have hst : s < (t : ℝ) := by
    rw [← hta] at ha
    have : ENNReal.ofReal s < ENNReal.ofReal (t : ℝ) := by simpa using ha
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0).mp this |>.trans_le le_rfl
  rw [← hta]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (s / ((t : ℝ) - s))
  refine eventually_atTop.mpr ⟨K₀ + 1, fun k hk => ?_⟩
  have hk0 : k ≠ 0 := by omega
  apply toENNReal_pressureRate_le_of_le_two_rpow hk0
  refine (fiedlerStullThinDirections_covering s hs0 hs1 M k).trans
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_))
  have hgap : 0 < (t : ℝ) - s := sub_pos.mpr hst
  have hkR : (K₀ : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have h1 := (div_lt_iff₀ hgap).mp hK₀
  push_cast
  nlinarith

/-- A thinned family whose base mask erases only logarithmically many digits below a cofinal
sequence of precisions has packing dimension at least `s`. -/
theorem fiedlerStullThinDirections_packing_ge (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (M : Set ℕ) (a : ℕ → ℕ) (ha : StrictMono a)
    (hlog : ∀ n, (fiedlerStullErasedCount M (a n) : ℝ) ≤ finiteFibreAllowance (a n)) :
    ENNReal.ofReal s ≤ metricPackingDimension (fiedlerStullThinDirections s M) := by
  obtain ⟨A, hA⟩ := packingAchievingOracle (euclideanPresentation 2)
    (fiedlerStullThinDirections s M)
  obtain ⟨e, he, -, hlow⟩ := exists_fiedlerStull_thinDirection s hs0 hs1 M A
  refine le_trans ?_ ((le_iSup₂ (f := fun z _ =>
    (staticPointDimensions (euclideanPresentation 2) A z).2) e he).trans hA)
  apply upperDimension_of_precisionDyadic_frequently_ge
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := fiedlerStullSparseLogSmall 1 (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (12 / ε)
  rw [Nat.frequently_atTop_iff_infinite, ← Set.not_finite]
  intro hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  let n := B + N₁ + N₂ + 1
  have hn : n ≤ a n := ha.id_le n
  have hmem : a n ∈ {r : ℕ | (s - ε) * (r : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius r) : ℝ)} := by
    have h1 := hlow (a n)
    have h2 := hlog n
    have h3 := hN₁ (a n) (by omega)
    have h4 : (12 / ε) < (a n : ℝ) := hN₂.trans_le (by exact_mod_cast (by omega : N₂ ≤ a n))
    have h5 : 6 ≤ (ε / 2) * (a n : ℝ) := by
      have := (div_lt_iff₀ hε).mp h4
      nlinarith
    change s * (a n : ℝ) - _ - 6 ≤
      (precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius (a n)) : ℝ) at h1
    show (s - ε) * (a n : ℝ) ≤ _
    nlinarith only [h1, h2, h3, h5]
  have := hB hmem
  omega

theorem fiedlerStullThinDirections_packing (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (M : Set ℕ) (a : ℕ → ℕ) (ha : StrictMono a)
    (hlog : ∀ n, (fiedlerStullErasedCount M (a n) : ℝ) ≤ finiteFibreAllowance (a n)) :
    metricPackingDimension (fiedlerStullThinDirections s M) = ENNReal.ofReal s :=
  le_antisymm (fiedlerStullThinDirections_packing_le s hs0 hs1 M)
    (fiedlerStullThinDirections_packing_ge s hs0 hs1 M a ha hlog)

end Directions


/-! ### Proposition 4 -/

/-- The thinned zero-density family realizes the sparse profile of slope `s`. -/
theorem fiedlerStullThinZeroBlock_profile (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    FiedlerStullProfileFamily (fiedlerStullThinDirections s fiedlerStullZeroBlockMask) s
      fiedlerStullSparsePrecision fiedlerStullSparseEnd := by
  intro A
  obtain ⟨e, he, hunit, hlow⟩ :=
    exists_fiedlerStull_thinDirection s hs0 hs1 fiedlerStullZeroBlockMask A
  refine ⟨e, he, hunit, 7, by norm_num, fun n => ⟨fun u hu => ?_, fun u _hbu hua => ?_⟩⟩
  · have hcount := fsErased_before_log n u hu
    have hone := fsAllowance_one (fiedlerStullSparsePrecision n)
    linarith only [hlow u, hcount, hone]
  · have hcount : (fiedlerStullErasedCount fiedlerStullZeroBlockMask u : ℝ) ≤
        (fiedlerStullSparseEnd n : ℝ) := by
      exact_mod_cast fsErased_before_next n u hua
    have hone := fsAllowance_one u
    linarith only [hlow u, hcount, hone]

/-- The thinned block family realizes the sparse profile of slope `s` with erased lengths at
most `K * a n`. -/
theorem fiedlerStullThinBlock_profile (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (K N₀ : ℕ) (hK : K ≤ N₀) (h2 : 2 ≤ N₀) :
    FiedlerStullProfileFamily (fiedlerStullThinDirections s (fiedlerStullBlockMask K N₀)) s
      fiedlerStullSparsePrecision (fun n => K * fiedlerStullSparsePrecision n) := by
  intro A
  obtain ⟨e, he, hunit, hlow⟩ :=
    exists_fiedlerStull_thinDirection s hs0 hs1 (fiedlerStullBlockMask K N₀) A
  refine ⟨e, he, hunit, 7, by norm_num, fun n => ⟨fun u hu => ?_, fun u _hbu hua => ?_⟩⟩
  · have hcount := fswErased_before_log K N₀ n u hK h2 hu
    have hone := fsAllowance_one (fiedlerStullSparsePrecision n)
    linarith only [hlow u, hcount, hone]
  · have hcount : (fiedlerStullErasedCount (fiedlerStullBlockMask K N₀) u : ℝ) ≤
        ((K * fiedlerStullSparsePrecision n : ℕ) : ℝ) := by
      exact_mod_cast fswErased_before_next K N₀ n u hua
    have hone := fsAllowance_one u
    linarith only [hlow u, hcount, hone]

/-- **Fiedler–Stull, Proposition 4(1).** For `0 < s ≤ 1` there is a set of unit directions of
lower box dimension `0` and packing dimension `s` that is universal for AD-regular planar sets
of Hausdorff dimension at most `s`. -/
theorem fiedlerStullPropositionFour_ADRegular (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ D : Set PlanePoint, HasLowerBoxDimensionZero D ∧
      metricPackingDimension D = ENNReal.ofReal s ∧ (∀ e ∈ D, ‖e‖ = 1) ∧
      ∀ (E : Set PlanePoint) (α C : ℝ), IsADRegular E α C → dimH E ≤ ENNReal.ofReal s →
        ∃ e ∈ D, dimH (projectionImage e E) = dimH E := by
  refine ⟨fiedlerStullThinDirections s fiedlerStullZeroBlockMask,
    fiedlerStullZeroBlockDirections_lowerBox.subset
      (fiedlerStullThinDirections_subset s _),
    fiedlerStullThinDirections_packing s hs.le hs1 _ fiedlerStullSparsePrecision
      fiedlerStullSparsePrecision_strictMono (fun n => fsErased_before_log n _ le_rfl),
    fiedlerStullThinDirections_unit s _, fun E α C hE hdim => ?_⟩
  obtain ⟨e, he, -, hproj⟩ := fiedlerStull_restrictedADUniversal _ s hs hs1
    fiedlerStullSparsePrecision fiedlerStullSparseEnd fiedlerStullSparsePrecision_strictMono
    fiedlerStullSparseEnd_le_square (fiedlerStullThinZeroBlock_profile s hs.le hs1)
    E α C hE hdim
  exact ⟨e, he, hproj⟩

/-- **Fiedler–Stull, Proposition 4(2).** For `0 < s ≤ 1` and `ε > 0` there is a set of unit
directions of lower box dimension at most `ε` and packing dimension `s` that is universal for
weakly regular planar sets (`dimH E = dimP E`) of Hausdorff dimension at most `s`. -/
theorem fiedlerStullPropositionFour_weaklyRegular (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ D : Set PlanePoint, HasLowerBoxDimensionAtMost D ε ∧
      metricPackingDimension D = ENNReal.ofReal s ∧ (∀ e ∈ D, ‖e‖ = 1) ∧
      ∀ E : Set PlanePoint, dimH E = metricPackingDimension E → dimH E ≤ ENNReal.ofReal s →
        ∃ e ∈ D, dimH (projectionImage e E) = dimH E := by
  let K := ⌈1 / ε⌉₊
  have hKpos : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hK1 : 1 ≤ K := hKpos
  have hKε : 1 / (K : ℝ) ≤ ε := by
    have h : 1 / ε ≤ (K : ℝ) := Nat.le_ceil _
    have hK0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
    rw [div_le_iff₀ hK0]
    have := (div_le_iff₀ hε).mp h
    linarith
  let N₀ := max K 2
  have hKN : K ≤ N₀ := le_max_left _ _
  have h2N : 2 ≤ N₀ := le_max_right _ _
  refine ⟨fiedlerStullThinDirections s (fiedlerStullBlockMask K N₀),
    ((fiedlerStullBlockDirections_lowerBox K N₀ hK1).mono hKε).subset
      (fiedlerStullThinDirections_subset s _),
    fiedlerStullThinDirections_packing s hs.le hs1 _ fiedlerStullSparsePrecision
      fiedlerStullSparsePrecision_strictMono
      (fun n => fswErased_before_log K N₀ n _ hKN h2N le_rfl),
    fiedlerStullThinDirections_unit s _, fun E hE hdim => ?_⟩
  obtain ⟨e, he, -, hproj⟩ := fiedlerStull_restrictedWeakUniversal _ s hs hs1
    fiedlerStullSparsePrecision (fun n => K * fiedlerStullSparsePrecision n) K
    fiedlerStullSparsePrecision_strictMono (by norm_num [fiedlerStullSparsePrecision])
    (fun _ => le_rfl) (fiedlerStullThinBlock_profile s hs.le hs1 K N₀ hKN h2N) E hE hdim
  exact ⟨e, he, hproj⟩

end

end Kolmogorov.PointToSet
