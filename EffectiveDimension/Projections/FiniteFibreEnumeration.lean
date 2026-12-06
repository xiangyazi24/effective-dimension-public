/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.UniformFibreRecenteredCoding
import EffectiveDimension.Projections.FiniteConditionedLemma11
import EffectiveDimension.Line.LiteralNearbyCode

/-!
# Finite-conditioned enumeration with an annular complexity threshold

Fiedler--Stull, Universal Sets for Projections, Section 3,
Lemma 14. The search uses the actual finite condition centres
and a finite advice word. Its budget is the natural-valued
minimum complexity of the distinguished point with that advice.
An annular estimate bounds the size of the correction.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

noncomputable section

private theorem localDyadic_two (s : ℕ) (hs : 0 < s) :
    dyadicRadius (s-1) = 2*dyadicRadius s := by
  have h : (s-1)+1 = s := by omega
  conv_rhs => rw [← h]
  simp only [dyadicRadius,pow_succ]
  ring

private theorem localAnnulus (r a : ℕ) (d : ℝ)
    (hl : dyadicRadius r ≤ d) (ha : d < dyadicRadius a) :
    ∃ s : ℕ, a < s ∧ s ≤ r ∧ dyadicRadius s ≤ d ∧
      d < dyadicRadius (s-1) := by
  let H : ∃ u : ℕ, dyadicRadius u ≤ d := ⟨r,hl⟩
  let s := Nat.find H
  have hlow : dyadicRadius s ≤ d := Nat.find_spec H
  have hsr : s ≤ r := Nat.find_min' H hl
  have has : a < s := by
    by_contra! h
    exact (not_lt_of_ge ((dyadicRadius_antitone h).trans hlow)) ha
  have hp : s-1 < s := by omega
  have hh : ¬ dyadicRadius (s-1) ≤ d := Nat.find_min H hp
  exact ⟨s,has,hsr,hlow,lt_of_not_ge hh⟩

private theorem localFibre_near_code (A : Set ℕ) (M : ℝ) (_hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (σ y : BitString) (w : PlanePoint) (r : ℕ),
      dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 y)) w ≤ M*dyadicRadius r →
      (advisedPrecisionComplexityNat 2 A w r σ : ℝ) ≤
        (oraclePrefixComplexityNat A y σ : ℝ)+literalPrecisionLength r+C := by
  obtain ⟨c,hc⟩ := advisedPrecisionComplexityNat_le_nearby_rationalCode_literal 2 A M
  let recode := fun y => rationalEuclideanVectorCode 2 (rationalEuclideanVectorDecode 2 y)
  have hrec : Computable recode :=
    (rationalEuclideanVectorCode_computable 2).comp (rationalEuclideanVectorDecode_computable 2)
  obtain ⟨d,hd⟩ := oracle_output_map_le A recode hrec
  refine ⟨|c|+(d : ℝ),by positivity,?_⟩
  intro σ y w r h
  have h₁ := hc σ w (rationalEuclideanVectorDecode 2 y) r h
  have h₂ : (oraclePrefixComplexityNat A (recode y) σ : ℝ) ≤
      (oraclePrefixComplexityNat A y σ : ℝ)+(d : ℝ) := by exact_mod_cast hd y σ
  dsimp only [recode] at h₂
  linarith only [h₁,h₂,le_abs_self c]

private theorem budgeted_code_witness
    (A : Set ℕ) (z : PlanePoint) (r : ℕ) (σ w : BitString)
    (T : BitString → BitString → Bool)
    (hT : Computable (fun p : BitString × BitString => T p.1 p.2))
    (h : ∀ i : ℕ, dist ((euclideanPresentation 2).ι i) z < dyadicRadius r →
      T w (natBits (euclideanCanonicalIndex 2 i)) = true) :
    ∃ y : BitString,
      y ∈ budgetedSearchOutput A T hT σ w (advisedPrecisionComplexityNat 2 A z r σ) ∧
      T w y = true ∧
      oraclePrefixComplexityNat A y σ ≤ advisedPrecisionComplexityNat 2 A z r σ := by
  obtain ⟨i,hi,p,hp,hprod⟩ := localCapSeed_program A z r σ
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp (budgetedSearchOutput_exists A T hT σ w
    (advisedPrecisionComplexityNat 2 A z r σ) ⟨p,_,hp.le,hprod,h i hi⟩)
  exact ⟨y,hy,budgetedSearchOutput_sound A T hT σ w _ y hy⟩

private theorem localCost_from_offset
    (A : Set ℕ) (z : PlanePoint) (K r s : ℕ) (M : ℝ)
    (y cond : BitString) (hs : s ≤ r)
    (hK : M*(2 : ℝ)^(dyadicGridShift 2)+2 ≤ (K : ℝ))
    (hDist : dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 y)) z ≤
      M*dyadicRadius s)
    (E : ℝ)
    (hCost : ∀ index : ℕ, index < (2*localOffsetRadius K r s+1)^2 →
      (oraclePrefixComplexityNat A (localVariableOffsetCode K y r s index) cond : ℝ) ≤
        ((natBits index).length : ℝ) + E) :
    ∃ i : ℕ, dist ((euclideanPresentation 2).ι i) z < dyadicRadius r ∧
      (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex 2 i)) cond : ℝ) ≤
        2*((r-s : ℕ):ℝ) + (2*Real.logb 2 ((2 : ℝ)*K+1)+1) + E := by
  obtain ⟨index,hi,hCode⟩ := localVariableOffsetCode_exists z y M K r s hs hK hDist
  obtain ⟨i,hball,hcanon⟩ := localGrid_precision_index z r
  refine ⟨i,hball,?_⟩
  have hcost := hCost index hi
  have hbits := localVariableOffsetCode_bits K r s index hi
  rw [hCode] at hcost
  rw [hcanon]
  linarith only [hcost,hbits]

private theorem localRaw_linear (K r s index : ℕ)
    (hi : index < (2*localOffsetRadius K r s+1)^2)
    (B : ℝ) (hB : 2 + (2*Real.logb 2 ((2 : ℝ)*K+1)+1) ≤ B) :
    ((natBits index).length : ℝ) ≤ B*((r : ℝ)+2) := by
  let C := 2*Real.logb 2 ((2 : ℝ)*K+1)+1
  have hc : 0 ≤ C := by
    have hC := Real.logb_nonneg (by norm_num : (1 : ℝ)<2)
      (show 1 ≤ (2 : ℝ)*K+1 by have := Nat.cast_nonneg (α := ℝ) K; linarith)
    dsimp [C]
    linarith
  have hb := localVariableOffsetCode_bits K r s index hi
  have hrs : ((r-s : ℕ):ℝ) ≤ r := by exact_mod_cast Nat.sub_le r s
  have h := mul_le_mul_of_nonneg_right hB (show (0 : ℝ) ≤ ↑r+2 by positivity)
  have hmul := mul_nonneg hc (show (0 : ℝ) ≤ r by positivity)
  dsimp only [C] at hmul hc
  nlinarith only [hb,hrs,h,hmul,hc]

private theorem dyadic_mul_gap (J : ℝ) (hJ : 0 ≤ J) :
    ∃ gap : ℕ, 4 ≤ gap ∧
      ∀ a r : ℕ, a+gap ≤ r → J*dyadicRadius r ≤ dyadicRadius a / 2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*J)
  let gap := max 4 n
  refine ⟨gap,le_max_left _ _,?_⟩
  intro a r h
  have hcast : (n : ℝ) ≤ (gap : ℝ) := by exact_mod_cast (le_max_right 4 n)
  have hPow : (gap : ℝ) ≤ (2 : ℝ)^gap := by
    exact_mod_cast (Nat.lt_two_pow_self (n := gap)).le
  have hs : 2*J ≤ (2 : ℝ)^gap := hn.le.trans (hcast.trans hPow)
  have hp : 0 < (2 : ℝ)^gap := by positivity
  have hd := mul_le_mul_of_nonneg_left (dyadicRadius_antitone h) hJ
  have he : dyadicRadius (a+gap) = dyadicRadius a / (2 : ℝ)^gap := by
    simp [dyadicRadius,pow_add,inv_pow,div_eq_mul_inv]
  rw [he] at hd
  have hhalf : J / (2 : ℝ)^gap ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hhalf (dyadicRadius_pos a).le
  calc
    _ ≤ _ := hd
    _ = (J / (2 : ℝ)^gap)*dyadicRadius a := by ring
    _ ≤ (1/2)*dyadicRadius a := hmul
    _ = _ := by ring

private theorem finiteRecenter_query_computable :
    Computable (fun u : (((BitString × BitString) × ℕ) × ℕ) × ℕ =>
      fibreRecenterQuery u.1.1.1.1 u.1.1.1.2 u.1.1.2 u.1.2 u.2) := by
  let T := (((BitString × BitString) × ℕ) × ℕ) × ℕ
  have hf : Computable (fun u : T => u.1) := Computable.fst
  have hff := Computable.fst.comp hf
  have hjk := Computable.fst.comp hff
  have ha := Computable.snd.comp hff
  have hr := Computable.snd.comp hf
  exact (fibreRecenterQuery_computable.comp
    (hjk.pair (ha.pair (hr.pair Computable.snd)))).of_eq (fun _ => rfl)

/-- The accepted finite output can be corrected using at most the
specified separation deficit, up to a bounded geometric factor.
Fiedler--Stull, Lemma 14. -/
private theorem finiteFibre_correction
    (A : Set ℕ) (z : PlanePoint) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (σ y : BitString) (e w : PlanePoint) (r a : ℕ) (H : ℝ),
        0 ≤ H →
        dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 y)) w ≤
          M * dyadicRadius r →
        dist z w < dyadicRadius a →
        projectionScalar e w = projectionScalar e z →
        oraclePrefixComplexityNat A y σ ≤ advisedPrecisionComplexityNat 2 A z r σ →
        (∀ s : ℕ, a < s → s ≤ r →
          ∀ v : PlanePoint, dist z v < dyadicRadius a →
          dyadicRadius s ≤ dist z v →
          dist z v < dyadicRadius (s-1) →
          projectionScalar e v = projectionScalar e z →
          (advisedPrecisionComplexityNat 2 A v r σ : ℝ) ≤
            (advisedPrecisionComplexityNat 2 A z r σ : ℝ) +
              literalPrecisionLength r + C →
          ((r-s : ℕ) : ℝ) ≤ H) →
        ∃ s : ℕ, s ≤ r ∧
          dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 y)) z ≤
            (M+2)*dyadicRadius s ∧ ((r-s : ℕ) : ℝ) ≤ H := by
  obtain ⟨C,hC,hCode⟩ := localFibre_near_code A M hM
  refine ⟨C,hC,?_⟩
  intro σ y e w r a H hH hloc hnear hproj hbudget hRank
  let q := rationalEuclideanPoint (rationalEuclideanVectorDecode 2 y)
  have htri := dist_triangle q w z
  rw [dist_comm w z] at htri
  by_cases hW : dist z w < dyadicRadius r
  · refine ⟨r,le_rfl,?_,?_⟩
    · change dist q z ≤ (M+2)*dyadicRadius r
      linarith only [htri,hloc,hW,(dyadicRadius_pos r).le]
    · simpa using hH
  · obtain ⟨s,has,hsr,hlow,hhigh⟩ :=
      localAnnulus r a (dist z w) (le_of_not_gt hW) hnear
    have hCodeW := hCode σ y w r hloc
    have hY : (oraclePrefixComplexityNat A y σ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A z r σ : ℝ) := by
      exact_mod_cast hbudget
    have hbound : (advisedPrecisionComplexityNat 2 A w r σ : ℝ) ≤
        (advisedPrecisionComplexityNat 2 A z r σ : ℝ) +
          literalPrecisionLength r+C := by
      linarith only [hCodeW,hY]
    refine ⟨s,hsr,?_,hRank s has hsr w hnear hlow hhigh hproj hbound⟩
    change dist q z ≤ (M+2)*dyadicRadius s
    rw [localDyadic_two s (by omega)] at hhigh
    have hMle := mul_le_mul_of_nonneg_left (dyadicRadius_antitone hsr) hM
    linarith only [htri,hloc,hhigh,hMle]

/-- Finite first-hit enumeration for every admissible pair of condition
centres. The constants precede the advice, direction, endpoints, and
annular deficit. Only a finite correction index and logarithmic
metadata are charged. Fiedler--Stull, Lemma 14. -/
theorem finiteFibre_enumeration_literal (A : Set ℕ) (z : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℝ, 0 ≤ D ∧
      ∀ (σ : BitString) (e : PlanePoint) (r a : ℕ) (H : ℝ),
        ‖e‖ = 1 → 1 ≤ a → a ≤ r → 0 ≤ H →
        (∀ s : ℕ, a < s → s ≤ r →
          ∀ v : PlanePoint, dist z v < dyadicRadius a →
          dyadicRadius s ≤ dist z v →
          dist z v < dyadicRadius (s-1) →
          projectionScalar e v = projectionScalar e z →
          (advisedPrecisionComplexityNat 2 A v r σ : ℝ) ≤
            (advisedPrecisionComplexityNat 2 A z r σ : ℝ) +
              literalPrecisionLength r+C →
          ((r-s : ℕ) : ℝ) ≤ H) →
        (advisedFibreConditionalComplexityNat A z e r a σ : ℝ) ≤
          2*H+D*finiteConditionedLog r+D := by
  let j₀ := euclideanPointIndex z 5
  let q₀ := rationalEuclideanVectorDecode 2 (natBits (euclideanCanonicalIndex 2 j₀))
  have hcoarse : dist (rationalEuclideanPoint q₀) z < (1/16 : ℝ) := by
    have hj := euclideanPointIndex_spec z 5
    dsimp only [q₀,j₀]
    rw [localDecode_index_center]
    norm_num [dyadicRadius] at hj
    linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (‖rationalEuclideanPoint q₀‖+5)
  let M : ℚ := (m : ℚ)
  have hM : ‖rationalEuclideanPoint q₀‖+5 ≤ (M : ℝ) := by
    dsimp only [M]
    exact_mod_cast hm.le
  let J : ℝ := 3*(M : ℝ)
  have hJ : 0 ≤ J := by
    dsimp only [J]
    linarith only [hM,norm_nonneg (rationalEuclideanPoint q₀)]
  obtain ⟨gap,hgap,hGap⟩ := dyadic_mul_gap J hJ
  obtain ⟨C,hC,hRank⟩ := finiteFibre_correction A z J hJ
  obtain ⟨K,hK⟩ := exists_nat_gt ((J+2)*(2 : ℝ)^(dyadicGridShift 2)+2)
  obtain ⟨Bcap,hBc,hCapLinear⟩ := localCapBudget_linear A z
  let C0 : ℝ := 2*Real.logb 2 ((2 : ℝ)*K+1)+1
  have hC0 : 0 ≤ C0 := by
    have h := Real.logb_nonneg (by norm_num : (1 : ℝ)<2)
      (show 1 ≤ (2 : ℝ)*K+1 by have := Nat.cast_nonneg (α := ℝ) K; linarith)
    dsimp only [C0]
    linarith
  let B := Bcap + (129^2 : ℝ) + C0+3
  have hB : 1 ≤ B := by dsimp only [B]; linarith
  have hB0 : 2+C0 ≤ B := by dsimp only [B]; linarith
  have hBcap : Bcap ≤ B := by dsimp only [B]; linarith
  have hMenu : (129^2 : ℝ) ≤ B := by dsimp only [B]; linarith
  obtain ⟨Dh,hDh,hHit⟩ := localRecover_hit_cost A K B hB
    (fibreRecenterTest q₀ M) (fibreRecenterTest_computable q₀ M)
    fibreRecenterQuery finiteRecenter_query_computable
  obtain ⟨Dd,hDd,hDirect⟩ := localRecover_direct_cost A K B hB
  let D0 := Dh+Dd+C0+2*(gap : ℝ)
  have hD0 : 0 ≤ D0 := by
    dsimp only [D0]
    positivity
  refine ⟨C,hC,D0+1,by positivity,?_⟩
  intro σ e r a H he ha har hH hComp
  let L := finiteConditionedLog r
  have hL : 0 ≤ L := le_trans (by norm_num) (finiteConditionedLog_one_le r)
  have hL' : 1 ≤ L := finiteConditionedLog_one_le r
  have hE : 0 ≤ 2*H+D0*L+D0 := by positivity
  have hf := fibreAdvisedConditionalComplexityNat_le_of_real_centres A z e r a σ
    (2*H+D0*L+D0) hE (by
      intro j hj k hk
      let j0 := natBits (euclideanCanonicalIndex 3 j)
      let k0 := natBits (euclideanCanonicalIndex 2 k)
      let cond := pairCode (pairCode j0 k0) σ
      by_cases hwide : a+gap ≤ r
      · have hr : 4 ≤ r := by omega
        obtain ⟨beta,hbeta,hAccept,hSound⟩ :=
          fibreRecenter_geometry q₀ M z e j k a r he hr
            hcoarse hM (hGap a r hwide) hj hk
        let b := advisedPrecisionComplexityNat 2 A z r σ
        let w := fibreRecenterQuery j0 k0 a r beta
        obtain ⟨y,hy,hTest,hY⟩ := budgeted_code_witness A z r σ w
          (fibreRecenterTest q₀ M) (fibreRecenterTest_computable q₀ M) hAccept
        obtain ⟨x,hproj,hx,hn⟩ := hSound y hTest
        obtain ⟨s,hs,hDist,hsep⟩ :=
          hRank σ y e x r a H hH hx hn hproj hY hComp
        have hbu : (b : ℝ) ≤ B*((r : ℝ)+2) :=
          (hCapLinear σ r).trans (mul_le_mul_of_nonneg_right hBcap (by positivity))
        have hbe : (beta : ℝ) ≤ B*((r : ℝ)+2) := by
          have hb' : (beta : ℝ) ≤ (129^2 : ℝ) := by exact_mod_cast hbeta.le
          have hB' : 0 ≤ B := by linarith
          have h := mul_le_mul_of_nonneg_left
            (show (1 : ℝ) ≤ (r : ℝ)+2 by
              have := Nat.cast_nonneg (α := ℝ) r; linarith) hB'
          linarith only [hb',hMenu,h]
        obtain ⟨i,hi,hcost⟩ := localCost_from_offset A z K r s (J+2) y cond
          hs hK.le hDist (Dh*L+Dh) (fun index hib => by
            have hh := hHit j0 k0 σ y r a s b beta index har hs hbu hbe
              (localRaw_linear K r s index hib B hB0) hy
            change _ ≤ _ + (Dh*L+Dh)
            change _ ≤ _ + Dh*L+Dh at hh
            linarith only [hh])
        refine ⟨i,hi,?_⟩
        have hsc : Dh ≤ D0 := by
          dsimp only [D0]
          linarith [Nat.cast_nonneg (α := ℝ) gap]
        have hconst : C0+Dh ≤ D0 := by
          dsimp only [D0]
          linarith [Nat.cast_nonneg (α := ℝ) gap]
        have hscaled := mul_le_mul_of_nonneg_right hsc hL
        change (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex 2 i)) cond : ℝ) ≤ _
        change _ ≤ _+C0+(Dh*L+Dh) at hcost
        linarith only [hcost,hsep,hscaled,hconst]
      · have hDist : dist (rationalEuclideanPoint (rationalEuclideanVectorDecode 2 k0)) z ≤
            (J+2)*dyadicRadius a := by
          rw [localDecode_index_center]
          nlinarith only [hk,mul_nonneg hJ (dyadicRadius_pos a).le,(dyadicRadius_pos a).le]
        obtain ⟨i,hi,hcost⟩ := localCost_from_offset A z K r a (J+2) k0 cond
          har hK.le hDist (Dd*L+Dd) (fun index hib => by
            have hh := hDirect j0 k0 σ r a index har (localRaw_linear K r a index hib B hB0)
            change _ ≤ _ + (Dd*L+Dd)
            change _ ≤ _ + Dd*L+Dd at hh
            linarith only [hh])
        refine ⟨i,hi,?_⟩
        have hsc : Dd ≤ D0 := by
          dsimp only [D0]
          linarith [Nat.cast_nonneg (α := ℝ) gap]
        have hconst : 2*(gap : ℝ)+C0+Dd ≤ D0 := by
          dsimp only [D0]
          linarith
        have hscaled := mul_le_mul_of_nonneg_right hsc hL
        have hgap' : ((r-a : ℕ):ℝ) ≤ (gap : ℝ) := by
          exact_mod_cast (show r-a ≤ gap by omega)
        change (oraclePrefixComplexityNat A (natBits (euclideanCanonicalIndex 2 i)) cond : ℝ) ≤ _
        change _ ≤ _+C0+(Dd*L+Dd) at hcost
        linarith only [hcost,hgap',hscaled,hconst,hH])
  change _ ≤ 2*H+(D0+1)*L+(D0+1)
  linarith only [hf,hL']

private theorem literalPrecisionLength_le_log (r : ℕ) :
    literalPrecisionLength r ≤ 3 * finiteConditionedLog r + 3 := by
  unfold literalPrecisionLength finiteConditionedLog
  have hbits : ((natBits r).length : ℝ) ≤ Real.logb 2 ((r : ℝ) + 2) + 1 := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
        (show (1 : ℝ) ≤ ((0 : ℕ) : ℝ) + 2 by norm_num)
      simp [natBits]
    · have h1 := length_bits_le_logb_add_one r
      have h2 : Real.logb 2 ((r : ℝ) + 1) ≤ Real.logb 2 ((r : ℝ) + 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      simp only [natBits]
      linarith
  have hlen0 : (0 : ℝ) ≤ ((natBits r).length : ℝ) := Nat.cast_nonneg _
  have hloglen : Real.logb 2 (((natBits r).length : ℝ) + 1) ≤
      ((natBits r).length : ℝ) := by
    set n := (natBits r).length
    have hpow : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ n := by
      have h := Nat.lt_two_pow_self (n := n)
      have h' : n + 1 ≤ 2 ^ n := h
      exact_mod_cast h'
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  linarith

/-- Finite first-hit enumeration with the logarithmic competitor window
`C log₂(r+2) + C`, deduced from `finiteFibre_enumeration_literal`.
Fiedler--Stull, Lemma 14. -/
theorem finiteFibre_enumeration_log (A : Set ℕ) (z : PlanePoint) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℝ, 0 ≤ D ∧
      ∀ (σ : BitString) (e : PlanePoint) (r a : ℕ) (H : ℝ),
        ‖e‖ = 1 → 1 ≤ a → a ≤ r → 0 ≤ H →
        (∀ s : ℕ, a < s → s ≤ r →
          ∀ v : PlanePoint, dist z v < dyadicRadius a →
          dyadicRadius s ≤ dist z v →
          dist z v < dyadicRadius (s-1) →
          projectionScalar e v = projectionScalar e z →
          (advisedPrecisionComplexityNat 2 A v r σ : ℝ) ≤
            (advisedPrecisionComplexityNat 2 A z r σ : ℝ) +
              C*finiteConditionedLog r+C →
          ((r-s : ℕ) : ℝ) ≤ H) →
        (advisedFibreConditionalComplexityNat A z e r a σ : ℝ) ≤
          2*H+D*finiteConditionedLog r+D := by
  obtain ⟨C,hC,D,hD,h⟩ := finiteFibre_enumeration_literal A z
  refine ⟨C+6,by positivity,D,hD,?_⟩
  intro σ e r a H he ha har hH hComp
  refine h σ e r a H he ha har hH ?_
  intro s has hsr v hv hlow hhigh hproj hcost
  refine hComp s has hsr v hv hlow hhigh hproj ?_
  have hlit := literalPrecisionLength_le_log r
  have hL : 1 ≤ finiteConditionedLog r := finiteConditionedLog_one_le r
  have hCL : C ≤ C * finiteConditionedLog r := by nlinarith only [hC, hL]
  have hexp : (C + 6) * finiteConditionedLog r = C * finiteConditionedLog r +
      6 * finiteConditionedLog r := by ring
  linarith only [hcost, hlit, hCL, hL, hexp, hC]

end

end Kolmogorov.PointToSet
