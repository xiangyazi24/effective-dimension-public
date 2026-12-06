/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FixedWindowTubeWitness
import EffectiveDimension.Projections.RenWangFromThm61
import EffectiveDimension.Geometry.OSNiceConfig
import EffectiveDimension.Geometry.OSSmallSubset

namespace Kolmogorov.PointToSet
open scoped Computability
noncomputable section
open Finset

/-- A nonempty point family in the normalized witness catalogue with a
point concentration bound yields a finite incidence configuration with
nonempty unit-square point family `P0` and containing tube family `T0`.
Writing `a`, `k`, and `e` for the line complexity budget, the lower fibre
size exponent, and the tube concentration exponent in `p`, respectively,
the point concentration constant is `CP * (a + 1)`, the tube concentration
constant is `2^(e+1)`, the common fibre size is `2^j` with `k ≤ j`, and
`T0.card < 2^(a+1)`. The proof selects a logarithmic size class and trims
its tube fibres; subset and catalogue identity relations are not part of
the exported conclusion.
Csörnyei–Stull, Propositions 3.4 and 3.6 and the incidence construction
for Theorem 3.7 (14); Orponen–Shmerkin, Definition 5.1. -/
theorem fw_line_common_fibres
    (A : Set ℕ) (n : ℕ) (p : LinePointParams)
    (hden : 0 < p.2.2.2.2.2)
    (P : Finset DyadicCellCode) (hsub : P ⊆ linePointFamily A p n)
    (hne : P.Nonempty) {t CP : ℝ} (ht : 0 ≤ t) (hCP : 1 ≤ CP)
    (hcap : ∀ m ≤ n, ∀ Q : DyadicCellCode,
      (dyadicDescendantCount (dyadicAddressFamily n P) m Q : ℝ) ≤
        CP * (2 : ℝ) ^ (-t * (m : ℝ)) * (P.card : ℝ)) :
    ∃ (P0 T0 : Finset DyadicCellAddress) (j : ℕ),
      p.2.2.1 ≤ j ∧
      P0.Nonempty ∧ (∀ Q ∈ P0, OSUnitCell n Q) ∧
      IsDyadicNonconcentrated n t (CP * ((p.2.1 : ℝ)+1)) P0 ∧
      OSNice n ((p.2.2.2.2.1 : ℝ)/(p.2.2.2.2.2 : ℝ))
        ((2 : ℝ) ^ (p.2.2.2.1+1)) (2^j) P0 T0 ∧
      T0.card < 2^(p.2.1+1) := by
  classical
  let a := p.2.1
  let k := p.2.2.1
  let e := p.2.2.2.1
  let s : ℝ := (p.2.2.2.2.1 : ℝ)/(p.2.2.2.2.2 : ℝ)
  let W := linePointTubes A p n
  have hs : 0 ≤ s := by
    dsimp only [s]
    exact div_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hden.le)
  have hspec (Q : DyadicCellCode) (hQ : Q ∈ P) :=
    linePointTubes_spec (hsub hQ)
  have hcard0 (Q : DyadicCellCode) (hQ : Q ∈ P) : (W Q).card ≠ 0 :=
    Nat.pos_iff_ne_zero.mp
      (lt_of_lt_of_le (Nat.two_pow_pos k) (hspec Q hQ).2.1)
  have hcardlt (Q : DyadicCellCode) (hQ : Q ∈ P) :
      (W Q).card < 2^(a+1) :=
    (Finset.card_le_card (hspec Q hQ).1).trans_lt
      (card_dyadicCellComplexityFiber_lt A a n)
  let bin : DyadicCellCode → ℕ := fun Q => Nat.log 2 (W Q).card
  have hbin (Q : DyadicCellCode) (hQ : Q ∈ P) :
      bin Q ∈ Finset.Icc k a := by
    refine Finset.mem_Icc.mpr
      ⟨Nat.le_log_of_pow_le (by norm_num) (hspec Q hQ).2.1, ?_⟩
    exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (hcard0 Q hQ) (hcardlt Q hQ))
  obtain ⟨Q₀, hQ₀⟩ := hne
  have hclasses : (Finset.Icc k a).Nonempty := ⟨bin Q₀, hbin Q₀ hQ₀⟩
  have hcpos : (0 : ℝ) < ((Finset.Icc k a).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hclasses
  obtain ⟨j, hj, hmass⟩ :=
    Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
      (s := P) (t := Finset.Icc k a) (f := bin)
      (b := (P.card : ℝ) / ((Finset.Icc k a).card : ℝ))
      hbin hclasses (by rw [nsmul_eq_mul, mul_div_cancel₀ _ hcpos.ne'])
  let R := P.filter (fun Q => bin Q = j)
  have hRP : R ⊆ P := Finset.filter_subset _ _
  have hRmem (Q : DyadicCellCode) (hQ : Q ∈ R) : Q ∈ P ∧ bin Q = j :=
    Finset.mem_filter.mp hQ
  have hcclasses : ((Finset.Icc k a).card : ℝ) ≤ (a : ℝ)+1 := by
    rw [Nat.card_Icc]
    exact_mod_cast (show a+1-k ≤ a+1 by omega)
  have hmassR : (P.card : ℝ) ≤ ((a : ℝ)+1) * (R.card : ℝ) := by
    have h := (div_le_iff₀ hcpos).mp hmass
    calc
      _ ≤ (R.card : ℝ) * ((Finset.Icc k a).card : ℝ) := h
      _ ≤ (R.card : ℝ) * ((a : ℝ)+1) :=
        mul_le_mul_of_nonneg_left hcclasses (by positivity)
      _ = _ := mul_comm _ _
  have hRne : R.Nonempty := by
    rw [← Finset.card_pos]
    have hp : (0 : ℝ) < (P.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨Q₀, hQ₀⟩
    have hpos : (0 : ℝ) < (R.card : ℝ) := by
      by_contra hh
      have hzero : (R.card : ℝ) ≤ 0 := le_of_not_gt hh
      have h := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ (a : ℝ)+1 by positivity) hzero
      linarith only [hp, hmassR, h]
    exact_mod_cast hpos
  let P0 := R.image cellCodeAddress
  let T0 := (dyadicCellComplexityFiber A a n []).image cellCodeAddress
  have hP0ne : P0.Nonempty := hRne.image _
  have hPunit : ∀ Q ∈ P0, OSUnitCell n Q := by
    intro Q hQ
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hQ
    have hn := normalized_of_mem_fiber
      (linePointFamily_subset A p n (hsub (hRP hQ')))
    exact ⟨(hn 0).1, (hn 0).2, (hn 1).1, (hn 1).2⟩
  have hPnc : IsDyadicNonconcentrated n t CP (P.image cellCodeAddress) :=
    isDyadicNonconcentrated_image ⟨Q₀, hQ₀⟩ ht (by linarith only [hCP]) hcap
  have hP0sub : P0 ⊆ P.image cellCodeAddress := image_subset_image hRP
  have hmassImage : ((P.image cellCodeAddress).card : ℝ) ≤
      ((a : ℝ)+1) * (P0.card : ℝ) := by
    change ((P.image cellCodeAddress).card : ℝ) ≤
      ((a : ℝ)+1) * ((R.image cellCodeAddress).card : ℝ)
    rw [Finset.card_image_of_injective _ cellCodeAddress_injective,
      Finset.card_image_of_injective _ cellCodeAddress_injective]
    exact hmassR
  have hPnc0 : IsDyadicNonconcentrated n t (CP * ((a : ℝ)+1)) P0 := by
    rw [mul_comm CP ((a : ℝ)+1)]
    exact hPnc.of_subset hP0sub hP0ne hmassImage
  have hNice : OSNice n s ((2 : ℝ)^(e+1)) (2^j) P0 T0 := by
    intro Q hQ
    obtain ⟨Q', hQ'R, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨hQ'P, hlabel⟩ := hRmem Q' hQ'R
    obtain ⟨hWsub, -, hmeet, hrat⟩ := hspec Q' hQ'P
    have hWne : (W Q').Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero (hcard0 Q' hQ'P))
    let S := (W Q').image cellCodeAddress
    have hSsub : S ⊆ T0 := image_subset_image hWsub
    have hScard : S.card = (W Q').card :=
      Finset.card_image_of_injective _ cellCodeAddress_injective
    have hSnc : IsDyadicNonconcentrated n s ((2 : ℝ)^e) S := by
      apply isDyadicNonconcentrated_image hWne hs (by positivity)
      intro m hm L
      have h := descendantCount_le_of_rational hrat m hm L
      have hC : (((((2^p.2.2.2.1 : ℕ) : ℚ)/((1:ℕ):ℚ) : ℚ)) : ℝ) =
          (2 : ℝ)^e := by
        dsimp only [e]
        push_cast
        ring
      rw [hC] at h
      exact h
    have hsizeLower : 2^j ≤ S.card := by
      rw [hScard, ← hlabel]
      exact Nat.pow_log_le_self 2 (hcard0 Q' hQ'P)
    have hsizeUpper : (S.card : ℝ) ≤ 2 * ((2^j : ℕ) : ℝ) := by
      have hh := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (W Q').card
      have h : S.card ≤ 2 * 2^j := by
        rw [hScard, ← hlabel]
        rw [pow_succ] at hh
        change (W Q').card ≤ 2 * 2^(Nat.log 2 (W Q').card)
        omega
      exact_mod_cast h
    obtain ⟨F, hFS, hFcard, hFnc⟩ :=
      exists_trim (r := (2 : ℝ)) hSnc (Nat.two_pow_pos j) hsizeLower hsizeUpper
    refine ⟨F, hFS.trans hSsub, ?_, hFcard, ?_⟩
    · rw [pow_succ, mul_comm ((2 : ℝ)^e) 2]
      exact hFnc
    · intro L hL
      obtain ⟨L', hL'W, rfl⟩ := Finset.mem_image.mp (hFS hL)
      have hnorm := normalized_of_mem_fiber (hWsub hL'W)
      constructor
      · change -(2 : ℤ)^n ≤ L' 0 ∧ L' 0 < (2 : ℤ)^n
        exact ⟨(neg_nonpos.mpr (by positivity : (0 : ℤ) ≤ (2 : ℤ)^n)).trans
          (hnorm 0).1, (hnorm 0).2⟩
      · exact osMeets_of_tubeMeets (hmeet L' hL'W)
  have hTcard : T0.card < 2^(a+1) :=
    Finset.card_image_le.trans_lt (card_dyadicCellComplexityFiber_lt A a n)
  exact ⟨P0, T0, j, (Finset.mem_Icc.mp hj).1, hP0ne, hPunit, hPnc0, hNice, hTcard⟩

/-- All-level point and conditional line lower profiles with additive
defects yield a finite nonempty normalized incidence configuration.
The point and tube concentration exponents contain their respective
defect once, their respective mesh loss, and a uniform logarithmic
overhead. Every point in `P` admits a fibre of exactly `M` incident tubes
from `T`. The cardinality bounds are
`log₂ M ≥ fwC A ell x n n − c * windowLog n` and
`T.card ≤ 2^(fwK A ell n + 1)`, with the logarithm base two and the
cardinalities interpreted as real numbers. This is the finite
configuration step for Csörnyei–Stull, Theorem 3.7 (14), using
Propositions 3.4 and 3.6. The subsequent geometric incidence gain is not
proved by this theorem. -/
theorem fw_finite_incidence_configuration
    (A : Set ℕ) (u v dP dT : ℕ)
    (hv : 0 < v) (hu : 0 < u) (huv : u ≤ v)
    (hdP : 0 < dP) (hdT : 0 < dT) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (n : ℕ) (x ell : PlanePoint) (t HP HT : ℝ),
      0 ≤ t → t ≤ 2 → 0 ≤ HP → 0 ≤ HT →
      InUnitSquare x → InUnitSquare ell →
      x 1 = ell 0 * x 0 + ell 1 →
      (∀ j ≤ n, t * (j : ℝ) - HP ≤ fwK A x j) →
      (∀ j ≤ n, ((u : ℝ)/(v : ℝ)) * (j : ℝ) - HT ≤ fwC A ell x j n) →
      ∃ (P T : Finset DyadicCellAddress) (M : ℕ),
        0 < M ∧ (∀ Q ∈ P, OSUnitCell n Q) ∧
        IsDyadicNonconcentrated n t
          ((2 : ℝ) ^ (HP + t*(n : ℝ)/(dP : ℝ) +
            c*windowLog n)) P ∧
        OSNice n ((u : ℝ)/(v : ℝ))
          ((2 : ℝ) ^ (HT + ((u : ℝ)/(v : ℝ))*(n : ℝ)/(dT : ℝ) +
            c*windowLog n)) M P T ∧
        (2 : ℝ) ^ (fwC A ell x n n - c*windowLog n) ≤ (M : ℝ) ∧
        (T.card : ℝ) ≤ (2 : ℝ) ^ (fwK A ell n+1) := by
  classical
  obtain ⟨h, hh, hWitness⟩ := fw_line_point_witness A u v dT hv hu huv hdT
  obtain ⟨a, ha, hMesh⟩ := dyadic_finite_mesh_profile_additive_defect A
    (linePointRelation A) (uniformlyREIn_linePointRelation A) dP hdP
  obtain ⟨L, hL, hLinear⟩ := dyadicCell_conditional_complexity_linear A
  obtain ⟨C, hAdvice⟩ := linePointAdvice_complexity_le A
  let Λ : ℝ := L + (u : ℝ) + (v : ℝ) + 2
  have hΛ : 2 ≤ Λ := by
    dsimp only [Λ]
    linarith only [hL, Nat.cast_nonneg (α := ℝ) u, Nat.cast_nonneg (α := ℝ) v]
  have hΛ0 : 0 ≤ Λ := by linarith only [hΛ]
  let G : ℝ := Real.logb 2 (Λ+2)
  have hG : 0 ≤ G := Real.logb_nonneg (by norm_num) (by linarith only [hΛ])
  let D : ℝ := 96 * (G+1) + max C 0
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let b : ℝ := 96 + D
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let g : ℝ := G+1
  have hg : 0 ≤ g := by dsimp [g]; positivity
  let c : ℝ := a+b+g+h+1
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  intro n x ell t HP HT ht ht2 hHP hHT hx hell hon hPoint hTube
  obtain ⟨k, e, hk, he, hkLower, heUpper, hxFamily⟩ :=
    hWitness n x ell HT hHT hx hell hon hTube
  let ax := oracleComplexity A (fwWord x n)
  let al := oracleComplexity A (fwWord ell n)
  let p : LinePointParams := (ax, al, k, e, u, v)
  let X : ℕ := ⌈Λ*((n : ℝ)+2)⌉₊
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hX : Λ*((n : ℝ)+2) ≤ (X : ℝ) := Nat.le_ceil _
  have hXlt : (X : ℝ) < Λ*((n : ℝ)+2)+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hLΛ : L ≤ Λ := by
    dsimp only [Λ]
    linarith only [Nat.cast_nonneg (α := ℝ) u, Nat.cast_nonneg (α := ℝ) v]
  have hlinX : L*((n : ℝ)+2) ≤ (X : ℝ) :=
    (mul_le_mul_of_nonneg_right hLΛ (by positivity)).trans hX
  have hax : ax ≤ X := by
    have hlin : (ax : ℝ) ≤ L*((n : ℝ)+2) :=
      hLinear n (FrostmanDyadic.coord n x) [] (coord_normalized_of_unit hx n)
    exact_mod_cast hlin.trans hlinX
  have hal : al ≤ X := by
    have hlin : (al : ℝ) ≤ L*((n : ℝ)+2) :=
      hLinear n (FrostmanDyadic.coord n ell) [] (coord_normalized_of_unit hell n)
    exact_mod_cast hlin.trans hlinX
  have h2nX : 2*n ≤ X := by
    have h := mul_le_mul_of_nonneg_right hΛ (show 0 ≤ (n : ℝ)+2 by positivity)
    have hr : (2 : ℝ)*(n : ℝ) ≤ (X : ℝ) := by
      linarith only [h, hX]
    exact_mod_cast hr
  have hkX : k ≤ X := hk.trans h2nX
  have heX : e ≤ X := he.trans (by omega)
  have hΛX : Λ ≤ (X : ℝ) := by
    calc
      Λ = Λ*1 := by ring
      _ ≤ Λ*((n : ℝ)+2) := mul_le_mul_of_nonneg_left (by linarith only [hn]) hΛ0
      _ ≤ _ := hX
  have huX : u ≤ X := by
    have huΛ : (u : ℝ) ≤ Λ := by
      dsimp only [Λ]
      linarith only [hL, Nat.cast_nonneg (α := ℝ) v]
    exact_mod_cast huΛ.trans hΛX
  have hvX : v ≤ X := by
    have hvΛ : (v : ℝ) ≤ Λ := by
      dsimp only [Λ]
      linarith only [hL, Nat.cast_nonneg (α := ℝ) u]
    exact_mod_cast hvΛ.trans hΛX
  have hXlog : Real.logb 2 ((X : ℝ)+1) ≤ G+windowLog n := by
    calc
      _ ≤ Real.logb 2 ((Λ+2)*((n : ℝ)+2)) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
        nlinarith only [hXlt, hn]
      _ = _ := by
        dsimp only [G, windowLog]
        exact Real.logb_mul (by positivity) (by positivity)
  have hlog : 1 ≤ windowLog n := by
    calc
      1 = windowLog 0 := by
        unfold windowLog
        rw [Nat.cast_zero, zero_add, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      _ ≤ windowLog n := windowLog_mono (Nat.zero_le n)
  have hlog0 := windowLog_nonneg n
  have hDlog : D ≤ D * windowLog n := by
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hlog hD)
  have hbLog : b * windowLog n = 96 * windowLog n + D * windowLog n := by
    dsimp only [b]
    ring
  have hKey : (oraclePrefixComplexityNat A (linePointAdvice p) [] : ℝ) ≤
      b * windowLog n := by
    have hAdv := hAdvice p X hax hal hkX heX huX hvX
    change (oraclePrefixComplexityNat A (linePointAdvice p) [] : ℝ) ≤
      96 * (Real.logb 2 ((X : ℝ)+1)+1) + C at hAdv
    have hConst : 96 * (G+1) + C ≤ D := by
      dsimp only [D]
      linarith only [le_max_left C 0]
    rw [hbLog]
    linarith only [hAdv, hXlog, hConst, hDlog]
  have hbinLog : Real.logb 2 ((al : ℝ)+1) ≤ g*windowLog n := by
    have hle : Real.logb 2 ((al : ℝ)+1) ≤ Real.logb 2 ((X : ℝ)+1) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      have h : (al : ℝ) ≤ (X : ℝ) := by exact_mod_cast hal
      linarith only [h]
    have hGlog : G ≤ G*windowLog n := by
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left hlog hG)
    dsimp only [g]
    rw [add_mul, one_mul]
    linarith only [hle, hXlog, hGlog]
  have hbinFactor : (al : ℝ)+1 ≤ (2 : ℝ)^(g*windowLog n) :=
    (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp hbinLog
  let Pfull := linePointFamily A p n
  have hnorm : IsNormalizedDyadicFamily n Pfull :=
    fun Q hQ => normalized_of_mem_fiber (linePointFamily_subset A p n hQ)
  have hkeep : FrostmanDyadic.coord n x ∈ Pfull := hxFamily
  obtain ⟨P', hPsub, hxP', -, -, hcap⟩ :=
    hMesh n x [] (linePointAdvice p) Pfull t HP (b*windowLog n)
      ht ht2 hHP (mul_nonneg hb hlog0) hKey hx hnorm
      (enumerates_linePointFamily A p n) hkeep hPoint
  let E : ℝ := HP + b*windowLog n + t*(n : ℝ)/(dP : ℝ) + a*windowLog n
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  let CP : ℝ := (2 : ℝ)^E
  have hCP : 1 ≤ CP := by
    simpa only [CP, Real.rpow_zero] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hE)
  obtain ⟨P0, T0, j, hj, -, hunit, hPnc, hNice, hTcard⟩ :=
    fw_line_common_fibres A n p hv P' hPsub ⟨_, hxP'⟩ ht hCP hcap
  have hcLog : c*windowLog n =
      a*windowLog n + b*windowLog n + g*windowLog n +
        h*windowLog n + windowLog n := by
    dsimp only [c]
    ring
  have hhLog : 0 ≤ h*windowLog n := mul_nonneg hh hlog0
  have haLog : 0 ≤ a*windowLog n := mul_nonneg ha hlog0
  have hbLog0 : 0 ≤ b*windowLog n := mul_nonneg hb hlog0
  have hgLog : 0 ≤ g*windowLog n := mul_nonneg hg hlog0
  have hPExp : E + g*windowLog n ≤ HP + t*(n : ℝ)/(dP : ℝ) + c*windowLog n := by
    dsimp only [E]
    rw [hcLog]
    linarith only [hhLog, hlog0]
  have hPointFactor : CP*((al : ℝ)+1) ≤
      (2 : ℝ)^(HP+t*(n : ℝ)/(dP : ℝ)+c*windowLog n) := by
    calc
      _ ≤ CP*(2 : ℝ)^(g*windowLog n) :=
        mul_le_mul_of_nonneg_left hbinFactor (by dsimp [CP]; positivity)
      _ = (2 : ℝ)^(E+g*windowLog n) := by
        change (2 : ℝ)^E * (2 : ℝ)^(g*windowLog n) =
          (2 : ℝ)^(E+g*windowLog n)
        exact (Real.rpow_add (by norm_num : (0 : ℝ) < 2) E
          (g*windowLog n)).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hPExp
  have hTubeExp : (e : ℝ)+1 ≤ HT + ((u : ℝ)/(v : ℝ))*(n : ℝ)/(dT : ℝ) +
      c*windowLog n := by
    rw [hcLog]
    linarith only [heUpper, hlog, haLog, hbLog0, hgLog]
  have hTubeFactor : (2 : ℝ)^(e+1 : ℕ) ≤
      (2 : ℝ)^(HT+((u : ℝ)/(v : ℝ))*(n : ℝ)/(dT : ℝ)+c*windowLog n) := by
    rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hTubeExp
  have hkj : k ≤ j := hj
  have hkjR : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hkj
  have hMExp : fwC A ell x n n-c*windowLog n ≤ (j : ℝ) := by
    rw [hcLog]
    linarith only [hkLower, hkjR, haLog, hbLog0, hgLog, hlog0]
  refine ⟨P0, T0, 2^j, Nat.two_pow_pos j, hunit, ?_, ?_, ?_, ?_⟩
  · exact hPnc.mono_const hPointFactor
  · intro Q hQ
    obtain ⟨F, hFT, hF, hcard, hmeets⟩ := hNice Q hQ
    exact ⟨F, hFT, hF.mono_const hTubeFactor, hcard, hmeets⟩
  · rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hMExp
  · have hcard : T0.card < 2^(al+1) := hTcard
    have hcardR : (T0.card : ℝ) ≤ (2 : ℝ)^(al+1 : ℕ) := by
      exact_mod_cast hcard.le
    calc
      _ ≤ (2 : ℝ)^(al+1 : ℕ) := hcardR
      _ = _ := by
        change (2 : ℝ)^(al+1 : ℕ) = (2 : ℝ)^((al : ℝ)+1)
        simpa only [Nat.cast_add, Nat.cast_one] using
          (Real.rpow_natCast (2 : ℝ) (al+1)).symm

end
end Kolmogorov.PointToSet
