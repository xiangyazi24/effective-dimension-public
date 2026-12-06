/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RWFixedWindowBlocks
import EffectiveDimension.Geometry.RWFixedWindowProduct
import EffectiveDimension.Distance.RenWangTheorem41DyadicScales
import EffectiveDimension.Distance.RWThm61OS

namespace Kolmogorov.PointToSet
noncomputable section
open Finset
open scoped BigOperators

/-- Ren–Wang, Theorem 4.1, in the exact-fibre nice-configuration
form of Orponen–Shmerkin, Definition 5.1. Both concentration constants
are at most `2^(eta*N)`; the containing tube family has cardinality at
least `M * 2^((renWangExponent s t-loss)*N)`.
This is the local incidence input for Csörnyei–Stull, Theorem 3.7 (14). -/
theorem fw_rw_qualitative_nice
    {s t loss : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (ht : 0 < t) (ht2 : t ≤ 2) (hloss : 0 < loss) :
    ∃ eta : ℝ, 0 < eta ∧ ∃ N0 : ℕ, ∀ N ≥ N0,
      ∀ (P T : Finset DyadicCellAddress) (M : ℕ), 0 < M →
      (∀ p ∈ P, OSUnitCell N p) →
      IsDyadicNonconcentrated N t ((2 : ℝ) ^ (eta * (N : ℝ))) P →
      OSNice N s ((2 : ℝ) ^ (eta * (N : ℝ))) M P T →
      (M : ℝ) * (2 : ℝ) ^
        ((renWangExponent s t-loss) * (N : ℝ)) ≤ T.card := by
  classical
  obtain ⟨eta, heta, N0, hRW⟩ :=
    rw_thm_41_os (s := s) (t := min t 2) hs.le hs1
      (le_min ht.le (by norm_num))
      (fun _ hε => rw_thm_61 hs hs1 hε) hloss
  rw [min_eq_left ht2] at hRW
  refine ⟨eta, heta, N0, ?_⟩
  intro N hN P T M hM hunit hP hNice
  let C : ℝ := (2 : ℝ) ^ (eta * (N : ℝ))
  let Tf : DyadicCellAddress → Finset DyadicCellAddress :=
    fun p => if hp : p ∈ P then Classical.choose (hNice p hp) else ∅
  have hf (p : DyadicCellAddress) (hp : p ∈ P) :
      Tf p ⊆ T ∧ IsDyadicNonconcentrated N s C (Tf p) ∧
        (Tf p).card = M ∧
        ∀ L ∈ Tf p, OSSlopeOK N L ∧ osMeets N p L := by
    simpa only [Tf, dite_eq_left hp, C] using
      (Classical.choose_spec (hNice p hp))
  have hsub : P.biUnion Tf ⊆ T := by
    intro L hL
    obtain ⟨p, hp, hLp⟩ := Finset.mem_biUnion.mp hL
    exact (hf p hp).1 hLp
  have hgain : (M : ℝ) * (2 : ℝ) ^
      ((renWangExponent s t-loss) * (N : ℝ)) ≤
      ((P.biUnion Tf).card : ℝ) :=
    hRW N hN P Tf M hunit hP (fun p hp => (hf p hp).2)
  have hCard : ((P.biUnion Tf).card : ℝ) ≤ (T.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hr : (2 : ℝ)^((renWangExponent s t-loss)*(N : ℝ)) ≤
      ((P.biUnion Tf).card : ℝ)/(M : ℝ) :=
    (le_div_iff₀ hMr).2 (by simpa only [mul_comm] using hgain)
  have hr' := hr.trans (div_le_div_of_nonneg_right hCard hMr.le)
  simpa only [mul_comm] using (le_div_iff₀ hMr).mp hr'

-- A common positive tolerance for the finitely many nonzero mesh rates.
private theorem mesh_nice_estimate {s rho : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hrho : 0 < rho)
    (J : ℕ) (hJ : 0 < J) :
    ∃ eta : ℝ, 0 < eta ∧ ∃ N0 : ℕ,
      ∀ j : ℕ, 0 < j → j ≤ J → ∀ N ≥ N0,
      ∀ (P T : Finset DyadicCellAddress) (M : ℕ), 0 < M →
      (∀ p ∈ P, OSUnitCell N p) →
      IsDyadicNonconcentrated N (fwMeshRate J j)
        ((2 : ℝ) ^ (eta * (N : ℝ))) P →
      OSNice N s ((2 : ℝ) ^ (eta * (N : ℝ))) M P T →
      (M : ℝ) * (2 : ℝ) ^
        ((renWangExponent s (fwMeshRate J j)-rho) * (N : ℝ)) ≤ T.card := by
  classical
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hrate (j : Fin J) :
      0 < fwMeshRate J (j.val+1) ∧ fwMeshRate J (j.val+1) ≤ 2 := by
    have hj : ((j.val+1 : ℕ) : ℝ) ≤ (J : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt j.isLt
    unfold fwMeshRate
    exact ⟨by positivity, (div_le_iff₀ hJr).2 (by linarith only [hj])⟩
  have hQ := fun j : Fin J =>
    fw_rw_qualitative_nice hs hs1 (hrate j).1 (hrate j).2 hrho
  choose ef hef nf hnf using hQ
  let F : Finset (Fin J) := univ
  have hF : F.Nonempty := ⟨⟨0, hJ⟩, by simp [F]⟩
  let eta := F.inf' hF ef
  let N0 := F.sup nf
  have heta : 0 < eta := (lt_inf'_iff hF).mpr (fun j _ => hef j)
  refine ⟨eta, heta, N0, ?_⟩
  intro j hj hjJ N hN P T M hM hunit hP hNice
  let i : Fin J := ⟨j-1, by omega⟩
  have hi : i.val+1 = j := by dsimp only [i]; omega
  have hiF : i ∈ F := by simp [F]
  have he : eta ≤ ef i := inf'_le _ hiF
  have hn : nf i ≤ N := (le_sup hiF).trans hN
  have hC : (2 : ℝ) ^ (eta * (N : ℝ)) ≤
      (2 : ℝ) ^ (ef i * (N : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg N))
  have hP' : IsDyadicNonconcentrated N (fwMeshRate J (i.val+1))
      ((2 : ℝ) ^ (ef i * (N : ℝ))) P := by
    rw [hi]
    exact hP.mono_const hC
  have hNice' : OSNice N s ((2 : ℝ) ^ (ef i * (N : ℝ))) M P T := by
    intro p hp
    obtain ⟨S, hST, hS, hcard, hmeet⟩ := hNice p hp
    exact ⟨S, hST, hS.mono_const hC, hcard, hmeet⟩
  simpa only [hi] using hnf i N hn P T M hM hunit hP' hNice'

-- The fixed reference constant and every possible block-product loss
-- are simultaneously absorbed in an arbitrarily small exponential.
private theorem split_polynomial_absorption (J G : ℕ) {kappa : ℝ}
    (hkappa : 0 < kappa) :
    ∃ N0 : ℕ, ∀ N ≥ N0, ∀ B ≤ J+1,
      (2 : ℝ)^(2*G) * fwSplitLoss N ^ B ≤
        (2 : ℝ)^(kappa*(N : ℝ)) := by
  obtain ⟨N0, hpoly⟩ := os_poly_le_exp (100*(J+1)) (2*G) hkappa
  refine ⟨N0, ?_⟩
  intro N hN B hB
  have hx : 1 ≤ (N : ℝ)+2 := by
    linarith only [Nat.cast_nonneg (α := ℝ) N]
  have hL : 1 ≤ fwSplitLoss N := by
    unfold fwSplitLoss
    calc
      1 = ((N : ℝ)+2)^0 := by simp
      _ ≤ ((N : ℝ)+2)^100 := pow_le_pow_right₀ hx (by decide)
  have hbase : (N : ℝ)+2 ≤ (2 : ℝ)^25*(2*(N : ℝ)+5) := by
    calc
      _ ≤ 2*(N : ℝ)+5 := by linarith only [Nat.cast_nonneg (α := ℝ) N]
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)
  calc
    _ ≤ (2 : ℝ)^(2*G) * fwSplitLoss N ^ (J+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hB) (by positivity)
    _ = ((N : ℝ)+2)^(100*(J+1)) * (2 : ℝ)^(2*G) := by
      unfold fwSplitLoss
      rw [pow_mul ((N : ℝ)+2) 100 (J+1)]
      ring
    _ ≤ ((2 : ℝ)^25*(2*(N : ℝ)+5))^(100*(J+1)) * (2 : ℝ)^(2*G) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hbase _) (by positivity)
    _ ≤ _ := hpoly N hN

-- Multiply local lower bounds and cancel the positive product of
-- fibre sizes against the cross-multiplied multiscale inequality.
private theorem incidence_product_bound {B M : ℕ} {L Z : ℝ}
    (Ti : ℕ → Finset DyadicCellAddress) (Mi : ℕ → ℕ) (g : ℕ → ℝ)
    (hMi : ∀ i < B, 0 < Mi i)
    (hgain : ∀ i < B, (Mi i : ℝ) * (2 : ℝ)^(g i) ≤ ((Ti i).card : ℝ))
    (hprod : (M : ℝ) * (∏ i ∈ range B, ((Ti i).card : ℝ)) ≤
      L * Z * (∏ i ∈ range B, (Mi i : ℝ))) :
    (M : ℝ) * (2 : ℝ)^(∑ i ∈ range B, g i) ≤ L * Z := by
  let X : ℝ := ∏ i ∈ range B, (Mi i : ℝ)
  have hX : 0 < X := by
    unfold X
    exact Finset.prod_pos (fun i hi => by exact_mod_cast hMi i (mem_range.mp hi))
  have hLocal :
      (∏ i ∈ range B, (Mi i : ℝ) * (2 : ℝ)^(g i)) ≤
        ∏ i ∈ range B, ((Ti i).card : ℝ) :=
    Finset.prod_le_prod₀ (fun i _ => by positivity)
      (fun i hi => hgain i (mem_range.mp hi))
  rw [Finset.prod_mul_distrib,
    ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)] at hLocal
  have hcross : ((M : ℝ) * (2 : ℝ)^(∑ i ∈ range B, g i)) * X ≤
      (L * Z) * X := calc
    _ = (M : ℝ) * (X * (2 : ℝ)^(∑ i ∈ range B, g i)) := by ring
    _ ≤ (M : ℝ) * (∏ i ∈ range B, ((Ti i).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hLocal (Nat.cast_nonneg M)
    _ ≤ _ := hprod
  exact le_of_mul_le_mul_right hcross hX

/-- Point-robust Ren–Wang incidence estimate. The point concentration
constant `CP ≥ 1` is arbitrary and is paid with coefficient one on the
logarithmic scale, while the tube concentration tolerance and precision
threshold are chosen independently of `CP`. The gain is the full
Ren–Wang exponent, including the two endpoint ranges.

This is the asymmetric multiscale strengthening of Ren–Wang,
arXiv:2308.08819, Theorem 4.1, using Proposition 6.7 (Orponen–Shmerkin,
arXiv:2106.03338v3, Proposition 5.2) and the lower branching profile.
It is the geometric estimate for the replacement proof of
Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7, equation (14).
No arbitrary-tube-constant strengthening is asserted. -/
theorem rw_point_robust
    {s t loss : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (ht : 0 < t) (ht2 : t ≤ 2) (hloss : 0 < loss) :
    ∃ eta : ℝ, 0 < eta ∧ ∃ N0 : ℕ, ∀ N ≥ N0,
      ∀ CP : ℝ, 1 ≤ CP →
      ∀ (P T : Finset DyadicCellAddress) (M : ℕ), 0 < M →
      (∀ p ∈ P, OSUnitCell N p) →
      IsDyadicNonconcentrated N t CP P →
      OSNice N s ((2 : ℝ) ^ (eta * (N : ℝ))) M P T →
      (M : ℝ) * (2 : ℝ) ^
        ((renWangExponent s t-loss) * (N : ℝ)) ≤
        CP * (T.card : ℝ) := by
  classical
  let d : ℝ := loss/8
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨J, hJlarge⟩ := exists_nat_gt (2/d)
  have hJr : 0 < (J : ℝ) := lt_trans (by positivity) hJlarge
  have hJ : 0 < J := by exact_mod_cast hJr
  have hmesh : 2/(J : ℝ) ≤ d := by
    apply (div_le_iff₀ hJr).2
    have h := (div_lt_iff₀ hd).1 hJlarge
    linarith only [h]
  let tau : ℝ := d/((J : ℝ)+1)
  have htau : 0 < tau := by dsimp only [tau]; positivity
  have htauEq : ((J : ℝ)+1)*tau = d := by
    calc
      _ = tau*((J : ℝ)+1) := mul_comm _ _
      _ = _ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨G, Nref, -, -, hReference⟩ :=
    fw_reference_blocks d hd J hJ hs.le hs1 ht.le ht2
  obtain ⟨etaStar, hetaStar, Nstar, hQual⟩ :=
    mesh_nice_estimate hs hs1 hd J hJ
  let eta : ℝ := tau*etaStar/4
  have heta : 0 < eta := by dsimp only [eta]; positivity
  let kappa : ℝ := min eta (loss/2)
  have hkappa : 0 < kappa := lt_min heta (by positivity)
  obtain ⟨Npoly, hPoly⟩ := split_polynomial_absorption J G hkappa
  obtain ⟨Nlong, hlongThreshold⟩ := exists_nat_gt ((Nstar : ℝ)/tau)
  refine ⟨eta, heta, max Nref (max Npoly Nlong), ?_⟩
  intro N hN CP hCP P T M hM hunit hP hNice
  have hNref : Nref ≤ N := le_of_max_le_left hN
  have hNpoly : Npoly ≤ N := le_of_max_le_left (le_of_max_le_right hN)
  have hNlong : Nlong ≤ N := le_of_max_le_right (le_of_max_le_right hN)
  have hNr : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hNlongR : (Nlong : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNlong
  have hStarN : (Nstar : ℝ) ≤ tau*(N : ℝ) := calc
    _ ≤ (Nlong : ℝ)*tau := ((div_lt_iff₀ htau).1 hlongThreshold).le
    _ ≤ (N : ℝ)*tau := mul_le_mul_of_nonneg_right hNlongR htau.le
    _ = _ := mul_comm _ _
  obtain ⟨U, hUP, B, a, Bf, q, hUne, hB, hBJ, ha, ha0, haB,
      hstep, hU, hbetween, hHull⟩ :=
    hReference N hNref P CP hCP hunit hP
  let len : ℕ → ℕ := fun i => a (i+1)-a i
  let v : ℕ → ℝ := fun i => fwMeshRate J (q i)
  have hv (i : ℕ) (hi : i < B) : 0 ≤ v i ∧ v i ≤ 2 := by
    have hq : (q i : ℝ) ≤ (J : ℝ) := by exact_mod_cast (hstep i hi).2
    dsimp only [v, fwMeshRate]
    exact ⟨by positivity, (div_le_iff₀ hJr).2 (by linarith only [hq])⟩
  have hLen : (∑ i ∈ range B, (len i : ℝ)) = (N : ℝ) := calc
    _ = ∑ i ∈ range B, ((a (i+1) : ℝ)-(a i : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Nat.cast_sub (ha (Nat.le_succ i))
    _ = (a B : ℝ)-(a 0 : ℝ) :=
      Finset.sum_range_sub (fun i => (a i : ℝ)) B
    _ = _ := by simp only [ha0, haB, Nat.cast_zero, sub_zero]
  let CR : ℝ := (2 : ℝ)^(2*G)
  let CT : ℝ := (2 : ℝ)^(eta*(N : ℝ))
  have hCR : 1 ≤ CR := by
    dsimp only [CR]
    simpa only [pow_zero] using
      (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (Nat.zero_le (2*G)))
  have hCT : 1 ≤ CT :=
    Real.one_le_rpow one_le_two (mul_nonneg heta.le hNr)
  have hNiceU : OSNice N s CT M U T := fun p hp => hNice p (hUP hp)
  obtain ⟨Pi, Ti, Mi, hLocal, hProduct⟩ :=
    fw_multiscale_product (R := 1) hB hM a Bf v ha ha0 haB
      (fun i hi => (hstep i hi).1) hv hs1 hCT hCR le_rfl
      U U T hUne (fun p hp => hunit p (hUP hp)) (by exact Subset.rfl)
      (by simp) hU hbetween hNiceU
  -- All polynomial factors are bounded independently of the input CP.
  have hPolyCR : CR * fwSplitLoss N ^ B ≤ (2 : ℝ)^(kappa*(N : ℝ)) :=
    hPoly N hNpoly B hBJ
  have hPolyB : fwSplitLoss N ^ B ≤ (2 : ℝ)^(kappa*(N : ℝ)) :=
    (le_mul_of_one_le_left
      (show 0 ≤ fwSplitLoss N ^ B by unfold fwSplitLoss; positivity)
      hCR).trans hPolyCR
  have hEtaPow : (2 : ℝ)^(kappa*(N : ℝ)) ≤ (2 : ℝ)^(eta*(N : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hNr)
  have hPolyLoss : fwSplitLoss N ^ B ≤ (2 : ℝ)^(loss/2*(N : ℝ)) :=
    hPolyB.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hNr))
  have hPCap : CR * 1 * fwSplitLoss N ^ B ≤ (2 : ℝ)^(eta*(N : ℝ)) := by
    simpa only [mul_one] using hPolyCR.trans hEtaPow
  have hTCap : CT * fwSplitLoss N ^ B ≤ (2 : ℝ)^((2*eta)*(N : ℝ)) := calc
    _ ≤ CT * (2 : ℝ)^(eta*(N : ℝ)) :=
      mul_le_mul_of_nonneg_left (hPolyB.trans hEtaPow) (by positivity)
    _ = _ := by
      dsimp only [CT]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
  -- Charge a uniform tau*N per block; this avoids a separate filtered
  -- sum over the short blocks. Zero-rate blocks are also covered.
  let g : ℕ → ℝ := fun i =>
    (renWangExponent s (v i)-d)*(len i : ℝ)-tau*(N : ℝ)
  have hLocalBound (i : ℕ) (hi : i < B) :
      (Mi i : ℝ)*(2 : ℝ)^(g i) ≤ ((Ti i).card : ℝ) := by
    obtain ⟨hPine, hMi, hUi, hPi, hTi⟩ := hLocal i hi
    have htriv : (Mi i : ℝ) ≤ ((Ti i).card : ℝ) := by
      obtain ⟨p, hp⟩ := hPine
      obtain ⟨F, hFT, -, hFcard, -⟩ := hTi p hp
      rw [← hFcard]
      exact_mod_cast Finset.card_le_card hFT
    have hsmall (he : g i ≤ 0) :
        (Mi i : ℝ)*(2 : ℝ)^(g i) ≤ ((Ti i).card : ℝ) := calc
      _ ≤ (Mi i : ℝ)*(2 : ℝ)^(0 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le one_le_two he) (Nat.cast_nonneg _)
      _ = (Mi i : ℝ) := by simp
      _ ≤ _ := htriv
    have hlen0 : 0 ≤ (len i : ℝ) := Nat.cast_nonneg _
    have hdebit : 0 ≤ d*(len i : ℝ) := mul_nonneg hd.le hlen0
    have htauN : 0 ≤ tau*(N : ℝ) := mul_nonneg htau.le hNr
    by_cases hq : q i = 0
    · have hz : v i = 0 := by simp [v, fwMeshRate, hq]
      have hzero : renWangExponent s (v i) = 0 := by
        rw [hz, renWangExponent]
        exact min_eq_left (le_min (by linarith only [hs]) (by norm_num))
      apply hsmall
      dsimp only [g]
      rw [hzero]
      linarith only [hdebit, htauN]
    by_cases hlong : tau*(N : ℝ) ≤ (len i : ℝ)
    · have hNlocal : Nstar ≤ len i := by
        exact_mod_cast hStarN.trans hlong
      have hLongExp : 2*eta*(N : ℝ) ≤ etaStar*(len i : ℝ) := calc
        _ ≤ etaStar*(tau*(N : ℝ)) := by
          dsimp only [eta]
          nlinarith only [show 0 ≤ etaStar*(tau*(N : ℝ)) by positivity]
        _ ≤ _ := mul_le_mul_of_nonneg_left hlong hetaStar.le
      have hPointExp : eta*(N : ℝ) ≤ etaStar*(len i : ℝ) := by
        nlinarith only [hLongExp, mul_nonneg heta.le hNr]
      have hPCap' : CR * 1 * fwSplitLoss N ^ B ≤
          (2 : ℝ)^(etaStar*(len i : ℝ)) :=
        hPCap.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hPointExp)
      have hTCap' : CT * fwSplitLoss N ^ B ≤
          (2 : ℝ)^(etaStar*(len i : ℝ)) :=
        hTCap.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hLongExp)
      have hPi' : IsDyadicNonconcentrated (len i) (v i)
          ((2 : ℝ)^(etaStar*(len i : ℝ))) (Pi i) := hPi.mono_const hPCap'
      have hTi' : OSNice (len i) s ((2 : ℝ)^(etaStar*(len i : ℝ)))
          (Mi i) (Pi i) (Ti i) := by
        intro p hp
        obtain ⟨F, hFT, hF, hcard, hmeet⟩ := hTi p hp
        exact ⟨F, hFT, hF.mono_const hTCap', hcard, hmeet⟩
      have hlocalGain := hQual (q i) (Nat.pos_of_ne_zero hq) (hstep i hi).2
        (len i) hNlocal (Pi i) (Ti i) (Mi i) hMi hUi hPi' hTi'
      have hE : g i ≤ (renWangExponent s (v i)-d)*(len i : ℝ) :=
        sub_le_self _ htauN
      exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le one_le_two hE)
        (Nat.cast_nonneg (Mi i))).trans hlocalGain
    · have hshort : (len i : ℝ) < tau*(N : ℝ) := lt_of_not_ge hlong
      have hPhi : renWangExponent s (v i) ≤ 1 :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hlenPhi := mul_le_mul_of_nonneg_right hPhi hlen0
      apply hsmall
      dsimp only [g]
      linarith only [hlenPhi, hdebit, hshort]
  have hRatio : (M : ℝ)*(2 : ℝ)^(∑ i ∈ range B, g i) ≤
      fwSplitLoss N ^ B * (T.card : ℝ) :=
    incidence_product_bound Ti Mi g (fun i hi => (hLocal i hi).2.1)
      hLocalBound hProduct
  have hSum : (∑ i ∈ range B, g i) =
      (∑ i ∈ range B, (len i : ℝ)*renWangExponent s (v i)) -
        d*(N : ℝ) - (B : ℝ)*(tau*(N : ℝ)) := calc
    _ = ∑ i ∈ range B,
        ((len i : ℝ)*renWangExponent s (v i)-d*(len i : ℝ)-tau*(N : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp only [g]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hLen]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hBJr : (B : ℝ) ≤ (J : ℝ)+1 := by exact_mod_cast hBJ
  have hBtau : (B : ℝ)*tau ≤ d := by
    rw [← htauEq]
    exact mul_le_mul_of_nonneg_right hBJr htau.le
  have hBudget : d + 2/(J : ℝ) + d + (B : ℝ)*tau ≤ loss/2 := by
    dsimp only [d] at hmesh hBtau ⊢
    linarith only [hmesh, hBtau]
  have hGain :
      (renWangExponent s t-loss/2)*(N : ℝ)-Real.logb 2 CP ≤
        ∑ i ∈ range B, g i := by
    change (renWangExponent s t-d-2/(J : ℝ))*(N : ℝ)-Real.logb 2 CP ≤
      ∑ i ∈ range B, (len i : ℝ)*renWangExponent s (v i) at hHull
    rw [hSum]
    have hbN := mul_le_mul_of_nonneg_right hBudget hNr
    nlinarith only [hHull, hbN]
  -- Pay the original point defect once, and cancel the exponential
  -- allowance reserved for the polynomial multiscale loss.
  have hCP0 : 0 < CP := lt_of_lt_of_le zero_lt_one hCP
  have hCPpow : (2 : ℝ)^(Real.logb 2 CP) = CP :=
    Real.rpow_logb (by norm_num) (by norm_num) hCP0
  have hExp : (renWangExponent s t-loss)*(N : ℝ) + loss/2*(N : ℝ) ≤
      Real.logb 2 CP + ∑ i ∈ range B, g i := by
    linarith only [hGain]
  have hPow :
      (2 : ℝ)^((renWangExponent s t-loss)*(N : ℝ)) *
        (2 : ℝ)^(loss/2*(N : ℝ)) ≤
      CP*(2 : ℝ)^(∑ i ∈ range B, g i) := calc
    _ = (2 : ℝ)^((renWangExponent s t-loss)*(N : ℝ)+loss/2*(N : ℝ)) :=
      (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ (2 : ℝ)^(Real.logb 2 CP+∑ i ∈ range B, g i) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hExp
    _ = _ := by rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), hCPpow]
  have hcross :
      ((M : ℝ)*(2 : ℝ)^((renWangExponent s t-loss)*(N : ℝ))) *
        (2 : ℝ)^(loss/2*(N : ℝ)) ≤
      (CP*(T.card : ℝ))*(2 : ℝ)^(loss/2*(N : ℝ)) := calc
    _ = (M : ℝ)*((2 : ℝ)^((renWangExponent s t-loss)*(N : ℝ)) *
          (2 : ℝ)^(loss/2*(N : ℝ))) := by ring
    _ ≤ (M : ℝ)*(CP*(2 : ℝ)^(∑ i ∈ range B, g i)) :=
      mul_le_mul_of_nonneg_left hPow (Nat.cast_nonneg M)
    _ = CP*((M : ℝ)*(2 : ℝ)^(∑ i ∈ range B, g i)) := by ring
    _ ≤ CP*(fwSplitLoss N ^ B*(T.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hRatio hCP0.le
    _ ≤ CP*((2 : ℝ)^(loss/2*(N : ℝ))*(T.card : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hPolyLoss (Nat.cast_nonneg _)) hCP0.le
    _ = _ := by ring
  exact le_of_mul_le_mul_right hcross (by positivity)

end
end Kolmogorov.PointToSet
