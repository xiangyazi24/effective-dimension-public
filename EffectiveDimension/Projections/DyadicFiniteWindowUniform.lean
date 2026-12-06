/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicFiniteWindowProfile

namespace Kolmogorov.PointToSet

open scoped Computability

/-! # Uniform constants in the finite-window dyadic profile -/

private theorem windowChartAddress_eq_cube (n : ℕ) (z : PlanePoint) :
    FrostmanDyadic.coord n z = dyadicCubeAddress n z := by
  funext i
  unfold FrostmanDyadic.coord dyadicCubeAddress FrostmanDyadic.side
  rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]

private theorem windowLog_one_le (n : ℕ) : 1 ≤ Real.logb 2 ((n:ℝ)+2) := by
  rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by
    linarith [Nat.cast_nonneg (α:=ℝ) n])

private theorem windowPadding_le_log (d n : ℕ) :
    (dyadicBudgetPadding d n:ℝ) ≤ 2*(d:ℝ)*Real.logb 2 ((n:ℝ)+2) := by
  have hlog : (Nat.log 2 (n+1):ℝ) ≤ Real.logb 2 ((n:ℝ)+2) := by
    apply (Real.natLog_le_logb (n+1) 2).trans
    push_cast
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hlen : ((natBits (n+1)).length:ℝ) ≤ (Nat.log 2 (n+1):ℝ)+1 := by
    exact_mod_cast length_natBits_le_log (n+1)
  have hh : ((natBits (n+1)).length:ℝ) ≤ 2*Real.logb 2 ((n:ℝ)+2) := by
    linarith only [hlog,hlen,windowLog_one_le n]
  unfold dyadicBudgetPadding
  rw [Nat.cast_mul]
  calc
    _ ≤ (d:ℝ)*(2*Real.logb 2 ((n:ℝ)+2)) :=
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d)
    _ = _ := by ring

/-- The unconditional finite-window extraction, with both constants
chosen before the cutoff fraction. The logarithmic cardinality loss
is even independent of the cutoff fraction.
Csörnyei–Stull, Proposition 3.6. -/
theorem dyadic_finite_window_complexity_profile_uniform
    (A : Set ℕ) (z : PlanePoint) (R : BitString → BitString → Prop)
    (hR : IsUniformlyEnumerableFamily A R) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
        ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
          ∀ (w : BitString) (P : Finset DyadicCellCode),
          IsNormalizedDyadicFamily n P →
          EnumeratesDyadicFamily R n w P →
          FrostmanDyadic.coord n z ∈ P →
          let t := dyadicWindowSlope A z θ n
          ∃ T : Finset DyadicCellCode,
            T ⊆ P ∧ FrostmanDyadic.coord n z ∈ T ∧
            (∀ m ≤ n, ∀ Q : DyadicCellCode,
              (dyadicDescendantCount
                (dyadicAddressFamily n T) m Q : ℝ) ≤
                (2 : ℝ) ^ (C * θ * (n : ℝ) + (w.length : ℝ)) *
                  (2 : ℝ) ^ (-t * (m : ℝ)) * (T.card : ℝ)) ∧
            (2 : ℝ) ^
              ((oracleComplexity A
                (dyadicCellWord n (FrostmanDyadic.coord n z)) : ℝ) -
                c * Real.logb 2 ((n : ℝ) + 2) -
                (w.length : ℝ)) ≤ (T.card : ℝ) := by
  obtain ⟨d,N₁,_,hBarrier⟩ := exists_normalizedDyadicAncestor_nonsaturated A
  obtain ⟨B,hB,hB'⟩ := dyadicCell_conditional_complexity_linear A
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hR' : IsUniformlyEnumerableFamily A (dyadicWindowSelection A R hR d) :=
    uniformlyREIn_dyadicWindowSelection A R hR d
  obtain ⟨c,hc,hSize⟩ := dyadicCell_cardinality_lower_of_linear_profile A _ hR' B hB₀
  let C := 4*c+2*(d:ℝ)+4*B+2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,4*c,hC,by positivity,?_⟩
  intro θ hθ hθ₁
  obtain ⟨Nθ,_,hLogθ⟩ := exists_scale_log_le_fraction θ hθ
  refine ⟨max 2 (max N₁ Nθ),
    (by decide : 1 ≤ (2:ℕ)).trans (le_max_left _ _),?_⟩
  intro n hN w P hP hEnum hQ
  let Q := FrostmanDyadic.coord n z
  let a := oracleComplexity A (dyadicCellWord n Q)
  let t := dyadicWindowSlope A z θ n
  let b := ⌊t*(n:ℝ)⌋₊
  let k := ⌈θ*(n:ℝ)⌉₊
  have hn₂ : 2 ≤ n := (le_max_left _ _).trans hN
  have hn : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hn₂' : (2:ℝ) ≤ n := by exact_mod_cast hn₂
  have hN₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNθ : Nθ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have ht : 0 ≤ t := dyadicWindowSlope_nonneg A z θ n
  have hk : k ≤ n :=
    Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_right hθ₁ hnR.le)
  have hkpos : 0 < k := by
    by_contra! hh
    have hθn := Nat.ceil_le.mp (show k ≤ 0 by omega)
    have hpos := mul_pos hθ hnR
    norm_num at hθn
    exact (not_le_of_gt hpos) hθn
  have hKn : t*(n:ℝ) ≤ (a:ℝ) :=
    dyadicWindowSlope_mul_le_of_mem A z (dyadicComplexityWindow_top hθ₁ hn)
  have hb : b ≤ a := by
    have hf : (b:ℝ) ≤ t*(n:ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast hf.trans hKn
  have ha : (a:ℝ) ≤ B*((n:ℝ)+2) := hB' n Q [] (hP Q hQ)
  have hbL : (b:ℝ) ≤ B*((n:ℝ)+2) := (by exact_mod_cast hb : (b:ℝ) ≤ a).trans ha
  have hkL : (k:ℝ) ≤ B*((n:ℝ)+2) := calc
    _ ≤ (n:ℝ) := by exact_mod_cast hk
    _ ≤ 1*((n:ℝ)+2) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (by positivity)
  have htB : t ≤ 2*B := by
    apply le_of_mul_le_mul_right _ hnR
    have hmul := mul_le_mul_of_nonneg_left (show (n:ℝ)+2 ≤ 2*(n:ℝ) by linarith) hB₀
    nlinarith only [hKn,ha,hmul]
  have hAnc (m : ℕ) (hm : m ≤ n) :
      dyadicAncestorAddress m n Q = FrostmanDyadic.coord m z := by
    dsimp [Q]
    rw [windowChartAddress_eq_cube,dyadicAncestorAddress_cubeAddress hm,
      ← windowChartAddress_eq_cube]
  obtain ⟨T,hT,hnorm,henum,hcap,hretain⟩ :=
    exists_dyadicWindowSelectedFamily_spec A R hR k d n a b w
  have hQ' : Q ∈ dyadicBudgetInputFamily A R n a w := by
    classical
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · exact (mem_dyadicCellComplexityFiber A a n [] Q).mpr ⟨hP Q hQ,le_rfl⟩
    · exact (hEnum (dyadicCellWord n Q)).mpr (Finset.mem_image.mpr ⟨Q,hQ,rfl⟩)
  have hkeep : Q ∈ T := by
    apply hretain Q hQ'
    intro m hm₀ hm
    have hmW : m ∈ dyadicComplexityWindow θ n :=
      mem_dyadicComplexityWindow.mpr ⟨hkpos.trans_le hm₀,Nat.ceil_le.mp hm₀,hm⟩
    have hK := dyadicWindowSlope_mul_le_of_mem A z hmW
    have hno := hBarrier n m t Q hN₁ hn ht hm (hP Q hQ) hKn (by rw [hAnc m hm]; exact hK)
    rw [dyadicGreedyAncestor_cell,dyadicWindowCap_key,dyadicBudgetCap_key]
    have hh := (dyadicBudgetFibre_lt_cap_iff_not_saturation A d n a b m []
      (dyadicCellWord m (dyadicAncestorAddress m n Q))).mpr hno
    rw [dyadicBudgetCap_key] at hh
    exact hh
  have hbud (i : ℕ) (hi : i ∈ [a,b,k]) : (i:ℝ) ≤ B*((n:ℝ)+2) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact ha
    · exact hbL
    · exact hkL
  have hsize : (2:ℝ)^((a:ℝ)-4*c*Real.logb 2 ((n:ℝ)+2)-(w.length:ℝ)) ≤ (T.card:ℝ) := by
    have h := hSize n [a,b,k] w T Q hbud hnorm henum hkeep
    norm_num at h ⊢
    exact h
  dsimp only
  refine ⟨T,hT.trans (dyadicBudgetInputFamily_subset_of_enumerates A R n a w P hEnum hP),
    hkeep,?_,hsize⟩
  intro m hm U
  let L := Real.logb 2 ((n:ℝ)+2)
  have hL : 0 ≤ 4*c*L := mul_nonneg (by positivity) ((zero_le_one).trans (windowLog_one_le n))
  have hFN : (ancestorFibreCard (fun m => dyadicAncestorAddress m n) m U T:ℝ) ≤ T.card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset (fun y => dyadicAncestorAddress m n y = U) T)
  have hnormal := dyadicFibre_le_normalizedScale (q := b*m/n) (D := dyadicBudgetPadding d n)
    (cutoff := k) ht hL (Nat.cast_nonneg w.length) (dyadicScaledBudget_le hb hm)
    (dyadicSlope_sub_two_le_scaledFloor hn hm) hsize hFN (fun hm₀ => by
      have h := hcap m hm₀ hm U
      rw [dyadicWindowCap_key,dyadicBudgetCap_key] at h
      exact_mod_cast h)
  change (ancestorFibreCard (fun m => dyadicAncestorAddress m n) m U T:ℝ) ≤ _
  refine hnormal.trans ?_
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hθn : 1 ≤ θ*(n:ℝ) := (windowLog_one_le n).trans (hLogθ n hNθ)
  have hkθ : (k:ℝ) ≤ θ*(n:ℝ)+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ θ*(n:ℝ))).le
  have htK : t*(k:ℝ) ≤ 4*B*(θ*(n:ℝ)) := calc
    _ ≤ (2*B)*(k:ℝ) := mul_le_mul_of_nonneg_right htB (Nat.cast_nonneg k)
    _ ≤ (2*B)*(θ*(n:ℝ)+1) := mul_le_mul_of_nonneg_left hkθ (by positivity)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hθn hB₀]
  have hLog : L ≤ θ*(n:ℝ) := hLogθ n hNθ
  dsimp [C]
  change (w.length:ℝ)+4*c*L+(dyadicBudgetPadding d n:ℝ)+2+t*(k:ℝ)-t*(m:ℝ) ≤ _
  nlinarith only [windowPadding_le_log d n,htK,hθn,
    mul_le_mul_of_nonneg_left hLog (show 0 ≤ 4*c by positivity),
    mul_le_mul_of_nonneg_left hLog (show 0 ≤ 2*(d:ℝ) by positivity)]

end Kolmogorov.PointToSet
