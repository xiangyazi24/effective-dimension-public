/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicAddressNonsaturation
import EffectiveDimension.Projections.DyadicAncestorBarrier

/-! # Csörnyei–Stull Proposition 3.4 via saturated ancestors -/

namespace Kolmogorov.PointToSet

private theorem chartAddress_eq_cubeAddress (n : ℕ) (z : PlanePoint) :
    FrostmanDyadic.coord n z = dyadicCubeAddress n z := by
  funext i
  unfold FrostmanDyadic.coord dyadicCubeAddress FrostmanDyadic.side
  rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]

private theorem padding_le_twice_log (d n : ℕ) :
    (dyadicBudgetPadding d n:ℝ) ≤ 2*(d:ℝ)*Real.logb 2 ((n:ℝ)+2) := by
  have h₂ : (2:ℝ) ≤ (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h₁ : 1 ≤ Real.logb 2 ((n:ℝ)+2) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h₂
  have hlog : (Nat.log 2 (n+1):ℝ) ≤ Real.logb 2 ((n:ℝ)+2) := by
    apply (Real.natLog_le_logb (n+1) 2).trans
    push_cast
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hlen : ((natBits (n+1)).length:ℝ) ≤ (Nat.log 2 (n+1):ℝ)+1 := by
    exact_mod_cast length_natBits_le_log (n+1)
  have hh : ((natBits (n+1)).length:ℝ) ≤ 2*Real.logb 2 ((n:ℝ)+2) := by
    linarith
  unfold dyadicBudgetPadding
  rw [Nat.cast_mul]
  calc
    _ ≤ (d:ℝ)*(2*Real.logb 2 ((n:ℝ)+2)) :=
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d)
    _ = _ := by ring

/-- The saturated-ancestor proof gives polynomial losses in n, with
exactly one copy of the advice length in each conclusion. -/
theorem dyadic_complexity_profile_polynomial
    (A : Set ℕ) (z : PlanePoint) (R : BitString → BitString → Prop)
    (hR : IsUniformlyEnumerableFamily A R) (t : ℝ) (ht : 0 < t)
    (hdim : ∃ N₀ : ℕ, ∀ n ≥ N₀,
      t*(n:ℝ) ≤ (oracleComplexity A (dyadicCellWord n (FrostmanDyadic.coord n z)):ℝ)) :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ (w : BitString) (P : Finset DyadicCellCode),
      IsNormalizedDyadicFamily n P → EnumeratesDyadicFamily R n w P →
      FrostmanDyadic.coord n z ∈ P →
      ∃ T : Finset DyadicCellCode, T ⊆ P ∧ FrostmanDyadic.coord n z ∈ T ∧
        (∀ m ≤ n, ∀ Q : DyadicCellCode,
          (dyadicDescendantCount (dyadicAddressFamily n T) m Q:ℝ) ≤
            (2:ℝ)^(B*Real.logb 2 ((n:ℝ)+2) + w.length) *
              (2:ℝ)^(-t*(m:ℝ))*(T.card:ℝ)) ∧
        (2:ℝ)^((oracleComplexity A (dyadicCellWord n (FrostmanDyadic.coord n z)):ℝ) -
          C*Real.logb 2 ((n:ℝ)+2) - w.length) ≤ (T.card:ℝ) := by
  obtain ⟨N₀,hD⟩ := hdim
  obtain ⟨d,N₁,_,hBarrier⟩ := exists_normalizedDyadicAncestor_nonsaturated A
  obtain ⟨C,hC,hAssemble⟩ :=
    exists_dyadicAddressSelection_of_nonsaturation A R hR N₀ d t ht.le
  let B := C+2*(d:ℝ)+2+t*N₀
  refine ⟨B,C,by dsimp [B]; positivity,hC,max 2 (max N₀ N₁),?_⟩
  intro n hN w P hP hEnum hQ
  let Q := FrostmanDyadic.coord n z
  have hn₂ : 2 ≤ n := (le_max_left _ _).trans hN
  have hn : 0 < n := by omega
  have hN₀ : N₀ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₁ : N₁ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hKn := hD n hN₀
  have hb : ⌊t*(n:ℝ)⌋₊ ≤ oracleComplexity A (dyadicCellWord n Q) := by
    have hf : (⌊t*(n:ℝ)⌋₊:ℝ) ≤ t*(n:ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast hf.trans hKn
  have hAnc (m : ℕ) (hm : m ≤ n) :
      dyadicAncestorAddress m n Q = FrostmanDyadic.coord m z := by
    dsimp [Q]
    rw [chartAddress_eq_cubeAddress,dyadicAncestorAddress_cubeAddress hm,
      ← chartAddress_eq_cubeAddress]
  have hNS : ∀ m, N₀ ≤ m → m ≤ n →
      ¬ dyadicBudgetSaturation A d (dyadicBudgetKey n
        (oracleComplexity A (dyadicCellWord n Q)) ⌊t*(n:ℝ)⌋₊ [])
        (pairCode (natBits m) (dyadicCellWord m (dyadicAncestorAddress m n Q))) := by
    intro m hm₀ hm
    apply hBarrier n m t Q hN₁ hn ht.le hm (hP Q hQ) hKn
    rw [hAnc m hm]
    exact hD m hm₀
  obtain ⟨T,hsub,hkeep,hsize,hcap⟩ := hAssemble n w P Q hn hP hEnum hQ hb hNS
  refine ⟨T,hsub,hkeep,?_,hsize⟩
  intro m hm U
  have hc := hcap m hm U
  have hlog : 1 ≤ Real.logb 2 ((n:ℝ)+2) := by
    have h₂ : (2:ℝ) ≤ (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h₂
  have hloss := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2+t*(N₀:ℝ) by positivity)
  change (ancestorFibreCard (fun m => dyadicAncestorAddress m n) m U T:ℝ) ≤ _
  refine hc.trans ?_
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  dsimp [B]
  nlinarith only [hloss,padding_le_twice_log d n]

private theorem scale_log_le_nat {n : ℕ} (hn : 2 ≤ n) :
    Real.logb 2 ((n:ℝ)+2) ≤ n := by
  have hpow : ∀ k : ℕ, 2 ≤ k → k+2 ≤ 2^k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk hi =>
      rw [pow_succ]
      omega
  apply (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr
  rw [Real.rpow_natCast]
  exact_mod_cast hpow n hn

/-- The literal normalized dyadic address formulation of Proposition 3.4.
The constants precede the precision, original advice, and input family. -/
theorem dyadic_complexity_profile
    (A : Set ℕ) (z : PlanePoint) (R : BitString → BitString → Prop)
    (hR : IsUniformlyEnumerableFamily A R) (ε t : ℝ) (hε : 0 < ε) (ht : 0 < t)
    (hdim : ∃ N₀ : ℕ, ∀ n ≥ N₀,
      t*(n:ℝ) ≤ (oracleComplexity A (dyadicCellWord n (FrostmanDyadic.coord n z)):ℝ)) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ (w : BitString) (P : Finset DyadicCellCode),
      IsNormalizedDyadicFamily n P → EnumeratesDyadicFamily R n w P →
      FrostmanDyadic.coord n z ∈ P →
      ∃ T : Finset DyadicCellCode, T ⊆ P ∧ FrostmanDyadic.coord n z ∈ T ∧
        (∀ m ≤ n, ∀ Q : DyadicCellCode,
          (dyadicDescendantCount (dyadicAddressFamily n T) m Q:ℝ) ≤
            (2:ℝ)^(C*ε*(n:ℝ) + w.length)*(2:ℝ)^(-t*(m:ℝ))*(T.card:ℝ)) ∧
        (2:ℝ)^((oracleComplexity A (dyadicCellWord n (FrostmanDyadic.coord n z)):ℝ) -
          (c/ε)*Real.logb 2 ((n:ℝ)+2) - w.length) ≤ (T.card:ℝ) := by
  obtain ⟨B,b,hB,hb,N,h⟩ := dyadic_complexity_profile_polynomial A z R hR t ht hdim
  refine ⟨B/ε,b*ε,by positivity,by positivity,max 2 N,?_⟩
  intro n hn w P hp he hq
  obtain ⟨T,hs,hq',hd,hc⟩ := h n ((le_max_right _ _).trans hn) w P hp he hq
  rw [mul_div_cancel_right₀ _ hε.ne']
  refine ⟨T,hs,hq',?_,hc⟩
  intro m hm Q
  refine (hd m hm Q).trans ?_
  rw [div_mul_cancel₀ _ hε.ne']
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact add_le_add_left (mul_le_mul_of_nonneg_left (scale_log_le_nat ((le_max_left _ _).trans hn))
    hB.le) _

end Kolmogorov.PointToSet
