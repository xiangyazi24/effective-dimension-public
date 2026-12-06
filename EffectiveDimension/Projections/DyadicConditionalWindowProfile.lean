/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicConditionalWindowSelection
import EffectiveDimension.Projections.DyadicConditionalBarrier
import EffectiveDimension.Projections.DyadicFiniteWindowProfile
import EffectiveDimension.Projections.DyadicCardinalityCoding

/-!
# Proposition 3.6, conditioned on the enumeration advice

Csörnyei–Stull, Proposition 3.6, in the form needed by Theorem 3.5.
In `dyadic_finite_window_complexity_profile` the family is enumerated with
advice `w`, and both the caps and the cardinality lower bound lose
`|w|` bits. In Theorem 3.5 the advice has linear length (it contains a
cell of the point), so that loss is fatal. Here every complexity is
conditioned on the advice itself: the window slope is the minimum of
`K^A(cell_m(z) | w) / m`, the caps are `2^{Cθn} 2^{-tm} |T|`, and the
size bound is `2^{K^A(cell_n(z) | w) - O(log n / θ)}`, with no `|w|`.
-/

namespace Kolmogorov.PointToSet

/-! ## The conditional window slope -/

/-- The finite minimum of conditional address complexity per bit of precision. -/
noncomputable def dyadicCondWindowSlope (A : Set ℕ) (w : BitString) (z : PlanePoint)
    (θ : ℝ) (n : ℕ) : ℝ := by
  classical
  let V := (dyadicComplexityWindow θ n).image (fun m =>
    (oraclePrefixComplexityNat A (dyadicCellWord m (FrostmanDyadic.coord m z)) w:ℝ) / (m:ℝ))
  exact if h : V.Nonempty then V.min' h else 0

/-- The conditional window slope is nonnegative. -/
theorem dyadicCondWindowSlope_nonneg (A : Set ℕ) (w : BitString) (z : PlanePoint)
    (θ : ℝ) (n : ℕ) : 0 ≤ dyadicCondWindowSlope A w z θ n := by
  classical
  dsimp only [dyadicCondWindowSlope]
  split
  · rename_i h
    have he := Finset.min'_mem _ h
    obtain ⟨m,_,hm⟩ := Finset.mem_image.mp he
    rw [← hm]
    positivity
  · exact le_rfl

/-- The conditional window slope times a window precision is at most the
conditional address complexity there. -/
theorem dyadicCondWindowSlope_mul_le_of_mem (A : Set ℕ) (w : BitString) (z : PlanePoint)
    {θ : ℝ} {n m : ℕ} (hm : m ∈ dyadicComplexityWindow θ n) :
    dyadicCondWindowSlope A w z θ n * (m:ℝ) ≤
      (oraclePrefixComplexityNat A (dyadicCellWord m (FrostmanDyadic.coord m z)) w:ℝ) := by
  classical
  dsimp only [dyadicCondWindowSlope]
  have hV := Finset.mem_image_of_mem
    (f := fun m => (oraclePrefixComplexityNat A
      (dyadicCellWord m (FrostmanDyadic.coord m z)) w:ℝ)/(m:ℝ)) hm
  rw [dite_eq_left (show _ from ⟨_,hV⟩)]
  exact (le_div_iff₀ (by exact_mod_cast (mem_dyadicComplexityWindow.mp hm).1)).mp
    (Finset.min'_le _ _ hV)

/-- For `θ ≤ 1` and `n > 0` the conditional window slope is attained. -/
theorem dyadicCondWindowSlope_eq_ratio (A : Set ℕ) (w : BitString) (z : PlanePoint)
    {θ : ℝ} {n : ℕ} (hθ : θ ≤ 1) (hn : 0 < n) :
    ∃ m ∈ dyadicComplexityWindow θ n, dyadicCondWindowSlope A w z θ n =
      (oraclePrefixComplexityNat A (dyadicCellWord m (FrostmanDyadic.coord m z)) w:ℝ)/(m:ℝ) := by
  classical
  dsimp only [dyadicCondWindowSlope]
  have ht := dyadicComplexityWindow_top hθ hn
  have hh := Finset.mem_image_of_mem
    (f := fun m => (oraclePrefixComplexityNat A
      (dyadicCellWord m (FrostmanDyadic.coord m z)) w:ℝ)/(m:ℝ)) ht
  have hV : ((dyadicComplexityWindow θ n).image (fun m =>
    (oraclePrefixComplexityNat A (dyadicCellWord m (FrostmanDyadic.coord m z)) w:ℝ)/(m:ℝ))).Nonempty :=
    ⟨_,hh⟩
  rw [dite_eq_left hV]
  obtain ⟨m,hm,he⟩ := Finset.mem_image.mp (Finset.min'_mem _ hV)
  exact ⟨m,hm,he.symm⟩

/-! ## Cardinality from conditional complexity -/

private theorem condScaleLog_one_le (n : ℕ) : 1 ≤ Real.logb 2 ((n:ℝ)+2) := by
  rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by
    linarith [Nat.cast_nonneg (α:=ℝ) n])

private theorem condNumeral_length_le
    (B : ℝ) (hB : 0 ≤ B) (n m : ℕ)
    (hm : (m : ℝ) ≤ B * ((n : ℝ) + 2)) :
    ((natBits m).length : ℝ) ≤
      Real.logb 2 (B + 1) + Real.logb 2 ((n : ℝ) + 2) + 1 := by
  have hbits : ((natBits m).length : ℝ) ≤ Real.logb 2 ((m : ℝ) + 1) + 1 :=
    length_bits_le_logb_add_one m
  have hn : 1 ≤ (n : ℝ) + 2 := by
    linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
  have hlog : Real.logb 2 ((m : ℝ) + 1) ≤
      Real.logb 2 (B + 1) + Real.logb 2 ((n : ℝ) + 2) := by
    calc
      Real.logb 2 ((m : ℝ) + 1) ≤ Real.logb 2 ((B + 1) * ((n : ℝ) + 2)) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
        nlinarith only [hm, hn]
      _ = Real.logb 2 (B + 1) + Real.logb 2 ((n : ℝ) + 2) :=
        Real.logb_mul (by positivity) (by positivity)
  linarith only [hbits, hlog]

private theorem logb_succ_le_self (N : ℕ) : Real.logb 2 ((N:ℝ)+1) ≤ N := by
  have h : ((N:ℝ)+1) ≤ (2:ℝ)^N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
  calc Real.logb 2 ((N:ℝ)+1) ≤ Real.logb 2 ((2:ℝ)^N) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h
    _ = N := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2), mul_one]

private theorem comp_condProfPair {X : Type} [Primcodable X] {f g : X → BitString}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => pairCode (f x) (g x)) :=
  Computable.comp (f := fun z : BitString × BitString => pairCode z.1 z.2)
    (g := fun x => (f x, g x)) pairCode_computable (hf.pair hg)

/-- Rebuild a three-number window profile from the advice and a packed triple. -/
private def condProfilePack (y : BitString) : BitString :=
  pairCode (natBits 3) (pairCode (decodeFirst (decodeSecond y))
    (pairCode (decodeFirst (decodeSecond (decodeSecond y)))
      (pairCode (decodeSecond (decodeSecond (decodeSecond y))) (decodeFirst y))))

private theorem comp_condProfilePack : Computable condProfilePack := by
  have h1 : Computable (fun y : BitString => decodeSecond y) := decodeSecond_computable
  have h2 := decodeSecond_computable.comp h1
  have h3 := decodeSecond_computable.comp h2
  have h := comp_condProfPair (Computable.const (natBits 3))
    (comp_condProfPair (decodeFirst_computable.comp h1)
      (comp_condProfPair (decodeFirst_computable.comp h2)
        (comp_condProfPair h3 decodeFirst_computable)))
  exact h

private theorem condProfilePack_pair (a b k : ℕ) (w : BitString) :
    condProfilePack (pairCode w (pairCode (natBits a) (pairCode (natBits b) (natBits k)))) =
      dyadicProfileAdvice [a,b,k] w := by
  have h3 : (natBits [a,b,k].length) = natBits 3 := rfl
  simp only [condProfilePack, dyadicProfileAdvice, List.foldr_cons, List.foldr_nil,
    decodeFirst_pairCode, decodeSecond_pairCode, h3]

/-- A cell of a normalized family enumerated with a three-number profile
and advice `w` has conditional complexity, given `w`, at most the
logarithm of the family size plus a logarithmic loss. The advice length
is not charged. -/
theorem dyadicCell_condCardinality_lower_three
    (A : Set ℕ) (R : BitString → BitString → Prop)
    (hR : IsUniformlyEnumerableFamily A R) (B : ℝ) (hB : 0 ≤ B) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (n a b k : ℕ) (w : BitString) (T : Finset DyadicCellCode) (Q : DyadicCellCode),
        (a : ℝ) ≤ B * ((n : ℝ) + 2) → (b : ℝ) ≤ B * ((n : ℝ) + 2) →
        (k : ℝ) ≤ B * ((n : ℝ) + 2) →
        IsNormalizedDyadicFamily n T →
        EnumeratesDyadicFamily R n (dyadicProfileAdvice [a,b,k] w) T → Q ∈ T →
        (2 : ℝ) ^ ((oraclePrefixComplexityNat A (dyadicCellWord n Q) w : ℝ) -
          c * Real.logb 2 ((n : ℝ) + 2)) ≤ (T.card : ℝ) := by
  obtain ⟨c₁, hc₁, hcard⟩ := dyadicCell_conditional_cardinality A R hR
  obtain ⟨c₂, hrem⟩ := oracle_conditional_remove_short_info A
  obtain ⟨c₃, hmap⟩ := oracle_condition_map_le A condProfilePack comp_condProfilePack
  obtain ⟨c₄, hlit⟩ := oracleComplexity_le_length_add_log A
  have hlogB : 0 ≤ Real.logb 2 (B + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith only [hB])
  let c := c₁ + c₂ + c₃ + max c₄ 0 + 15 * Real.logb 2 (B + 1) + 50
  refine ⟨c, by positivity, ?_⟩
  intro n a b k w T Q ha hb hk hT hE hQ
  let L := Real.logb 2 ((n : ℝ) + 2)
  have hL : 1 ≤ L := condScaleLog_one_le n
  let x := dyadicCellWord n Q
  let v := dyadicProfileAdvice [a,b,k] w
  let k3 := pairCode (natBits a) (pairCode (natBits b) (natBits k))
  have h₁ : (oraclePrefixComplexityNat A x v : ℝ) ≤
      Real.logb 2 (T.card : ℝ) + 4 * L + c₁ := hcard n v T Q hT hE hQ
  have h₂ : (oraclePrefixComplexityNat A x w : ℝ) ≤
      (oraclePrefixComplexityNat A x (pairCode w k3) : ℝ) + (oracleComplexity A k3 : ℝ) + c₂ := by
    exact_mod_cast hrem x w k3
  have h₃ : (oraclePrefixComplexityNat A x (pairCode w k3) : ℝ) ≤
      (oraclePrefixComplexityNat A x v : ℝ) + c₃ := by
    have h := hmap x (pairCode w k3)
    rw [condProfilePack_pair] at h
    exact_mod_cast h
  have h₄ : (oracleComplexity A k3 : ℝ) ≤
      (k3.length : ℝ) + 2 * Real.logb 2 ((k3.length : ℝ) + 1) + c₄ := hlit k3
  have h₅ : Real.logb 2 ((k3.length : ℝ) + 1) ≤ (k3.length : ℝ) := logb_succ_le_self _
  have hlen : (k3.length : ℝ) =
      2 * ((natBits a).length : ℝ) + 2 * ((natBits b).length : ℝ) +
        ((natBits k).length : ℝ) + 2 := by
    simp only [k3, length_pairCode]
    push_cast
    ring
  have hna := condNumeral_length_le B hB n a ha
  have hnb := condNumeral_length_le B hB n b hb
  have hnk := condNumeral_length_le B hB n k hk
  have hK : (oraclePrefixComplexityNat A x w : ℝ) ≤ Real.logb 2 (T.card : ℝ) + c * L := by
    have hm := le_max_left c₄ 0
    have hS0 : 0 ≤ c₁ + (c₂:ℝ) + (c₃:ℝ) + max c₄ 0 + 15 * Real.logb 2 (B + 1) := by positivity
    have habsorb : 0 ≤ (c₁ + (c₂:ℝ) + (c₃:ℝ) + max c₄ 0 + 15 * Real.logb 2 (B + 1)) * (L - 1) :=
      mul_nonneg hS0 (by linarith only [hL])
    have hcL : c * L = (c₁ + (c₂:ℝ) + (c₃:ℝ) + max c₄ 0 + 15 * Real.logb 2 (B + 1)) * (L - 1) +
        (c₁ + (c₂:ℝ) + (c₃:ℝ) + max c₄ 0 + 15 * Real.logb 2 (B + 1)) + 50 * L := by
      dsimp only [c]; ring
    rw [hcL]
    linarith only [h₁, h₂, h₃, h₄, h₅, hlen, hna, hnb, hnk, habsorb, hm, hL]
  have hcardpos : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨Q, hQ⟩)
  apply (Real.le_logb_iff_rpow_le (by norm_num) hcardpos).mp
  linarith only [hK]

/-! ## Proposition 3.6, conditional form -/

private theorem condChartAddress_eq_cube (n : ℕ) (z : PlanePoint) :
    FrostmanDyadic.coord n z = dyadicCubeAddress n z := by
  funext i
  unfold FrostmanDyadic.coord dyadicCubeAddress FrostmanDyadic.side
  rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]

private theorem condPadding_le_log (d n : ℕ) :
    (dyadicBudgetPadding d n:ℝ) ≤ 2*(d:ℝ)*Real.logb 2 ((n:ℝ)+2) := by
  have hlog : (Nat.log 2 (n+1):ℝ) ≤ Real.logb 2 ((n:ℝ)+2) := by
    apply (Real.natLog_le_logb (n+1) 2).trans
    push_cast
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hlen : ((natBits (n+1)).length:ℝ) ≤ (Nat.log 2 (n+1):ℝ)+1 := by
    exact_mod_cast length_natBits_le_log (n+1)
  have hh : ((natBits (n+1)).length:ℝ) ≤ 2*Real.logb 2 ((n:ℝ)+2) := by
    linarith only [hlog,hlen,condScaleLog_one_le n]
  unfold dyadicBudgetPadding
  rw [Nat.cast_mul]
  calc
    _ ≤ (d:ℝ)*(2*Real.logb 2 ((n:ℝ)+2)) :=
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d)
    _ = _ := by ring

/-- Proposition 3.6 conditioned on the advice, with the cap constant `C`
and the logarithmic loss `c` chosen before the window fraction `θ`. -/
theorem dyadic_finite_window_complexity_profile_conditional_uniform
    (A : Set ℕ) (R : BitString → BitString → Prop)
    (hR : IsUniformlyEnumerableFamily A R) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ (z : PlanePoint)
      (w : BitString) (P : Finset DyadicCellCode),
      IsNormalizedDyadicFamily n P → EnumeratesDyadicFamily R n w P →
      FrostmanDyadic.coord n z ∈ P →
      let t := dyadicCondWindowSlope A w z θ n
      ∃ T : Finset DyadicCellCode, T ⊆ P ∧ FrostmanDyadic.coord n z ∈ T ∧
        (∀ m ≤ n, ∀ Q : DyadicCellCode,
          (dyadicDescendantCount (dyadicAddressFamily n T) m Q:ℝ) ≤
            (2:ℝ)^(C*θ*(n:ℝ))*(2:ℝ)^(-t*(m:ℝ))*(T.card:ℝ)) ∧
        (2:ℝ)^((oraclePrefixComplexityNat A
            (dyadicCellWord n (FrostmanDyadic.coord n z)) w:ℝ) -
          c*Real.logb 2 ((n:ℝ)+2)) ≤ (T.card:ℝ) := by
  obtain ⟨d,N₁,_,hBarrier⟩ := exists_normalizedDyadicAncestor_cond_nonsaturated A
  obtain ⟨B,hB,hB'⟩ := dyadicCell_conditional_complexity_linear A
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hR' : IsUniformlyEnumerableFamily A (dyadicCondWindowSelection A R hR d) :=
    uniformlyREIn_dyadicCondWindowSelection A R hR d
  obtain ⟨c,hc,hSize⟩ := dyadicCell_condCardinality_lower_three A _ hR' B hB₀
  let C := c+2*(d:ℝ)+4*B+2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,c,hC,hc,?_⟩
  intro θ hθ hθ₁
  obtain ⟨Nθ,_,hLogθ⟩ := exists_scale_log_le_fraction θ hθ
  refine ⟨max 2 (max N₁ Nθ),
    (by decide : 1 ≤ (2:ℕ)).trans (le_max_left _ _),?_⟩
  intro n hN z w P hP hEnum hQ
  let Q := FrostmanDyadic.coord n z
  let a := oraclePrefixComplexityNat A (dyadicCellWord n Q) w
  let t := dyadicCondWindowSlope A w z θ n
  let b := ⌊t*(n:ℝ)⌋₊
  let k := ⌈θ*(n:ℝ)⌉₊
  have hn₂ : 2 ≤ n := (le_max_left _ _).trans hN
  have hn : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hN₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNθ : Nθ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have ht : 0 ≤ t := dyadicCondWindowSlope_nonneg A w z θ n
  have hk : k ≤ n :=
    Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_right hθ₁ hnR.le)
  have hkpos : 0 < k := by
    by_contra! hh
    have hθn := Nat.ceil_le.mp (show k ≤ 0 by omega)
    have hpos := mul_pos hθ hnR
    norm_num at hθn
    exact (not_le_of_gt hpos) hθn
  have hKn : t*(n:ℝ) ≤ (a:ℝ) :=
    dyadicCondWindowSlope_mul_le_of_mem A w z (dyadicComplexityWindow_top hθ₁ hn)
  have hb : b ≤ a := by
    have hf : (b:ℝ) ≤ t*(n:ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast hf.trans hKn
  have ha : (a:ℝ) ≤ B*((n:ℝ)+2) := hB' n Q w (hP Q hQ)
  have hbL : (b:ℝ) ≤ B*((n:ℝ)+2) := (by exact_mod_cast hb : (b:ℝ) ≤ a).trans ha
  have hkL : (k:ℝ) ≤ B*((n:ℝ)+2) := calc
    _ ≤ (n:ℝ) := by exact_mod_cast hk
    _ ≤ 1*((n:ℝ)+2) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (by positivity)
  have htB : t ≤ 2*B := by
    apply le_of_mul_le_mul_right _ hnR
    have hmul := mul_le_mul_of_nonneg_left (show (n:ℝ)+2 ≤ 2*(n:ℝ) by
      have : (2:ℝ) ≤ n := by exact_mod_cast hn₂
      linarith) hB₀
    nlinarith only [hKn,ha,hmul]
  have hAnc (m : ℕ) (hm : m ≤ n) :
      dyadicAncestorAddress m n Q = FrostmanDyadic.coord m z := by
    dsimp [Q]
    rw [condChartAddress_eq_cube,dyadicAncestorAddress_cubeAddress hm,
      ← condChartAddress_eq_cube]
  obtain ⟨T,hT,hnorm,henum,hcap,hretain⟩ :=
    exists_dyadicCondWindowSelectedFamily_spec A R hR k d n a b w
  have hQ' : Q ∈ dyadicCondInputFamily A R n a w := by
    classical
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · exact (mem_dyadicCellComplexityFiber A a n w Q).mpr ⟨hP Q hQ,le_rfl⟩
    · exact (hEnum (dyadicCellWord n Q)).mpr (Finset.mem_image.mpr ⟨Q,hQ,rfl⟩)
  have hkeep : Q ∈ T := by
    apply hretain Q hQ'
    intro m hm₀ hm
    have hmW : m ∈ dyadicComplexityWindow θ n :=
      mem_dyadicComplexityWindow.mpr ⟨hkpos.trans_le hm₀,Nat.ceil_le.mp hm₀,hm⟩
    have hK := dyadicCondWindowSlope_mul_le_of_mem A w z hmW
    have hno := hBarrier n m t Q w hN₁ hn ht hm (hP Q hQ) hKn (by rw [hAnc m hm]; exact hK)
    rw [dyadicGreedyAncestor_cell,dyadicWindowCap_key,dyadicBudgetCap_key]
    have hh := (dyadicCondBudgetFibre_lt_cap_iff_not_saturation A d n a b m w
      (dyadicCellWord m (dyadicAncestorAddress m n Q))).mpr hno
    rw [dyadicBudgetCap_key] at hh
    exact hh
  have hsize : (2:ℝ)^((a:ℝ)-c*Real.logb 2 ((n:ℝ)+2)) ≤ (T.card:ℝ) :=
    hSize n a b k w T Q ha hbL hkL hnorm henum hkeep
  have hsize' : (2:ℝ)^((a:ℝ)-c*Real.logb 2 ((n:ℝ)+2)-0) ≤ (T.card:ℝ) := by
    rw [sub_zero]; exact hsize
  dsimp only
  refine ⟨T,hT.trans (dyadicCondInputFamily_subset_of_enumerates A R n a w P hEnum hP),
    hkeep,?_,hsize⟩
  intro m hm U
  let L := Real.logb 2 ((n:ℝ)+2)
  have hL : 0 ≤ c*L := mul_nonneg hc ((zero_le_one).trans (condScaleLog_one_le n))
  have hFN : (ancestorFibreCard (fun m => dyadicAncestorAddress m n) m U T:ℝ) ≤ T.card := by
    exact_mod_cast Finset.card_le_card
      (Finset.filter_subset (fun y => dyadicAncestorAddress m n y = U) T)
  have hnormal := dyadicFibre_le_normalizedScale (q := b*m/n) (D := dyadicBudgetPadding d n)
    (cutoff := k) (W := 0) ht hL le_rfl (dyadicScaledBudget_le hb hm)
    (dyadicSlope_sub_two_le_scaledFloor hn hm) hsize' hFN (fun hm₀ => by
      have h := hcap m hm₀ hm U
      rw [dyadicWindowCap_key,dyadicBudgetCap_key] at h
      exact_mod_cast h)
  change (ancestorFibreCard (fun m => dyadicAncestorAddress m n) m U T:ℝ) ≤ _
  refine hnormal.trans ?_
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hθn : 1 ≤ θ*(n:ℝ) := (condScaleLog_one_le n).trans (hLogθ n hNθ)
  have hkθ : (k:ℝ) ≤ θ*(n:ℝ)+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ θ*(n:ℝ))).le
  have htK : t*(k:ℝ) ≤ 4*B*(θ*(n:ℝ)) := calc
    _ ≤ (2*B)*(k:ℝ) := mul_le_mul_of_nonneg_right htB (Nat.cast_nonneg k)
    _ ≤ (2*B)*(θ*(n:ℝ)+1) := mul_le_mul_of_nonneg_left hkθ (by positivity)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hθn hB₀]
  have hLog : L ≤ θ*(n:ℝ) := hLogθ n hNθ
  dsimp [C]
  change (0:ℝ)+c*L+(dyadicBudgetPadding d n:ℝ)+2+t*(k:ℝ)-t*(m:ℝ) ≤ _
  nlinarith only [condPadding_le_log d n,htK,hθn,
    mul_le_mul_of_nonneg_left hLog hc,
    mul_le_mul_of_nonneg_left hLog (show 0 ≤ 2*(d:ℝ) by positivity)]

/-- **Proposition 3.6, conditioned on the advice.** A normalized family
enumerated with advice `w` and containing the cell of `z` has a subfamily
containing that cell, with caps `2^{Cθn} 2^{-tm} |T|` at every scale `m`,
where `t` is the window slope of the complexity of `z` given `w`, and of
size at least `2^{K(cell_n(z) | w) - (c/θ) log(n+2)}`. The constants and
the threshold precede the precision, the advice and the family; nothing
depends on the length of `w`. -/
theorem dyadic_finite_window_complexity_profile_conditional
    (A : Set ℕ) (z : PlanePoint) (R : BitString → BitString → Prop)
    (hR : IsUniformlyEnumerableFamily A R) (θ : ℝ) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ (w : BitString) (P : Finset DyadicCellCode),
      IsNormalizedDyadicFamily n P → EnumeratesDyadicFamily R n w P →
      FrostmanDyadic.coord n z ∈ P →
      let t := dyadicCondWindowSlope A w z θ n
      ∃ T : Finset DyadicCellCode, T ⊆ P ∧ FrostmanDyadic.coord n z ∈ T ∧
        (∀ m ≤ n, ∀ Q : DyadicCellCode,
          (dyadicDescendantCount (dyadicAddressFamily n T) m Q:ℝ) ≤
            (2:ℝ)^(C*θ*(n:ℝ))*(2:ℝ)^(-t*(m:ℝ))*(T.card:ℝ)) ∧
        (2:ℝ)^((oraclePrefixComplexityNat A
            (dyadicCellWord n (FrostmanDyadic.coord n z)) w:ℝ) -
          (c/θ)*Real.logb 2 ((n:ℝ)+2)) ≤ (T.card:ℝ) := by
  obtain ⟨C,c,hC,hc,h⟩ := dyadic_finite_window_complexity_profile_conditional_uniform A R hR
  obtain ⟨N,hN,hn⟩ := h θ hθ hθ₁
  refine ⟨C,c*θ,hC,by positivity,N,hN,?_⟩
  intro n hn'
  rw [mul_div_cancel_right₀ _ hθ.ne']
  exact hn n hn' z

end Kolmogorov.PointToSet
