/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FixedWindowMeshRelation
import EffectiveDimension.Projections.LineIncidenceFamilies
import EffectiveDimension.Projections.DyadicComplexitySymmetry
import EffectiveDimension.Projections.FixedWindowWords

namespace Kolmogorov.PointToSet
open scoped Computability
noncomputable section
open Finset

private theorem mesh_log_one_le (n : ℕ) : 1 ≤ windowLog n := by
  unfold windowLog
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
    (by linarith only [Nat.cast_nonneg (α := ℝ) n])

private theorem mesh_log_absorb (n : ℕ) (p q c : ℝ)
    (hq : 0 ≤ q) (hc : p + q ≤ c) :
    p * windowLog n + q ≤ c * windowLog n := by
  have h := mul_le_mul_of_nonneg_left (mesh_log_one_le n) hq
  rw [mul_one] at h
  calc
    _ ≤ p * windowLog n + q * windowLog n := by linarith only [h]
    _ = (p + q) * windowLog n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (windowLog_nonneg n)

private theorem mesh_coord_ancestor {m n : ℕ} (hmn : m ≤ n)
    (z : PlanePoint) :
    dyadicAncestorAddress m n (FrostmanDyadic.coord n z) =
      FrostmanDyadic.coord m z := by
  have hcoord (r : ℕ) : FrostmanDyadic.coord r z = dyadicCubeAddress r z := by
    funext i
    rw [coord_eq_floor_mul]
    unfold dyadicCubeAddress
    rw [mul_comm]
  rw [hcoord n, dyadicAncestorAddress_cubeAddress hmn, ← hcoord m]

-- The finite list contains exactly the indicated indexed budgets, including
-- the empty list when there are no sampled tests.
private theorem mesh_budget_list (d : ℕ) (b : ℕ → ℕ) :
    ∃ bs : List ℕ, bs.length = d ∧
      (∀ i < d, bs.getD i 0 = b i) ∧
      (∀ a ∈ bs, ∃ i < d, a = b i) := by
  induction d generalizing b with
  | zero =>
      refine ⟨[], rfl, ?_, ?_⟩
      · intro i hi
        omega
      · intro a ha
        simp at ha
  | succ d ih =>
      obtain ⟨bs, hlen, hget, hmem⟩ := ih (fun i => b (i+1))
      refine ⟨b 0 :: bs, by simp [hlen], ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => rfl
        | succ i =>
            change bs.getD i 0 = b (i+1)
            exact hget i (by omega)
      · intro a ha
        rcases List.mem_cons.mp ha with h | h
        · exact ⟨0, Nat.zero_lt_succ _, h⟩
        · obtain ⟨i, hi, he⟩ := hmem a h
          exact ⟨i+1, by omega, he⟩

-- Program counting with an arbitrary common condition, not just the empty
-- condition. Injectivity here uses the normalization hypothesis.
private theorem mesh_budget_card (A : Set ℕ) (n b : ℕ)
    (v : BitString) (T : Finset DyadicCellCode)
    (hT : IsNormalizedDyadicFamily n T)
    (hK : ∀ Q ∈ T, oraclePrefixComplexityNat A (dyadicCellWord n Q) v ≤ b) :
    (T.card : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ)+1) := by
  classical
  have hinj : Set.InjOn (dyadicCellWord n) (T : Set DyadicCellCode) := by
    intro Q hQ U hU he
    exact ((dyadicCellWord_eq_iff n n Q U
      (fun i => (hT Q hQ i).1) (fun i => (hT U hU i).1)).mp he).2
  have hc := oracleBudget_card_lt A v b (T.image (dyadicCellWord n)) (by
    intro u hu
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hu
    rw [← oraclePrefixComplexity_coe]
    exact_mod_cast hK Q hQ)
  rw [Finset.card_image_of_injOn hinj] at hc
  calc
    (T.card : ℝ) ≤ (2 : ℝ) ^ (b+1) := by exact_mod_cast hc.le
    _ = (2 : ℝ) ^ ((b : ℝ)+1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Real.rpow_natCast (2 : ℝ) (b+1)).symm

/-- Select a subfamily containing the given fine cell, by imposing its
exact conditional fine-word budget and its exact ancestor-conditioned
budgets on a fixed finite mesh. The lower size bound charges the original
enumeration key by its conditional complexity given the base condition;
the upper size and sampled descendant bounds follow from program counting.
The logarithmic coefficient is uniform in the scale, point, conditions and
family, with the oracle, enumerator and number of samples fixed.
Csörnyei–Stull, Propositions 3.4 and 3.6, sampled profile extraction for
Theorem 3.7, equation (14). -/
theorem fw_mesh_selection
    (A : Set ℕ) (R : BitString → BitString → Prop)
    (hR : IsUniformlyEnumerableFamily A R) (d : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (n : ℕ) (z : PlanePoint) (w w' : BitString)
        (P : Finset DyadicCellCode),
      InUnitSquare z → IsNormalizedDyadicFamily n P →
      EnumeratesDyadicFamily R n w' P →
      FrostmanDyadic.coord n z ∈ P →
      ∃ P' ⊆ P, FrostmanDyadic.coord n z ∈ P' ∧
        (2 : ℝ) ^ ((oraclePrefixComplexityNat A (fwWord z n) w : ℝ) -
          (oraclePrefixComplexityNat A w' w : ℝ) -
          c * windowLog n) ≤ (P'.card : ℝ) ∧
        (P'.card : ℝ) ≤ (2 : ℝ) ^
          ((oraclePrefixComplexityNat A (fwWord z n) w : ℝ)+1) ∧
        (∀ i < d, ∀ Q : DyadicCellCode,
          (dyadicDescendantCount (dyadicAddressFamily n P')
            (fwSample n d i) Q : ℝ) ≤
          (2 : ℝ) ^ ((oraclePrefixComplexityNat A (fwWord z n) w : ℝ) -
            (oraclePrefixComplexityNat A
              (fwWord z (fwSample n d i)) w : ℝ) + c * windowLog n)) := by
  classical
  obtain ⟨S, hS, hMesh⟩ := fw_mesh_enumeration A R hR d
  obtain ⟨L, hL, hLinear⟩ := dyadicCell_conditional_complexity_linear A
  obtain ⟨cA, hcA, hAdvice⟩ := fw_mesh_advice_cost A d L
    (zero_le_one.trans hL)
  obtain ⟨cR, hcR, hRank⟩ := dyadicCell_conditional_cardinality A S hS
  obtain ⟨cC, hcC, hChain⟩ := fw_ancestor_conditional_chain A
  obtain ⟨e, hCompose⟩ := oracle_two_stage_condition_map_le A
    (fun v : BitString => decodeSecond (decodeFirst v))
    (decodeSecond_computable.comp decodeFirst_computable)
  let c : ℝ := 5 + cA + cR + cC + (e : ℝ) +
    (oracleComplexity A ([] : BitString) : ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  intro n z w w' P hz hP hEnum hzP
  let a := oraclePrefixComplexityNat A (fwWord z n) w
  let budget (i : ℕ) := oraclePrefixComplexityNat A (fwWord z n)
    (pairCode w (fwWord z (fwSample n d i)))
  obtain ⟨bs, hlen, hget, hmem⟩ := mesh_budget_list d budget
  have ha : (a : ℝ) ≤ L * ((n : ℝ)+2) :=
    hLinear n (FrostmanDyadic.coord n z) w (coord_normalized_of_unit hz n)
  have hbs : ∀ b ∈ bs, (b : ℝ) ≤ L * ((n : ℝ)+2) := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := hmem b hb
    exact hLinear n (FrostmanDyadic.coord n z)
      (pairCode w (fwWord z (fwSample n d i))) (coord_normalized_of_unit hz n)
  let T := P.filter (fwMeshAccepted A n d a bs w)
  have hsub : T ⊆ P := Finset.filter_subset _ _
  have hT : IsNormalizedDyadicFamily n T := fun Q hQ => hP Q (hsub hQ)
  have hKeep : FrostmanDyadic.coord n z ∈ T := by
    apply Finset.mem_filter.mpr
    refine ⟨hzP, ?_⟩
    unfold fwMeshAccepted
    refine ⟨le_rfl, ?_⟩
    intro i hi
    have hm : fwSample n d i ≤ n := min_le_left _ _
    rw [hget i hi, mesh_coord_ancestor hm]
    change budget i ≤ budget i
    exact le_rfl
  have hE : EnumeratesDyadicFamily S n (fwMeshAdvice a bs w w') T :=
    hMesh n a bs w w' P hlen hP hEnum
  let key := fwMeshAdvice a bs w w'
  have hRank' : (oraclePrefixComplexityNat A (fwWord z n) key : ℝ) ≤
      Real.logb 2 (T.card : ℝ) + 4 * windowLog n + cR :=
    hRank n key T (FrostmanDyadic.coord n z) hT hE hKeep
  have hAdvice' : (oraclePrefixComplexityNat A key w : ℝ) ≤
      (oraclePrefixComplexityNat A w' w : ℝ) + cA * windowLog n :=
    hAdvice n a bs w w' hlen ha hbs
  have hComp := hCompose (fwWord z n) w key []
  simp only [decodeFirst_pairCode, decodeSecond_pairCode] at hComp
  have hComp' :
      (oraclePrefixComplexityNat A (fwWord z n) w : ℝ) ≤
        (oraclePrefixComplexityNat A key w : ℝ) +
        (oraclePrefixComplexityNat A (fwWord z n) key : ℝ) +
        (oracleComplexity A ([] : BitString) : ℝ) + (e : ℝ) := by
    exact_mod_cast hComp
  have hRankCost := mesh_log_absorb n (4+cA)
    (cR + (oracleComplexity A ([] : BitString) : ℝ) + (e : ℝ)) c
    (by positivity) (by dsimp [c]; linarith only [hcC])
  refine ⟨T, hsub, hKeep, ?_, ?_, ?_⟩
  · have hpos : (0 : ℝ) < (T.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨_, hKeep⟩
    apply (Real.le_logb_iff_rpow_le (by norm_num) hpos).mp
    linarith only [hRank', hAdvice', hComp', hRankCost]
  · change (T.card : ℝ) ≤ (2 : ℝ) ^ ((a : ℝ)+1)
    apply mesh_budget_card A n a w T hT
    intro U hU
    exact (Finset.mem_filter.mp hU).2.1
  · intro i hi Q
    let m := fwSample n d i
    have hm : m ≤ n := min_le_left _ _
    let F := T.filter (fun U => dyadicAncestorAddress m n U = Q)
    have hF : IsNormalizedDyadicFamily n F := by
      intro U hU
      exact hT U (Finset.mem_filter.mp hU).1
    have hFK : ∀ U ∈ F,
        oraclePrefixComplexityNat A (dyadicCellWord n U)
          (pairCode w (dyadicCellWord m Q)) ≤ budget i := by
      intro U hU
      obtain ⟨hUT, hanc⟩ := Finset.mem_filter.mp hU
      have htests : fwMeshAccepted A n d a bs w U :=
        (Finset.mem_filter.mp hUT).2
      have htest := htests.2 i hi
      change dyadicAncestorAddress m n U = Q at hanc
      change oraclePrefixComplexityNat A (dyadicCellWord n U)
        (pairCode w (dyadicCellWord m (dyadicAncestorAddress m n U))) ≤
          bs.getD i 0 at htest
      rw [hanc, hget i hi] at htest
      exact htest
    have hcount := mesh_budget_card A n (budget i)
      (pairCode w (dyadicCellWord m Q)) F hF hFK
    change (F.card : ℝ) ≤ _
    refine hcount.trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hchain := hChain m n z w hm hz
    change (budget i : ℝ) +
      (oraclePrefixComplexityNat A (fwWord z m) w : ℝ) ≤
      (a : ℝ) + cC * windowLog n at hchain
    have hCost := mesh_log_absorb n cC 1 c (by norm_num) (by
      dsimp [c]
      linarith only [hcA, hcR, Nat.cast_nonneg (α := ℝ) e,
        Nat.cast_nonneg (α := ℝ) (oracleComplexity A ([] : BitString))])
    change (budget i : ℝ)+1 ≤
      (a : ℝ) - (oraclePrefixComplexityNat A (fwWord z m) w : ℝ) +
        c * windowLog n
    linarith only [hchain, hCost]

-- Every level either lies before the first sample or has a preceding
-- sample at distance at most n/d + 1. This also allows n=0 and repeated
-- samples at n. Use the least sample at or above the requested level.
private theorem mesh_preceding_sample (n d m : ℕ) (hd : 0 < d)
    (hm : m ≤ n) :
    (m : ℝ) ≤ (n : ℝ)/(d : ℝ)+1 ∨
    ∃ i < d, fwSample n d i ≤ m ∧
      (m : ℝ) ≤ (fwSample n d i : ℝ)+(n : ℝ)/(d : ℝ)+1 := by
  classical
  let q : ℕ := (n+d-1)/d
  have hsum : d*q + (n+d-1)%d = n+d-1 := by
    simpa [q, Nat.mul_comm, Nat.add_comm] using Nat.div_add_mod (n+d-1) d
  have hrem := Nat.mod_lt (n+d-1) hd
  have hcover : n ≤ d*q := by omega
  have hqN : q*d ≤ n+d-1 := Nat.div_mul_le_self _ _
  have hqRmul : (q : ℝ)*(d : ℝ) ≤ (n : ℝ)+(d : ℝ) := by
    exact_mod_cast hqN.trans (Nat.sub_le (n+d) 1)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hqR : (q : ℝ) ≤ (n : ℝ)/(d : ℝ)+1 := by
    have h : (q : ℝ)-1 ≤ (n : ℝ)/(d : ℝ) :=
      (le_div_iff₀ hdR).mpr (by nlinarith only [hqRmul])
    linarith only [h]
  have hlast : m ≤ fwSample n d (d-1) := by
    change m ≤ min n ((d-1+1)*q)
    have h : d-1+1 = d := by omega
    rw [h, min_eq_left hcover]
    exact hm
  have hex : ∃ i : ℕ, m ≤ fwSample n d i := ⟨d-1, hlast⟩
  have hj : Nat.find hex ≤ d-1 := Nat.find_min' hex hlast
  have hmin := Nat.find_spec hex
  cases hfind : Nat.find hex with
  | zero =>
      rw [hfind] at hmin
      have hzero : m ≤ q := hmin.trans (by
        change min n ((0+1)*q) ≤ q
        simpa only [zero_add, one_mul] using (min_le_right n q))
      left
      exact (show (m : ℝ) ≤ (q : ℝ) by exact_mod_cast hzero).trans hqR
  | succ i =>
      have hp : ¬ m ≤ fwSample n d i :=
        Nat.find_min hex (by omega : i < Nat.find hex)
      have hp' : fwSample n d i < m := lt_of_not_ge hp
      rw [hfind] at hmin hj
      have hprod : (i+1)*q < n := by
        by_contra! hge
        have heq : fwSample n d i = n := by
          change min n ((i+1)*q) = n
          exact min_eq_left hge
        rw [heq] at hp'
        omega
      have heq : fwSample n d i = (i+1)*q :=
        min_eq_right hprod.le
      have hnext : m ≤ (i+1+1)*q :=
        hmin.trans (min_le_right _ _)
      rw [Nat.add_mul, one_mul] at hnext
      have hgap : m ≤ fwSample n d i + q := by
        rw [heq]
        exact hnext
      have hgapR : (m : ℝ) ≤ (fwSample n d i : ℝ)+(q : ℝ) := by
        exact_mod_cast hgap
      exact Or.inr ⟨i, by omega, hp'.le, by linarith only [hgapR, hqR]⟩

private theorem mesh_descendant_le_ancestor {n m j : ℕ}
    (hjm : j ≤ m) (hmn : m ≤ n)
    (T : Finset DyadicCellCode) (Q : DyadicCellCode) :
    dyadicDescendantCount (dyadicAddressFamily n T) m Q ≤
      dyadicDescendantCount (dyadicAddressFamily n T) j
        (dyadicAncestorAddress j m Q) := by
  classical
  change (T.filter (fun U => dyadicAncestorAddress m n U = Q)).card ≤
    (T.filter (fun U => dyadicAncestorAddress j n U =
      dyadicAncestorAddress j m Q)).card
  apply Finset.card_le_card
  intro U hU
  obtain ⟨hUT, he⟩ := Finset.mem_filter.mp hU
  exact Finset.mem_filter.mpr ⟨hUT, by
    rw [← dyadicAncestorAddress_comp hjm hmn U, he]⟩

private theorem mesh_descendant_le_card (n m : ℕ)
    (T : Finset DyadicCellCode) (Q : DyadicCellCode) :
    dyadicDescendantCount (dyadicAddressFamily n T) m Q ≤ T.card := by
  classical
  change (T.filter (fun U => dyadicAncestorAddress m n U = Q)).card ≤ T.card
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- A uniform lower conditional complexity profile with additive defect H
yields a retained normalized-cell subfamily whose descendant counts obey
an all-level nonconcentration estimate. Relative to the lower size bound,
the exponent of the concentration constant is H + B + alpha*n/d plus
a logarithmic loss: the defect H and the bound B on the enumeration-key
complexity are each charged once, not once per sampled level.
Csörnyei–Stull, Propositions 3.4 and 3.6, additive-defect finite profile
for the literal-window proof of Theorem 3.7, equation (14). -/
theorem dyadic_finite_mesh_profile_additive_defect
    (A : Set ℕ) (R : BitString → BitString → Prop)
    (hR : IsUniformlyEnumerableFamily A R) (d : ℕ) (hd : 0 < d) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (n : ℕ) (z : PlanePoint) (w w' : BitString)
        (P : Finset DyadicCellCode) (alpha H B : ℝ),
      0 ≤ alpha → alpha ≤ 2 → 0 ≤ H → 0 ≤ B →
      (oraclePrefixComplexityNat A w' w : ℝ) ≤ B →
      InUnitSquare z → IsNormalizedDyadicFamily n P →
      EnumeratesDyadicFamily R n w' P →
      FrostmanDyadic.coord n z ∈ P →
      (∀ j ≤ n, alpha * (j : ℝ) - H ≤
        (oraclePrefixComplexityNat A (fwWord z j) w : ℝ)) →
      ∃ P' ⊆ P, FrostmanDyadic.coord n z ∈ P' ∧
        (2 : ℝ) ^ ((oraclePrefixComplexityNat A (fwWord z n) w : ℝ) -
          B - c * windowLog n) ≤ (P'.card : ℝ) ∧
        (P'.card : ℝ) ≤ (2 : ℝ) ^
          ((oraclePrefixComplexityNat A (fwWord z n) w : ℝ)+1) ∧
        (∀ m ≤ n, ∀ Q : DyadicCellCode,
          (dyadicDescendantCount (dyadicAddressFamily n P') m Q : ℝ) ≤
          (2 : ℝ) ^ (H + B + alpha * (n : ℝ)/(d : ℝ) +
            c * windowLog n) *
          (2 : ℝ) ^ (-alpha * (m : ℝ)) * (P'.card : ℝ)) := by
  obtain ⟨a, ha, hSelection⟩ := fw_mesh_selection A R hR d
  let c : ℝ := 2*a+2
  refine ⟨c, by dsimp [c]; positivity, ?_⟩
  intro n z w w' P alpha H B hα hα₂ hH hB hkey hz hP hEnum hzP hRate
  obtain ⟨T, hsub, hKeep, hsize, hupper, hcap⟩ :=
    hSelection n z w w' P hz hP hEnum hzP
  let K : ℝ := (oraclePrefixComplexityNat A (fwWord z n) w : ℝ)
  have hsizeB : (2 : ℝ) ^ (K - B - a * windowLog n) ≤
      (T.card : ℝ) := by
    refine le_trans ?_ hsize
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    dsimp only [K]
    linarith only [hkey]
  have hac : a ≤ c := by dsimp [c]; linarith only [ha]
  have hacLog := mul_le_mul_of_nonneg_right hac (windowLog_nonneg n)
  refine ⟨T, hsub, hKeep, ?_, hupper, ?_⟩
  · refine le_trans ?_ hsizeB
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    change K - B - c * windowLog n ≤ K - B - a * windowLog n
    linarith only [hacLog]
  · intro m hm Q
    let E : ℝ := H + B + alpha * (n : ℝ)/(d : ℝ) + c * windowLog n
    change (dyadicDescendantCount (dyadicAddressFamily n T) m Q : ℝ) ≤
      (2 : ℝ)^E * (2 : ℝ)^(-alpha*(m : ℝ)) * (T.card : ℝ)
    have hlog := mesh_log_one_le n
    rcases mesh_preceding_sample n d m hd hm with hroot | ⟨i, hi, hjm, hgap⟩
    · have hmul : alpha * (m : ℝ) ≤
          alpha * (n : ℝ)/(d : ℝ) + alpha := by
        simpa only [mul_add, mul_one, ← mul_div_assoc] using
          (mul_le_mul_of_nonneg_left hroot hα)
      have hCL : 2 ≤ c * windowLog n := by
        have h2c : (2 : ℝ) ≤ c := by dsimp [c]; linarith only [ha]
        have hh := mul_le_mul_of_nonneg_right h2c (windowLog_nonneg n)
        linarith only [hh, hlog]
      have hExp : 0 ≤ E + (-alpha*(m : ℝ)) := by
        dsimp only [E]
        linarith only [hmul, hα₂, hH, hB, hCL]
      have hOne : (1 : ℝ) ≤ (2 : ℝ)^E * (2 : ℝ)^(-alpha*(m : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ)<2)]
        simpa only [Real.rpow_zero] using
          (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hExp)
      calc
        _ ≤ (T.card : ℝ) := by
          exact_mod_cast mesh_descendant_le_card n m T Q
        _ ≤ _ := by
          simpa only [one_mul] using
            (mul_le_mul_of_nonneg_right hOne (Nat.cast_nonneg T.card : 0 ≤ (T.card : ℝ)))
    · let j := fwSample n d i
      have hjn : j ≤ n := min_le_left _ _
      have hrate := hRate j hjn
      have hmul : alpha * (m : ℝ) ≤
          alpha * (j : ℝ) + alpha * (n : ℝ)/(d : ℝ) + alpha := by
        have h := mul_le_mul_of_nonneg_left hgap hα
        change alpha * (m : ℝ) ≤
          alpha * ((j : ℝ)+(n : ℝ)/(d : ℝ)+1) at h
        simpa only [mul_add, mul_one, ← mul_div_assoc] using h
      have hlogCost : c * windowLog n =
          2 * (a * windowLog n) + 2 * windowLog n := by
        dsimp only [c]
        ring
      have hExp :
          K - (oraclePrefixComplexityNat A (fwWord z j) w : ℝ) +
            a * windowLog n ≤
          E + (-alpha*(m : ℝ)) + (K - B - a * windowLog n) := by
        dsimp only [E]
        rw [hlogCost]
        linarith only [hrate, hmul, hα₂, hlog]
      calc
        _ ≤ (dyadicDescendantCount (dyadicAddressFamily n T) j
            (dyadicAncestorAddress j m Q) : ℝ) := by
              exact_mod_cast mesh_descendant_le_ancestor hjm hm T Q
        _ ≤ (2 : ℝ) ^ (K -
              (oraclePrefixComplexityNat A (fwWord z j) w : ℝ) +
                a * windowLog n) :=
              hcap i hi (dyadicAncestorAddress j m Q)
        _ ≤ (2 : ℝ) ^ (E + (-alpha*(m : ℝ)) +
              (K - B - a * windowLog n)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp
        _ = (2 : ℝ)^E * (2 : ℝ)^(-alpha*(m : ℝ)) *
              (2 : ℝ)^(K - B - a * windowLog n) := by
              simp only [Real.rpow_add (by norm_num : (0 : ℝ)<2)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsizeB (by positivity)

end
end Kolmogorov.PointToSet
