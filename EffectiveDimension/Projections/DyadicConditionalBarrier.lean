/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicConditionalBudget
import EffectiveDimension.Projections.DyadicAncestorBarrier
import EffectiveDimension.Projections.OracleConditionalRankLength

/-!
# Saturated ancestors in the conditional universe

The conditional analogue of `DyadicSaturatedRank` and
`DyadicAncestorBarrier`. A coarse word saturated in the conditional
universe has a short rank description given the advice `w`: the key holds
the four numbers `n, a, b, m` and the condition `w` is not paid for.
Above a cutoff, logarithmic padding therefore excludes every coarse word
whose complexity given `w` is at least the scaled budget.
-/

namespace Kolmogorov.PointToSet

open scoped Computability

private theorem comp_condRankPair {Z : Type*} [Primcodable Z]
    (f g : Z → BitString) (hf : Computable f) (hg : Computable g) :
    Computable (fun z => pairCode (f z) (g z)) :=
  Computable.comp (f := fun p : BitString × BitString => pairCode p.1 p.2)
    (g := fun z => (f z, g z)) pairCode_computable (hf.pair hg)

/-- The budget key of a full conditional rank key: the short key's numbers
and the key's condition. -/
private def condRankSection (key : BitString) : BitString :=
  dyadicBudgetKey (dyadicBudgetScale (decodeFirst (decodeFirst key)))
    (dyadicBudgetUpper (decodeFirst (decodeFirst key)))
    (dyadicBudgetSlope (decodeFirst (decodeFirst key))) (decodeSecond key)

private def condRankCoarseScale (key : BitString) : ℕ :=
  decodeBits (decodeSecond (decodeFirst key))

private theorem comp_condRankSection : Computable condRankSection := by
  have hk : Computable (fun key : BitString => decodeFirst (decodeFirst key)) :=
    decodeFirst_computable.comp decodeFirst_computable
  have hn : Computable (fun key : BitString => dyadicBudgetScale (decodeFirst (decodeFirst key))) :=
    (decodeBits_computable.comp decodeSecond_computable).comp hk
  have ht : Computable (fun key : BitString =>
      decodeSecond (decodeFirst (decodeFirst (decodeFirst key)))) :=
    decodeSecond_computable.comp (decodeFirst_computable.comp hk)
  have ha : Computable (fun key => dyadicBudgetUpper (decodeFirst (decodeFirst key))) :=
    decodeBits_computable.comp (decodeFirst_computable.comp ht)
  have hb : Computable (fun key => dyadicBudgetSlope (decodeFirst (decodeFirst key))) :=
    decodeBits_computable.comp (decodeFirst_computable.comp (decodeSecond_computable.comp ht))
  have hw : Computable (fun key : BitString => decodeSecond key) := decodeSecond_computable
  have hnb := natBits_computable.comp hn
  have hab := natBits_computable.comp ha
  have hbb := natBits_computable.comp hb
  have h := comp_condRankPair _ _
    (comp_condRankPair _ _ (Computable.const (natBits 2))
      (comp_condRankPair _ _ hab (comp_condRankPair _ _ hbb hw))) hnb
  exact h

/-- A full key fixes a conditional saturation search; its output is the
candidate word alone. -/
def dyadicCondSaturatedRankRelation (A : Set ℕ) (d : ℕ) (key candidate : BitString) : Prop :=
  dyadicCondBudgetSaturation A d (condRankSection key)
    (pairCode (natBits (condRankCoarseScale key)) candidate)

/-- The conditional saturated-rank relation is uniformly oracle enumerable. -/
theorem uniformlyREIn_dyadicCondSaturatedRankRelation (A : Set ℕ) (d : ℕ) :
    UniformlyREIn A (dyadicCondSaturatedRankRelation A d) := by
  let Z := BitString × BitString
  have hfst : Computable (@Prod.fst BitString BitString) := Computable.fst
  have hsnd : Computable (@Prod.snd BitString BitString) := Computable.snd
  have hm : Computable condRankCoarseScale :=
    decodeBits_computable.comp (decodeSecond_computable.comp decodeFirst_computable)
  have hmb : Computable (fun z : Z => natBits (condRankCoarseScale z.1)) :=
    natBits_computable.comp (hm.comp hfst)
  have hq := comp_condRankPair _ _ hmb hsnd
  have harg := (comp_condRankSection.comp hfst).pair hq
  have h : IsREIn A (fun z : Z => dyadicCondBudgetSaturation A d z.1 z.2) :=
    uniformlyREIn_dyadicCondBudgetSaturation A d
  exact IsREIn.comp (F := fun z : Z => dyadicCondBudgetSaturation A d z.1 z.2)
    (f := fun z : Z => (condRankSection z.1,
      pairCode (natBits (condRankCoarseScale z.1)) z.2)) h harg.computableIn

private theorem condRankSection_key_decode (n a b m : ℕ) (w : BitString) :
    condRankSection (pairCode (dyadicSaturatedRankKey n a b m) w) = dyadicBudgetKey n a b w ∧
    condRankCoarseScale (pairCode (dyadicSaturatedRankKey n a b m) w) = m := by
  obtain ⟨hn,ha,hb,_⟩ := dyadicBudgetKey_decode n a b []
  have hm : decodeBits (natBits m) = m := decodeBits_natBits m
  simp only [condRankSection, condRankCoarseScale, dyadicSaturatedRankKey,
    decodeFirst_pairCode, decodeSecond_pairCode, hn, ha, hb, hm, and_self]

/-- Canonical keys give the intended conditional search. -/
theorem dyadicCondSaturatedRankRelation_key_iff (A : Set ℕ) (d n a b m : ℕ)
    (w candidate : BitString) :
    dyadicCondSaturatedRankRelation A d (pairCode (dyadicSaturatedRankKey n a b m) w) candidate ↔
      dyadicCondBudgetSaturation A d (dyadicBudgetKey n a b w)
        (pairCode (natBits m) candidate) := by
  obtain ⟨hk,hm⟩ := condRankSection_key_decode n a b m w
  unfold dyadicCondSaturatedRankRelation
  rw [hk,hm]

/-- The finite universe of canonical words at scale `n`, budget `a`, given `w`. -/
noncomputable def dyadicCondSaturatedWordUniverse (A : Set ℕ) (n a : ℕ) (w : BitString) :
    Finset BitString :=
  (dyadicCellComplexityFiber A a n w).image (dyadicCellWord n)

/-- The conditional universe satisfies the strict description bound. -/
theorem card_dyadicCondSaturatedWordUniverse_lt (A : Set ℕ) (n a : ℕ) (w : BitString) :
    (dyadicCondSaturatedWordUniverse A n a w).card < 2^(a+1) := by
  apply oracleBudget_card_lt A w a
  intro x hx
  obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hx
  have h := ((mem_dyadicCellComplexityFiber A a n w Q).mp hQ).2
  rw [← oraclePrefixComplexity_coe]
  exact_mod_cast h

/-- A finite model of the conditional saturation section for every key. -/
noncomputable def dyadicCondSaturatedRankCover (A : Set ℕ) (d : ℕ)
    (key : BitString) : Finset BitString :=
  let k := decodeFirst (decodeFirst key)
  let n := dyadicBudgetScale k
  let a := dyadicBudgetUpper k
  let b := dyadicBudgetSlope k
  let m := condRankCoarseScale key
  let w := decodeSecond key
  saturatedAddresses (dyadicGreedyAncestor m) (dyadicCondSaturatedWordUniverse A n a w)
    (dyadicBudgetCap d (dyadicBudgetKey n a b w) m)

private lemma condSaturation_iff_mem_saturatedAddresses (A : Set ℕ)
    (d n a b m : ℕ) (w candidate : BitString) :
    dyadicCondBudgetSaturation A d (dyadicBudgetKey n a b w)
        (pairCode (natBits m) candidate) ↔
      candidate ∈ saturatedAddresses (dyadicGreedyAncestor m)
        (dyadicCondSaturatedWordUniverse A n a w)
        (dyadicBudgetCap d (dyadicBudgetKey n a b w) m) := by
  have hp : 0 < dyadicBudgetCap d (dyadicBudgetKey n a b w) m := by
    rw [dyadicBudgetCap_key]
    positivity
  rw [dyadicCondBudgetSaturation_key_iff, mem_saturatedAddresses_iff _ _ hp]
  have dh : decodeBits (natBits m) = m := decodeBits_natBits m
  have hh (z : BitString) :
      dyadicSaturationHit (dyadicBudgetKey n a b w, pairCode (natBits m) candidate) z = true ↔
        dyadicGreedyAncestor m z = candidate := by
    simp only [dyadicSaturationHit, decodeFirst_pairCode, decodeSecond_pairCode, dh,
      dyadicCoarseWordHit, dyadicGreedyAncestor, decide_eq_true_eq]
  simp only [dyadicCondSaturatedWordUniverse, hh]

/-- The finite cover is exact, also for a noncanonical key. -/
theorem dyadicCondSaturatedRankRelation_iff_mem_cover (A : Set ℕ) (d : ℕ)
    (key candidate : BitString) :
    dyadicCondSaturatedRankRelation A d key candidate ↔
      candidate ∈ dyadicCondSaturatedRankCover A d key := by
  unfold dyadicCondSaturatedRankRelation condRankSection dyadicCondSaturatedRankCover
  exact condSaturation_iff_mem_saturatedAddresses A d _ _ _ _ _ candidate

private theorem dyadicCondSaturatedRankCover_key (A : Set ℕ) (d n a b m : ℕ) (w : BitString) :
    dyadicCondSaturatedRankCover A d (pairCode (dyadicSaturatedRankKey n a b m) w) =
      saturatedAddresses (dyadicGreedyAncestor m) (dyadicCondSaturatedWordUniverse A n a w)
        (2^(a-b*m/n+dyadicBudgetPadding d n)) := by
  obtain ⟨hn,ha,hb,_⟩ := dyadicBudgetKey_decode n a b []
  obtain ⟨_,hm⟩ := condRankSection_key_decode n a b m w
  unfold dyadicCondSaturatedRankCover
  rw [hm]
  simp only [dyadicSaturatedRankKey, decodeFirst_pairCode, decodeSecond_pairCode, hn, ha, hb,
    dyadicBudgetCap_key]

attribute [local irreducible] dyadicCondSaturatedRankCover dyadicCondSaturatedRankRelation

private theorem condRankCeiling_of_mem
    (S : Finset BitString) (candidate : BitString) (q D : ℕ)
    (hw : candidate ∈ S) (hEmpty : q+1 ≤ D → S = ∅)
    (hLt : D < q+1 → S.card < 2^((q+1)-D)) :
    0 < (q+1)-D ∧ S.card < 2^((q+1)-D) := by
  have hD : D < q+1 := by
    apply Nat.lt_of_not_ge
    intro h
    rw [hEmpty h] at hw
    exact Finset.notMem_empty candidate hw
  exact ⟨Nat.sub_pos_of_lt hD, hLt hD⟩

/-- A saturated candidate has a short rank description given the condition.
The decoder constant is chosen before the numbers, the condition and the
candidate. -/
theorem exists_oraclePrefixComplexity_le_dyadicCondSaturatedRank
    (A : Set ℕ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n a b m : ℕ) (w candidate : BitString),
      b ≤ a → m ≤ n →
      dyadicCondBudgetSaturation A d (dyadicBudgetKey n a b w)
        (pairCode (natBits m) candidate) →
      let J := (b*m/n+1)-dyadicBudgetPadding d n
      let key := dyadicSaturatedRankKey n a b m
      0 < J ∧ (oraclePrefixComplexityNat A candidate w : ℝ) ≤
        (J : ℝ) + 2*(key.length : ℝ) + 1 +
        2*Real.logb 2 ((J : ℝ) + 2*(key.length : ℝ) + 2) + C := by
  let P := dyadicCondSaturatedRankRelation A d
  let S := dyadicCondSaturatedRankCover A d
  have hRE : UniformlyREIn A P := uniformlyREIn_dyadicCondSaturatedRankRelation A d
  have hCover : ∀ k z, P k z → z ∈ S k :=
    fun k z hz => (dyadicCondSaturatedRankRelation_iff_mem_cover A d k z).mp hz
  obtain ⟨C,hC,hcode⟩ := exists_oraclePrefixComplexityNat_le_conditional_short_rank A P hRE
  refine ⟨C,hC,?_⟩
  intro n a b m w candidate hba hmn hs
  let key := dyadicSaturatedRankKey n a b m
  have hw : P (pairCode key w) candidate :=
    (dyadicCondSaturatedRankRelation_key_iff A d n a b m w candidate).mpr hs
  have hmem : candidate ∈ S (pairCode key w) := hCover _ _ hw
  have hq : b*m/n ≤ a := dyadicScaledBudget_le hba hmn
  have hU := card_dyadicCondSaturatedWordUniverse_lt A n a w
  have hS : S (pairCode key w) = saturatedAddresses (dyadicGreedyAncestor m)
      (dyadicCondSaturatedWordUniverse A n a w) (2^(a-b*m/n+dyadicBudgetPadding d n)) :=
    dyadicCondSaturatedRankCover_key A d n a b m w
  obtain ⟨hpos,hLt⟩ := condRankCeiling_of_mem (S (pairCode key w)) candidate (b*m/n)
    (dyadicBudgetPadding d n) hmem
    (fun hD => by rw [hS]; exact saturatedAddresses_eq_empty_of_exponent_boundary _ _ hq hD hU)
    (fun hD => by rw [hS]; exact card_saturatedAddresses_lt_rankCeiling _ _ hq hD hU)
  exact ⟨hpos, hcode key w candidate hw _ S hCover hLt⟩

private def condRankDigits (n : ℕ) : ℕ := (natBits (n+1)).length

private theorem condSuccessor_lt_pow_rankDigits (n : ℕ) :
    n+1 < 2 ^ condRankDigits n :=
  lt_two_pow_length_natBits (n+1)

private theorem condRankDigits_gt_after {N n : ℕ} (h : 2^N ≤ n) : N < condRankDigits n := by
  by_contra! hn
  have ht := condSuccessor_lt_pow_rankDigits n
  have hpow : (2 : ℕ)^condRankDigits n ≤ 2^N := Nat.pow_le_pow_right (by decide) hn
  omega

private theorem condRankBound_absorbs_padding
    {q d L H E : ℕ} {C K : ℝ}
    (hd : d = 2*H+3) (hL : 2 + 2*(E:ℝ) + C < L)
    (hJ : 0 < (q+1)-d*L)
    (hk : K ≤ (((q+1)-d*L : ℕ) : ℝ) +
      2*((H*L : ℕ) : ℝ)+1+2*((E:ℝ)+L)+C) : K < q := by
  have hp : d*L ≤ q+1 := by omega
  have hd' : (d:ℝ) = 2*(H:ℝ)+3 := by exact_mod_cast hd
  rw [Nat.cast_sub hp, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hk
  nlinarith only [hk,hL,hd']

/-- Choose the padding multiplier before the scale cutoff. Above that
cutoff, a coarse word whose complexity given `w` is at least the scaled
budget is not saturated in the conditional universe. -/
theorem exists_dyadicCondBudgetSaturation_excluded
    (A : Set ℕ) (B : ℕ) :
    ∃ d N : ℕ, 0 < d ∧ ∀ (n a b m : ℕ) (w candidate : BitString),
      N ≤ n → a ≤ B*(n+1) → b ≤ a → m ≤ n →
      b*m/n ≤ oraclePrefixComplexityNat A candidate w →
      ¬ dyadicCondBudgetSaturation A d (dyadicBudgetKey n a b w)
        (pairCode (natBits m) candidate) := by
  let H := 16*B+50
  let E := B+2*H+3
  let d := 2*H+3
  obtain ⟨C, _, hcode⟩ := exists_oraclePrefixComplexity_le_dyadicCondSaturatedRank A d
  obtain ⟨M,hM⟩ := exists_nat_gt (2+2*(E:ℝ)+C)
  refine ⟨d,2^M,by dsimp [d]; omega,?_⟩
  intro n a b m w candidate hn ha hb hm hlow hsat
  let L := condRankDigits n
  let J := (b*m/n+1)-dyadicBudgetPadding d n
  let key := dyadicSaturatedRankKey n a b m
  obtain ⟨hJ,hKC⟩ := hcode n a b m w candidate hb hm hsat
  change 0 < J at hJ
  have hJM : J ≤ a+1 :=
    (Nat.sub_le _ _).trans (Nat.add_le_add_right (dyadicScaledBudget_le hb hm) 1)
  have hKL : key.length ≤ H*L := dyadicSaturatedRankKey_length_le n a b m B ha hb hm
  have hLog : Real.logb 2 ((J:ℝ)+2*(key.length:ℝ)+2) ≤ (E:ℝ)+L :=
    dyadicSaturatedRank_log_le n a b m B J ha hb hm hJM
  have hL : 2+2*(E:ℝ)+C < L :=
    hM.trans (by exact_mod_cast condRankDigits_gt_after hn)
  have hBound : (oraclePrefixComplexityNat A candidate w : ℝ) ≤
      (J:ℝ) + 2*((H*L:ℕ):ℝ) + 1 + 2*((E:ℝ)+L) + C := by
    change _ ≤ (J:ℝ)+2*(key.length:ℝ)+1+
      2*Real.logb 2 ((J:ℝ)+2*(key.length:ℝ)+2)+C at hKC
    have hKL' : (key.length:ℝ) ≤ ((H*L:ℕ):ℝ) := by exact_mod_cast hKL
    linarith only [hKC,hKL',hLog]
  have hcontr := condRankBound_absorbs_padding (q := b*m/n) (d := d) rfl hL hJ hBound
  exact (not_lt_of_ge (by exact_mod_cast hlow)) hcontr

/-- The conditional complexity of a normalized cell word has a linear bound
depending only on the oracle. -/
theorem exists_normalizedDyadicCondBudget_bound (A : Set ℕ) :
    ∃ B : ℕ, ∀ (n : ℕ) (Q : DyadicCellCode) (w : BitString),
      (∀ i, 0 ≤ Q i ∧ Q i < (2:ℤ)^n) →
      oraclePrefixComplexityNat A (dyadicCellWord n Q) w ≤ B*(n+1) := by
  obtain ⟨C,hC,hlin⟩ := dyadicCell_conditional_complexity_linear A
  obtain ⟨B,hB⟩ := exists_nat_gt (2*C)
  refine ⟨B,?_⟩
  intro n Q w hQ
  have h := hlin n Q w hQ
  have hmul := mul_le_mul_of_nonneg_right hB.le (show 0 ≤ (n:ℝ)+1 by positivity)
  have hscale : C*((n:ℝ)+2) ≤ (B:ℝ)*((n:ℝ)+1) := by
    nlinarith only [hmul, mul_nonneg (show 0 ≤ C by linarith) (Nat.cast_nonneg (α:=ℝ) n)]
  exact_mod_cast h.trans hscale

/-- For a normalized fine cell, with its actual conditional budget, the
ancestor at every scale whose conditional complexity is at least the
slope times the scale is not saturated. The cutoff and the padding
precede the scales, the condition and the cell. -/
theorem exists_normalizedDyadicAncestor_cond_nonsaturated (A : Set ℕ) :
    ∃ d N : ℕ, 0 < d ∧ ∀ (n m : ℕ) (t : ℝ) (Q : DyadicCellCode) (w : BitString),
      N ≤ n → 0 < n → 0 ≤ t → m ≤ n →
      (∀ i, 0 ≤ Q i ∧ Q i < (2:ℤ)^n) →
      t*(n:ℝ) ≤ (oraclePrefixComplexityNat A (dyadicCellWord n Q) w:ℝ) →
      t*(m:ℝ) ≤
        (oraclePrefixComplexityNat A (dyadicCellWord m (dyadicAncestorAddress m n Q)) w:ℝ) →
      ¬ dyadicCondBudgetSaturation A d
        (dyadicBudgetKey n (oraclePrefixComplexityNat A (dyadicCellWord n Q) w)
          ⌊t*(n:ℝ)⌋₊ w)
        (pairCode (natBits m) (dyadicCellWord m (dyadicAncestorAddress m n Q))) := by
  obtain ⟨B,hB⟩ := exists_normalizedDyadicCondBudget_bound A
  obtain ⟨d,N,hd,h⟩ := exists_dyadicCondBudgetSaturation_excluded A B
  refine ⟨d,N,hd,?_⟩
  intro n m t Q w hN hn ht hm hQ hf hc
  let a := oraclePrefixComplexityNat A (dyadicCellWord n Q) w
  have hb : ⌊t*(n:ℝ)⌋₊ ≤ a := by
    have hfloor : (⌊t*(n:ℝ)⌋₊ : ℝ) ≤ t*(n:ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast hfloor.trans hf
  apply h n a ⌊t*(n:ℝ)⌋₊ m w _ hN (hB n Q w hQ) hb hm
  exact_mod_cast (dyadicScaledFloor_le_slope ht (m := m) hn).trans hc

end Kolmogorov.PointToSet
