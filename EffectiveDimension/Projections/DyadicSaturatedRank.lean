/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicBudgetGreedy
import EffectiveDimension.Projections.OracleBudgetCount
import EffectiveDimension.Projections.SaturatedRankCap
import EffectiveDimension.Projections.OracleRankLength

/-! # Short-key oracle ranks of saturated dyadic ancestors -/

namespace Kolmogorov.PointToSet

open scoped Computability

/-- A saturated ancestor's rank is conditioned on four integers, without
the original input family's advice. -/
def dyadicSaturatedRankKey (n a b m : ℕ) : BitString :=
  pairCode (dyadicBudgetKey n a b []) (natBits m)

private theorem comp_rankPair {Z : Type*} [Primcodable Z]
    (f g : Z → BitString) (hf : Computable f) (hg : Computable g) :
    Computable (fun z => pairCode (f z) (g z)) :=
  Computable.comp (f := fun p : BitString × BitString => pairCode p.1 p.2)
    (g := fun z => (f z, g z)) pairCode_computable (hf.pair hg)

private theorem comp_rankBudgetKey :
    Computable (fun p : ℕ × (ℕ × ℕ) => dyadicBudgetKey p.1 p.2.1 p.2.2 []) := by
  let Z := ℕ × (ℕ × ℕ)
  have hn : Computable (fun p : Z => natBits p.1) :=
    natBits_computable.comp Computable.fst
  have ha : Computable (fun p : Z => natBits p.2.1) :=
    natBits_computable.comp (Computable.fst.comp Computable.snd)
  have hb : Computable (fun p : Z => natBits p.2.2) :=
    natBits_computable.comp (Computable.snd.comp Computable.snd)
  have h₁ := comp_rankPair _ _ hb (Computable.const [])
  have h₂ := comp_rankPair _ _ ha h₁
  have h₃ := comp_rankPair _ _ (Computable.const (natBits 2)) h₂
  exact comp_rankPair _ _ h₃ hn

private def dyadicRankCoarseScale (key : BitString) : ℕ :=
  decodeBits (decodeSecond key)

private def dyadicRankSection (key : BitString) : BitString :=
  let k := decodeFirst key
  dyadicBudgetKey (dyadicBudgetScale k) (dyadicBudgetUpper k) (dyadicBudgetSlope k) []

private theorem comp_rankSection : Computable dyadicRankSection := by
  have hbase : Computable (fun key : BitString => decodeSecond (decodeFirst key)) :=
    decodeSecond_computable.comp decodeFirst_computable
  have hn : Computable (fun key => dyadicBudgetScale (decodeFirst key)) :=
    decodeBits_computable.comp hbase
  have ht : Computable (fun key : BitString => decodeSecond (decodeFirst (decodeFirst key))) :=
    decodeSecond_computable.comp (decodeFirst_computable.comp decodeFirst_computable)
  have ha : Computable (fun key => dyadicBudgetUpper (decodeFirst key)) :=
    decodeBits_computable.comp (decodeFirst_computable.comp ht)
  have hb : Computable (fun key => dyadicBudgetSlope (decodeFirst key)) :=
    decodeBits_computable.comp (decodeFirst_computable.comp (decodeSecond_computable.comp ht))
  have hp : Computable (fun key =>
      (dyadicBudgetScale (decodeFirst key), (dyadicBudgetUpper (decodeFirst key),
        dyadicBudgetSlope (decodeFirst key)))) := hn.pair (ha.pair hb)
  unfold dyadicRankSection
  exact Computable.comp
    (f := fun p : ℕ × (ℕ × ℕ) => dyadicBudgetKey p.1 p.2.1 p.2.2 [])
    (g := fun key => (dyadicBudgetScale (decodeFirst key),
      (dyadicBudgetUpper (decodeFirst key), dyadicBudgetSlope (decodeFirst key))))
    comp_rankBudgetKey hp

/-- A short key fixes a whole-budget saturation search, but its output is
the candidate word alone. Decoding normalizes even a noncanonical key. -/
def dyadicSaturatedRankRelation (A : Set ℕ) (d : ℕ) (key candidate : BitString) : Prop :=
  dyadicBudgetSaturation A d (dyadicRankSection key)
    (pairCode (natBits (dyadicRankCoarseScale key)) candidate)

/-- Saturated ancestor words, not strings decorated with their parameters,
are uniformly oracle enumerable. -/
theorem uniformlyREIn_dyadicSaturatedRankRelation (A : Set ℕ) (d : ℕ) :
    UniformlyREIn A (dyadicSaturatedRankRelation A d) := by
  let Z := BitString × BitString
  have hfst : Computable (@Prod.fst BitString BitString) := Computable.fst
  have hsnd : Computable (@Prod.snd BitString BitString) := Computable.snd
  have hm : Computable dyadicRankCoarseScale :=
    decodeBits_computable.comp decodeSecond_computable
  have hmb : Computable (fun z : Z => natBits (dyadicRankCoarseScale z.1)) :=
    natBits_computable.comp (hm.comp hfst)
  have hq := comp_rankPair _ _ hmb hsnd
  have harg := (comp_rankSection.comp hfst).pair hq
  have h : IsREIn A (fun z : Z => dyadicBudgetSaturation A d z.1 z.2) :=
    uniformlyREIn_dyadicBudgetSaturation A d
  exact IsREIn.comp (F := fun z : Z => dyadicBudgetSaturation A d z.1 z.2)
    (f := fun z : Z => (dyadicRankSection z.1,
      pairCode (natBits (dyadicRankCoarseScale z.1)) z.2)) h harg.computableIn

private theorem rankSection_key_decode (n a b m : ℕ) :
    dyadicRankSection (dyadicSaturatedRankKey n a b m) = dyadicBudgetKey n a b [] ∧
    dyadicRankCoarseScale (dyadicSaturatedRankKey n a b m) = m := by
  obtain ⟨hn,ha,hb,_⟩ := dyadicBudgetKey_decode n a b []
  have hm : decodeBits (natBits m) = m := decodeBits_natBits m
  simp only [dyadicRankSection, dyadicRankCoarseScale, dyadicSaturatedRankKey,
    decodeFirst_pairCode, decodeSecond_pairCode, hn, ha, hb, hm, and_self]

/-- Canonical short keys give the intended search on the full complexity universe. -/
theorem dyadicSaturatedRankRelation_key_iff (A : Set ℕ) (d n a b m : ℕ)
    (candidate : BitString) :
    dyadicSaturatedRankRelation A d (dyadicSaturatedRankKey n a b m) candidate ↔
      dyadicBudgetSaturation A d (dyadicBudgetKey n a b []) (pairCode (natBits m) candidate) := by
  obtain ⟨hk,hm⟩ := rankSection_key_decode n a b m
  unfold dyadicSaturatedRankRelation
  rw [hk,hm]

/-- The finite universe of canonical words at scale n and budget a. -/
noncomputable def dyadicSaturatedWordUniverse (A : Set ℕ) (n a : ℕ) : Finset BitString :=
  (dyadicCellComplexityFiber A a n []).image (dyadicCellWord n)

/-- The normalized complexity universe satisfies the strict description bound. -/
theorem card_dyadicSaturatedWordUniverse_lt (A : Set ℕ) (n a : ℕ) :
    (dyadicSaturatedWordUniverse A n a).card < 2^(a+1) := by
  apply oracleBudget_card_lt A [] a
  intro w hw
  obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hw
  have h := ((mem_dyadicCellComplexityFiber A a n [] Q).mp hQ).2
  rw [← oraclePrefixComplexity_coe]
  exact_mod_cast h

/-- A finite model of the saturation section for every supplied key. -/
noncomputable def dyadicSaturatedRankCover (A : Set ℕ) (d : ℕ)
    (key : BitString) : Finset BitString :=
  let k := decodeFirst key
  let n := dyadicBudgetScale k
  let a := dyadicBudgetUpper k
  let b := dyadicBudgetSlope k
  let m := dyadicRankCoarseScale key
  saturatedAddresses (dyadicGreedyAncestor m) (dyadicSaturatedWordUniverse A n a)
    (dyadicBudgetCap d (dyadicBudgetKey n a b []) m)

private lemma saturation_iff_mem_saturatedAddresses (A : Set ℕ)
    (d n a b m : ℕ) (candidate : BitString) :
    dyadicBudgetSaturation A d (dyadicBudgetKey n a b [])
        (pairCode (natBits m) candidate) ↔
      candidate ∈ saturatedAddresses (dyadicGreedyAncestor m)
        (dyadicSaturatedWordUniverse A n a) (dyadicBudgetCap d (dyadicBudgetKey n a b []) m) := by
  have hp : 0 < dyadicBudgetCap d (dyadicBudgetKey n a b []) m := by
    rw [dyadicBudgetCap_key]
    positivity
  rw [dyadicBudgetSaturation_key_iff, mem_saturatedAddresses_iff _ _ hp]
  have dh : decodeBits (natBits m) = m := decodeBits_natBits m
  have hh (z : BitString) :
      dyadicSaturationHit (dyadicBudgetKey n a b [], pairCode (natBits m) candidate) z = true ↔
        dyadicGreedyAncestor m z = candidate := by
    simp only [dyadicSaturationHit, decodeFirst_pairCode, decodeSecond_pairCode, dh,
      dyadicCoarseWordHit, dyadicGreedyAncestor, decide_eq_true_eq]
  simp only [dyadicSaturatedWordUniverse, hh]

/-- The finite cover is exact, also for a noncanonical section key. -/
theorem dyadicSaturatedRankRelation_iff_mem_cover (A : Set ℕ) (d : ℕ)
    (key candidate : BitString) :
    dyadicSaturatedRankRelation A d key candidate ↔
      candidate ∈ dyadicSaturatedRankCover A d key := by
  unfold dyadicSaturatedRankRelation dyadicRankSection dyadicSaturatedRankCover
  exact saturation_iff_mem_saturatedAddresses A d _ _ _ _ candidate

private theorem dyadicSaturatedRankCover_key (A : Set ℕ) (d n a b m : ℕ) :
    dyadicSaturatedRankCover A d (dyadicSaturatedRankKey n a b m) =
      saturatedAddresses (dyadicGreedyAncestor m) (dyadicSaturatedWordUniverse A n a)
        (2^(a-b*m/n+dyadicBudgetPadding d n)) := by
  obtain ⟨hn,ha,hb,_⟩ := dyadicBudgetKey_decode n a b []
  obtain ⟨_,hm⟩ := rankSection_key_decode n a b m
  unfold dyadicSaturatedRankCover
  rw [hm]
  simp only [dyadicSaturatedRankKey, decodeFirst_pairCode, hn, ha, hb, dyadicBudgetCap_key]

/-- The rank ceiling is strict when a canonical saturation section can
have members; the complementary exponent boundary gives no candidates. -/
theorem dyadicSaturatedRankCover_bounds (A : Set ℕ) (d n a b m : ℕ)
    (hba : b ≤ a) (hmn : m ≤ n) :
    let D := dyadicBudgetPadding d n
    let q := b*m/n
    let S := dyadicSaturatedRankCover A d (dyadicSaturatedRankKey n a b m)
    (q+1 ≤ D → S = ∅) ∧ (D < q+1 → S.card < 2^((q+1)-D)) := by
  dsimp only
  rw [dyadicSaturatedRankCover_key]
  have hq : b*m/n ≤ a := dyadicScaledBudget_le hba hmn
  have hU := card_dyadicSaturatedWordUniverse_lt A n a
  exact ⟨fun hD => saturatedAddresses_eq_empty_of_exponent_boundary _ _ hq hD hU,
    fun hD => card_saturatedAddresses_lt_rankCeiling _ _ hq hD hU⟩

/-- The total short-key length is the explicit cost of the four framed numerals. -/
theorem dyadicSaturatedRankKey_length (n a b m : ℕ) :
    (dyadicSaturatedRankKey n a b m).length =
      8*(natBits a).length + 8*(natBits b).length + 2*(natBits n).length +
       (natBits m).length + 31 := by
  have htwo : (natBits 2).length = 2 := by decide
  simp only [dyadicSaturatedRankKey, dyadicBudgetKey, dyadicProfileAdvice, length_pairCode,
    List.length_cons, List.length_nil, List.foldr_cons, List.foldr_nil, htwo]
  omega

attribute [local irreducible] dyadicSaturatedRankCover dyadicSaturatedRankRelation

private theorem rankCeiling_of_mem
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

private theorem rankKey_has_strict_cover (A : Set ℕ) (d n a b m : ℕ)
    (candidate : BitString) (hba : b ≤ a) (hmn : m ≤ n)
    (hw : dyadicSaturatedRankRelation A d (dyadicSaturatedRankKey n a b m) candidate) :
    let J := (b*m/n+1)-dyadicBudgetPadding d n
    0 < J ∧ (dyadicSaturatedRankCover A d (dyadicSaturatedRankKey n a b m)).card < 2^J := by
  let k := dyadicSaturatedRankKey n a b m
  let S := dyadicSaturatedRankCover A d k
  change 0 < (b*m/n+1)-dyadicBudgetPadding d n ∧
    S.card < 2^((b*m/n+1)-dyadicBudgetPadding d n)
  have hmem : candidate ∈ S := by
    change candidate ∈ dyadicSaturatedRankCover A d k
    rw [← dyadicSaturatedRankRelation_iff_mem_cover]
    exact hw
  have hBounds : (b*m/n+1 ≤ dyadicBudgetPadding d n → S = ∅) ∧
      (dyadicBudgetPadding d n < b*m/n+1 →
        S.card < 2^((b*m/n+1)-dyadicBudgetPadding d n)) :=
    dyadicSaturatedRankCover_bounds A d n a b m hba hmn
  exact rankCeiling_of_mem S candidate (b*m/n) (dyadicBudgetPadding d n)
    hmem hBounds.1 hBounds.2

/-- A saturated candidate has a short one-based oracle rank description.
All long advice is excluded and the decoder constant is chosen before
the four numerical parameters and the candidate. -/
theorem exists_oracleComplexity_le_dyadicSaturatedRank
    (A : Set ℕ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n a b m : ℕ) (candidate : BitString),
      b ≤ a → m ≤ n →
      dyadicBudgetSaturation A d (dyadicBudgetKey n a b [])
        (pairCode (natBits m) candidate) →
      let J := (b*m/n+1)-dyadicBudgetPadding d n
      let key := dyadicSaturatedRankKey n a b m
      0 < J ∧ (oracleComplexity A candidate : ℝ) ≤
        (J : ℝ) + 2*(key.length : ℝ) + 1 +
        2*Real.logb 2 ((J : ℝ) + 2*(key.length : ℝ) + 2) + C := by
  let P := dyadicSaturatedRankRelation A d
  let S := dyadicSaturatedRankCover A d
  have hRE : UniformlyREIn A P := uniformlyREIn_dyadicSaturatedRankRelation A d
  have hCover : ∀ k z, P k z → z ∈ S k :=
    fun k z hz => (dyadicSaturatedRankRelation_iff_mem_cover A d k z).mp hz
  obtain ⟨C,hC,hcode⟩ := exists_oracleComplexity_le_short_rank A P hRE
  refine ⟨C,hC,?_⟩
  intro n a b m candidate hba hmn hs
  let key := dyadicSaturatedRankKey n a b m
  let J := (b*m/n+1)-dyadicBudgetPadding d n
  have hw : P key candidate :=
    (dyadicSaturatedRankRelation_key_iff A d n a b m candidate).mpr hs
  obtain ⟨hpos,hLt⟩ := rankKey_has_strict_cover A d n a b m candidate hba hmn hw
  change 0 < J ∧ (oracleComplexity A candidate : ℝ) ≤
    (J : ℝ) + 2*(key.length : ℝ) + 1 +
      2*Real.logb 2 ((J : ℝ) + 2*(key.length : ℝ) + 2) + C
  exact ⟨hpos, hcode key candidate hw J S hCover hLt⟩

end Kolmogorov.PointToSet
