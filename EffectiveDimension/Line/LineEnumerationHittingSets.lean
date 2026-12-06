/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic

/-!
# Finite hitting sets for compatible line descriptions

Lutz and Stull, *Bounding the dimension of points on a line*,
arXiv:1612.00143v3, Lemma 6. A bounded finite family of queries can be hit
by a short list of block positions. Counting functions that miss a
query gives the bound using finite cardinalities.
-/

namespace Kolmogorov.PointToSet

open scoped BigOperators

private theorem lineHitting_oneRound_half (m d n : ℕ)
    (hd : 0 < d) (hdm : d ≤ m) (hn : m ≤ n * d) :
    2 * (m - d) ^ n ≤ m ^ n := by
  by_cases hEq : m = d
  · subst m
    have hn0 : n ≠ 0 := by
      intro hz
      simp only [hz, zero_mul] at hn
      omega
    simp [zero_pow hn0]
  · have hgap : 0 < m - d := by omega
    let M : ℝ := (m - d : ℕ)
    have hM : 0 < M := Nat.cast_pos.mpr hgap
    have hN : (m : ℝ) ≤ (n : ℝ) * (d : ℝ) := by exact_mod_cast hn
    have hm : M + d = (m : ℝ) := by
      dsimp only [M]
      rw [Nat.cast_sub hdm]
      ring
    have hMle : M ≤ (m : ℝ) := by
      linarith only [hm, Nat.cast_nonneg (α := ℝ) d]
    let x : ℝ := (d : ℝ) / M
    have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg d) hM.le
    have hSmall : (1 : ℝ) ≤ (n : ℝ) * x := by
      dsimp only [x]
      rw [← mul_div_assoc]
      exact (le_div_iff₀ hM).mpr (by simpa only [one_mul] using hMle.trans hN)
    have hTwo : (2 : ℝ) ≤ (1 + x) ^ n :=
      (by linarith only [hSmall] : 2 ≤ 1 + (n : ℝ) * x).trans (one_add_mul_le_pow (by linarith only [hx] : -2 ≤ x) n)
    have heq : (1 + x) * M = (m : ℝ) := by
      dsimp only [x]
      rw [add_mul, one_mul, div_mul_cancel₀ _ hM.ne']
      exact hm
    have hh : (2 : ℝ) * M ^ n ≤ (m : ℝ) ^ n := by
      calc
        _ ≤ (1 + x) ^ n * M ^ n := mul_le_mul_of_nonneg_right hTwo (pow_nonneg hM.le _)
        _ = ((1 + x) * M) ^ n := (mul_pow _ _ _).symm
        _ = _ := by rw [heq]
    have hh' : ((2 * (m - d) ^ n : ℕ) : ℝ) ≤ ((m ^ n : ℕ) : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, M] using hh
    exact Nat.cast_le.mp hh'

open Classical in
private theorem lineHitting_bad_maps_card {Q B : Type*} [Fintype B]
    (hits : Q → B → Prop) (q : Q) (s d : ℕ)
    (hd : d ≤ (Finset.univ.filter (hits q)).card) :
    ((Finset.univ : Finset (Fin s → B)).filter (fun f => ∀ i : Fin s, ¬ hits q (f i))).card
      ≤ (Fintype.card B - d) ^ s := by
  let good := (Finset.univ : Finset B).filter (hits q)
  let avoid := (Finset.univ : Finset B) \ good
  let bad := (Finset.univ : Finset (Fin s → B)).filter (fun f => ∀ i : Fin s, ¬ hits q (f i))
  let f (g : bad) (i : Fin s) : avoid :=
    ⟨g.val i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun h => (Finset.mem_filter.mp g.property).2 i (Finset.mem_filter.mp h).2⟩⟩
  have hInj : Function.Injective f := by
    intro g h heq
    apply Subtype.ext
    funext i
    exact congrArg (fun F : Fin s → avoid => (F i).val) heq
  have hAtMost := Fintype.card_le_of_injective f hInj
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at hAtMost
  have hAvoid : avoid.card ≤ Fintype.card B - d := by
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ good)
    change avoid.card + good.card = (Finset.univ : Finset B).card at hadd
    rw [Finset.card_univ] at hadd
    change d ≤ good.card at hd
    omega
  exact hAtMost.trans (Nat.pow_le_pow_left hAvoid _)

open Classical in
private theorem lineHitting_exists_of_sample_bound {Q B : Type*} [Fintype Q] [Fintype B]
    (hits : Q → B → Prop) (d s : ℕ)
    (hd : ∀ q, d ≤ (Finset.univ.filter (hits q)).card)
    (hBound : Fintype.card Q * (Fintype.card B - d) ^ s < (Fintype.card B) ^ s) :
    ∃ S : Finset B, S.card ≤ s ∧ ∀ q, ∃ b ∈ S, hits q b := by
  let bad (q : Q) :=
    (Finset.univ : Finset (Fin s → B)).filter (fun f => ∀ i : Fin s, ¬ hits q (f i))
  let badAll := (Finset.univ : Finset Q).biUnion bad
  have hcard : badAll.card < Fintype.card (Fin s → B) := by
    have hsum : badAll.card ≤ Fintype.card Q * (Fintype.card B - d) ^ s := by
      calc
        _ ≤ ∑ q ∈ (Finset.univ : Finset Q), (bad q).card := Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ (Finset.univ : Finset Q), (Fintype.card B - d) ^ s :=
          Finset.sum_le_sum fun q _ => lineHitting_bad_maps_card hits q s d (hd q)
        _ = _ := by simp
    simpa only [Fintype.card_fun, Fintype.card_fin] using hsum.trans_lt hBound
  obtain ⟨g, hg⟩ : ∃ g : Fin s → B, g ∉ badAll := by
    by_contra hn
    have hAll : ∀ g : Fin s → B, g ∈ badAll := fun g => by
      by_contra hNo
      exact hn ⟨g, hNo⟩
    have heq : badAll = Finset.univ := Finset.eq_univ_of_forall hAll
    rw [heq, Finset.card_univ] at hcard
    exact (lt_irrefl _ hcard)
  let S := (Finset.univ : Finset (Fin s)).image g
  refine ⟨S, Finset.card_image_le.trans_eq (by simp), ?_⟩
  intro q
  by_contra hMiss
  have hAll (i : Fin s) : ¬ hits q (g i) := fun h => hMiss
    ⟨g i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, h⟩
  have hg' : g ∈ bad q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAll⟩
  exact hg (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hg'⟩)

open Classical in
/-- With `d` hits per eligible query and at most `n*d` positions, fewer than
`2^L` queries have a common hitting set of at most `n*L` positions. Positions
can have repeated labels. This is the finite hitting lemma used to sharpen
the enumeration argument in Lutz–Stull, arXiv:1612.00143v3, Lemma 6. -/
theorem lineHitting_exists_of_density {Q B : Type*} [Fintype Q] [Fintype B]
    (hits : Q → B → Prop) (d n L : ℕ) (hd : 0 < d)
    (hPositions : Fintype.card B ≤ n * d) (hQueries : Fintype.card Q < 2 ^ L) :
    ∃ S : Finset B, S.card ≤ n * L ∧
      ∀ q, d ≤ (Finset.univ.filter (hits q)).card → ∃ b ∈ S, hits q b := by
  by_cases hdm : d ≤ Fintype.card B
  · let high := (Finset.univ : Finset Q).filter fun q => d ≤ (Finset.univ.filter (hits q)).card
    let hits' (q : high) : B → Prop := hits q.val
    have hHigh : Fintype.card high < 2 ^ L := by
      rw [Fintype.card_coe]
      exact (Finset.card_filter_le _ _).trans_lt (by simpa using hQueries)
    have hFirst := lineHitting_oneRound_half (Fintype.card B) d n hd hdm hPositions
    have hPowers : 2 ^ L * (Fintype.card B - d) ^ (n * L) ≤ (Fintype.card B) ^ (n * L) := by
      simpa only [mul_pow, pow_mul] using Nat.pow_le_pow_left hFirst L
    have hStrict : Fintype.card high * (Fintype.card B - d) ^ (n * L) < (Fintype.card B) ^ (n * L) := by
      by_cases hZero : (Fintype.card B - d) ^ (n * L) = 0
      · rw [hZero, mul_zero]
        exact pow_pos (hd.trans_le hdm) _
      · exact (Nat.mul_lt_mul_of_pos_right hHigh (Nat.pos_of_ne_zero hZero)).trans_le hPowers
    obtain ⟨S, hS, hHit⟩ := lineHitting_exists_of_sample_bound hits' d (n * L)
      (fun q => (Finset.mem_filter.mp q.property).2) hStrict
    exact ⟨S, hS, fun q hq => hHit ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩⟩
  · refine ⟨∅, by simp, ?_⟩
    intro q hq
    have hCard : (Finset.univ.filter (hits q)).card ≤ (Finset.univ : Finset B).card :=
      Finset.card_filter_le _ _
    rw [Finset.card_univ] at hCard
    exact (hdm (hq.trans hCard)).elim

private theorem lineHitting_filter_finRange_card (m : ℕ) (f : Fin m → Bool) :
    ((List.finRange m).filter f).length =
      (Finset.univ.filter (fun i => f i = true)).card := by
  let L := (List.finRange m).filter f
  have hSub : L.Sublist (List.finRange m) := List.filter_sublist
  have hNodup : L.Nodup := hSub.nodup (List.nodup_finRange m)
  have heq : L.toFinset = Finset.univ.filter (fun i => f i = true) := by
    ext i
    simp [L]
  rw [← heq, List.toFinset_card_of_nodup hNodup]

private theorem lineHitting_list_filter_card {B : Type*} (block : List B) (T : B → Bool) :
    (block.filter T).length =
      (Finset.univ.filter (fun i : Fin block.length => T (block.get i) = true)).card := by
  have hmap : (List.finRange block.length).map block.get = block := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  have heq : block.filter T =
      ((List.finRange block.length).filter (fun i => T (block.get i))).map block.get := by
    conv_lhs => rw [← hmap]
    rw [List.filter_map, Function.comp_def]
  rw [heq, List.length_map]
  exact lineHitting_filter_finRange_card _ _

/-- A list of query labels admits a short sublist of the block hitting every
eligible query. A repeated entry in the block counts at each of its
positions. Lutz–Stull, arXiv:1612.00143v3, Lemma 6, finite block selection. -/
theorem lineHitting_exists_sublist {Q B : Type*} (T : Q → B → Bool)
    (qs : List Q) (block : List B) (d n L : ℕ) (hd : 0 < d)
    (hPositions : block.length ≤ n * d) (hQueries : qs.length < 2 ^ L) :
    ∃ chosen : List B, chosen.Sublist block ∧ chosen.length ≤ n * L ∧
      ∀ q ∈ qs, d ≤ (block.filter (T q)).length → ∃ v ∈ chosen, T q v = true := by
  classical
  let hits (q : Fin qs.length) (i : Fin block.length) := T (qs.get q) (block.get i) = true
  obtain ⟨S, hS, hHit⟩ := lineHitting_exists_of_density hits d n L hd
    (by simpa only [Fintype.card_fin] using hPositions)
    (by simpa only [Fintype.card_fin] using hQueries)
  let picked := (List.finRange block.length).filter (fun i => decide (i ∈ S))
  let chosen := picked.map block.get
  have hmap : (List.finRange block.length).map block.get = block := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  have hSub : picked.Sublist (List.finRange block.length) := List.filter_sublist
  refine ⟨chosen, ?_, ?_, ?_⟩
  · exact hmap ▸ hSub.map block.get
  · have heq : (Finset.univ.filter (fun i : Fin block.length => decide (i ∈ S) = true)) = S := by
      ext i
      simp
    have hlen := lineHitting_filter_finRange_card block.length (fun i => decide (i ∈ S))
    rw [heq] at hlen
    change (picked.map block.get).length ≤ _
    rw [List.length_map]
    exact hlen.trans_le hS
  · intro q hq hDense
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hq
    subst q
    rw [lineHitting_list_filter_card] at hDense
    let H := @Finset.filter (Fin block.length) (hits j)
      (fun i => Classical.propDecidable (hits j i)) Finset.univ
    have hEq : H =
        (Finset.univ.filter (fun i : Fin block.length => T (qs.get j) (block.get i) = true)) := by
      ext i
      simp only [H, Finset.mem_filter, hits]
    have hDense' : d ≤ H.card := by
      rw [hEq]
      exact hDense
    obtain ⟨i, hi, hTi⟩ := hHit j hDense'
    refine ⟨block.get i, List.mem_map.mpr ⟨i, ?_, rfl⟩, hTi⟩
    change i ∈ (List.finRange block.length).filter (fun k => decide (k ∈ S))
    simp [hi]

end Kolmogorov.PointToSet
