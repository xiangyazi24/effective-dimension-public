/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RW51Count

/-!
# Ren–Wang, Lemma 5.2 (the `L²` energy bound)

Source: K. Ren, H. Wang, arXiv:2308.08819v3, Lemma 5.2 and its proof (text l. 829–846).

A multiset of level-`n` squares is a `Finset ι` with positions `pos : ι → ℤ × ℤ`. For a predicate `mem`
(the squares lying in a tube or a tubelet), `rwNcount m n b P pos mem` is `N_{Δ,b}`: the number of occupied
level-`m` cells holding at least `b` points satisfying `mem`.

`rw_energy` is Lemma 5.2 for an abstract family `U` of tubes or tubelets: if two points in different level-`m`
cells lie in at most `C₀ 2^{n-j}/d` members of `U` (`d` their distance), all points lie in one level-`j` cell, and
the points are `(2^{-m}/2^{-j}, 1, K)`-spaced inside it, then
  `b² Σ_{N(t) ≥ 2} N(t)² ≤ 36 C₀ K (m − j) |P|²`.
The two halves are the paper's double count of `J`: `rwNcount_pairs` (each member with `N ≥ 2` carries
`≥ b² N (N−1)` pairs) and `rw_shell_sum` (the dyadic shells around a point).
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

variable {ι τ : Type*} [DecidableEq ι]

/-- The points of `P` in the level-`m` cell `Q` satisfying `mem`. -/
def rwCellCount (m n : ℕ) (P : Finset ι) (pos : ι → ℤ × ℤ) (mem : ι → Prop) [DecidablePred mem]
    (Q : ℤ × ℤ) : ℕ :=
  (P.filter fun i => osAnc m n (pos i) = Q ∧ mem i).card

/-- `N_{Δ,b}`: occupied level-`m` cells holding at least `b` points satisfying `mem`. -/
def rwNcount (m n : ℕ) (b : ℝ) (P : Finset ι) (pos : ι → ℤ × ℤ) (mem : ι → Prop)
    [DecidablePred mem] : ℕ :=
  ((P.image fun i => osAnc m n (pos i)).filter fun Q => b ≤ (rwCellCount m n P pos mem Q : ℝ)).card

/-- The ordered pairs of points of `mem` in different level-`m` cells. -/
def rwPairs (m n : ℕ) (P : Finset ι) (pos : ι → ℤ × ℤ) (mem : ι → Prop) [DecidablePred mem] : ℝ :=
  ∑ i ∈ P, ∑ i' ∈ P,
    if osAnc m n (pos i) ≠ osAnc m n (pos i') ∧ mem i ∧ mem i' then (1 : ℝ) else 0

omit [DecidableEq ι] in
theorem rwPairs_nonneg (m n : ℕ) (P : Finset ι) (pos : ι → ℤ × ℤ) (mem : ι → Prop)
    [DecidablePred mem] : 0 ≤ rwPairs m n P pos mem :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- A member with `N` rich cells carries `≥ b² N (N − 1)` pairs. -/
theorem rwNcount_pairs {m n : ℕ} {b : ℝ} (hb : 0 ≤ b) (P : Finset ι) (pos : ι → ℤ × ℤ)
    (mem : ι → Prop) [DecidablePred mem] :
    b ^ 2 * ((rwNcount m n b P pos mem : ℝ) * ((rwNcount m n b P pos mem : ℝ) - 1)) ≤
      rwPairs m n P pos mem := by
  set anc := fun i => osAnc m n (pos i) with hanc
  set C := (P.image anc).filter fun Q => b ≤ (rwCellCount m n P pos mem Q : ℝ) with hC
  set N := rwNcount m n b P pos mem with hN
  have hNC : N = C.card := rfl
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · rw [h0, Nat.cast_zero, zero_mul, mul_zero]; exact rwPairs_nonneg m n P pos mem
  set Sf : ℤ × ℤ → Finset ι := fun Q => P.filter fun i => anc i = Q ∧ mem i with hSf
  have hdisj : ∀ D : Finset (ℤ × ℤ), (D : Set (ℤ × ℤ)).PairwiseDisjoint Sf := by
    intro D Q _ Q' _ hne
    refine disjoint_left.mpr fun i hi hi' => hne ?_
    rw [← (mem_filter.mp hi).2.1, ← (mem_filter.mp hi').2.1]
  have hcellb : ∀ Q ∈ C, b ≤ ((Sf Q).card : ℝ) := fun Q hQ => (mem_filter.mp hQ).2
  -- the points of `mem` in rich cells
  set S := C.biUnion Sf with hS
  have hScard : (N : ℝ) * b ≤ S.card := by
    rw [hS, card_biUnion (hdisj C)]
    push_cast
    calc (N : ℝ) * b = ∑ _Q ∈ C, b := by rw [sum_const, nsmul_eq_mul, hNC]
      _ ≤ _ := sum_le_sum hcellb
  -- each of them sees `≥ (N-1) b` partners
  have hinner : ∀ i ∈ S, ((N : ℝ) - 1) * b ≤ ∑ i' ∈ P,
      if anc i ≠ anc i' ∧ mem i ∧ mem i' then (1 : ℝ) else 0 := by
    intro i hi
    obtain ⟨Q, hQ, hiQ⟩ := mem_biUnion.mp hi
    obtain ⟨hiP, hQi, hmi⟩ := mem_filter.mp hiQ
    rw [sum_boole]
    have hsub : (C.erase Q).biUnion Sf ⊆ P.filter fun i' => anc i ≠ anc i' ∧ mem i ∧ mem i' := by
      intro i' hi'
      obtain ⟨Q', hQ', hi'Q'⟩ := mem_biUnion.mp hi'
      obtain ⟨hi'P, hQ'i', hmi'⟩ := mem_filter.mp hi'Q'
      refine mem_filter.mpr ⟨hi'P, ?_, hmi, hmi'⟩
      rw [hQi, hQ'i']; exact (ne_of_mem_erase hQ').symm
    have hc := card_le_card hsub
    rw [card_biUnion (hdisj _)] at hc
    have hcR : (∑ Q' ∈ C.erase Q, ((Sf Q').card : ℝ)) ≤
        ((P.filter fun i' => anc i ≠ anc i' ∧ mem i ∧ mem i').card : ℝ) := by exact_mod_cast hc
    refine le_trans ?_ hcR
    have hce : ((C.erase Q).card : ℝ) = N - 1 := by
      rw [card_erase_of_mem hQ, hNC, Nat.cast_sub (card_pos.mpr ⟨Q, hQ⟩)]; simp
    calc ((N : ℝ) - 1) * b = ∑ _Q' ∈ C.erase Q, b := by rw [sum_const, nsmul_eq_mul, hce]
      _ ≤ _ := sum_le_sum fun Q' hQ' => hcellb Q' (mem_of_mem_erase hQ')
  have hSP : S ⊆ P := fun i hi => by
    obtain ⟨Q, -, hiQ⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hiQ).1
  have hN1 : (0 : ℝ) ≤ ((N : ℝ) - 1) * b := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hpos
    nlinarith
  calc b ^ 2 * ((N : ℝ) * ((N : ℝ) - 1)) = ((N : ℝ) * b) * (((N : ℝ) - 1) * b) := by ring
    _ ≤ S.card * (((N : ℝ) - 1) * b) := mul_le_mul_of_nonneg_right hScard hN1
    _ = ∑ _i ∈ S, ((N : ℝ) - 1) * b := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, ∑ i' ∈ P, if anc i ≠ anc i' ∧ mem i ∧ mem i' then (1 : ℝ) else 0 :=
        sum_le_sum hinner
    _ ≤ ∑ i ∈ P, ∑ i' ∈ P, if anc i ≠ anc i' ∧ mem i ∧ mem i' then (1 : ℝ) else 0 :=
        sum_le_sum_of_subset_of_nonneg hSP fun _ _ _ =>
          sum_nonneg fun _ _ => by split_ifs <;> norm_num
    _ = rwPairs m n P pos mem := rfl

/-- Points near `p` at a fixed scale: at most nine level-`r` cells. -/
theorem card_filter_osDist_lt_le {r n : ℕ} {P : Finset ι} {pos : ι → ℤ × ℤ} {B : ℝ}
    (hB : ∀ R : ℤ × ℤ, ((P.filter fun i => osAnc r n (pos i) = R).card : ℝ) ≤ B) (p : ℤ × ℤ) :
    ((P.filter fun i => osDist p (pos i) < 2 ^ (n - r)).card : ℝ) ≤ 9 * B := by
  set a := osAnc r n p
  set nb := (Icc (a.1 - 1) (a.1 + 1)) ×ˢ (Icc (a.2 - 1) (a.2 + 1)) with hnb
  have hsub : (P.filter fun i => osDist p (pos i) < 2 ^ (n - r)) ⊆
      nb.biUnion fun R => P.filter fun i => osAnc r n (pos i) = R := by
    intro i hi
    obtain ⟨hiP, hd⟩ := mem_filter.mp hi
    obtain ⟨h1, h2⟩ := osAnc_adjacent hd
    rw [abs_le] at h1 h2
    refine mem_biUnion.mpr ⟨osAnc r n (pos i), ?_, mem_filter.mpr ⟨hiP, rfl⟩⟩
    rw [hnb, mem_product, mem_Icc, mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hc := (card_le_card hsub).trans card_biUnion_le
  have hnb9 : nb.card = 9 := by
    rw [hnb, card_product, Int.card_Icc, Int.card_Icc]
    have e1 : a.1 + 1 + 1 - (a.1 - 1) = 3 := by ring
    have e2 : a.2 + 1 + 1 - (a.2 - 1) = 3 := by ring
    rw [e1, e2]; rfl
  have hcR : ((P.filter fun i => osDist p (pos i) < 2 ^ (n - r)).card : ℝ) ≤
      ∑ R ∈ nb, ((P.filter fun i => osAnc r n (pos i) = R).card : ℝ) := by exact_mod_cast hc
  refine hcR.trans ?_
  calc ∑ R ∈ nb, ((P.filter fun i => osAnc r n (pos i) = R).card : ℝ) ≤ ∑ _R ∈ nb, B :=
        sum_le_sum fun R _ => hB R
    _ = 9 * B := by rw [sum_const, nsmul_eq_mul, hnb9]; norm_num

/-- **The shell sum.** `Σ_{q ∉ cell(p)} 2^{n-j}/d(p, q) ≤ 18 K (m − j) |P|`. -/
theorem rw_shell_sum {m n j : ℕ} (hjm : j ≤ m) (hmn : m ≤ n) {P : Finset ι} {pos : ι → ℤ × ℤ}
    {K : ℝ} (hK : ∀ r, j ≤ r → r < m → ∀ R : ℤ × ℤ,
      ((P.filter fun i => osAnc r n (pos i) = R).card : ℝ) ≤ K * P.card / 2 ^ (r - j))
    {p : ℤ × ℤ}
    (hsep : ∀ i ∈ P, osAnc m n p ≠ osAnc m n (pos i) → 2 ^ (n - m) ≤ osDist p (pos i))
    (hcol : ∀ i ∈ P, osDist p (pos i) < 2 ^ (n - j)) :
    ∑ i ∈ P, (if osAnc m n p ≠ osAnc m n (pos i) then
      (2 : ℝ) ^ (n - j) / osDist p (pos i) else 0) ≤ 18 * K * (m - j : ℕ) * P.card := by
  set A := P.filter fun i => osAnc m n p ≠ osAnc m n (pos i) with hA
  rw [← sum_filter]
  set D : ι → ℕ := fun i => (osDist p (pos i)).toNat with hD
  have hDpos : ∀ i ∈ A, (0 : ℤ) < osDist p (pos i) := fun i hi => by
    have h := hsep i (mem_filter.mp hi).1 (mem_filter.mp hi).2
    have : (0 : ℤ) < 2 ^ (n - m) := by positivity
    linarith
  have hDeq : ∀ i ∈ A, (D i : ℤ) = osDist p (pos i) := fun i hi =>
    Int.toNat_of_nonneg (hDpos i hi).le
  set lev : ι → ℕ := fun i => Nat.log 2 (D i) with hlev
  have hlevmem : ∀ i ∈ A, lev i ∈ Ico (n - m) (n - j) := by
    intro i hi
    have h1 := hsep i (mem_filter.mp hi).1 (mem_filter.mp hi).2
    have h2 := hcol i (mem_filter.mp hi).1
    rw [← hDeq i hi] at h1 h2
    have h1' : 2 ^ (n - m) ≤ D i := by exact_mod_cast h1
    have h2' : D i < 2 ^ (n - j) := by exact_mod_cast h2
    rw [mem_Ico]
    exact ⟨Nat.le_log_of_pow_le (by norm_num) h1',
      Nat.log_lt_of_lt_pow (by have h3 := hDeq i hi; have h4 := hDpos i hi; omega) h2'⟩
  rw [← sum_fiberwise_of_maps_to hlevmem]
  have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hfib : ∀ l ∈ Ico (n - m) (n - j),
      ∑ i ∈ A.filter (fun i => lev i = l), (2 : ℝ) ^ (n - j) / osDist p (pos i) ≤ 18 * K * P.card := by
    intro l hl
    rw [mem_Ico] at hl
    set r := n - l - 1 with hr
    have hrj : j ≤ r := by omega
    have hrm : r < m := by omega
    have hnr : n - r = l + 1 := by omega
    have hnj : n - j = l + (r - j) + 1 := by omega
    have hterm : ∀ i ∈ A.filter (fun i => lev i = l),
        (2 : ℝ) ^ (n - j) / osDist p (pos i) ≤ 2 ^ (n - j) / 2 ^ l := by
      intro i hi
      obtain ⟨hiA, hil⟩ := mem_filter.mp hi
      have h1 : 2 ^ l ≤ D i := by
        rw [← hil]; exact Nat.pow_log_le_self 2 (by have h3 := hDeq i hiA; have h4 := hDpos i hiA; omega)
      have h1' : (2 : ℝ) ^ l ≤ osDist p (pos i) := by
        rw [← hDeq i hiA]; exact_mod_cast h1
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1'
    have hsub : A.filter (fun i => lev i = l) ⊆ P.filter fun i => osDist p (pos i) < 2 ^ (n - r) := by
      intro i hi
      obtain ⟨hiA, hil⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨(mem_filter.mp hiA).1, ?_⟩
      have h2 : D i < 2 ^ (l + 1) := by
        rw [← hil]; exact Nat.lt_pow_succ_log_self (by norm_num) _
      rw [← hDeq i hiA, hnr]; exact_mod_cast h2
    have hcnt := card_filter_osDist_lt_le (r := r) (n := n) (P := P) (pos := pos)
      (fun R => hK r hrj hrm R) p
    have hcnt' : ((A.filter fun i => lev i = l).card : ℝ) ≤ 9 * (K * P.card / 2 ^ (r - j)) :=
      (by exact_mod_cast card_le_card hsub : ((A.filter fun i => lev i = l).card : ℝ) ≤ _).trans hcnt
    calc ∑ i ∈ A.filter (fun i => lev i = l), (2 : ℝ) ^ (n - j) / osDist p (pos i)
        ≤ ∑ _i ∈ A.filter (fun i => lev i = l), (2 : ℝ) ^ (n - j) / 2 ^ l := sum_le_sum hterm
      _ = ((A.filter fun i => lev i = l).card : ℝ) * (2 ^ (n - j) / 2 ^ l) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ 9 * (K * P.card / 2 ^ (r - j)) * (2 ^ (n - j) / 2 ^ l) :=
          mul_le_mul_of_nonneg_right hcnt' (by positivity)
      _ = 18 * K * P.card := by
          rw [hnj, pow_add, pow_add]; field_simp; ring
  calc ∑ l ∈ Ico (n - m) (n - j), ∑ i ∈ A.filter (fun i => lev i = l),
        (2 : ℝ) ^ (n - j) / osDist p (pos i) ≤ ∑ _l ∈ Ico (n - m) (n - j), 18 * K * P.card :=
        sum_le_sum hfib
    _ = 18 * K * (m - j : ℕ) * P.card := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
        have : n - j - (n - m) = m - j := by omega
        rw [this]; ring

/-- **Ren–Wang, Lemma 5.2** for an abstract family of tubes or tubelets. -/
theorem rw_energy {m n j : ℕ} (hjm : j ≤ m) (hmn : m ≤ n) {P : Finset ι} {pos : ι → ℤ × ℤ}
    {K : ℝ} (hK : ∀ r, j ≤ r → r < m → ∀ R : ℤ × ℤ,
      ((P.filter fun i => osAnc r n (pos i) = R).card : ℝ) ≤ K * P.card / 2 ^ (r - j))
    (hsep : ∀ i ∈ P, ∀ i' ∈ P, osAnc m n (pos i) ≠ osAnc m n (pos i') →
      2 ^ (n - m) ≤ osDist (pos i) (pos i'))
    (hcol : ∀ i ∈ P, ∀ i' ∈ P, osDist (pos i) (pos i') < 2 ^ (n - j))
    {U : Finset τ} {mem : τ → ι → Prop} [∀ t, DecidablePred (mem t)] {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hpair : ∀ i ∈ P, ∀ i' ∈ P, osAnc m n (pos i) ≠ osAnc m n (pos i') →
      ((U.filter fun t => mem t i ∧ mem t i').card : ℝ) ≤ C0 * 2 ^ (n - j) / osDist (pos i) (pos i'))
    {b : ℝ} (hb : 0 ≤ b) :
    b ^ 2 * ∑ t ∈ U.filter (fun t => 2 ≤ rwNcount m n b P pos (mem t)),
        (rwNcount m n b P pos (mem t) : ℝ) ^ 2 ≤ 36 * C0 * K * (m - j : ℕ) * P.card ^ 2 := by
  set U' := U.filter (fun t => 2 ≤ rwNcount m n b P pos (mem t)) with hU'
  -- each rich member carries many pairs
  have h1 : b ^ 2 * ∑ t ∈ U', (rwNcount m n b P pos (mem t) : ℝ) ^ 2 ≤
      2 * ∑ t ∈ U', rwPairs m n P pos (mem t) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun t ht => ?_
    have h2 : (2 : ℝ) ≤ rwNcount m n b P pos (mem t) := by exact_mod_cast (mem_filter.mp ht).2
    have hp := rwNcount_pairs (m := m) (n := n) hb P pos (mem t)
    set N : ℝ := (rwNcount m n b P pos (mem t) : ℝ)
    have : N ^ 2 ≤ 2 * (N * (N - 1)) := by nlinarith
    calc b ^ 2 * N ^ 2 ≤ b ^ 2 * (2 * (N * (N - 1))) := mul_le_mul_of_nonneg_left this (sq_nonneg b)
      _ = 2 * (b ^ 2 * (N * (N - 1))) := by ring
      _ ≤ 2 * rwPairs m n P pos (mem t) := by linarith
  -- the double count
  have h2 : ∑ t ∈ U', rwPairs m n P pos (mem t) ≤
      ∑ i ∈ P, ∑ i' ∈ P, (if osAnc m n (pos i) ≠ osAnc m n (pos i') then C0 * 2 ^ (n - j) / osDist (pos i) (pos i') else 0) := by
    unfold rwPairs
    rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    rw [sum_comm]
    refine sum_le_sum fun i' hi' => ?_
    by_cases hA : osAnc m n (pos i) = osAnc m n (pos i')
    · simp [hA]
    · have e : (∑ t ∈ U', if osAnc m n (pos i) ≠ osAnc m n (pos i') ∧ mem t i ∧ mem t i'
            then (1 : ℝ) else 0) = ((U'.filter fun t => mem t i ∧ mem t i').card : ℝ) := by
        rw [← sum_boole]
        refine sum_congr rfl fun t _ => ?_
        simp only [ne_eq, hA, not_false_eq_true, true_and]
      rw [e]; simp only [ne_eq, hA, not_false_eq_true, ↓reduceIte]
      refine le_trans ?_ (hpair i hi i' hi' hA)
      exact_mod_cast card_le_card (fun t ht => mem_filter.mpr
        ⟨(mem_filter.mp (mem_filter.mp ht).1).1, (mem_filter.mp ht).2⟩)
  have h3 : ∑ i ∈ P, ∑ i' ∈ P,
      (if osAnc m n (pos i) ≠ osAnc m n (pos i') then C0 * 2 ^ (n - j) / osDist (pos i) (pos i') else 0) ≤
      ∑ _i ∈ P, C0 * (18 * K * (m - j : ℕ) * P.card) := by
    refine sum_le_sum fun i hi => ?_
    have hs := rw_shell_sum hjm hmn hK (p := pos i) (fun i' hi' h => hsep i hi i' hi' h)
      (fun i' hi' => hcol i hi i' hi')
    calc ∑ i' ∈ P, (if osAnc m n (pos i) ≠ osAnc m n (pos i') then C0 * 2 ^ (n - j) / osDist (pos i) (pos i') else 0)
        = C0 * ∑ i' ∈ P, (if osAnc m n (pos i) ≠ osAnc m n (pos i') then
            (2 : ℝ) ^ (n - j) / osDist (pos i) (pos i') else 0) := by
          rw [mul_sum]
          refine sum_congr rfl fun i' _ => ?_
          split_ifs <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hC0
  calc b ^ 2 * ∑ t ∈ U', (rwNcount m n b P pos (mem t) : ℝ) ^ 2
      ≤ 2 * ∑ t ∈ U', rwPairs m n P pos (mem t) := h1
    _ ≤ 2 * ∑ _i ∈ P, C0 * (18 * K * (m - j : ℕ) * P.card) := by linarith
    _ = 36 * C0 * K * (m - j : ℕ) * P.card ^ 2 := by rw [sum_const, nsmul_eq_mul]; ring

/-- `|X| ≤ c M` bounds the floor quotient: `|X / M| ≤ c`. -/
theorem abs_ediv_le_of_abs_le {X M c : ℤ} (hM : 0 < M) (h : |X| ≤ c * M) : |X / M| ≤ c := by
  have h1 := Int.ediv_mul_le X hM.ne'
  have h2 := Int.lt_ediv_add_one_mul_self X hM
  rw [abs_le] at h ⊢
  constructor
  · by_contra hc; push Not at hc
    have : (X / M + 1) * M ≤ -c * M := mul_le_mul_of_nonneg_right (by linarith) hM.le
    linarith
  · by_contra hc; push Not at hc
    have : c * M + M ≤ X / M * M := by nlinarith
    nlinarith

/-- Squares in far level-`m` cells are at distance `≥ 2^{n-m}`. -/
theorem osDist_ge_of_osAnc_far {m n : ℕ} {p q : ℤ × ℤ} (h : 2 ≤ osDist (osAnc m n p) (osAnc m n q)) :
    2 ^ (n - m) ≤ osDist p q := by
  by_contra hc; push Not at hc
  obtain ⟨h1, h2⟩ := osAnc_adjacent (r := m) (n := n) hc
  unfold osDist at h
  have : max |(osAnc m n q).1 - (osAnc m n p).1| |(osAnc m n q).2 - (osAnc m n p).2| ≤ 1 :=
    max_le h1 h2
  omega

/-- **Tubes through two squares** (the case `j = 0` of `card_tubelets_two_le`). -/
theorem card_tubes_two_near_le {n c : ℕ} {p q : ℤ × ℤ} (hp : OSUnitCell n p) (hq : OSUnitCell n q)
    (hd : 2 * (2 * (c : ℤ) + 1) ≤ osDist p q) (U : Finset (ℤ × ℤ)) (hU : ∀ T ∈ U, OSSlopeOK n T) :
    ((U.filter fun T => osNear n c p T ∧ osNear n c q T).card : ℝ) ≤
      (10 * c + 6) * (2 * c + 5) * (2 * c + 1) * 2 ^ n / osDist p q := by
  classical
  set e : ℤ × ℤ → (ℤ × ℤ) × (ℤ × ℤ) := fun T => (T, (0, 0)) with he
  have hinj : Function.Injective e := fun T T' h => congrArg Prod.fst h
  set V := U.image e
  have hV : ∀ τ ∈ V, RWTubeletOK n 0 0 τ := by
    intro τ hτ
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hτ
    refine ⟨by rw [Nat.sub_zero]; exact hU T hT, by simp [he], by simp [he]⟩
  have hin : ∀ {x : ℤ × ℤ} (T : ℤ × ℤ), OSUnitCell n x → osNear n c x T → rwInTubelet n 0 c (e T) x := by
    intro x T hx hn
    obtain ⟨h0, h1, -, -⟩ := hx
    refine ⟨?_, ?_⟩
    · simp only [he, Nat.sub_zero]
      exact Int.ediv_eq_zero_of_lt h0 h1
    · simp only [he, sub_zero, rwRow, Nat.sub_zero]
      refine abs_ediv_le_of_abs_le (by positivity) ?_
      unfold osNear at hn
      rw [show x.2 * 2 ^ n - T.1 * x.1 - T.2 * 2 ^ n = -(T.1 * x.1 + T.2 * 2 ^ n - x.2 * 2 ^ n) by ring,
        abs_neg]
      exact hn
  have hsub : (U.filter fun T => osNear n c p T ∧ osNear n c q T).image e ⊆
      V.filter fun τ => rwInTubelet n 0 c τ p ∧ rwInTubelet n 0 c τ q := by
    intro τ hτ
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hτ
    obtain ⟨hTU, h1, h2⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨mem_image_of_mem e hTU, hin T hp h1, hin T hq h2⟩
  have hc := card_le_card hsub
  rw [card_image_of_injective _ hinj] at hc
  have h := card_tubelets_two_le (n := n) (j := 0) (c := c) (R := 0) (Nat.zero_le n) hd V hV
  rw [Nat.sub_zero] at h
  calc ((U.filter fun T => osNear n c p T ∧ osNear n c q T).card : ℝ)
      ≤ ((V.filter fun τ => rwInTubelet n 0 c τ p ∧ rwInTubelet n 0 c τ q).card : ℝ) := by
        exact_mod_cast hc
    _ ≤ _ := h
    _ = _ := by push_cast; ring

/-- **The weak estimate** (23): Lemma 5.2 for `δ`-tubes. -/
theorem renWang_richTube_quadraticCount {m n : ℕ} (hmn : m + 5 ≤ n) {P : Finset ι} {pos : ι → ℤ × ℤ}
    (hPu : ∀ i ∈ P, OSUnitCell n (pos i)) {K : ℝ}
    (hK : ∀ r, r < m → ∀ R : ℤ × ℤ,
      ((P.filter fun i => osAnc r n (pos i) = R).card : ℝ) ≤ K * P.card / 2 ^ r)
    (hsep : ∀ i ∈ P, ∀ i' ∈ P, osAnc m n (pos i) ≠ osAnc m n (pos i') →
      2 ≤ osDist (osAnc m n (pos i)) (osAnc m n (pos i')))
    {Tset : Finset (ℤ × ℤ)} (hT : ∀ T ∈ Tset, OSSlopeOK n T) {a b : ℝ} (ha : 2 ≤ a) (hb : 0 < b)
    (hN : ∀ T ∈ Tset, a ≤ rwNcount m n b P pos (fun i => osNear n 6 (pos i) T)) :
    (Tset.card : ℝ) * a ^ 2 * b ^ 2 ≤ 36 * 14586 * K * m * P.card ^ 2 := by
  have hsep' : ∀ i ∈ P, ∀ i' ∈ P, osAnc m n (pos i) ≠ osAnc m n (pos i') →
      2 ^ (n - m) ≤ osDist (pos i) (pos i') := fun i hi i' hi' h =>
    osDist_ge_of_osAnc_far (hsep i hi i' hi' h)
  have hE := rw_energy (j := 0) (Nat.zero_le m) (by omega) (P := P) (pos := pos) (K := K)
    (fun r _ hr R => by rw [Nat.sub_zero]; exact hK r hr R) hsep'
    (fun i hi i' hi' => by rw [Nat.sub_zero]; exact osDist_lt (hPu i hi) (hPu i' hi'))
    (U := Tset) (mem := fun T i => osNear n 6 (pos i) T) (C0 := 14586) (by norm_num)
    (fun i hi i' hi' h => by
      have hd : 2 * (2 * ((6 : ℕ) : ℤ) + 1) ≤ osDist (pos i) (pos i') := by
        have h1 := hsep' i hi i' hi' h
        have h2 : (32 : ℤ) ≤ 2 ^ (n - m) := by
          calc (32 : ℤ) = 2 ^ 5 := by norm_num
            _ ≤ 2 ^ (n - m) := pow_le_pow_right₀ (by norm_num) (by omega)
        push_cast; linarith
      have := card_tubes_two_near_le (hPu i hi) (hPu i' hi') hd Tset hT
      rw [Nat.sub_zero]
      refine this.trans (le_of_eq ?_)
      push_cast; ring)
    hb.le
  have hfilt : Tset.filter (fun T => 2 ≤ rwNcount m n b P pos (fun i => osNear n 6 (pos i) T)) = Tset :=
    filter_true_of_mem fun T hT => by
      have := (ha.trans (hN T hT)); exact_mod_cast this
  rw [hfilt, Nat.sub_zero] at hE
  have hsum : (Tset.card : ℝ) * a ^ 2 ≤
      ∑ T ∈ Tset, (rwNcount m n b P pos (fun i => osNear n 6 (pos i) T) : ℝ) ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun T hT => pow_le_pow_left₀ (by linarith) (hN T hT) 2
  calc (Tset.card : ℝ) * a ^ 2 * b ^ 2 = b ^ 2 * ((Tset.card : ℝ) * a ^ 2) := by ring
    _ ≤ b ^ 2 * ∑ T ∈ Tset, (rwNcount m n b P pos (fun i => osNear n 6 (pos i) T) : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg b)
    _ ≤ _ := hE
    _ = _ := by ring

end

end Kolmogorov.PointToSet
