/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSThickTubes

/-!
# Orponen–Shmerkin, Lemma 2.7: small `(δ, s)`-subsets

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Lemma 2.7 (text l. 452): a `(δ, s, C)`-set contains a
`(δ, s, O(C))`-subset of cardinality `≤ δ^{-s}`. The source gives no proof.

Dyadic form (`exists_small_nonconc_subset`): a `(δ, s, C)`-set `P` (level `n`, `δ = 2⁻ⁿ`) contains a
`(δ, s, 2C)`-set `K` with `|K| δ^s ≤ |D_1(P)|` (the number of unit cells meeting `P`) and `2C δ^s |K| ≥ 1`.

Proof (discrete Frostman lemma): prune bottom-up, level by level, keeping at most
`cap_i = ⌊(2^{n-i})^s⌋` elements below each level-`i` cell. With `λ = 1/(2Cδ^s|P|)`, induction on the
level shows `|K ∩ Q| ≥ λ |P ∩ Q|`: the children's bounds add up, and `λ|P ∩ Q| ≤ (2^{n-i})^s/2 ≤ cap_i` by
the nonconcentration of `P`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- Keep at most `c` elements of `A`. -/
def trimTo {α : Type*} (A : Finset α) (c : ℕ) : Finset α :=
  if h : c ≤ A.card then Classical.choose (Finset.exists_subset_card_eq h) else A

theorem trimTo_subset {α : Type*} (A : Finset α) (c : ℕ) : trimTo A c ⊆ A := by
  unfold trimTo; split_ifs with h
  · exact (Classical.choose_spec (Finset.exists_subset_card_eq h)).1
  · exact subset_rfl

theorem card_trimTo {α : Type*} (A : Finset α) (c : ℕ) : (trimTo A c).card = min c A.card := by
  unfold trimTo; split_ifs with h
  · rw [(Classical.choose_spec (Finset.exists_subset_card_eq h)).2, min_eq_left h]
  · rw [min_eq_right (by omega)]

/-- The capacity of a level-`i` cell: `⌊(2^{n-i})^s⌋`. -/
def osCap (n i : ℕ) (s : ℝ) : ℕ := ⌊((2 : ℝ) ^ (n - i)) ^ s⌋₊

/-- Prune below every level-`i` cell to its capacity. -/
def trimLevel (n i : ℕ) (s : ℝ) (A : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (A.image (osAnc i n)).biUnion
    (fun Q => trimTo (A.filter fun T => osAnc i n T = Q) (osCap n i s))

theorem trimLevel_subset (n i : ℕ) (s : ℝ) (A : Finset (ℤ × ℤ)) : trimLevel n i s A ⊆ A := by
  intro T hT
  obtain ⟨Q, -, hTQ⟩ := mem_biUnion.mp hT
  exact (mem_filter.mp (trimTo_subset _ _ hTQ)).1

theorem filter_trimLevel (n i : ℕ) (s : ℝ) (A : Finset (ℤ × ℤ)) (Q : ℤ × ℤ) :
    (trimLevel n i s A).filter (fun T => osAnc i n T = Q) =
      trimTo (A.filter fun T => osAnc i n T = Q) (osCap n i s) := by
  ext T; constructor
  · intro hT
    obtain ⟨hT1, hT2⟩ := mem_filter.mp hT
    obtain ⟨Q', -, hTQ'⟩ := mem_biUnion.mp hT1
    have := (mem_filter.mp (trimTo_subset _ _ hTQ')).2
    rw [hT2] at this; rw [this]; exact hTQ'
  · intro hT
    have h := mem_filter.mp (trimTo_subset _ _ hT)
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨Q, h.2 ▸ mem_image_of_mem _ h.1, hT⟩, h.2⟩

/-- The pruning stages: stage `t` has been pruned at levels `n - 1, …, n - t`. -/
def pruneStage (n : ℕ) (s : ℝ) (P : Finset (ℤ × ℤ)) : ℕ → Finset (ℤ × ℤ)
  | 0 => P
  | t + 1 => trimLevel n (n - (t + 1)) s (pruneStage n s P t)

theorem osAnc_self (n : ℕ) (T : ℤ × ℤ) : osAnc n n T = T := by
  rw [osAnc_eq]; simp

/-- Counting below a level-`i` cell through its level-`(i+1)` children. -/
theorem card_filter_anc_children {i n : ℕ} (hi : i + 1 ≤ n) (A P : Finset (ℤ × ℤ)) (hAP : A ⊆ P)
    (Q : ℤ × ℤ) :
    (A.filter fun T => osAnc i n T = Q).card =
      ∑ Q' ∈ (P.filter fun T => osAnc i n T = Q).image (osAnc (i + 1) n),
        (A.filter fun T => osAnc (i + 1) n T = Q').card := by
  rw [card_eq_sum_card_fiberwise (s := A.filter fun T => osAnc i n T = Q) (f := osAnc (i + 1) n)
    (t := (P.filter fun T => osAnc i n T = Q).image (osAnc (i + 1) n))
    fun T hT => mem_image_of_mem _ (mem_filter.mpr ⟨hAP (mem_filter.mp hT).1, (mem_filter.mp hT).2⟩)]
  refine sum_congr rfl fun Q' hQ' => ?_
  obtain ⟨T₀, hT₀, rfl⟩ := mem_image.mp hQ'
  congr 1; ext T
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    rw [← osAnc_comp (Nat.le_succ i) hi, h3, osAnc_comp (Nat.le_succ i) hi]
    exact (mem_filter.mp hT₀).2

theorem half_le_floor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 := Nat.lt_floor_add_one x
  have h2 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.one_le_floor_iff x |>.mpr hx
  by_cases hx2 : x < 2
  · linarith
  · push Not at hx2; linarith

/-- The capacity in terms of side lengths: `(2^{n-i})^s = side i^s / side n^s`. -/
theorem two_pow_rpow_eq {n i : ℕ} (hi : i ≤ n) (s : ℝ) :
    ((2 : ℝ) ^ (n - i)) ^ s * FrostmanDyadic.side n ^ s = FrostmanDyadic.side i ^ s := by
  rw [side_eq_side_div hi, Real.mul_rpow (FrostmanDyadic.side_pos n).le (by positivity), mul_comm]

/-- **Orponen–Shmerkin, Lemma 2.7** (dyadic form). -/
theorem exists_small_nonconc_subset {n : ℕ} {s C : ℝ} {P : Finset (ℤ × ℤ)}
    (hP : IsDyadicNonconcentrated n s C P) :
    ∃ K ⊆ P, IsDyadicNonconcentrated n s (2 * C) K ∧
      (K.card : ℝ) * FrostmanDyadic.side n ^ s ≤ (P.image (osAnc 0 n)).card ∧
      1 ≤ 2 * C * FrostmanDyadic.side n ^ s * K.card := by
  classical
  obtain ⟨hPne, hs, hC, hPd⟩ := hP
  have hsn : 0 < FrostmanDyadic.side n ^ s := Real.rpow_pos_of_pos (FrostmanDyadic.side_pos n) s
  have hPc : (0 : ℝ) < P.card := by exact_mod_cast hPne.card_pos
  -- `C δ^s |P| ≥ 1` from a single cell at level `n`
  obtain ⟨T₀, hT₀⟩ := hPne
  have hCpos : 1 ≤ C * FrostmanDyadic.side n ^ s * P.card := by
    have h := hPd n le_rfl T₀
    have : 1 ≤ (dyadicDescendants n n P T₀).card :=
      card_pos.mpr ⟨T₀, mem_filter.mpr ⟨hT₀, osAnc_self n T₀⟩⟩
    have : (1 : ℝ) ≤ (dyadicDescendants n n P T₀).card := by exact_mod_cast this
    linarith
  have hDpos : 0 < 2 * C * FrostmanDyadic.side n ^ s * P.card := by linarith
  have hC0 : 0 < C := by
    rcases hC.lt_or_eq with h | h
    · exact h
    · rw [← h] at hCpos; simp at hCpos; linarith
  set lam : ℝ := 1 / (2 * C * FrostmanDyadic.side n ^ s * P.card) with hlam
  have hlam0 : 0 ≤ lam := div_nonneg zero_le_one hDpos.le
  have hlam1 : lam ≤ 1 := by
    rw [hlam, div_le_one hDpos]; linarith
  -- `λ |P ∩ Q| ≤ (2^{n-i})^s / 2`
  have hlamcap : ∀ i, i ≤ n → ∀ Q, lam * (P.filter fun T => osAnc i n T = Q).card ≤ osCap n i s := by
    intro i hi Q
    have h := hPd i hi Q
    have e := two_pow_rpow_eq hi s
    have hx : (1 : ℝ) ≤ ((2 : ℝ) ^ (n - i)) ^ s :=
      Real.one_le_rpow (one_le_pow₀ (by norm_num)) hs
    refine le_trans ?_ (half_le_floor hx)
    have : lam * ((dyadicDescendants i n P Q).card : ℝ) ≤
        lam * (C * FrostmanDyadic.side i ^ s * P.card) := mul_le_mul_of_nonneg_left h hlam0
    refine this.trans (le_of_eq ?_)
    rw [hlam, ← e]; field_simp
  -- the invariants
  have hinv : ∀ t, t ≤ n → pruneStage n s P t ⊆ P ∧
      (∀ i, n - t ≤ i → i ≤ n → ∀ Q,
        ((pruneStage n s P t).filter fun T => osAnc i n T = Q).card ≤ osCap n i s) ∧
      ∀ Q, lam * (P.filter fun T => osAnc (n - t) n T = Q).card ≤
        ((pruneStage n s P t).filter fun T => osAnc (n - t) n T = Q).card := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨subset_rfl, fun i hi hin Q => ?_, fun Q => ?_⟩
      · have hin' : i = n := by omega
        subst hin'
        have h1 : (osCap i i s) = 1 := by simp [osCap]
        rw [h1]
        refine card_le_one.mpr fun a ha b hb => ?_
        have ha' := (mem_filter.mp ha).2; have hb' := (mem_filter.mp hb).2
        rw [osAnc_self] at ha' hb'; rw [ha', hb']
      · simp only [pruneStage, Nat.sub_zero]
        have h0 : (0 : ℝ) ≤ (P.filter fun T => osAnc n n T = Q).card := by positivity
        nlinarith
    | succ t ih =>
      intro ht
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have hstep : pruneStage n s P (t + 1) = trimLevel n (n - (t + 1)) s (pruneStage n s P t) := rfl
      refine ⟨hstep ▸ (trimLevel_subset _ _ _ _).trans h1, fun i hi hin Q => ?_, fun Q => ?_⟩
      · rcases Nat.eq_or_lt_of_le hi with hieq | hilt
        · subst hieq
          rw [hstep, filter_trimLevel, card_trimTo]; exact min_le_left _ _
        · refine le_trans (card_le_card ?_) (h2 i (by omega) hin Q)
          rw [hstep]; exact filter_subset_filter _ (trimLevel_subset _ _ _ _)
      · rw [hstep, filter_trimLevel, card_trimTo]
        rw [Nat.cast_min, le_min_iff]
        refine ⟨hlamcap _ (by omega) Q, ?_⟩
        have hi1 : n - (t + 1) + 1 = n - t := by omega
        have hc1 := card_filter_anc_children (i := n - (t + 1)) (n := n) (by omega)
          (pruneStage n s P t) P h1 Q
        have hc2 := card_filter_anc_children (i := n - (t + 1)) (n := n) (by omega) P P subset_rfl Q
        rw [hi1] at hc1 hc2
        rw [hc1, hc2]; push_cast
        rw [mul_sum]
        exact sum_le_sum fun Q' _ => h3 Q'
  obtain ⟨hK1, hK2, hK3⟩ := hinv n le_rfl
  set K := pruneStage n s P n with hK
  rw [Nat.sub_self] at hK3
  -- lower bound on `|K|`
  have hKlow : 1 ≤ 2 * C * FrostmanDyadic.side n ^ s * K.card := by
    have hsum : lam * P.card ≤ K.card := by
      rw [card_eq_sum_card_fiberwise (s := P) (f := osAnc 0 n) (t := P.image (osAnc 0 n))
        fun T hT => mem_image_of_mem _ hT]
      rw [card_eq_sum_card_fiberwise (s := K) (f := osAnc 0 n) (t := P.image (osAnc 0 n))
        fun T hT => mem_image_of_mem _ (hK1 hT)]
      push_cast; rw [mul_sum]
      exact sum_le_sum fun Q _ => hK3 Q
    have e : lam * P.card * (2 * C * FrostmanDyadic.side n ^ s) = 1 := by
      rw [hlam]; field_simp
    nlinarith [mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ 2 * C * FrostmanDyadic.side n ^ s)]
  have hKc : (0 : ℝ) < K.card := by
    by_contra h; push Not at h
    have : (K.card : ℝ) = 0 := le_antisymm h (by positivity)
    rw [this, mul_zero] at hKlow; linarith
  refine ⟨K, hK1, ⟨card_pos.mp (by exact_mod_cast hKc), hs, by linarith, fun m hm Q => ?_⟩, ?_, hKlow⟩
  · -- nonconcentration with constant `2C`
    have h := hK2 m (by omega) hm Q
    have hx : (osCap n m s : ℝ) ≤ ((2 : ℝ) ^ (n - m)) ^ s :=
      Nat.floor_le (Real.rpow_nonneg (by positivity) s)
    have e := two_pow_rpow_eq hm s
    have hcap : (osCap n m s : ℝ) * FrostmanDyadic.side n ^ s ≤ FrostmanDyadic.side m ^ s := by
      rw [← e]; exact mul_le_mul_of_nonneg_right hx hsn.le
    have h' : ((dyadicDescendants m n K Q).card : ℝ) ≤ osCap n m s := by exact_mod_cast h
    have hsm : 0 ≤ FrostmanDyadic.side m ^ s := (Real.rpow_pos_of_pos (FrostmanDyadic.side_pos m) s).le
    -- `|K ∩ Q| ≤ cap ≤ side_m^s / side_n^s ≤ 2C side_m^s |K|`
    have : ((dyadicDescendants m n K Q).card : ℝ) * FrostmanDyadic.side n ^ s ≤
        FrostmanDyadic.side m ^ s * (2 * C * FrostmanDyadic.side n ^ s * K.card) := by
      calc ((dyadicDescendants m n K Q).card : ℝ) * FrostmanDyadic.side n ^ s
          ≤ (osCap n m s : ℝ) * FrostmanDyadic.side n ^ s := mul_le_mul_of_nonneg_right h' hsn.le
        _ ≤ FrostmanDyadic.side m ^ s := hcap
        _ = FrostmanDyadic.side m ^ s * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hKlow hsm
    have e2 : FrostmanDyadic.side m ^ s * (2 * C * FrostmanDyadic.side n ^ s * K.card) =
        (2 * C * FrostmanDyadic.side m ^ s * K.card) * FrostmanDyadic.side n ^ s := by ring
    rw [e2] at this
    exact le_of_mul_le_mul_right this hsn
  · -- upper bound on `|K|`
    have hcap0 : (osCap n 0 s : ℝ) * FrostmanDyadic.side n ^ s ≤ 1 := by
      have e := two_pow_rpow_eq (Nat.zero_le n) s
      have hx : (osCap n 0 s : ℝ) ≤ ((2 : ℝ) ^ (n - 0)) ^ s :=
        Nat.floor_le (Real.rpow_nonneg (by positivity) s)
      have h0 : FrostmanDyadic.side 0 ^ s = 1 := by simp [FrostmanDyadic.side]
      rw [← h0, ← e]; exact mul_le_mul_of_nonneg_right hx hsn.le
    have hKsum : K.card ≤ (P.image (osAnc 0 n)).card * osCap n 0 s := by
      rw [card_eq_sum_card_fiberwise (s := K) (f := osAnc 0 n) (t := P.image (osAnc 0 n))
        fun T hT => mem_image_of_mem _ (hK1 hT)]
      calc ∑ Q ∈ P.image (osAnc 0 n), (K.filter fun T => osAnc 0 n T = Q).card
          ≤ ∑ _Q ∈ P.image (osAnc 0 n), osCap n 0 s :=
            sum_le_sum fun Q _ => hK2 0 (by omega) (Nat.zero_le n) Q
        _ = _ := by rw [sum_const, smul_eq_mul]
    have hKsum' : (K.card : ℝ) ≤ (P.image (osAnc 0 n)).card * (osCap n 0 s : ℝ) := by
      exact_mod_cast hKsum
    have hI : (0 : ℝ) ≤ (P.image (osAnc 0 n)).card := by positivity
    calc (K.card : ℝ) * FrostmanDyadic.side n ^ s
        ≤ (P.image (osAnc 0 n)).card * (osCap n 0 s : ℝ) * FrostmanDyadic.side n ^ s :=
          mul_le_mul_of_nonneg_right hKsum' hsn.le
      _ = (P.image (osAnc 0 n)).card * ((osCap n 0 s : ℝ) * FrostmanDyadic.side n ^ s) := by ring
      _ ≤ (P.image (osAnc 0 n)).card * 1 := mul_le_mul_of_nonneg_left hcap0 hI
      _ = _ := mul_one _

end

end Kolmogorov.PointToSet
