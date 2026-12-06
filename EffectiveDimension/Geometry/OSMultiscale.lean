/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSProp75Base

/-!
# Orponen–Shmerkin, §7: uniform sets across a sequence of scales

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Definitions 7.1–7.2 and Lemma 7.3
(text l. 1505–1555).

Scales are levels `k 0 ≤ k 1 ≤ ⋯ ≤ k n = N` (`Δ_j = 2^{-k j}`, `δ = 2^{-N}`); `P` is a finite set of
level-`N` cells.

* `osChildren a b N P Q`: the level-`b` cells of `P` inside the level-`a` cell `Q`, so that
  `|P ∩ Q|_{2^{-b}} = (osChildren a b N P Q).card`.
* `OSUniformOn k Nf lo hi N P`: Definition 7.2 on the blocks `lo ≤ i < hi`: every level-`k i` cell of
  `P` has exactly `Nf i` children at level `k (i+1)`.
* `card_filter_of_uniform`, `card_eq_prod_of_uniform`: `|P ∩ Q| = ∏ N_i` below a cell of a uniform set,
  and `|P| = ∏ N_i` for unit-square cells with `k 0 = 0`.
* `os_uniform_subset`: **Lemma 7.3** (bottom-to-top pigeonholing): a uniform `P' ⊆ P` with
  `|P| ≤ ∏_i (4 (k (i+1) - k i) + 2) |P'|`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- The level-`b` cells of `P` (a set of level-`N` cells) inside the level-`a` cell `Q`. -/
def osChildren (a b N : ℕ) (P : Finset (ℤ × ℤ)) (Q : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (P.filter fun p => osAnc a N p = Q).image (osAnc b N)

/-- **Definition 7.2** on the blocks `lo ≤ i < hi`. -/
def OSUniformOn (k : ℕ → ℕ) (Nf : ℕ → ℕ) (lo hi N : ℕ) (P : Finset (ℤ × ℤ)) : Prop :=
  ∀ i, lo ≤ i → i < hi → ∀ Q ∈ P.image (osAnc (k i) N),
    (osChildren (k i) (k (i + 1)) N P Q).card = Nf i

theorem mem_osChildren {a b N : ℕ} (hab : a ≤ b) (hbN : b ≤ N) {P : Finset (ℤ × ℤ)}
    {Q Q' : ℤ × ℤ} (h : Q' ∈ osChildren a b N P Q) :
    osAnc a b Q' = Q ∧ ∃ p ∈ P, osAnc a N p = Q ∧ osAnc b N p = Q' := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp h
  obtain ⟨hpP, hpQ⟩ := mem_filter.mp hp
  exact ⟨by rw [osAnc_comp hab hbN, hpQ], p, hpP, hpQ, rfl⟩

theorem osChildren_mono {a b N : ℕ} {P P' : Finset (ℤ × ℤ)} (h : P' ⊆ P) (Q : ℤ × ℤ) :
    osChildren a b N P' Q ⊆ osChildren a b N P Q :=
  image_subset_image (filter_subset_filter _ h)

/-- Mass decomposition: `|P ∩ Q| = ∑_{Q' child of Q} |P ∩ Q'|`. -/
theorem card_filter_split {a b N : ℕ} (hab : a ≤ b) (hbN : b ≤ N) (P : Finset (ℤ × ℤ))
    (Q : ℤ × ℤ) :
    (P.filter fun p => osAnc a N p = Q).card =
      ∑ Q' ∈ osChildren a b N P Q, (P.filter fun p => osAnc b N p = Q').card := by
  rw [card_eq_sum_card_fiberwise (f := osAnc b N) (t := osChildren a b N P Q)
    (fun p hp => mem_image_of_mem _ hp)]
  refine sum_congr rfl fun Q' hQ' => ?_
  have hc := (mem_osChildren hab hbN hQ').1
  congr 1; ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨⟨h1, by rw [← osAnc_comp hab hbN, h3, hc]⟩, h3⟩

/-- A cell has at most `4^{b-a}` children. -/
theorem card_osChildren_le {a b N : ℕ} (hab : a ≤ b) (hbN : b ≤ N) (P : Finset (ℤ × ℤ))
    (Q : ℤ × ℤ) : (osChildren a b N P Q).card ≤ 4 ^ (b - a) := by
  set d := b - a
  have hsub : osChildren a b N P Q ⊆
      Ico (2 ^ d * Q.1) (2 ^ d * Q.1 + 2 ^ d) ×ˢ Ico (2 ^ d * Q.2) (2 ^ d * Q.2 + 2 ^ d) := by
    intro Q' hQ'
    obtain ⟨h1, h2, h3, h4⟩ := osAnc_block (mem_osChildren hab hbN hQ').1
    exact mem_product.mpr ⟨mem_Ico.mpr ⟨h1, h2⟩, mem_Ico.mpr ⟨h3, h4⟩⟩
  refine (card_le_card hsub).trans (le_of_eq ?_)
  rw [card_product, Int.card_Ico, Int.card_Ico, add_sub_cancel_left, add_sub_cancel_left,
    show (4 : ℕ) ^ d = 2 ^ d * 2 ^ d by rw [← mul_pow]; norm_num]
  have : ((2 : ℤ) ^ d).toNat = 2 ^ d := by
    rw [show (2 : ℤ) ^ d = ((2 ^ d : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
  rw [this]

theorem OSUniformOn.mono_lo {k Nf : ℕ → ℕ} {lo lo' hi N : ℕ} {P : Finset (ℤ × ℤ)}
    (h : OSUniformOn k Nf lo hi N P) (hlo : lo ≤ lo') : OSUniformOn k Nf lo' hi N P :=
  fun i hi1 hi2 Q hQ => h i (hlo.trans hi1) hi2 Q hQ

/-- Below a level-`k r` cell of a set uniform on `[r, n)`, the mass is `∏_{r ≤ i < n} N_i`. -/
theorem card_filter_of_uniform {k Nf : ℕ → ℕ} {n N : ℕ} (hk : Monotone k) (hkn : k n = N)
    {P : Finset (ℤ × ℤ)} : ∀ d r, r + d = n → OSUniformOn k Nf r n N P →
      ∀ Q ∈ P.image (osAnc (k r) N),
        (P.filter fun p => osAnc (k r) N p = Q).card = ∏ i ∈ Ico r n, Nf i := by
  intro d
  induction d with
  | zero =>
    intro r hr _ Q hQ
    rw [add_zero] at hr
    subst hr
    rw [Ico_self, prod_empty, hkn]
    rw [hkn] at hQ
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hQ
    rw [card_eq_one]
    refine ⟨osAnc N N q, ?_⟩
    ext p
    simp only [mem_filter, mem_singleton, osAnc_self]
    constructor
    · rintro ⟨-, h⟩; exact h
    · rintro rfl; exact ⟨hq, rfl⟩
  | succ d ih =>
    intro r hr hU Q hQ
    have hr1 : r < n := by omega
    have hab : k r ≤ k (r + 1) := hk (Nat.le_succ r)
    have hbN : k (r + 1) ≤ N := hkn ▸ hk (by omega)
    rw [card_filter_split hab hbN, prod_eq_prod_Ico_succ_bot hr1]
    have hU' := hU.mono_lo (Nat.le_succ r)
    rw [sum_congr rfl fun Q' hQ' => ih (r + 1) (by omega) hU' Q' (by
      obtain ⟨-, p, hp, -, hpQ'⟩ := mem_osChildren hab hbN hQ'
      exact hpQ' ▸ mem_image_of_mem _ hp), sum_const, hU r le_rfl hr1 Q hQ, smul_eq_mul]

/-- The level-`0` ancestor of a unit-square cell is `(0, 0)`. -/
theorem osAnc_zero_of_unitCell {N : ℕ} {p : ℤ × ℤ} (hp : OSUnitCell N p) : osAnc 0 N p = (0, 0) := by
  rw [osAnc_eq]
  obtain ⟨h1, h2, h3, h4⟩ := hp
  simp only [Nat.sub_zero, Prod.mk.injEq]
  exact ⟨Int.ediv_eq_zero_of_lt h1 h2, Int.ediv_eq_zero_of_lt h3 h4⟩

/-- `|P| = ∏_{i < n} N_i` for a uniform set of unit-square cells with `k 0 = 0`. -/
theorem card_eq_prod_of_uniform {k Nf : ℕ → ℕ} {n N : ℕ} (hk : Monotone k) (hk0 : k 0 = 0)
    (hkn : k n = N) {P : Finset (ℤ × ℤ)} (hP : ∀ p ∈ P, OSUnitCell N p) (hne : P.Nonempty)
    (hU : OSUniformOn k Nf 0 n N P) : P.card = ∏ i ∈ range n, Nf i := by
  obtain ⟨p₀, hp₀⟩ := hne
  have h := card_filter_of_uniform hk hkn n 0 (zero_add n) hU (0, 0)
    (by rw [hk0]; exact osAnc_zero_of_unitCell (hP p₀ hp₀) ▸ mem_image_of_mem _ hp₀)
  rw [range_eq_Ico, ← h, hk0]
  congr 1
  exact (filter_true_of_mem fun p hp => osAnc_zero_of_unitCell (hP p hp)).symm

private theorem uniform_trim_fiber_eq {a b N : ℕ} (hab : a ≤ b) (hbN : b ≤ N)
    (P : Finset (ℤ × ℤ)) (cl : ℤ × ℤ → ℕ) (ch : ℤ × ℤ → Finset (ℤ × ℤ))
    (c : ℕ) (P' : Finset (ℤ × ℤ))
    (hP' : P' = P.filter fun p => cl (osAnc a N p) = c ∧ osAnc b N p ∈ ch (osAnc a N p)) :
    ∀ l, b ≤ l → l ≤ N → ∀ Q ∈ P'.image (osAnc l N),
      (P'.filter fun p => osAnc l N p = Q) = (P.filter fun p => osAnc l N p = Q) := by
  classical
  intro l hbl hlN Q hQ
  obtain ⟨p0, hp0, hp0Q⟩ := mem_image.mp hQ
  rw [hP'] at hp0
  have hp0' := (mem_filter.mp hp0).2
  ext p
  simp only [hP', mem_filter]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have eb : osAnc b N p = osAnc b N p0 := by
      rw [← osAnc_comp hbl hlN, h2, ← hp0Q, osAnc_comp hbl hlN]
    have ea : osAnc a N p = osAnc a N p0 := by
      rw [← osAnc_comp hab hbN, eb, osAnc_comp hab hbN]
    exact ⟨⟨h1, by rw [ea, eb]; exact hp0'⟩, h2⟩

private theorem uniform_trim_mass {a b N c X : ℕ} (hab : a ≤ b) (hbN : b ≤ N)
    (P P' : Finset (ℤ × ℤ))
    (v cl : ℤ × ℤ → ℕ) (hv : v = fun Q => (osChildren a b N P Q).card)
    (hcl : cl = fun Q => Nat.log 2 (v Q))
    (ch : ℤ × ℤ → Finset (ℤ × ℤ))
    (hP' : P' = P.filter fun p => cl (osAnc a N p) = c ∧ osAnc b N p ∈ ch (osAnc a N p))
    (hX : ∀ Q' ∈ P.image (osAnc b N), (P.filter fun p => osAnc b N p = Q').card = X)
    (hF3 : ∀ Q, cl Q = c → osChildren a b N P' Q = ch Q)
    (hchcard : ∀ Q ∈ P.image (osAnc a N), cl Q = c → (ch Q).card = 2 ^ c) :
    ((P.filter fun p => cl (osAnc a N p) = c).card : ℝ) ≤ 2 * P'.card := by
  classical
  have hP'P : P' ⊆ P := by rw [hP']; exact filter_subset _ _
  have hF1 := uniform_trim_fiber_eq hab hbN P cl ch c P' hP'
  -- mass
  set Sc := (P.image (osAnc a N)).filter fun Q => cl Q = c with hSc
  have hmassP : ∀ Q ∈ Sc, (P.filter fun p => osAnc a N p = Q).card = v Q * X := by
    intro Q hQ
    rw [card_filter_split hab hbN, sum_congr rfl fun Q' hQ' => hX Q' (by
      obtain ⟨-, p, hp, -, hpQ'⟩ := mem_osChildren hab hbN hQ'
      exact hpQ' ▸ mem_image_of_mem _ hp), sum_const, smul_eq_mul, hv]
  have hmassP' : ∀ Q ∈ Sc, (P'.filter fun p => osAnc a N p = Q).card = 2 ^ c * X := by
    intro Q hQ
    obtain ⟨hQP, hQc⟩ := mem_filter.mp hQ
    rw [card_filter_split hab hbN, hF3 Q hQc]
    rw [sum_congr rfl fun Q' hQ' => ?_, sum_const, smul_eq_mul, hchcard Q hQP hQc]
    have hQ'' : Q' ∈ osChildren a b N P' Q := by rw [hF3 Q hQc]; exact hQ'
    obtain ⟨-, p, hp, -, hpQ'⟩ := mem_osChildren hab hbN hQ''
    have hm : Q' ∈ P'.image (osAnc b N) := hpQ' ▸ mem_image_of_mem _ hp
    rw [hF1 b le_rfl hbN Q' hm]
    exact hX Q' (image_subset_image hP'P hm)
  have hcls : ((P.filter fun p => cl (osAnc a N p) = c).card : ℝ) ≤ 2 * P'.card := by
    have e1 : (P.filter fun p => cl (osAnc a N p) = c).card =
        ∑ Q ∈ Sc, (P.filter fun p => osAnc a N p = Q).card := by
      rw [card_eq_sum_card_fiberwise (f := osAnc a N) (t := Sc) (fun p hp => by
        obtain ⟨hpP, hpc⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_image_of_mem _ hpP, hpc⟩)]
      refine sum_congr rfl fun Q hQ => ?_
      congr 1; ext p
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact (mem_filter.mp hQ).2⟩, h2⟩
    have e2 : P'.card = ∑ Q ∈ Sc, (P'.filter fun p => osAnc a N p = Q).card :=
      card_eq_sum_card_fiberwise (fun p hp => by
        rw [hP'] at hp
        obtain ⟨hpP, hpc, -⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_image_of_mem _ hpP, hpc⟩)
    have hle : ∀ Q ∈ Sc, (P.filter fun p => osAnc a N p = Q).card ≤
        2 * (P'.filter fun p => osAnc a N p = Q).card := by
      intro Q hQ
      rw [hmassP Q hQ, hmassP' Q hQ]
      have hlt : v Q < 2 ^ (c + 1) := by
        rw [← (mem_filter.mp hQ).2, hcl]; exact Nat.lt_pow_succ_log_self (by norm_num) (v Q)
      calc v Q * X ≤ 2 ^ (c + 1) * X := Nat.mul_le_mul_right _ hlt.le
        _ = 2 * (2 ^ c * X) := by ring
    have : (P.filter fun p => cl (osAnc a N p) = c).card ≤ 2 * P'.card := by
      rw [e1, e2, mul_sum]; exact sum_le_sum hle
    exact_mod_cast this
  exact hcls

/-- **One step of Lemma 7.3.** If `P` is uniform on the blocks `> r`, a subset `P'` is uniform on the
blocks `≥ r` and keeps a `(4 (k (r+1) - k r) + 2)`-th of the mass: pigeonhole the children counts of
the level-`k r` cells into dyadic classes, keep the heaviest class, and keep `2^c` children of each of
its cells. -/
theorem os_uniform_step {k Nf : ℕ → ℕ} {n N r : ℕ} (hk : Monotone k) (hkn : k n = N) (hr : r < n)
    {P : Finset (ℤ × ℤ)} (hne : P.Nonempty) (hU : OSUniformOn k Nf (r + 1) n N P) :
    ∃ P' ⊆ P, P'.Nonempty ∧ ∃ c : ℕ, OSUniformOn k (Function.update Nf r (2 ^ c)) r n N P' ∧
      (P.card : ℝ) ≤ (4 * ((k (r + 1) - k r : ℕ) : ℝ) + 2) * P'.card := by
  classical
  set a := k r with ha
  set b := k (r + 1) with hb
  have hab : a ≤ b := hk (Nat.le_succ r)
  have hbN : b ≤ N := hkn ▸ hk (by omega)
  set dd := b - a with hdd
  set v : ℤ × ℤ → ℕ := fun Q => (osChildren a b N P Q).card with hv
  set cl : ℤ × ℤ → ℕ := fun Q => Nat.log 2 (v Q) with hcl
  set X := ∏ i ∈ Ico (r + 1) n, Nf i with hXdef
  have hX : ∀ Q' ∈ P.image (osAnc b N), (P.filter fun p => osAnc b N p = Q').card = X :=
    card_filter_of_uniform hk hkn (n - (r + 1)) (r + 1) (by omega) hU
  have hcl_lt : ∀ Q, cl Q < 2 * dd + 1 := by
    intro Q
    have hv4 : v Q ≤ 4 ^ dd := card_osChildren_le hab hbN P Q
    by_cases hv0 : v Q = 0
    · simp only [hcl, hv0, Nat.log_zero_right]; omega
    · apply Nat.log_lt_of_lt_pow hv0
      calc v Q ≤ 4 ^ dd := hv4
        _ = 2 ^ (2 * dd) := by rw [pow_mul]; norm_num
        _ < 2 ^ (2 * dd + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hsum : (P.card : ℝ) =
      ∑ c ∈ range (2 * dd + 1), ((P.filter fun p => cl (osAnc a N p) = c).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := fun p => cl (osAnc a N p)) (t := range (2 * dd + 1))
      (fun p _ => mem_range.mpr (hcl_lt _))]
    push_cast; rfl
  obtain ⟨c, -, hcP⟩ : ∃ c ∈ range (2 * dd + 1),
      (P.card : ℝ) / (2 * dd + 1) ≤ ((P.filter fun p => cl (osAnc a N p) = c).card : ℝ) := by
    apply exists_le_of_sum_le ⟨0, mem_range.mpr (by omega)⟩
    rw [sum_const, card_range, nsmul_eq_mul, ← hsum]
    push_cast
    rw [mul_div_cancel₀ _ (by positivity)]
  set ch : ℤ × ℤ → Finset (ℤ × ℤ) := fun Q => trimTo (osChildren a b N P Q) (2 ^ c) with hch
  set P' := P.filter fun p => cl (osAnc a N p) = c ∧ osAnc b N p ∈ ch (osAnc a N p) with hP'
  have hP'P : P' ⊆ P := filter_subset _ _
  have hF1 := uniform_trim_fiber_eq hab hbN P cl ch c P' hP'
  -- the children of a class-`c` cell in `P'` are exactly `ch Q`
  have hF3 : ∀ Q, cl Q = c → osChildren a b N P' Q = ch Q := by
    intro Q hQc
    ext Q'
    constructor
    · intro h
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      obtain ⟨hpP', hpQ⟩ := mem_filter.mp hp
      have := (mem_filter.mp hpP').2.2
      rwa [hpQ] at this
    · intro h
      obtain ⟨-, p, hp, hpQ, hpQ'⟩ := mem_osChildren hab hbN (trimTo_subset _ _ h)
      refine mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨hp, ?_, ?_⟩, hpQ⟩, hpQ'⟩
      · rw [hpQ]; exact hQc
      · rw [hpQ, hpQ']; exact h
  have hvpos : ∀ Q ∈ P.image (osAnc a N), v Q ≠ 0 := by
    intro Q hQ
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hQ
    apply Nat.pos_iff_ne_zero.mp
    exact card_pos.mpr ⟨osAnc b N p, mem_image_of_mem _ (mem_filter.mpr ⟨hp, rfl⟩)⟩
  have hchcard : ∀ Q ∈ P.image (osAnc a N), cl Q = c → (ch Q).card = 2 ^ c := by
    intro Q hQ hQc
    rw [hch, card_trimTo]
    apply min_eq_left
    rw [← hQc]
    exact Nat.pow_log_le_self 2 (hvpos Q hQ)
  -- uniformity of `P'` on the blocks `≥ r`
  have hU' : OSUniformOn k (Function.update Nf r (2 ^ c)) r n N P' := by
    intro i hi1 hi2 Q hQ
    rcases hi1.lt_or_eq with hi | rfl
    · rw [Function.update_of_ne (by omega)]
      have hli : b ≤ k i := hk (by omega)
      have hlN : k i ≤ N := hkn ▸ hk hi2.le
      have heq := hF1 (k i) hli hlN Q hQ
      have hQP : Q ∈ P.image (osAnc (k i) N) := image_subset_image hP'P hQ
      rw [osChildren, heq]
      exact hU i (by omega) hi2 Q hQP
    · rw [Function.update_self]
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hQ
      have hpc := (mem_filter.mp hp).2.1
      rw [hF3 _ hpc]
      exact hchcard _ (mem_image_of_mem _ (hP'P hp)) hpc
  have hcls := uniform_trim_mass hab hbN P P' v cl hv hcl ch hP' hX hF3 hchcard
  have hfinal : (P.card : ℝ) ≤ (4 * (dd : ℝ) + 2) * P'.card := by
    have h1 : (P.card : ℝ) ≤ (2 * dd + 1) * ((P.filter fun p => cl (osAnc a N p) = c).card : ℝ) := by
      rwa [div_le_iff₀ (by positivity), mul_comm] at hcP
    calc (P.card : ℝ) ≤ (2 * dd + 1) * ((P.filter fun p => cl (osAnc a N p) = c).card : ℝ) := h1
      _ ≤ (2 * dd + 1) * (2 * P'.card) := mul_le_mul_of_nonneg_left hcls (by positivity)
      _ = (4 * (dd : ℝ) + 2) * P'.card := by ring
  have hP'ne : P'.Nonempty := by
    rw [← card_pos]
    have hPpos : (0 : ℝ) < P.card := by exact_mod_cast hne.card_pos
    have : (0 : ℝ) < P'.card := by
      by_contra h
      push Not at h
      have : (4 * (dd : ℝ) + 2) * P'.card ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) h
      linarith
    exact_mod_cast this
  exact ⟨P', hP'P, hP'ne, c, hU', hfinal⟩

/-- **Lemma 7.3 on the blocks `r ≤ i < n`.** -/
theorem os_uniform_subset_from {k : ℕ → ℕ} {n N : ℕ} (hk : Monotone k) (hkn : k n = N)
    {P : Finset (ℤ × ℤ)} (hne : P.Nonempty) : ∀ d r, r + d = n → ∃ P' ⊆ P, P'.Nonempty ∧
      ∃ Nf : ℕ → ℕ, OSUniformOn k Nf r n N P' ∧
      (P.card : ℝ) ≤ (∏ i ∈ Ico r n, (4 * ((k (i + 1) - k i : ℕ) : ℝ) + 2)) * P'.card := by
  intro d
  induction d with
  | zero =>
    intro r hr
    rw [add_zero] at hr
    subst hr
    exact ⟨P, subset_rfl, hne, fun _ => 0, fun i h1 h2 => absurd h2 (by omega),
      by rw [Ico_self, prod_empty, one_mul]⟩
  | succ d ih =>
    intro r hr
    obtain ⟨P1, hP1, hP1ne, Nf1, hU1, hc1⟩ := ih (r + 1) (by omega)
    obtain ⟨P2, hP2, hP2ne, c, hU2, hc2⟩ := os_uniform_step hk hkn (by omega) hP1ne hU1
    refine ⟨P2, hP2.trans hP1, hP2ne, _, hU2, ?_⟩
    rw [prod_eq_prod_Ico_succ_bot (by omega)]
    have hprod : (0 : ℝ) ≤ ∏ i ∈ Ico (r + 1) n, (4 * ((k (i + 1) - k i : ℕ) : ℝ) + 2) :=
      prod_nonneg fun i _ => by positivity
    calc (P.card : ℝ) ≤ (∏ i ∈ Ico (r + 1) n, (4 * ((k (i + 1) - k i : ℕ) : ℝ) + 2)) * P1.card := hc1
      _ ≤ (∏ i ∈ Ico (r + 1) n, (4 * ((k (i + 1) - k i : ℕ) : ℝ) + 2)) *
            ((4 * ((k (r + 1) - k r : ℕ) : ℝ) + 2) * P2.card) :=
          mul_le_mul_of_nonneg_left hc2 hprod
      _ = _ := by ring

/-- **Lemma 7.3 (Orponen–Shmerkin).** Every nonempty `P` has a uniform subset `P'` with
`|P| ≤ ∏_{i < n} (4 (k (i+1) - k i) + 2) |P'|` (the paper's `(4 log(1/δ))^n` loss). -/
theorem os_uniform_subset {k : ℕ → ℕ} {n N : ℕ} (hk : Monotone k) (hkn : k n = N)
    {P : Finset (ℤ × ℤ)} (hne : P.Nonempty) :
    ∃ P' ⊆ P, P'.Nonempty ∧ ∃ Nf : ℕ → ℕ, OSUniformOn k Nf 0 n N P' ∧
      (P.card : ℝ) ≤ (∏ i ∈ range n, (4 * ((k (i + 1) - k i : ℕ) : ℝ) + 2)) * P'.card := by
  obtain ⟨P', h1, h2, Nf, h3, h4⟩ := os_uniform_subset_from hk hkn hne n 0 (zero_add n)
  exact ⟨P', h1, h2, Nf, h3, by rwa [range_eq_Ico]⟩

end

end Kolmogorov.PointToSet
