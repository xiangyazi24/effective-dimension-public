/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSMultiscale

/-!
# Orponen–Shmerkin, §7: between-scale properties and the uniformisation lemma

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Definition 7.1 and Lemma 7.4
(text l. 1514–1584).

* `osAnc_osResc`, `osResc_osResc`: the homotheties `S_Q` commute with taking ancestors and compose.
* `OSBetween a b N s C P`: Definition 7.1(1), stated without rescaling: inside every level-`a` cell
  `Q` of `P`, the level-`b` cells of `P` form a `(2^{a-b}, s, C)`-set relative to `Q`.
* `OSRegBetween a b N t C P`: Definition 7.1(2) with `K = C` (the half-way count is
  `|P ∩ Q|_{2^{-(a+b)/2}} ≤ C (2^{a-b})^{-t/2}`).
* `OSBetween.nonconc_resc`, `OSRegBetween.card_mid_resc`: for `P` inside one level-`a` cell `R`, the
  rescaled level-`b` cells form a `(b - a, s, C)`-set, with the half-way count.
* `os_uniformisation`: **Lemma 7.4** for a set inside one cell: a uniform `P'' ⊆ P'` whose block counts
  lose at most the factor `L ∏ (4 (k (i+1) - k i) + 2)`; `OSBetween.of_uniform_subset` and
  `OSRegBetween.of_uniform_subset` transfer the between-scale properties.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- `S_Q` commutes with ancestors: `π_{a'}(S_Q p) = S_Q (π_{m+a'} p)`. -/
theorem osAnc_osResc {m a' N : ℕ} (h : m + a' ≤ N) (Q p : ℤ × ℤ) :
    osAnc a' (N - m) (osResc m N Q p) = osResc m (m + a') Q (osAnc (m + a') N p) := by
  have e1 : N - m - a' = N - (m + a') := by omega
  have e2 : m + a' - m = a' := by omega
  have e3 : (2 : ℤ) ^ (N - m) = 2 ^ a' * 2 ^ (N - (m + a')) := by
    rw [← pow_add]; congr 1; omega
  simp only [osAnc_eq, osResc, e1, e2, e3]
  have hd : (2 : ℤ) ^ (N - (m + a')) ≠ 0 := by positivity
  ext
  · show (p.1 - 2 ^ a' * 2 ^ (N - (m + a')) * Q.1) / 2 ^ (N - (m + a')) =
      p.1 / 2 ^ (N - (m + a')) - 2 ^ a' * Q.1
    rw [show p.1 - 2 ^ a' * 2 ^ (N - (m + a')) * Q.1 =
      p.1 + (-(2 ^ a' * Q.1)) * 2 ^ (N - (m + a')) by ring, Int.add_mul_ediv_right _ _ hd]; ring
  · show (p.2 - 2 ^ a' * 2 ^ (N - (m + a')) * Q.2) / 2 ^ (N - (m + a')) =
      p.2 / 2 ^ (N - (m + a')) - 2 ^ a' * Q.2
    rw [show p.2 - 2 ^ a' * 2 ^ (N - (m + a')) * Q.2 =
      p.2 + (-(2 ^ a' * Q.2)) * 2 ^ (N - (m + a')) by ring, Int.add_mul_ediv_right _ _ hd]; ring

/-- The cell of level `a + m` corresponding to the level-`m` cell `Q` of `S_R([0,1)²)`. -/
def osUnresc (m : ℕ) (R Q : ℤ × ℤ) : ℤ × ℤ := (Q.1 + 2 ^ m * R.1, Q.2 + 2 ^ m * R.2)

/-- Composition of homotheties: `S_Q ∘ S_R = S_{Q'}`. -/
theorem osResc_osResc {a m N : ℕ} (h : a + m ≤ N) (R Q p : ℤ × ℤ) :
    osResc m (N - a) Q (osResc a N R p) = osResc (a + m) N (osUnresc m R Q) p := by
  have e : (2 : ℤ) ^ (N - a) = 2 ^ (N - (a + m)) * 2 ^ m := by
    rw [← pow_add]; congr 1; omega
  have e' : N - a - m = N - (a + m) := by omega
  simp only [osResc, osUnresc, e, e']
  ext <;> simp only <;> ring

/-- `S_R` maps the level-`(a+m)` cell `osUnresc m R Q` to `Q`. -/
theorem osResc_osUnresc (a m : ℕ) (R Q : ℤ × ℤ) :
    osResc a (a + m) R (osUnresc m R Q) = Q := by
  have e : a + m - a = m := by omega
  simp only [osResc, osUnresc, e]
  ext <;> simp only <;> ring

/-- **Definition 7.1(1)**, unrescaled: `P` is an `(s, C)`-set between the levels `a ≤ b`. -/
def OSBetween (a b N : ℕ) (s C : ℝ) (P : Finset (ℤ × ℤ)) : Prop :=
  ∀ Q ∈ P.image (osAnc a N), ∀ l, a ≤ l → l ≤ b → ∀ R : ℤ × ℤ,
    (((osChildren a b N P Q).filter fun x => osAnc l b x = R).card : ℝ) ≤
      C * FrostmanDyadic.side (l - a) ^ s * (osChildren a b N P Q).card

/-- **Definition 7.1(2)**, unrescaled, with `K = C`. -/
def OSRegBetween (a b N : ℕ) (t C : ℝ) (P : Finset (ℤ × ℤ)) : Prop :=
  OSBetween a b N t C P ∧ ∀ Q ∈ P.image (osAnc a N),
    ((osChildren a ((a + b) / 2) N P Q).card : ℝ) ≤ C * FrostmanDyadic.side (b - a) ^ (-(t / 2))

/-- The children of a cell `Q` of `P` at level `≥ m` only see the part of `P` inside `Q`'s
level-`m` ancestor. -/
theorem osChildren_filter {m a b N : ℕ} (hma : m ≤ a) (haN : a ≤ N) (P : Finset (ℤ × ℤ))
    (R Q : ℤ × ℤ) (hQ : Q ∈ (P.filter fun p => osAnc m N p = R).image (osAnc a N)) :
    osChildren a b N (P.filter fun p => osAnc m N p = R) Q = osChildren a b N P Q := by
  obtain ⟨p0, hp0, rfl⟩ := mem_image.mp hQ
  have hp0R := (mem_filter.mp hp0).2
  unfold osChildren
  congr 1
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, ?_⟩, h2⟩
    rw [← osAnc_comp hma haN, h2, osAnc_comp hma haN, hp0R]

theorem image_filter_subset (a m N : ℕ) (P : Finset (ℤ × ℤ)) (R : ℤ × ℤ) :
    (P.filter fun p => osAnc m N p = R).image (osAnc a N) ⊆ P.image (osAnc a N) :=
  image_subset_image (filter_subset _ _)

theorem OSUniformOn.filter {k Nf : ℕ → ℕ} {r n N : ℕ} (hk : Monotone k) (hkn : k n = N)
    {P : Finset (ℤ × ℤ)} (hU : OSUniformOn k Nf r n N P) {r' : ℕ} (hr : r ≤ r') (R : ℤ × ℤ) :
    OSUniformOn k Nf r' n N (P.filter fun p => osAnc (k r') N p = R) := by
  intro i hi1 hi2 Q hQ
  have hiN : k i ≤ N := hkn ▸ hk hi2.le
  rw [osChildren_filter (hk hi1) hiN P R Q hQ]
  exact hU i (by omega) hi2 Q (image_filter_subset _ _ _ _ _ hQ)

theorem OSBetween.filter {m a b N : ℕ} (hma : m ≤ a) (haN : a ≤ N) {s C : ℝ}
    {P : Finset (ℤ × ℤ)} (h : OSBetween a b N s C P) (R : ℤ × ℤ) :
    OSBetween a b N s C (P.filter fun p => osAnc m N p = R) := by
  intro Q hQ l hl1 hl2 R'
  rw [osChildren_filter hma haN P R Q hQ]
  exact h Q (image_filter_subset _ _ _ _ _ hQ) l hl1 hl2 R'

theorem OSRegBetween.filter {m a b N : ℕ} (hma : m ≤ a) (haN : a ≤ N) {t C : ℝ}
    {P : Finset (ℤ × ℤ)} (h : OSRegBetween a b N t C P) (R : ℤ × ℤ) :
    OSRegBetween a b N t C (P.filter fun p => osAnc m N p = R) := by
  refine ⟨h.1.filter hma haN R, fun Q hQ => ?_⟩
  rw [osChildren_filter hma haN P R Q hQ]
  exact h.2 Q (image_filter_subset _ _ _ _ _ hQ)

/-- Inside one level-`a` cell `R`, the children of `R` are all the level-`b` cells. -/
theorem osChildren_root {a b N : ℕ} {P : Finset (ℤ × ℤ)} {R : ℤ × ℤ}
    (hR : ∀ p ∈ P, osAnc a N p = R) : osChildren a b N P R = P.image (osAnc b N) := by
  unfold osChildren; rw [filter_true_of_mem hR]

/-- **Definition 7.1(1), rescaled.** For `P` inside the level-`a` cell `R`, `S_R` of the level-`b`
cells of `P` is a `(b - a, s, C)`-set. -/
theorem OSBetween.nonconc_resc {a b N : ℕ} (hab : a ≤ b) {s C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    {P : Finset (ℤ × ℤ)} {R : ℤ × ℤ} (hR : ∀ p ∈ P, osAnc a N p = R) (hne : P.Nonempty)
    (h : OSBetween a b N s C P) :
    IsDyadicNonconcentrated (b - a) s C ((P.image (osAnc b N)).image (osResc a b R)) := by
  classical
  have hRimg : R ∈ P.image (osAnc a N) := by
    obtain ⟨p, hp⟩ := hne; exact mem_image.mpr ⟨p, hp, hR p hp⟩
  have hch := osChildren_root (b := b) hR
  refine ⟨(hne.image _).image _, hs, hC, fun l hl Q' => ?_⟩
  have hinj := osResc_injective a b R
  have hX : ((P.image (osAnc b N)).image (osResc a b R)).card = (P.image (osAnc b N)).card :=
    card_image_of_injective _ hinj
  unfold dyadicDescendants
  change ((((P.image (osAnc b N)).image (osResc a b R)).filter
    (fun x => osAnc l (b - a) x = Q')).card : ℝ) ≤ _
  rw [filter_image, card_image_of_injective _ hinj, hX]
  have hcomm : ∀ x, osAnc l (b - a) (osResc a b R x) = osResc a (a + l) R (osAnc (a + l) b x) :=
    fun x => osAnc_osResc (by omega) R x
  by_cases hex : ∃ x ∈ P.image (osAnc b N), osAnc l (b - a) (osResc a b R x) = Q'
  · obtain ⟨x0, -, hx0⟩ := hex
    have hfe : (P.image (osAnc b N)).filter (fun x => osAnc l (b - a) (osResc a b R x) = Q') =
        (P.image (osAnc b N)).filter (fun x => osAnc (a + l) b x = osAnc (a + l) b x0) := by
      apply filter_congr
      intro x _
      rw [hcomm, ← hx0, hcomm]
      exact (osResc_injective a (a + l) R).eq_iff
    rw [hfe]
    have := h R hRimg (a + l) (by omega) (by omega) (osAnc (a + l) b x0)
    rw [hch] at this
    simpa only [show a + l - a = l by omega] using this
  · push Not at hex
    rw [filter_false_of_mem hex, card_empty, Nat.cast_zero]
    have : (0 : ℝ) ≤ FrostmanDyadic.side l ^ s :=
      Real.rpow_nonneg (by unfold FrostmanDyadic.side; positivity) _
    positivity

/-- **Definition 7.1(2), rescaled**: the half-way count of `S_R(P)`. -/
theorem OSRegBetween.card_mid_resc {a b N h : ℕ} (hab : b = a + 2 * h) {t C : ℝ}
    {P : Finset (ℤ × ℤ)} {R : ℤ × ℤ} (hR : ∀ p ∈ P, osAnc a N p = R) (hne : P.Nonempty)
    (hbN : b ≤ N) (hreg : OSRegBetween a b N t C P) :
    ((((P.image (osAnc b N)).image (osResc a b R)).image (osAnc h (b - a))).card : ℝ) ≤
      C * FrostmanDyadic.side (b - a) ^ (-(t / 2)) := by
  classical
  have hRimg : R ∈ P.image (osAnc a N) := by
    obtain ⟨p, hp⟩ := hne; exact mem_image.mpr ⟨p, hp, hR p hp⟩
  have hmid : (a + b) / 2 = a + h := by omega
  have hsub : ((P.image (osAnc b N)).image (osResc a b R)).image (osAnc h (b - a)) ⊆
      (osChildren a (a + h) N P R).image (osResc a (a + h) R) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    rw [osAnc_osResc (by omega), osAnc_comp (by omega) hbN]
    exact mem_image_of_mem _ (by rw [osChildren_root hR]; exact mem_image_of_mem _ hp)
  have h1 := card_le_card hsub
  have h2 := card_image_le (s := osChildren a (a + h) N P R) (f := osResc a (a + h) R)
  have h3 := hreg.2 R hRimg
  rw [hmid] at h3
  calc _ ≤ ((osChildren a (a + h) N P R).card : ℝ) := by exact_mod_cast h1.trans h2
    _ ≤ _ := h3

/-- **Lemma 7.4 (uniformisation)**, for a set inside one level-`k r` cell. -/
theorem os_uniformisation {k Nf : ℕ → ℕ} {r n N : ℕ} (hk : Monotone k) (hkn : k n = N)
    (hrn : r ≤ n) {R : ℤ × ℤ} {P P' : Finset (ℤ × ℤ)} (hR : ∀ p ∈ P, osAnc (k r) N p = R)
    (hU : OSUniformOn k Nf r n N P) (hP'P : P' ⊆ P) (hne : P'.Nonempty) {L : ℝ}
    (hL : (P.card : ℝ) ≤ L * P'.card) :
    ∃ P'' ⊆ P', P''.Nonempty ∧ ∃ Nf'' : ℕ → ℕ, OSUniformOn k Nf'' r n N P'' ∧
      ∀ i, r ≤ i → i < n → (Nf i : ℝ) ≤
        L * (∏ j ∈ Ico r n, (4 * ((k (j + 1) - k j : ℕ) : ℝ) + 2)) * Nf'' i := by
  classical
  set F := ∏ j ∈ Ico r n, (4 * ((k (j + 1) - k j : ℕ) : ℝ) + 2) with hF
  obtain ⟨P'', hsub, hne'', Nf'', hU'', hc⟩ := os_uniform_subset_from hk hkn hne (n - r) r (by omega)
  refine ⟨P'', hsub, hne'', Nf'', hU'', fun i hri hin => ?_⟩
  have hP''P : P'' ⊆ P := hsub.trans hP'P
  have hR'' : ∀ p ∈ P'', osAnc (k r) N p = R := fun p hp => hR p (hP''P hp)
  have hcard : ∀ (S : Finset (ℤ × ℤ)) (G : ℕ → ℕ), S.Nonempty → (∀ p ∈ S, osAnc (k r) N p = R) →
      OSUniformOn k G r n N S → S.card = ∏ j ∈ Ico r n, G j := by
    intro S G hS hSR hSU
    obtain ⟨p, hp⟩ := hS
    have := card_filter_of_uniform hk hkn (n - r) r (by omega) hSU R
      (mem_image.mpr ⟨p, hp, hSR p hp⟩)
    rwa [filter_true_of_mem hSR] at this
  have hPc := hcard P Nf (hne.mono hP'P) hR hU
  have hP''c := hcard P'' Nf'' hne'' hR'' hU''
  -- `1 ≤ N''_j ≤ N_j`
  have hle : ∀ j, r ≤ j → j < n → 1 ≤ Nf'' j ∧ Nf'' j ≤ Nf j := by
    intro j hj1 hj2
    obtain ⟨p, hp⟩ := hne''
    have hQ : osAnc (k j) N p ∈ P''.image (osAnc (k j) N) := mem_image_of_mem _ hp
    have e1 := hU'' j hj1 hj2 _ hQ
    have e2 := hU j hj1 hj2 _ (image_subset_image hP''P hQ)
    refine ⟨?_, ?_⟩
    · rw [← e1]
      exact card_pos.mpr ⟨osAnc (k (j + 1)) N p, mem_image_of_mem _ (mem_filter.mpr ⟨hp, rfl⟩)⟩
    · rw [← e1, ← e2]; exact card_le_card (osChildren_mono hP''P _)
  have hmem : i ∈ Ico r n := mem_Ico.mpr ⟨hri, hin⟩
  set A := ∏ j ∈ (Ico r n).erase i, (Nf'' j : ℝ) with hA
  have hApos : 0 < A := prod_pos fun j hj => by
    obtain ⟨hj1, hj2⟩ := mem_Ico.mp (mem_of_mem_erase hj)
    exact_mod_cast (hle j hj1 hj2).1
  have hPr : (P.card : ℝ) ≥ Nf i * A := by
    rw [hPc, Nat.cast_prod, ← mul_prod_erase _ _ hmem]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg (Nf'' j)) (fun j hj => ?_)
    obtain ⟨hj1, hj2⟩ := mem_Ico.mp (mem_of_mem_erase hj)
    exact_mod_cast (hle j hj1 hj2).2
  have hP''r : (P''.card : ℝ) = Nf'' i * A := by
    rw [hP''c, Nat.cast_prod, ← mul_prod_erase _ _ hmem]
  have hP'pos : (0 : ℝ) < P'.card := by exact_mod_cast hne.card_pos
  have hPpos : (0 : ℝ) < P.card := by exact_mod_cast (hne.mono hP'P).card_pos
  have hL0 : 0 ≤ L := by
    by_contra hL0; push Not at hL0
    have : L * P'.card < 0 := mul_neg_of_neg_of_pos hL0 hP'pos
    linarith
  have key : (Nf i : ℝ) * A ≤ L * F * Nf'' i * A := by
    calc (Nf i : ℝ) * A ≤ P.card := hPr
      _ ≤ L * P'.card := hL
      _ ≤ L * (F * P''.card) := mul_le_mul_of_nonneg_left hc hL0
      _ = L * F * Nf'' i * A := by rw [hP''r]; ring
  exact le_of_mul_le_mul_right key hApos

theorem OSBetween.of_uniform_subset {k Nf Nf'' : ℕ → ℕ} {r n N i : ℕ} {P P'' : Finset (ℤ × ℤ)}
    (hU : OSUniformOn k Nf r n N P) (hU'' : OSUniformOn k Nf'' r n N P'') (hsub : P'' ⊆ P)
    (hri : r ≤ i) (hin : i < n) {L s C : ℝ} (hC : 0 ≤ C) (hNf : (Nf i : ℝ) ≤ L * Nf'' i)
    (h : OSBetween (k i) (k (i + 1)) N s C P) : OSBetween (k i) (k (i + 1)) N s (L * C) P'' := by
  intro Q hQ l hl1 hl2 R'
  have hQP := image_subset_image hsub hQ
  have h1 := h Q hQP l hl1 hl2 R'
  have h2 : ((osChildren (k i) (k (i + 1)) N P'' Q).filter fun x => osAnc l (k (i + 1)) x = R') ⊆
      ((osChildren (k i) (k (i + 1)) N P Q).filter fun x => osAnc l (k (i + 1)) x = R') :=
    filter_subset_filter _ (osChildren_mono hsub _)
  rw [hU i hri hin Q hQP] at h1
  rw [hU'' i hri hin Q hQ]
  have hs : 0 ≤ C * FrostmanDyadic.side (l - k i) ^ s :=
    mul_nonneg hC (Real.rpow_nonneg (by unfold FrostmanDyadic.side; positivity) _)
  calc _ ≤ (((osChildren (k i) (k (i + 1)) N P Q).filter
        fun x => osAnc l (k (i + 1)) x = R').card : ℝ) := by exact_mod_cast card_le_card h2
    _ ≤ C * FrostmanDyadic.side (l - k i) ^ s * Nf i := h1
    _ ≤ C * FrostmanDyadic.side (l - k i) ^ s * (L * Nf'' i) := mul_le_mul_of_nonneg_left hNf hs
    _ = _ := by ring

theorem OSRegBetween.of_uniform_subset {k Nf Nf'' : ℕ → ℕ} {r n N i : ℕ} {P P'' : Finset (ℤ × ℤ)}
    (hU : OSUniformOn k Nf r n N P) (hU'' : OSUniformOn k Nf'' r n N P'') (hsub : P'' ⊆ P)
    (hri : r ≤ i) (hin : i < n) {L t C : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hNf : (Nf i : ℝ) ≤ L * Nf'' i)
    (h : OSRegBetween (k i) (k (i + 1)) N t C P) :
    OSRegBetween (k i) (k (i + 1)) N t (L * C) P'' := by
  refine ⟨h.1.of_uniform_subset hU hU'' hsub hri hin hC hNf, fun Q hQ => ?_⟩
  have h1 := h.2 Q (image_subset_image hsub hQ)
  have hs : 0 ≤ C * FrostmanDyadic.side (k (i + 1) - k i) ^ (-(t / 2)) :=
    mul_nonneg hC (Real.rpow_nonneg (by unfold FrostmanDyadic.side; positivity) _)
  calc _ ≤ ((osChildren (k i) ((k i + k (i + 1)) / 2) N P Q).card : ℝ) := by
        exact_mod_cast card_le_card (osChildren_mono hsub _)
    _ ≤ _ := h1
    _ ≤ L * (C * FrostmanDyadic.side (k (i + 1) - k i) ^ (-(t / 2))) := le_mul_of_one_le_left hs hL
    _ = _ := by ring

end

end Kolmogorov.PointToSet
