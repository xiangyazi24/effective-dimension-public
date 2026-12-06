/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSThm421
import EffectiveDimension.Distance.OSProp440

/-!
# Orponen–Shmerkin 2301.10199, Proposition 4.34(b): passing to a coarser scale

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, proof of Proposition 4.34, estimates (4.41)–(4.48)
(text l. 1527–1690).

The theorem `os_prop_434b` is the cell-form good-slope estimate used to establish
(4.48), not the entirety of the printed Proposition 4.34(b). Fix `ω ≥ 1`,
`0 ≤ s ≤ 1`, the projection hypothesis `OSProjection (2 * ω + 1) s σ t`, and
a positive scale-gap parameter `η`. There exist `ε₁ > 0` and a natural cutoff
`m₁` such that the estimate holds uniformly for `n ≥ m₁` and
`0 ≤ ε` with `4ε ≤ ε₁`. Put `δ = 2^{-n}`, and choose any natural
`a ≤ n` with `η n ≤ n - a`, so `δ̄ = 2^{-a}`.
Assume `P` satisfies `OSRegW n t (δ^{-ε}) P` and its nonnegative weights
`w` satisfy `OSFrostW n t (δ^{-ε}) P w`. The slope indices `E` lie in
`[0, 2^n)` and satisfy `IsDeltaSetZ δ s (δ^{-ε}) E`.
For thresholds `X ≥ 8 M (δ̄/δ)^σ`, if every slope in `E` has unit-square
fine high-multiplicity w-mass greater than `δ^ε` at width `ω`, then at
least half of the slopes have unit-square coarse high-multiplicity w-mass
greater than `δ^ε / 2` at threshold `M` and width `ω + 2`.

The proof uses the counting correction to Proposition 4.40:
the printed Proposition 4.40 and its weighted remainder in (4.41)–(4.43)
are not valid under the paper's upper-only regularity assumptions. The
formalized `os_prop_440` instead bounds the remainder by a constant times
`δ^{t-ε}` times a count of fine cells near the unit cell having local
multiplicity at least `4 (δ̄/δ)^σ` at width `2ω`. In particular, the
local estimate does not use the original weight `w` on those cells.
Theorem 4.21 (`os_thm_421`) is applied to the uniform auxiliary weight
`δ^t` on each of nine translates of `P`; `OSRegW.frost_unif` gives
the needed Frostman bound from counting regularity. Dense bad-slope subsets
would contradict that theorem. The resulting counting estimate, multiplied
by the remainder prefactor, bounds the low-coarse-multiplicity w-mass by
`δ^ε / 2`. This is the corrected cell-form argument for (4.48), rather
than the printed weighted argument.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-! ### Translates -/

/-- The translate `P - 2^n B` of a set of level-`n` cells (Orponen–Shmerkin, Proposition 4.34(b)). -/
def osTr (n : ℕ) (B : ℤ × ℤ) (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  P.image fun q => q - osShift n B

/-- Orponen–Shmerkin, Proposition 4.34(b): Translation is renormalization at unchanged depth, as used in (4.43)–(4.47). -/
theorem osTr_eq_osRenP (n : ℕ) (B : ℤ × ℤ) (P : Finset (ℤ × ℤ)) : osTr n B P = osRenP n n n B P := by
  rw [osRenP, image_osAnc_self, osTr]

/-- Orponen–Shmerkin, Proposition 4.34(b): Taking ancestors commutes with translation by a unit-cell shift, as in (4.43)–(4.47). -/
theorem image_osAnc_osTr {b n : ℕ} (hb : b ≤ n) (B : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    (osTr n B P).image (osAnc b n) = (P.image (osAnc b n)).image fun q => q - osShift b B := by
  classical
  simp only [osTr, image_image]
  exact image_congr fun q _ => by simp only [Function.comp_apply, osAnc_sub_osShift hb]

/-- Orponen–Shmerkin, Proposition 4.34(b): Simultaneous translation of cells and the fibre centre preserves multiplicity, as in (4.43)–(4.47). -/
theorem osMult_osTr {ω : ℝ} {n b j : ℕ} (hb : b ≤ n) (l : ℝ) (B : ℤ × ℤ) (P : Finset (ℤ × ℤ))
    (p : ℤ × ℤ) : osMult ω n b j l (osTr n B P) (p - osShift n B) = osMult ω n b j l P p := by
  classical
  unfold osMult
  rw [osAnc_sub_osShift hb, osWin, osWin, image_osAnc_osTr hb, filter_image, filter_image,
    card_image_of_injective _ sub_left_injective]
  congr 1
  ext q
  simp only [mem_filter, osInWin_sub, sub_add_cancel, osLineNbr, Prod.fst_sub, Prod.snd_sub,
    sub_sub_sub_cancel_right]

/-- Orponen–Shmerkin, Proposition 4.34(b): Translation preserves membership in the local high-multiplicity set, as in (4.43)–(4.47). -/
theorem mem_osLocHigh_osTr {ω : ℝ} {n : ℕ} {σ : ℝ} {j₀ : ℕ} {l : ℝ} {P : Finset (ℤ × ℤ)}
    (B : ℤ × ℤ) {p : ℤ × ℤ} (hp : p ∈ osLocHigh ω n σ j₀ l P) :
    p - osShift n B ∈ osLocHigh ω n σ j₀ l (osTr n B P) := by
  rw [mem_osLocHigh] at hp ⊢
  obtain ⟨hpP, b, hb, j, hj, h⟩ := hp
  refine ⟨mem_image_of_mem _ hpP, b, hb, j, hj, ?_⟩
  rw [osMult_osTr (Nat.lt_succ_iff.1 (mem_range.1 hb))]
  exact h

/-- Orponen–Shmerkin, Proposition 4.34(b): The unit ancestor is translated by the unit-cell index, as in (4.43)–(4.47). -/
theorem osAnc_zero_osTr {n : ℕ} (B p : ℤ × ℤ) :
    osAnc 0 n (p - osShift n B) = osAnc 0 n p - B := by
  rw [osAnc_sub_osShift (Nat.zero_le n)]
  simp [osShift]

/-- Orponen–Shmerkin, Proposition 4.34(b): Window regularity with the same constant is preserved by translation, as in (4.43)–(4.47). -/
theorem OSRegW.osTr {n : ℕ} {t C : ℝ} {P : Finset (ℤ × ℤ)} (h : OSRegW n t C P) (B : ℤ × ℤ) :
    OSRegW n t C (osTr n B P) := by
  rw [osTr_eq_osRenP]; exact h.renorm le_rfl le_rfl B

/-! ### The uniform weight -/

/-- Orponen–Shmerkin, Proposition 4.34(b): An ancestor window lifts to a fine window with one extra dyadic level, as used in (4.43)–(4.47). -/
theorem abs_sub_mul_le_of_ediv {x c : ℤ} {k j : ℕ} (h : |x / 2 ^ k - c| ≤ 2 ^ j) :
    |x - 2 ^ k * c| ≤ 2 ^ (j + k + 1) := by
  have hk : (0 : ℤ) < 2 ^ k := by positivity
  have h1 := Int.mul_ediv_add_emod x (2 ^ k)
  have h2 := Int.emod_nonneg x hk.ne'
  have h3 := Int.emod_lt_of_pos x hk
  rw [abs_le] at h ⊢
  have e : (2 : ℤ) ^ (j + k + 1) = 2 * (2 ^ j * 2 ^ k) := by ring
  have h4 : 2 ^ k * (x / 2 ^ k - c) ≤ 2 ^ k * 2 ^ j := mul_le_mul_of_nonneg_left h.2 hk.le
  have h5 : 2 ^ k * (-2 ^ j) ≤ 2 ^ k * (x / 2 ^ k - c) := mul_le_mul_of_nonneg_left h.1 hk.le
  have hj1 : (1 : ℤ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h7 : (2 : ℤ) ^ k ≤ 2 ^ j * 2 ^ k := le_mul_of_one_le_left hk.le hj1
  have e2 : 2 ^ k * (x / 2 ^ k - c) = 2 ^ k * (x / 2 ^ k) - 2 ^ k * c := by ring
  rw [e]
  constructor <;> linarith

/-- A regular set of cells carries the uniform weight `δ^t` as a Frostman weight with constant `2^t C` (Orponen–Shmerkin, Proposition 4.34(b), (4.43)–(4.47)). -/
theorem OSRegW.frost_unif {n : ℕ} {t C : ℝ} {P : Finset (ℤ × ℤ)} (h : OSRegW n t C P) :
    OSFrostW n t ((2 : ℝ) ^ t * C) P fun _ => (2 : ℝ) ^ (-(t * n)) := by
  classical
  refine ⟨fun _ => by positivity, fun a ha c j => ?_⟩
  rw [osWinMass, sum_const, nsmul_eq_mul]
  set c' : ℤ × ℤ := osShift (n - a) c
  have hsub : P.filter (fun p => osInWin c j (osAnc a n p)) ⊆ osWin n n P c' (j + (n - a) + 1) := by
    intro p hp
    rw [mem_filter] at hp
    rw [osWin, image_osAnc_self, mem_filter]
    refine ⟨hp.1, ?_, ?_⟩
    · have := hp.2.1; rw [osAnc_eq] at this; exact abs_sub_mul_le_of_ediv this
    · have := hp.2.2; rw [osAnc_eq] at this; exact abs_sub_mul_le_of_ediv this
  have h1 : ((P.filter fun p => osInWin c j (osAnc a n p)).card : ℝ) ≤
      C * (2 : ℝ) ^ (t * ((j + (n - a) + 1 : ℕ) : ℝ)) :=
    (by exact_mod_cast card_le_card hsub : _ ≤ ((osWin n n P c' _).card : ℝ)).trans
      (h n le_rfl c' _)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(t * n)) := by positivity
  calc ((P.filter fun p => osInWin c j (osAnc a n p)).card : ℝ) * (2 : ℝ) ^ (-(t * n))
      ≤ C * (2 : ℝ) ^ (t * ((j + (n - a) + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-(t * n)) := by gcongr
    _ = (2 : ℝ) ^ t * C * (2 : ℝ) ^ (t * ((j : ℝ) - a)) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num), mul_comm ((2 : ℝ) ^ t) C, mul_assoc,
        ← Real.rpow_add (by norm_num)]
      congr 2
      push_cast [Nat.cast_sub ha]
      ring

/-! ### Splitting off the coarse part -/

/-- Orponen–Shmerkin, Proposition 4.34(b): Fine high-multiplicity mass is bounded by its low-coarse-multiplicity part plus coarse high-multiplicity mass, as in (4.41)–(4.42). -/
theorem osUnitMass_high_split {n a : ℕ} {ω l X M : ℝ} {P : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ}
    (hw : ∀ p, 0 ≤ w p) :
    osUnitMass n (osHigh ω n n n l X P) w ≤
      osUnitMass n (P.filter fun p => X ≤ (osMult ω n n n l P p : ℝ) ∧
        (osMult (ω + 2) n a a l P p : ℝ) ≤ M) w + osUnitMass n (osHigh (ω + 2) n a a l M P) w := by
  classical
  unfold osUnitMass
  rw [← sum_filter_add_sum_filter_not _ fun p => M ≤ (osMult (ω + 2) n a a l P p : ℝ)]
  rw [add_comm]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => hw p)
    (sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => hw p)
  · intro p hp
    simp only [osHigh, mem_filter] at hp ⊢
    exact ⟨⟨hp.1.1.1, hp.1.1.2, (not_le.1 hp.2).le⟩, hp.1.2⟩
  · intro p hp
    simp only [osHigh, mem_filter] at hp ⊢
    exact ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2⟩

/-- The `9` unit cells around the unit cell (Orponen–Shmerkin, Proposition 4.34(b)). -/
def osNine : Finset (ℤ × ℤ) := Icc (-1) 1 ×ˢ Icc (-1) 1

/-- Orponen–Shmerkin, Proposition 4.34(b): The three-by-three block of unit cells has cardinality nine, as used in (4.43)–(4.47). -/
theorem card_osNine : osNine.card = 9 := by decide

/-- Orponen–Shmerkin, Proposition 4.34(b): A unit ancestor in the radius-one integer window lies in the nine-cell block, as used in (4.43)–(4.47). -/
theorem mem_osNine_of_osInWin {q : ℤ × ℤ} (h : osInWin (0, 0) 0 q) : q ∈ osNine := by
  obtain ⟨h1, h2⟩ := h
  simp only [sub_zero, pow_zero, abs_le] at h1 h2
  simp only [osNine, mem_product, mem_Icc]
  omega

/-- Fine cells near the unit cell with local multiplicity at least `4 * 2^{σ(n-a)}`
are counted by the local high-multiplicity sets of the nine translates, with
uniform weight `2^{-tn}`. Here `n-a` is truncated natural subtraction for all
natural `a,n`; when `a ≤ n`, the threshold is `4 (δ̄/δ)^σ` for `δ = 2^{-n}`
and `δ̄ = 2^{-a}`. Orponen–Shmerkin, Proposition 4.34(b), (4.43)–(4.48),
with the counting correction to Proposition 4.40. -/
theorem card_high_near_le {n a : ℕ} {ω σ t l : ℝ} {P : Finset (ℤ × ℤ)} :
    ((((osHigh ω n n (n - a) l (4 * (2 : ℝ) ^ (σ * (n - a : ℕ))) P).filter
        fun p => osInWin (0, 0) 0 (osAnc 0 n p)).image (osAnc n n)).card : ℝ) *
        (2 : ℝ) ^ (-(t * n)) ≤
      ∑ B ∈ osNine, osUnitMass n (osLocHigh ω n σ (n - a) l (osTr n B P))
        fun _ => (2 : ℝ) ^ (-(t * n)) := by
  classical
  set F := (osHigh ω n n (n - a) l (4 * (2 : ℝ) ^ (σ * (n - a : ℕ))) P).filter
    fun p => osInWin (0, 0) 0 (osAnc 0 n p)
  set U : ℤ × ℤ → Finset (ℤ × ℤ) := fun B =>
    (osLocHigh ω n σ (n - a) l (osTr n B P)).filter fun p => osAnc 0 n p = (0, 0)
  have hsub : F ⊆ osNine.biUnion fun B => (U B).image fun q => q + osShift n B := by
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨hpH, hpw⟩ := hp
    rw [mem_biUnion]
    refine ⟨osAnc 0 n p, mem_osNine_of_osInWin hpw, mem_image.2 ⟨p - osShift n (osAnc 0 n p), ?_,
      sub_add_cancel _ _⟩⟩
    rw [mem_filter, osAnc_zero_osTr, sub_self]
    refine ⟨mem_osLocHigh_osTr _ ?_, rfl⟩
    rw [osHigh, mem_filter] at hpH
    rw [mem_osLocHigh]
    exact ⟨hpH.1, n, mem_range.2 (Nat.lt_succ_self n), n - a,
      mem_Icc.2 ⟨le_rfl, Nat.sub_le n a⟩, hpH.2⟩
  have hc : (F.image (osAnc n n)).card ≤ ∑ B ∈ osNine, (U B).card :=
    card_image_le.trans ((card_le_card hsub).trans (card_biUnion_le.trans
      (sum_le_sum fun B _ => card_image_le)))
  calc ((F.image (osAnc n n)).card : ℝ) * (2 : ℝ) ^ (-(t * n))
      ≤ (∑ B ∈ osNine, (U B).card : ℕ) * (2 : ℝ) ^ (-(t * n)) := by gcongr
    _ = _ := by
      push_cast
      rw [sum_mul]
      refine sum_congr rfl fun B _ => ?_
      rw [osUnitMass, sum_const, nsmul_eq_mul]

/-! ### Proposition 4.34(b) -/

/-- Exponential slack absorbs a fixed constant at sufficiently fine scales. -/
private theorem os_coarse_constant_bound {D r : ℝ} (hD : 0 ≤ D) (hr : 0 < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → D ≤ (2 : ℝ) ^ (r * n) := by
  obtain ⟨N, hN⟩ := exists_poly_le_two_rpow D hr
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hbase : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith only [hn0]
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := one_le_pow₀ hbase
  have h2 := mul_le_mul_of_nonneg_left h1 hD
  rw [mul_one] at h2
  exact h2.trans h

/-- The exponent budget in Proposition 4.34(b) permits the Frostman and
slope-set constants to be enlarged simultaneously. -/
private theorem os_coarse_exponent_budget {n : ℕ} {ε ε₁ : ℝ} (hεε : 4 * ε ≤ ε₁)
    (hε : 0 ≤ ε) :
    (2 : ℝ) ^ (ε * n) * (2 : ℝ) ^ (ε₁ / 2 * n) ≤ (2 : ℝ) ^ (ε₁ * n) := by
  rw [← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h := mul_le_mul_of_nonneg_right hεε (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have h' := mul_nonneg hε (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  linarith only [h, h']

/-- If every admissible dense subset contains a good slope, then the
exceptional slopes for a translated target are sparse. Proposition 4.34(b). -/
private theorem os_coarse_bad_card {n : ℕ} {s ε ε₁ G : ℝ} {E : Finset ℤ}
    (hEs : IsDeltaSetZ ((2 : ℝ) ^ (-(n : ℝ))) s ((2 : ℝ) ^ (ε * n)) E)
    (hAG : (2 : ℝ) ^ (ε * n) * G ≤ (2 : ℝ) ^ (ε₁ * n))
    (L : ℤ → ℝ)
    (hproj : ∀ F : Finset ℤ, F ⊆ E →
      IsDeltaSetZ ((2 : ℝ) ^ (-(n : ℝ))) s ((2 : ℝ) ^ (ε₁ * n)) F →
      ∃ k ∈ F, L k ≤ (2 : ℝ) ^ (-(ε₁ * n))) :
    (((E.filter fun k => (2 : ℝ) ^ (-(ε₁ * n)) < L k).card : ℝ) * G) < E.card := by
  classical
  let bad := E.filter fun k => (2 : ℝ) ^ (-(ε₁ * n)) < L k
  change (bad.card : ℝ) * G < E.card
  by_contra hle
  push Not at hle
  have hEpos : (0 : ℝ) < E.card := by exact_mod_cast hEs.1.card_pos
  have hne : bad.Nonempty := by
    rw [← card_pos]
    by_contra h0
    push Not at h0
    have he : bad.card = 0 := by omega
    rw [he, Nat.cast_zero, zero_mul] at hle
    linarith only [hle, hEpos]
  have hδ : 0 < (2 : ℝ) ^ (-(n : ℝ)) := by positivity
  have hsub : bad ⊆ E := filter_subset _ _
  have hEs' := IsDeltaSetZ.mono_const hδ
    (hEs.subset_dense hδ (by positivity) hsub hne (by rw [mul_comm]; exact hle)) hAG
  obtain ⟨k, hk, hsmall⟩ := hproj bad hsub hEs'
  exact absurd hsmall (not_le.2 (mem_filter.1 hk).2)

/-- The union of nine exceptional slope sets has at most half the
slopes if each set has density at most 1/G and G is at least 18. -/
private theorem os_coarse_nine_card {E : Finset ℤ} {G : ℝ}
    (bad : ℤ × ℤ → Finset ℤ) (hG18 : 18 ≤ G)
    (hbad : ∀ B, ((bad B).card : ℝ) * G < E.card) :
    ((osNine.biUnion bad).card : ℝ) * 2 ≤ E.card := by
  classical
  have h1 : ((osNine.biUnion bad).card : ℝ) ≤ ∑ B ∈ osNine, ((bad B).card : ℝ) := by
    exact_mod_cast card_biUnion_le
  have h2 : ∑ B ∈ osNine, ((bad B).card : ℝ) * G ≤ ∑ _B ∈ osNine, (E.card : ℝ) :=
    sum_le_sum fun B _ => (hbad B).le
  rw [← sum_mul, sum_const, card_osNine, nsmul_eq_mul] at h2
  have hS0 : (0 : ℝ) ≤ ∑ B ∈ osNine, ((bad B).card : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h3 := mul_le_mul_of_nonneg_left hG18 hS0
  push_cast at h2
  linarith only [h1, h2, h3]

/-- The slope represented by an index in the unit grid has absolute value at most one. -/
private theorem os_coarse_slope {n : ℕ} {k : ℤ} (hk : 0 ≤ k ∧ k < 2 ^ n) :
    |(k : ℝ) * (2 : ℝ) ^ (-(n : ℝ))| ≤ 1 := by
  obtain ⟨h1, h2⟩ := slope_range_wide hk
  have c1 : -(2 : ℝ) ^ n ≤ k := by exact_mod_cast h1
  have c2 : (k : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast h2
  let δ : ℝ := (2 : ℝ) ^ (-(n : ℝ))
  have hδ : 0 < δ := by positivity
  have hδn : δ * 2 ^ n = 1 := by
    change (2 : ℝ) ^ (-(n : ℝ)) * 2 ^ n = 1
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    simp
  change |(k : ℝ) * δ| ≤ 1
  have m1 := mul_le_mul_of_nonneg_right c1 hδ.le
  have m2 := mul_le_mul_of_nonneg_right c2 hδ.le
  rw [abs_le]
  constructor <;> linarith only [m1, m2, hδn, hδ]

/-- The local-multiplicity error budget in (4.43)–(4.48). -/
private theorem os_coarse_error_budget {n : ℕ} {ε ε₁ K0 : ℝ}
    (hεε : 4 * ε ≤ ε₁)
    (h18K : 18 * K0 ≤ (2 : ℝ) ^ (ε₁ / 2 * n)) :
    K0 * (2 : ℝ) ^ (ε * n) * (9 * (2 : ℝ) ^ (-(ε₁ * n))) ≤
      (2 : ℝ) ^ (-(ε * n)) / 2 := by
  have hGle : (2 : ℝ) ^ (ε₁ / 2 * n) ≤ (2 : ℝ) ^ ((ε₁ - 2 * ε) * n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h := mul_le_mul_of_nonneg_right hεε (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith only [h]
  have e : (2 : ℝ) ^ (ε * n) * (2 : ℝ) ^ (-(ε₁ * n)) *
      (2 : ℝ) ^ ((ε₁ - 2 * ε) * n) = (2 : ℝ) ^ (-(ε * n)) := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have h := mul_le_mul_of_nonneg_left (h18K.trans hGle)
    (show 0 ≤ (2 : ℝ) ^ (ε * n) * (2 : ℝ) ^ (-(ε₁ * n)) by positivity)
  rw [e] at h
  nlinarith only [h]

/-- Under the Frostman, scale, width, slope and threshold hypotheses of the
corrected counting Proposition 4.40, if the fine unit-cell mass exceeds
its fine mass threshold and the local masses with uniform weight on all
nine translates satisfy the stated bounds and error budget, then the
coarse unit-cell mass exceeds half that fine mass threshold.
Orponen–Shmerkin, Proposition 4.34(b), using Proposition 4.40. -/
private theorem os_coarse_mass {n a : ℕ} {ω σ t ε ε₁ l X M : ℝ}
    {P : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ}
    (han : a ≤ n) (hω : 1 ≤ ω) (hl : |l| ≤ 1)
    (hF : OSFrostW n t ((2 : ℝ) ^ (ε * n)) P w)
    (hX : 2 * M * (4 * (2 : ℝ) ^ (σ * (n - a : ℕ))) ≤ X)
    (hlocal : ∀ B ∈ osNine,
      osUnitMass n (osLocHigh (2 * ω) n σ (n - a) l (osTr n B P))
        (fun _ => (2 : ℝ) ^ (-(t * n))) ≤ (2 : ℝ) ^ (-(ε₁ * n)))
    (hbudget : (2 * (2 * ((⌈ω⌉₊ : ℝ) + 1) + 1)) *
      (2 : ℝ) ^ (ε * n) * (9 * (2 : ℝ) ^ (-(ε₁ * n))) ≤ (2 : ℝ) ^ (-(ε * n)) / 2)
    (hcon : (2 : ℝ) ^ (-(ε * n)) < osUnitMass n (osHigh ω n n n l X P) w) :
    (2 : ℝ) ^ (-(ε * n)) < 2 * osUnitMass n (osHigh (ω + 2) n a a l M P) w := by
  classical
  set K0 : ℝ := 2 * (2 * ((⌈ω⌉₊ : ℝ) + 1) + 1)
  set A : ℝ := (2 : ℝ) ^ (ε * n)
  let L : ℤ × ℤ → ℝ := fun B =>
    osUnitMass n (osLocHigh (2 * ω) n σ (n - a) l (osTr n B P))
      (fun _ => (2 : ℝ) ^ (-(t * n)))
  have hsplit := osUnitMass_high_split (a := a) (ω := ω) (l := l) (X := X) (M := M)
    (n := n) (P := P) hF.1
  have h440 := os_prop_440 han le_rfl hF hl hω (by positivity) hX
  have hcount := card_high_near_le (n := n) (a := a) (ω := 2 * ω) (σ := σ) (t := t)
    (l := l) (P := P)
  have hsumL : ∑ B ∈ osNine, L B ≤ 9 * (2 : ℝ) ^ (-(ε₁ * n)) := by
    calc ∑ B ∈ osNine, L B ≤ ∑ _B ∈ osNine, (2 : ℝ) ^ (-(ε₁ * n)) :=
          sum_le_sum hlocal
      _ = 9 * (2 : ℝ) ^ (-(ε₁ * n)) := by rw [sum_const, card_osNine, nsmul_eq_mul]; norm_num
  set c : ℝ := ((((osHigh (2 * ω) n n (n - a) l (4 * (2 : ℝ) ^ (σ * (n - a : ℕ))) P).filter
      fun p => osInWin (0, 0) 0 (osAnc 0 n p)).image (osAnc n n)).card : ℝ)
  have e0 : (2 : ℝ) ^ (t * (((0 : ℕ) : ℝ) - n)) = (2 : ℝ) ^ (-(t * n)) := by
    congr 1
    push_cast
    ring
  rw [e0] at h440
  change K0 * A * (9 * (2 : ℝ) ^ (-(ε₁ * n))) ≤ (2 : ℝ) ^ (-(ε * n)) / 2 at hbudget
  have h2 : c * (2 : ℝ) ^ (-(t * n)) ≤ 9 * (2 : ℝ) ^ (-(ε₁ * n)) := hcount.trans hsumL
  have hrem : K0 * (A * (2 : ℝ) ^ (-(t * n))) * c ≤ (2 : ℝ) ^ (-(ε * n)) / 2 := by
    calc K0 * (A * (2 : ℝ) ^ (-(t * n))) * c =
          K0 * A * (c * (2 : ℝ) ^ (-(t * n))) := by ring
      _ ≤ K0 * A * (9 * (2 : ℝ) ^ (-(ε₁ * n))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := hbudget
  have hlocalmass : osUnitMass n (P.filter fun p => X ≤ (osMult ω n n n l P p : ℝ) ∧
      (osMult (ω + 2) n a a l P p : ℝ) ≤ M) w ≤ (2 : ℝ) ^ (-(ε * n)) / 2 :=
    h440.trans hrem
  linarith only [hsplit, hlocalmass, hcon]

/-- **Orponen–Shmerkin, good-slope estimate for (4.48)** in the proof of
Proposition 4.34(b), in cell form. Fix `ω ≥ 1`, `0 ≤ s ≤ 1`, the projection
hypothesis at width `2ω + 1`, and `η > 0`. There are `ε₁ > 0` and `m₁`
uniformly for all `n ≥ m₁`, `0 ≤ ε`, `4ε ≤ ε₁`, and all `a ≤ n` with
`η n ≤ n-a`. Assume counting regularity and nonnegative Frostman weights
with constant `δ^{-ε}`, and a slope delta-set in the unit grid with that
same constant. If `X ≥ 8 M (δ̄/δ)^σ` and every slope has fine unit-square
high-multiplicity w-mass greater than `δ^ε` at width `ω`, at least half
have coarse unit-square high-multiplicity w-mass greater than `δ^ε / 2`
at width `ω + 2` and threshold `M`. Here `δ = 2^{-n}`, `δ̄ = 2^{-a}`.
The proof uses the corrected counting remainder of Proposition 4.40
and applies Theorem 4.21 to the auxiliary uniform weight `δ^t`, not to the
original weight `w` in the invalid printed remainder of (4.41)–(4.43).
This is the good-slope estimate, not the full printed proposition. -/
theorem os_prop_434b {ω s σ t : ℝ} (hω : 1 ≤ ω) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hP : OSProjection (2 * ω + 1) s σ t) {η : ℝ} (hη : 0 < η) :
    ∃ ε₁ > (0 : ℝ), ∃ m₁ : ℕ, ∀ n : ℕ, m₁ ≤ n → ∀ ε : ℝ, 0 ≤ ε → 4 * ε ≤ ε₁ →
      ∀ (P : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) (E : Finset ℤ),
      OSFrostW n t ((2 : ℝ) ^ (ε * n)) P w → OSRegW n t ((2 : ℝ) ^ (ε * n)) P →
      (∀ k ∈ E, 0 ≤ k ∧ k < 2 ^ n) →
      IsDeltaSetZ ((2 : ℝ) ^ (-(n : ℝ))) s ((2 : ℝ) ^ (ε * n)) E →
      ∀ a : ℕ, a ≤ n → η * n ≤ ((n - a : ℕ) : ℝ) → ∀ X M : ℝ,
      2 * M * (4 * (2 : ℝ) ^ (σ * (n - a : ℕ))) ≤ X →
      (∀ k ∈ E, (2 : ℝ) ^ (-(ε * n)) <
        osUnitMass n (osHigh ω n n n (k * (2 : ℝ) ^ (-(n : ℝ))) X P) w) →
      (E.card : ℝ) ≤ 2 * (E.filter fun k : ℤ => (2 : ℝ) ^ (-(ε * n)) <
        2 * osUnitMass n (osHigh (ω + 2) n a a ((k : ℝ) * (2 : ℝ) ^ (-(n : ℝ))) M P) w).card := by
  classical
  obtain ⟨ε₁, hε₁, m₁, h421⟩ := os_thm_421 (ω := 2 * ω) hs0 hs1 hP hη
  set K0 : ℝ := 2 * (2 * ((⌈ω⌉₊ : ℝ) + 1) + 1) with hK0
  have hK0pos : 0 < K0 := by positivity
  obtain ⟨N, hN⟩ := os_coarse_constant_bound
    (D := 18 * K0 + 18 + (2 : ℝ) ^ t) (by positivity) (show 0 < ε₁ / 2 by positivity)
  refine ⟨ε₁, hε₁, max m₁ N, fun n hn ε hε hεε P w E hF hR hE hEs a han hj₀ X M hX hcon => ?_⟩
  have hn1 : m₁ ≤ n := le_of_max_le_left hn
  have hnN : (18 * K0 + 18 + (2 : ℝ) ^ t) ≤ (2 : ℝ) ^ (ε₁ / 2 * n) := by
    exact hN n (le_of_max_le_right hn)
  set δ : ℝ := (2 : ℝ) ^ (-(n : ℝ)) with hδdef
  set A : ℝ := (2 : ℝ) ^ (ε * n) with hAdef
  set G : ℝ := (2 : ℝ) ^ (ε₁ / 2 * n) with hGdef
  have h2t0 : (0 : ℝ) ≤ (2 : ℝ) ^ t := by positivity
  have hG18 : 18 ≤ G := by linarith only [hnN, hK0pos, h2t0]
  have h2tG : (2 : ℝ) ^ t ≤ G := by linarith only [hnN, hK0pos]
  have h18K : 18 * K0 ≤ G := by linarith only [hnN, h2t0]
  set u : ℤ × ℤ → ℝ := fun _ => (2 : ℝ) ^ (-(t * n)) with hudef
  -- `2^t A ≤ 2^{ε₁ n}` and `A G ≤ 2^{ε₁ n}`
  have hAG : A * G ≤ (2 : ℝ) ^ (ε₁ * n) := os_coarse_exponent_budget hεε hε
  have h2tA : (2 : ℝ) ^ t * A ≤ (2 : ℝ) ^ (ε₁ * n) := by
    refine le_trans ?_ hAG
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2tG (by positivity)
  have hAle : A ≤ (2 : ℝ) ^ (ε₁ * n) := by
    refine le_trans ?_ hAG
    exact le_mul_of_one_le_right (by positivity) (by linarith only [hG18])
  let L : ℤ × ℤ → ℤ → ℝ := fun B k =>
    osUnitMass n (osLocHigh (2 * ω) n σ (n - a) (k * δ) (osTr n B P)) u
  let bad : ℤ × ℤ → Finset ℤ := fun B =>
    E.filter fun k => (2 : ℝ) ^ (-(ε₁ * n)) < L B k
  have hbad : ∀ B, ((bad B).card : ℝ) * G < E.card := by
    intro B
    apply os_coarse_bad_card hEs hAG (L B)
    intro F hsub hEs'
    exact h421 n hn1 (osTr n B P) u F
      (((hR.osTr B).frost_unif).mono_const h2tA) ((hR.osTr B).mono_const hAle)
      (fun k hk => hE k (hsub hk)) hEs' (n - a) hj₀
  let Ebad := osNine.biUnion bad
  have hEbadc : (Ebad.card : ℝ) * 2 ≤ E.card := os_coarse_nine_card bad hG18 hbad
  have hbudget := os_coarse_error_budget hεε h18K
  have hgood : E \ Ebad ⊆ E.filter fun k : ℤ => (2 : ℝ) ^ (-(ε * n)) <
      2 * osUnitMass n (osHigh (ω + 2) n a a ((k : ℝ) * δ) M P) w := by
    intro k hk
    obtain ⟨hkE, hkb⟩ := mem_sdiff.1 hk
    refine mem_filter.2 ⟨hkE, ?_⟩
    have hLk : ∀ B ∈ osNine, L B k ≤ (2 : ℝ) ^ (-(ε₁ * n)) := by
      intro B hB
      by_contra h
      push Not at h
      exact hkb (mem_biUnion.2 ⟨B, hB, mem_filter.2 ⟨hkE, h⟩⟩)
    exact os_coarse_mass han hω (os_coarse_slope (hE k hkE)) hF hX hLk hbudget (hcon k hkE)
  have hfin := card_le_card_sdiff_add_card (s := E) (t := Ebad)
  have hg := card_le_card hgood
  have hsum : (E.card : ℝ) ≤ (E \ Ebad).card + Ebad.card := by exact_mod_cast hfin
  have hg' : ((E \ Ebad).card : ℝ) ≤ (E.filter fun k : ℤ => (2 : ℝ) ^ (-(ε * n)) <
      2 * osUnitMass n (osHigh (ω + 2) n a a ((k : ℝ) * δ) M P) w).card := by exact_mod_cast hg
  linarith only [hsum, hg', hEbadc]

end

end Kolmogorov.PointToSet
