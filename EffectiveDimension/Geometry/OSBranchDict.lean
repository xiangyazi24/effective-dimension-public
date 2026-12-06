/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSBetweenScaleRegularity

/-!
# Orponen–Shmerkin, Lemma 8.3: the branching-function dictionary

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, §8, Lemma 8.3 (text l. 1880–1930).

For a set `P` of level-`ℓ n` cells which is uniform on the fine scales `ℓ i` (`0 ≤ i ≤ n`) with
children counts `Nf i`, the *branching function* is
`osLogf ℓ Nf j = (1/ℓ) ∑_{i<j} log₂ Nf i`, so that `|P ∩ Q|_{2^{-ℓ j}} = 2^{ℓ (f j - f i)}` for every
level-`ℓ i` cell `Q` of `P` (`card_osChildren_of_uniform`, `prod_eq_rpow_logf`).

* `osLogf_succ_sub`: the increments of `f` lie in `[0, 2]`.
* `os_logf_lower`: if `P` is a `(ℓ n, t, C)`-set, then `f i ≥ t i - log₂ C / ℓ`.
* `os_between_of_logf`: if `f x ≥ f i + σ (x - i) - E` on `[i, j]`, then `P` is an
  `(σ, 2^{ℓ(σ+E)})`-set between the levels `ℓ i` and `ℓ j` (Definition 7.1(1)).
* `os_regBetween_of_logf`: if moreover `f x ≤ f i + σ (x - i) + E`, then `P` is
  `(σ, 2^{ℓ(σ+E)})`-regular between them (Definition 7.1(2)).

The intermediate levels `l` with `ℓ x ≤ l < ℓ (x+1)` are handled by rounding down to `ℓ x`, which
costs the factor `2^{σ ℓ}`; this replaces the paper's appeal to the piecewise-linear interpolation.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- The branching function `f(j) = ℓ⁻¹ ∑_{i<j} log₂ N_i` of a uniform set (OS (8.2)). -/
def osLogf (ℓ : ℕ) (Nf : ℕ → ℕ) (j : ℕ) : ℝ := (∑ i ∈ range j, Real.logb 2 (Nf i)) / ℓ

theorem osLogf_zero (ℓ : ℕ) (Nf : ℕ → ℕ) : osLogf ℓ Nf 0 = 0 := by simp [osLogf]

theorem side_rpow_eq_two_rpow (n : ℕ) (σ : ℝ) :
    FrostmanDyadic.side n ^ σ = (2 : ℝ) ^ (-(σ * n)) := by
  unfold FrostmanDyadic.side
  rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
    ← Real.rpow_mul (by norm_num)]
  congr 1; ring

/-- The level-`k j` cells of a uniform `P` inside a level-`k i` cell of `P`: `∏_{i ≤ r < j} N_r`. -/
theorem card_osChildren_of_uniform {k Nf : ℕ → ℕ} {n N : ℕ} (hk : Monotone k) (hkn : k n = N)
    {P : Finset (ℤ × ℤ)} (hU : OSUniformOn k Nf 0 n N P) {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n)
    {Q : ℤ × ℤ} (hQ : Q ∈ P.image (osAnc (k i) N)) :
    (osChildren (k i) (k j) N P Q).card = ∏ r ∈ Ico i j, Nf r := by
  have hki : k i ≤ k j := hk hij
  have hkj : k j ≤ N := hkn ▸ hk hjn
  have hA := card_filter_of_uniform hk hkn (n - i) i (by omega) (hU.mono_lo (Nat.zero_le i)) Q hQ
  rw [card_filter_split hki hkj] at hA
  have hB : ∀ Q' ∈ osChildren (k i) (k j) N P Q,
      (P.filter fun p => osAnc (k j) N p = Q').card = ∏ r ∈ Ico j n, Nf r := fun Q' hQ' => by
    obtain ⟨-, p, hp, -, hpQ'⟩ := mem_osChildren hki hkj hQ'
    exact card_filter_of_uniform hk hkn (n - j) j (by omega) (hU.mono_lo (Nat.zero_le j)) Q'
      (hpQ' ▸ mem_image_of_mem _ hp)
  rw [sum_congr rfl hB, sum_const, smul_eq_mul, ← prod_Ico_consecutive _ hij hjn] at hA
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hQ
  have hmem : osAnc (k j) N p ∈ osChildren (k i) (k j) N P (osAnc (k i) N p) :=
    mem_image_of_mem _ (mem_filter.mpr ⟨hp, rfl⟩)
  have hpos : 0 < ∏ r ∈ Ico j n, Nf r := by
    rw [← hB _ hmem]
    exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
  exact Nat.eq_of_mul_eq_mul_right hpos hA

theorem one_le_Nf_of_uniform {k Nf : ℕ → ℕ} {n N : ℕ}
    {P : Finset (ℤ × ℤ)} (hne : P.Nonempty) (hU : OSUniformOn k Nf 0 n N P) {i : ℕ} (hi : i < n) :
    1 ≤ Nf i := by
  obtain ⟨p, hp⟩ := hne
  rw [← hU i (Nat.zero_le i) hi (osAnc (k i) N p) (mem_image_of_mem _ hp)]
  exact card_pos.mpr ⟨osAnc (k (i + 1)) N p, mem_image_of_mem _ (mem_filter.mpr ⟨hp, rfl⟩)⟩

theorem Nf_le_of_uniform {k Nf : ℕ → ℕ} {n N : ℕ} (hk : Monotone k) (hkn : k n = N)
    {P : Finset (ℤ × ℤ)} (hne : P.Nonempty) (hU : OSUniformOn k Nf 0 n N P) {i : ℕ} (hi : i < n) :
    Nf i ≤ 4 ^ (k (i + 1) - k i) := by
  obtain ⟨p, hp⟩ := hne
  rw [← hU i (Nat.zero_le i) hi (osAnc (k i) N p) (mem_image_of_mem _ hp)]
  exact card_osChildren_le (hk (Nat.le_succ i)) (hkn ▸ hk (by omega)) P _

/-- `∏_{i ≤ r < j} N_r = 2^{ℓ (f j - f i)}`. -/
theorem prod_eq_rpow_logf {ℓ : ℕ} (hℓ : 0 < ℓ) {Nf : ℕ → ℕ} {i j : ℕ} (hij : i ≤ j)
    (h1 : ∀ r, r < j → 1 ≤ Nf r) :
    ((∏ r ∈ Ico i j, Nf r : ℕ) : ℝ) = (2 : ℝ) ^ ((ℓ : ℝ) * (osLogf ℓ Nf j - osLogf ℓ Nf i)) := by
  have hℓ' : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have e : (ℓ : ℝ) * (osLogf ℓ Nf j - osLogf ℓ Nf i) = ∑ r ∈ Ico i j, Real.logb 2 (Nf r) := by
    unfold osLogf
    rw [sum_Ico_eq_sub _ hij]
    field_simp
  rw [e, Real.rpow_sum_of_pos (by norm_num), Nat.cast_prod]
  refine prod_congr rfl fun r hr => ?_
  have := h1 r (mem_Ico.mp hr).2
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast this)]

theorem osLogf_succ_sub (ℓ : ℕ) (Nf : ℕ → ℕ) (i : ℕ) :
    osLogf ℓ Nf (i + 1) - osLogf ℓ Nf i = Real.logb 2 (Nf i) / ℓ := by
  unfold osLogf; rw [sum_range_succ]; ring

/-- The increments of the branching function lie in `[0, 2]`. -/
theorem osLogf_inc {ℓ n : ℕ} (hℓ : 0 < ℓ) {Nf : ℕ → ℕ} {P : Finset (ℤ × ℤ)} (hne : P.Nonempty)
    (hU : OSUniformOn (ℓ * ·) Nf 0 n (ℓ * n) P) {i : ℕ} (hi : i < n) :
    0 ≤ osLogf ℓ Nf (i + 1) - osLogf ℓ Nf i ∧ osLogf ℓ Nf (i + 1) - osLogf ℓ Nf i ≤ 2 := by
  have hk : Monotone (ℓ * ·) := fun a b h => Nat.mul_le_mul_left ℓ h
  have h1 := one_le_Nf_of_uniform hne hU hi
  have h2 := Nf_le_of_uniform hk rfl hne hU hi
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  rw [osLogf_succ_sub]
  have hNf1 : (1 : ℝ) ≤ Nf i := by exact_mod_cast h1
  refine ⟨div_nonneg (Real.logb_nonneg one_lt_two hNf1) hℓ'.le, ?_⟩
  rw [div_le_iff₀ hℓ']
  have e : ℓ * (i + 1) - ℓ * i = ℓ := by rw [Nat.mul_succ]; omega
  rw [e] at h2
  have h4 : ((Nf i : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ) := by
    rw [pow_mul]; norm_num; exact_mod_cast h2
  calc Real.logb 2 (Nf i) ≤ Real.logb 2 ((2 : ℝ) ^ (2 * ℓ)) :=
        Real.logb_le_logb_of_le one_lt_two (by linarith) h4
    _ = 2 * ℓ := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; push_cast; ring

/-- **Nonconcentration gives a lower bound on the branching function.** -/
theorem os_logf_lower {ℓ n : ℕ} (hℓ : 0 < ℓ) {Nf : ℕ → ℕ} {P : Finset (ℤ × ℤ)} (hne : P.Nonempty)
    (hcell : ∀ p ∈ P, OSUnitCell (ℓ * n) p) (hU : OSUniformOn (ℓ * ·) Nf 0 n (ℓ * n) P)
    {t C : ℝ} (hP : IsDyadicNonconcentrated (ℓ * n) t C P) {i : ℕ} (hin : i ≤ n) :
    t * i - Real.logb 2 C / ℓ ≤ osLogf ℓ Nf i := by
  have hk : Monotone (ℓ * ·) := fun a b h => Nat.mul_le_mul_left ℓ h
  have h1 : ∀ r, r < n → 1 ≤ Nf r := fun r hr => one_le_Nf_of_uniform hne hU hr
  obtain ⟨p, hp⟩ := hne
  set Q := osAnc (ℓ * i) (ℓ * n) p
  have hQ : Q ∈ P.image (osAnc (ℓ * i) (ℓ * n)) := mem_image_of_mem _ hp
  have hA := card_filter_of_uniform (k := (ℓ * ·)) hk rfl (n - i) i (by omega)
    (hU.mono_lo (Nat.zero_le i)) Q hQ
  have hall := card_eq_prod_of_uniform (k := (ℓ * ·)) hk (by simp) rfl hcell ⟨p, hp⟩ hU
  obtain ⟨-, ht, hC, hcount⟩ := hP
  have hc := hcount (ℓ * i) (Nat.mul_le_mul_left ℓ hin) Q
  have hdesc : dyadicDescendants (ℓ * i) (ℓ * n) P Q = P.filter fun p => osAnc (ℓ * i) (ℓ * n) p = Q :=
    rfl
  rw [hdesc, hA, hall, ← prod_range_mul_prod_Ico _ hin] at hc
  have hlen : (0 : ℝ) < ((∏ r ∈ Ico i n, Nf r : ℕ) : ℝ) := by
    rw [prod_eq_rpow_logf hℓ hin h1]; positivity
  have hpre := prod_eq_rpow_logf hℓ (Nat.zero_le i) (fun r hr => h1 r (by omega))
  rw [range_eq_Ico] at hc
  push_cast at hc hlen hpre
  rw [hpre, osLogf_zero, sub_zero] at hc
  -- hc : X ≤ C * side^t * (2^(ℓ f i) * X)
  have hX := hlen
  have h2 : (1 : ℝ) ≤ C * FrostmanDyadic.side (ℓ * i) ^ t * (2 : ℝ) ^ ((ℓ : ℝ) * osLogf ℓ Nf i) := by
    have := hc
    nlinarith
  have hCpos : 0 < C := by
    rcases hC.lt_or_eq with h | h
    · exact h
    · rw [← h] at h2; simp at h2; linarith
  rw [side_rpow_eq_two_rpow, ← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hCpos,
    ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)] at h2
  have hexp : 0 ≤ Real.logb 2 C + -(t * ((ℓ * i : ℕ) : ℝ)) + ℓ * osLogf ℓ Nf i := by
    by_contra hneg
    push Not at hneg
    have := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hneg
    linarith
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have e : osLogf ℓ Nf i + Real.logb 2 C / ℓ - t * i =
      (Real.logb 2 C + -(t * ((ℓ * i : ℕ) : ℝ)) + ℓ * osLogf ℓ Nf i) / ℓ := by
    push_cast; field_simp; ring
  have := div_nonneg hexp hℓ'.le
  rw [sub_le_iff_le_add]
  linarith

/-- Coarser children are images of finer ones, so the count is monotone in the level. -/
theorem card_osChildren_mono_level {a b b' N : ℕ} (hbb' : b ≤ b') (hb'N : b' ≤ N)
    (P : Finset (ℤ × ℤ)) (Q : ℤ × ℤ) :
    (osChildren a b N P Q).card ≤ (osChildren a b' N P Q).card := by
  have : osChildren a b N P Q = (osChildren a b' N P Q).image (osAnc b b') := by
    unfold osChildren; rw [image_image]
    exact image_congr fun p _ => (osAnc_comp hbb' hb'N p).symm
  rw [this]; exact card_image_le

/-- The level-`k j` cells inside a level-`k i` cell `Q` which lie in a level-`l` cell `R`, with
`k x ≤ l`, number at most `∏_{x ≤ r < j} N_r`. -/
theorem card_filter_osChildren_le {k Nf : ℕ → ℕ} {n N : ℕ} (hk : Monotone k) (hkn : k n = N)
    {P : Finset (ℤ × ℤ)} (hU : OSUniformOn k Nf 0 n N P) {i j x l : ℕ} (hix : i ≤ x) (hxj : x ≤ j)
    (hjn : j ≤ n) (hxl : k x ≤ l) (hlj : l ≤ k j) (Q R : ℤ × ℤ) :
    ((osChildren (k i) (k j) N P Q).filter fun c => osAnc l (k j) c = R).card ≤
      ∏ r ∈ Ico x j, Nf r := by
  have hkiN : k i ≤ k j := hk (hix.trans hxj)
  have hkjN : k j ≤ N := hkn ▸ hk hjn
  rcases (((osChildren (k i) (k j) N P Q).filter fun c => osAnc l (k j) c = R)).eq_empty_or_nonempty
    with h | ⟨c, hc⟩
  · rw [h, card_empty]; exact Nat.zero_le _
  obtain ⟨hc1, hc2⟩ := mem_filter.mp hc
  obtain ⟨-, p, hp, -, rfl⟩ := mem_osChildren hkiN hkjN hc1
  have hanc : ∀ q : ℤ × ℤ, osAnc (k x) N q = osAnc (k x) l (osAnc l (k j) (osAnc (k j) N q)) :=
    fun q => by rw [osAnc_comp hlj hkjN, osAnc_comp hxl (hlj.trans hkjN)]
  rw [← card_osChildren_of_uniform hk hkn hU hxj hjn (mem_image_of_mem _ hp)]
  refine card_le_card fun c' hc' => ?_
  obtain ⟨hc'1, hc'2⟩ := mem_filter.mp hc'
  obtain ⟨-, p', hp', -, rfl⟩ := mem_osChildren hkiN hkjN hc'1
  refine mem_image.mpr ⟨p', mem_filter.mpr ⟨hp', ?_⟩, rfl⟩
  rw [hanc p', hanc p, hc'2, hc2]

/-- **Lemma 8.3, lower half.** A lower bound `f x ≥ f i + σ (x - i) - E` on `[i, j]` makes `P` an
`(σ, 2^{ℓ(σ+E)})`-set between the levels `ℓ i` and `ℓ j`. -/
theorem os_between_of_logf {ℓ n : ℕ} (hℓ : 0 < ℓ) {Nf : ℕ → ℕ} {P : Finset (ℤ × ℤ)}
    (hne : P.Nonempty) (hU : OSUniformOn (ℓ * ·) Nf 0 n (ℓ * n) P) {i j : ℕ} (hij : i ≤ j)
    (hjn : j ≤ n) {σ E : ℝ} (hσ : 0 ≤ σ)
    (hlow : ∀ x, i ≤ x → x ≤ j → osLogf ℓ Nf i + σ * ((x : ℝ) - i) - E ≤ osLogf ℓ Nf x) :
    OSBetween (ℓ * i) (ℓ * j) (ℓ * n) σ ((2 : ℝ) ^ ((ℓ : ℝ) * (σ + E))) P := by
  have hk : Monotone (ℓ * ·) := fun a b h => Nat.mul_le_mul_left ℓ h
  have h1 : ∀ r, r < n → 1 ≤ Nf r := fun r hr => one_le_Nf_of_uniform hne hU hr
  intro Q hQ l hl1 hl2 R
  set x := l / ℓ with hx
  have hxl : ℓ * x ≤ l := by rw [mul_comm]; exact Nat.div_mul_le_self l ℓ
  have hlx : l < ℓ * x + ℓ := by
    have := Nat.lt_div_mul_add (a := l) hℓ
    rw [← hx] at this; linarith [mul_comm x ℓ]
  have hix : i ≤ x := (Nat.le_div_iff_mul_le hℓ).mpr (by rw [mul_comm]; exact hl1)
  have hxj : x ≤ j := Nat.div_le_of_le_mul hl2
  have hfilt := card_filter_osChildren_le (k := (ℓ * ·)) hk rfl hU hix hxj hjn hxl hl2 Q R
  have htot := card_osChildren_of_uniform (k := (ℓ * ·)) hk rfl hU hij hjn hQ
  have hlow' := hlow x hix hxj
  have hℓ' : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hcast : (((l - ℓ * i : ℕ)) : ℝ) = l - ℓ * i := by push_cast [hl1]; ring
  have hlxR : (l : ℝ) ≤ ℓ * x + ℓ := by exact_mod_cast hlx.le
  have hixR : (i : ℝ) ≤ x := by exact_mod_cast hix
  have h3 : σ * ((l : ℝ) - ℓ * i) ≤ σ * (ℓ * ((x : ℝ) - i) + ℓ) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hσ
  have h4 : (ℓ : ℝ) * (σ * ((x : ℝ) - i) - E) ≤ ℓ * (osLogf ℓ Nf x - osLogf ℓ Nf i) :=
    mul_le_mul_of_nonneg_left (by linarith) hℓ'
  calc (((osChildren (ℓ * i) (ℓ * j) (ℓ * n) P Q).filter fun c => osAnc l (ℓ * j) c = R).card : ℝ)
      ≤ ((∏ r ∈ Ico x j, Nf r : ℕ) : ℝ) := by exact_mod_cast hfilt
    _ = (2 : ℝ) ^ ((ℓ : ℝ) * (osLogf ℓ Nf j - osLogf ℓ Nf x)) :=
        prod_eq_rpow_logf hℓ hxj (fun r hr => h1 r (by omega))
    _ ≤ (2 : ℝ) ^ ((ℓ : ℝ) * (σ + E) + -(σ * (((l - ℓ * i : ℕ)) : ℝ)) +
          (ℓ : ℝ) * (osLogf ℓ Nf j - osLogf ℓ Nf i)) := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        rw [hcast]; nlinarith
    _ = _ := by
        rw [htot, prod_eq_rpow_logf hℓ hij (fun r hr => h1 r (by omega)), side_rpow_eq_two_rpow,
          ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]

/-- **Lemma 8.3, upper half.** An upper bound `f x ≤ f i + σ (x - i) + E` on `[i, j]` bounds the
half-way count by `2^{ℓ(σ+E)} (2^{-ℓ(j-i)})^{-σ/2}`. -/
theorem os_mid_of_logf {ℓ n : ℕ} (hℓ : 0 < ℓ) {Nf : ℕ → ℕ} {P : Finset (ℤ × ℤ)}
    (hne : P.Nonempty) (hU : OSUniformOn (ℓ * ·) Nf 0 n (ℓ * n) P) {i j : ℕ} (hij : i ≤ j)
    (hjn : j ≤ n) {σ E : ℝ} (hσ : 0 ≤ σ)
    (hup : ∀ x, i ≤ x → x ≤ j → osLogf ℓ Nf x ≤ osLogf ℓ Nf i + σ * ((x : ℝ) - i) + E) :
    ∀ Q ∈ P.image (osAnc (ℓ * i) (ℓ * n)),
      ((osChildren (ℓ * i) ((ℓ * i + ℓ * j) / 2) (ℓ * n) P Q).card : ℝ) ≤
        (2 : ℝ) ^ ((ℓ : ℝ) * (σ + E)) * FrostmanDyadic.side (ℓ * j - ℓ * i) ^ (-(σ / 2)) := by
  have hk : Monotone (ℓ * ·) := fun a b h => Nat.mul_le_mul_left ℓ h
  have h1 : ∀ r, r < n → 1 ≤ Nf r := fun r hr => one_le_Nf_of_uniform hne hU hr
  intro Q hQ
  set x := (i + j + 1) / 2 with hx
  have hix : i ≤ x := by omega
  have hxj : x ≤ j := by omega
  have h2x : 2 * x ≤ j - i + 1 + 2 * i := by omega
  have hmid : (ℓ * i + ℓ * j) / 2 ≤ ℓ * x := by
    apply Nat.div_le_of_le_mul
    have : i + j ≤ 2 * x := by omega
    calc ℓ * i + ℓ * j = ℓ * (i + j) := by ring
      _ ≤ ℓ * (2 * x) := Nat.mul_le_mul_left ℓ this
      _ = 2 * (ℓ * x) := by ring
  have hcnt := card_osChildren_of_uniform (k := (ℓ * ·)) hk rfl hU hix (hxj.trans hjn) hQ
  have hmono := card_osChildren_mono_level (a := ℓ * i) hmid (Nat.mul_le_mul_left ℓ (hxj.trans hjn))
    P Q
  have hup' := hup x hix hxj
  have hℓ' : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have h2xR : 2 * (x : ℝ) ≤ (j : ℝ) - i + 1 + 2 * i := by
    have : (2 * x : ℕ) ≤ j - i + 1 + 2 * i := h2x
    have hji : ((j - i : ℕ) : ℝ) = (j : ℝ) - i := by push_cast [hij]; ring
    calc 2 * (x : ℝ) = ((2 * x : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((j - i + 1 + 2 * i : ℕ) : ℝ) := by exact_mod_cast this
      _ = _ := by push_cast [hij]; ring
  have hcast : (((ℓ * j - ℓ * i : ℕ)) : ℝ) = ℓ * ((j : ℝ) - i) := by
    rw [Nat.cast_sub (Nat.mul_le_mul_left ℓ hij)]; push_cast; ring
  have h3 : (ℓ : ℝ) * (osLogf ℓ Nf x - osLogf ℓ Nf i) ≤ ℓ * (σ * ((x : ℝ) - i) + E) :=
    mul_le_mul_of_nonneg_left (by linarith) hℓ'
  have h4 : (ℓ : ℝ) * (σ * (2 * (x : ℝ))) ≤ ℓ * (σ * ((j : ℝ) - i + 1 + 2 * i)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2xR hσ) hℓ'
  calc ((osChildren (ℓ * i) ((ℓ * i + ℓ * j) / 2) (ℓ * n) P Q).card : ℝ)
      ≤ ((∏ r ∈ Ico i x, Nf r : ℕ) : ℝ) := by rw [← hcnt]; exact_mod_cast hmono
    _ = (2 : ℝ) ^ ((ℓ : ℝ) * (osLogf ℓ Nf x - osLogf ℓ Nf i)) :=
        prod_eq_rpow_logf hℓ hix (fun r hr => h1 r (by omega))
    _ ≤ (2 : ℝ) ^ ((ℓ : ℝ) * (σ + E) + -(-(σ / 2) * (((ℓ * j - ℓ * i : ℕ)) : ℝ))) := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        rw [hcast]; nlinarith
    _ = _ := by rw [side_rpow_eq_two_rpow, ← Real.rpow_add (by norm_num)]

/-- **Lemma 8.3.** Two-sided bounds `|f x - f i - σ (x - i)| ≤ E` on `[i, j]` make `P`
`(σ, 2^{ℓ(σ+E)})`-regular between the levels `ℓ i` and `ℓ j`. -/
theorem os_regBetween_of_logf {ℓ n : ℕ} (hℓ : 0 < ℓ) {Nf : ℕ → ℕ} {P : Finset (ℤ × ℤ)}
    (hne : P.Nonempty) (hU : OSUniformOn (ℓ * ·) Nf 0 n (ℓ * n) P) {i j : ℕ} (hij : i ≤ j)
    (hjn : j ≤ n) {σ E : ℝ} (hσ : 0 ≤ σ)
    (hlin : ∀ x, i ≤ x → x ≤ j → |osLogf ℓ Nf x - osLogf ℓ Nf i - σ * ((x : ℝ) - i)| ≤ E) :
    OSRegBetween (ℓ * i) (ℓ * j) (ℓ * n) σ ((2 : ℝ) ^ ((ℓ : ℝ) * (σ + E))) P := by
  refine ⟨os_between_of_logf hℓ hne hU hij hjn hσ fun x h1 h2 => ?_,
    os_mid_of_logf hℓ hne hU hij hjn hσ fun x h1 h2 => ?_⟩
  · have := (abs_le.mp (hlin x h1 h2)).1; linarith
  · have := (abs_le.mp (hlin x h1 h2)).2; linarith

end

end Kolmogorov.PointToSet
