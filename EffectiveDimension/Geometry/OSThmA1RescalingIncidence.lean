/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSKaufmanAverage
import EffectiveDimension.Geometry.OSNiceConfig

/-!
# Orponen–Shmerkin, Appendix A: tools for the proof of Theorem A.1

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Appendix A (text l. 2229–2870).

* `nonconc_translate`: an integer translate of a one-dimensional `(Δ, s, C)`-set is a `(Δ, s, 2C)`-set.
* `nonconc_resc`: the homothety `S_U` (`osResc`) maps a large subset of the descendants of a level-`m`
  cell `U` in a `(δ, s, C)`-set to a `(δ/Δ, s)`-set (used for the squares `S_Q(P ∩ Q)` and for the tubes
  `T(p) ∩ T₀` rescaled to `T(z)`).
* `osMeets_near`: a tube meeting a square is near-incident in integer form,
  `|T₁ p₁ + T₂ 2ⁿ − p₂ 2ⁿ| < 3 · 2ⁿ`.
* `os_lemma_A5` (**Lemma A.5**): `|⋃ T(p)| ≳ m δ^{-s}` from Corollary 2.14.
* `card_inter_tubes_le`: tubes through two squares at distance `D` (Corollary A.4 / Lemma 2.12):
  at most `640 C D^{-s} |T|`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- One-dimensional cells: the descendants of `R` among `Y × {0}` come from `y` with `y / 2^{k-m} = R₁`. -/
theorem card_desc_line_le {m k : ℕ} (Y : Finset ℤ) (R : ℤ × ℤ) :
    (dyadicDescendants m k (Y.image fun y => (y, (0 : ℤ))) R).card ≤
      (Y.filter fun y => y / 2 ^ (k - m) = R.1).card := by
  classical
  have : dyadicDescendants m k (Y.image fun y => (y, (0 : ℤ))) R ⊆
      (Y.filter fun y => y / 2 ^ (k - m) = R.1).image fun y => (y, (0 : ℤ)) := by
    intro p hp
    simp only [dyadicDescendants, mem_filter, mem_image, os_dyadicAncestor_eq] at hp ⊢
    obtain ⟨⟨y, hy, rfl⟩, he⟩ := hp
    exact ⟨y, ⟨hy, by rw [← he]⟩, rfl⟩
  exact (card_le_card this).trans card_image_le

theorem card_image_line (Y : Finset ℤ) : (Y.image fun y => (y, (0 : ℤ))).card = Y.card :=
  card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1

/-- **Translates.** An integer translate of a one-dimensional `(Δ, s, C)`-set is a `(Δ, s, 2C)`-set. -/
theorem nonconc_translate {k : ℕ} {s C : ℝ} {X : Finset ℤ}
    (hX : IsDyadicNonconcentrated k s C (X.image fun x => (x, (0 : ℤ)))) (c : ℤ) :
    IsDyadicNonconcentrated k s (2 * C) ((X.image (· + c)).image fun x => (x, (0 : ℤ))) := by
  classical
  obtain ⟨hne, hs, hC, -⟩ := id hX
  have hXc : (X.image (· + c)).card = X.card := card_image_of_injective _ (add_left_injective c)
  refine ⟨?_, hs, by linarith, fun m hm R => ?_⟩
  · simp only [Finset.image_nonempty] at hne ⊢; exact hne
  rw [card_image_line, hXc]
  set D : ℤ := 2 ^ (k - m) with hD
  have hD0 : 0 < D := by positivity
  have h1 := card_desc_line_le (m := m) (k := k) (X.image (· + c)) R
  have h2 : (X.image (· + c)).filter (fun y => y / D = R.1) ⊆
      ((X.filter fun x => R.1 * D - c ≤ x ∧ x ≤ R.1 * D - c + (D - 1))).image (· + c) := by
    intro y hy
    obtain ⟨hy, hyR⟩ := mem_filter.mp hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, ?_, ?_⟩, rfl⟩
    · have := Int.ediv_mul_le (x + c) hD0.ne'; rw [hyR] at this; linarith
    · have := Int.lt_ediv_add_one_mul_self (x + c) hD0; rw [hyR] at this; linarith
  have h3 := card_filter_Icc_le (m := m) (L := 1) hm hX (lo := R.1 * D - c) (hi := R.1 * D - c + (D - 1))
    (by push_cast; linarith)
  calc ((dyadicDescendants m k ((X.image (· + c)).image fun x => (x, (0 : ℤ))) R).card : ℝ)
      ≤ (((X.filter fun x => R.1 * D - c ≤ x ∧ x ≤ R.1 * D - c + (D - 1))).card : ℝ) := by
        exact_mod_cast h1.trans ((card_le_card h2).trans card_image_le)
    _ ≤ _ := h3
    _ = 2 * C * FrostmanDyadic.side m ^ s * X.card := by push_cast; ring

/-- **Rescaling.** Let `F ⊆ S`, `S` a `(δ, s, C)`-set at level `n` (in the use, `F` lies in the level-`m`
cell `U`). Then `S_U(F)` is a `(δ/Δ, s, C Δ^s |S| / |F|)`-set at level `n − m`. -/
theorem nonconc_resc {m n : ℕ} (hmn : m ≤ n) {s C : ℝ} {S F : Finset (ℤ × ℤ)}
    (hS : IsDyadicNonconcentrated n s C S) (hFS : F ⊆ S) (U : ℤ × ℤ) (hF : F.Nonempty) :
    IsDyadicNonconcentrated (n - m) s (C * FrostmanDyadic.side m ^ s * S.card / F.card)
      (F.image (osResc m n U)) := by
  classical
  obtain ⟨hSne, hs, hC, hcount⟩ := hS
  have hFc : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have hinj := osResc_injective m n U
  have hcard : (F.image (osResc m n U)).card = F.card := card_image_of_injective _ hinj
  refine ⟨hF.image _, hs, div_nonneg (mul_nonneg (mul_nonneg hC (by unfold FrostmanDyadic.side; positivity))
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _), fun j hj R => ?_⟩
  rw [hcard]
  set K : ℤ := 2 ^ (n - m - j) with hK
  have hK0 : 0 < K := by positivity
  -- a rescaled descendant of `R` comes from a level-`(m + j)` descendant of `R + 2^j U`
  have hsub : dyadicDescendants j (n - m) (F.image (osResc m n U)) R ⊆
      (dyadicDescendants (m + j) n S (R.1 + 2 ^ j * U.1, R.2 + 2 ^ j * U.2)).image (osResc m n U) := by
    intro T' hT'
    simp only [dyadicDescendants, mem_filter, mem_image] at hT' ⊢
    obtain ⟨⟨T, hT, rfl⟩, he⟩ := hT'
    refine ⟨T, ⟨hFS hT, ?_⟩, rfl⟩
    rw [os_dyadicAncestor_eq] at he ⊢
    have hsplit : (2 : ℤ) ^ (n - m) = 2 ^ j * K := by rw [hK, ← pow_add]; congr 1; omega
    have hnj : n - (m + j) = n - m - j := by omega
    have e1 := congrArg Prod.fst he
    have e2 := congrArg Prod.snd he
    simp only [osResc] at e1 e2
    rw [hnj, ← hK]
    rw [← hK] at e1 e2
    rw [hsplit] at e1 e2
    refine Prod.ext ?_ ?_
    · show T.1 / K = R.1 + 2 ^ j * U.1
      rw [← e1, show T.1 - 2 ^ j * K * U.1 = T.1 + (-(2 ^ j * U.1)) * K by ring,
        Int.add_mul_ediv_right _ _ hK0.ne']
      ring
    · show T.2 / K = R.2 + 2 ^ j * U.2
      rw [← e2, show T.2 - 2 ^ j * K * U.2 = T.2 + (-(2 ^ j * U.2)) * K by ring,
        Int.add_mul_ediv_right _ _ hK0.ne']
      ring
  have hside : FrostmanDyadic.side (m + j) ^ s = FrostmanDyadic.side m ^ s * FrostmanDyadic.side j ^ s := by
    unfold FrostmanDyadic.side
    rw [pow_add, Real.mul_rpow (by positivity) (by positivity)]
  calc ((dyadicDescendants j (n - m) (F.image (osResc m n U)) R).card : ℝ)
      ≤ (dyadicDescendants (m + j) n S (R.1 + 2 ^ j * U.1, R.2 + 2 ^ j * U.2)).card := by
        exact_mod_cast (card_le_card hsub).trans card_image_le
    _ ≤ C * FrostmanDyadic.side (m + j) ^ s * S.card := hcount (m + j) (by omega) _
    _ = C * FrostmanDyadic.side m ^ s * S.card / F.card * FrostmanDyadic.side j ^ s * F.card := by
        rw [hside]; field_simp

/-- **Near-incidence.** A tube meeting a square: `|T₁ p₁ + T₂ 2ⁿ − p₂ 2ⁿ| < 3 · 2ⁿ`. -/
theorem osMeets_near {n : ℕ} {p T : ℤ × ℤ} (hp : OSUnitCell n p) (hT : OSSlopeOK n T)
    (h : osMeets n p T) : |T.1 * p.1 + T.2 * 2 ^ n - p.2 * 2 ^ n| < 3 * 2 ^ n := by
  obtain ⟨X, a, B, hX1, hX2, ha1, ha2, hB1, hB2, hY1, hY2⟩ := h
  have haa : |a| ≤ 1 := abs_slope_le_one hT ha1 ha2
  have hδ := osSide_mul_two_pow n
  have hs := FrostmanDyadic.side_pos n
  obtain ⟨hp0, hp1⟩ := unitCell_real hp
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  set A := a * 2 ^ n with hA
  have hA1 : (T.1 : ℝ) ≤ A := by
    have := mul_le_mul_of_nonneg_right ha1 hN.le; rw [mul_assoc, hδ, mul_one] at this; exact this
  have hA2 : A < T.1 + 1 := by
    have := mul_lt_mul_of_pos_right ha2 hN; rw [mul_assoc, hδ, mul_one] at this; exact this
  have hAa : |A| ≤ 2 ^ n := by
    rw [hA, abs_mul, abs_of_pos hN]; nlinarith [abs_nonneg a]
  have e1 : 0 ≤ (A - T.1) * p.1 := mul_nonneg (by linarith) hp0
  have e2 : (A - T.1) * p.1 < 2 ^ n := by
    calc (A - T.1) * p.1 ≤ 1 * p.1 := by gcongr; linarith
      _ < 2 ^ n := by linarith
  have e3 : |A * (X - p.1)| ≤ 2 ^ n := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ X - p.1)]
    calc |A| * (X - p.1) ≤ 2 ^ n * 1 := by gcongr; linarith
      _ = 2 ^ n := mul_one _
  have e4 : (p.2 : ℝ) * 2 ^ n ≤ A * X + B * 2 ^ n := by
    have := mul_le_mul_of_nonneg_right hY1 hN.le; nlinarith
  have e5 : A * X + B * 2 ^ n < (p.2 + 1) * 2 ^ n := by
    have := mul_lt_mul_of_pos_right hY2 hN; nlinarith
  have hB1' : (T.2 : ℝ) * 2 ^ n ≤ B * 2 ^ n := mul_le_mul_of_nonneg_right hB1 hN.le
  have hB2' : B * 2 ^ n < (T.2 + 1) * 2 ^ n := mul_lt_mul_of_pos_right hB2 hN
  rw [abs_le] at e3
  have key : |((T.1 * p.1 + T.2 * 2 ^ n - p.2 * 2 ^ n : ℤ) : ℝ)| < 3 * 2 ^ n := by
    push_cast
    rw [abs_lt]; constructor <;> nlinarith
  have : ((|T.1 * p.1 + T.2 * 2 ^ n - p.2 * 2 ^ n| : ℤ) : ℝ) < ((3 * 2 ^ n : ℤ) : ℝ) := by
    push_cast at key ⊢; exact key
  exact_mod_cast this

/-- **Lemma A.5.** If `P` is a `(δ, t, C_P)`-set of squares with `0 ≤ s < 1`, `s ≤ t ≤ 1`, and each `T(p)` is a
`(δ, s, C_F)`-set of tubes meeting `p` with `m ≤ |T(p)| ≤ R m`, then `m δ^{-s} ≲ |⋃ T(p)|`; precisely
`m ≤ 21600 k C_P C_F R δ^s |⋃ T(p)|`. -/
theorem os_lemma_A5 {k : ℕ} (hk : 1 ≤ k) {s t CP CF R mlo : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hst : s ≤ t) (ht1 : t ≤ 1) (hCF : 1 ≤ CF) (hR : 1 ≤ R) (hm : 0 < mlo)
    {P : Finset (ℤ × ℤ)} {Tf : ℤ × ℤ → Finset (ℤ × ℤ)} (hP : ∀ p ∈ P, OSUnitCell k p)
    (hT : ∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK k T ∧ osMeets k p T)
    (hPnc : IsDyadicNonconcentrated k t CP P) (hTnc : ∀ p ∈ P, IsDyadicNonconcentrated k s CF (Tf p))
    (hlo : ∀ p ∈ P, mlo ≤ ((Tf p).card : ℝ)) (hhi : ∀ p ∈ P, ((Tf p).card : ℝ) ≤ R * mlo) :
    mlo ≤ 21600 * k * CP * CF * R * FrostmanDyadic.side k ^ s * ((P.biUnion Tf).card : ℝ) := by
  classical
  set θ := (1 - t) / (1 - s) with hθ
  have h1s : 0 < 1 - s := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) h1s.le
  have hθ1 : θ ≤ 1 := (div_le_one h1s).mpr (by linarith)
  have htθ : t = s * θ + (1 - θ) := by
    rw [hθ]; field_simp; ring
  have hmain := os_card_union_ge hP hT hs0 hs1.le hθ0 hθ1 htθ hCF hPnc hTnc hm hlo hhi
    (by exact_mod_cast hk)
  set U := ((P.biUnion Tf).card : ℝ)
  set δs := FrostmanDyadic.side k ^ s with hδs
  have hδ0 : 0 < δs := Real.rpow_pos_of_pos (FrostmanDyadic.side_pos k) _
  obtain ⟨p0, hp0⟩ := hPnc.1
  have hCP : 0 ≤ CP := hPnc.2.2.1
  -- `1 ≤ C_F δ^s |T(p)| ≤ C_F R m δ^s`
  have hx : 1 ≤ CF * (R * mlo) * δs := by
    have := one_le_nonconc_mul (hTnc p0 hp0)
    have h := hhi p0 hp0
    calc (1 : ℝ) ≤ CF * δs * (Tf p0).card := this
      _ ≤ CF * δs * (R * mlo) := by gcongr
      _ = _ := by ring
  have hxθ : (CF * (R * mlo) * δs) ^ θ ≤ CF * (R * mlo) * δs := by
    calc (CF * (R * mlo) * δs) ^ θ ≤ (CF * (R * mlo) * δs) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx hθ1
      _ = _ := Real.rpow_one _
  -- `1 ≤ C_P δ^t |P| ≤ C_P δ^s |P|`
  have hP1 : 1 ≤ CP * δs * P.card := by
    have := one_le_nonconc_mul hPnc
    have hts : FrostmanDyadic.side k ^ t ≤ δs :=
      Real.rpow_le_rpow_of_exponent_ge (FrostmanDyadic.side_pos k)
        (by unfold FrostmanDyadic.side; exact pow_le_one₀ (by norm_num) (by norm_num)) hst
    calc (1 : ℝ) ≤ CP * FrostmanDyadic.side k ^ t * P.card := this
      _ ≤ CP * δs * P.card :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hts hCP) (Nat.cast_nonneg _)
  have hCP1 : 0 < CP := by
    by_contra h; push Not at h
    have : CP * δs * P.card ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hδ0.le) (Nat.cast_nonneg _)
    linarith
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set K := 21600 * (k : ℝ) * CP * CF * R with hK
  have hKpos : 0 < K := by positivity
  rcases le_total (mlo * P.card / 2)
    (mlo ^ 2 / (21600 * k * CP * (CF * (R * mlo) * δs) ^ θ)) with hab | hab
  · rw [min_eq_left hab] at hmain
    have hkcr : 1 ≤ (k : ℝ) * CF * R :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk0 hCF) hR
    have h2 : 2 * CP ≤ K := by
      have : K = 21600 * CP * ((k : ℝ) * CF * R) := by rw [hK]; ring
      rw [this]; nlinarith [mul_le_mul_of_nonneg_left hkcr hCP1.le]
    calc mlo ≤ mlo * (CP * δs * P.card) := le_mul_of_one_le_right hm.le hP1
      _ = 2 * CP * δs * (mlo * P.card / 2) := by ring
      _ ≤ K * δs * (mlo * P.card / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hδ0.le)
            (div_nonneg (mul_nonneg hm.le (Nat.cast_nonneg _)) zero_le_two)
      _ ≤ K * δs * U := mul_le_mul_of_nonneg_left hmain (mul_pos hKpos hδ0).le
  · rw [min_eq_right hab] at hmain
    have hden : 0 < 21600 * (k : ℝ) * CP * (CF * (R * mlo) * δs) ^ θ := by
      have : 0 < CF * (R * mlo) * δs := by linarith
      positivity
    have hb : mlo ^ 2 / (21600 * k * CP * (CF * (R * mlo) * δs)) ≤
        mlo ^ 2 / (21600 * k * CP * (CF * (R * mlo) * δs) ^ θ) :=
      div_le_div_of_nonneg_left (by positivity) hden (by gcongr)
    have heq : K * δs * (mlo ^ 2 / (21600 * k * CP * (CF * (R * mlo) * δs))) = mlo := by
      rw [hK]; field_simp
    calc mlo = K * δs * (mlo ^ 2 / (21600 * k * CP * (CF * (R * mlo) * δs))) := heq.symm
      _ ≤ K * δs * U := mul_le_mul_of_nonneg_left (hb.trans hmain) (mul_pos hKpos hδ0).le

/-- **Tubes through two squares** (Lemma 2.12 / Corollary A.4, discrete). If `S` is a `(δ, s, C)`-set
of tubes meeting `p`, at most `640 C D^{-s} |S|` of them also meet `q`, `D = dist(p, q)`. -/
theorem card_tubes_two_le {n : ℕ} {p q : ℤ × ℤ} (hp : OSUnitCell n p) (hq : OSUnitCell n q)
    (hpq : p ≠ q) {S : Finset (ℤ × ℤ)} (hS : ∀ T ∈ S, OSSlopeOK n T ∧ osMeets n p T) {s C : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hC : 1 ≤ C) (hnc : IsDyadicNonconcentrated n s C S)
    {F : Finset (ℤ × ℤ)} (hFS : F ⊆ S) (hFq : ∀ T ∈ F, osMeets n q T) :
    (F.card : ℝ) ≤
      640 * C * (osDist p q : ℝ) ^ (-s) * S.card := by
  classical
  have hD0 : (0 : ℝ) < osDist p q := by exact_mod_cast osDist_pos hpq
  have hDlt : (osDist p q : ℝ) < 2 ^ n := by exact_mod_cast osDist_lt hp hq
  set D : ℝ := ((osDist p q : ℤ) : ℝ) with hD
  have hDs : D ^ (-s) * D ^ s = 1 := by
    rw [← Real.rpow_add hD0]; simp
  have hDs1 : D ^ s ≤ D := by
    have h1 : (1 : ℤ) ≤ osDist p q := osDist_pos hpq
    have h : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast h1
    calc D ^ s ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hs1
      _ = D := Real.rpow_one D
  have hfS : (F.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card hFS
  rcases lt_or_ge D 8 with hD8 | hD8
  · -- trivial range: `640 C D^{-s} ≥ 1`
    have h1 : 1 ≤ 640 * C * D ^ (-s) := by
      have hDs8 : D ^ s < 8 := lt_of_le_of_lt hDs1 hD8
      have hpos : 0 < D ^ s := Real.rpow_pos_of_pos hD0 s
      have : D ^ (-s) = (D ^ s)⁻¹ := Real.rpow_neg hD0.le s
      rw [this]
      have : (1 : ℝ) / 8 < (D ^ s)⁻¹ := by
        rw [one_div]; exact inv_strictAnti₀ hpos hDs8
      nlinarith
    calc _ ≤ (S.card : ℝ) := hfS
      _ ≤ 640 * C * D ^ (-s) * S.card := le_mul_of_one_le_left (Nat.cast_nonneg _) h1
  · rcases F.eq_empty_or_nonempty with he | ⟨T0, hT0⟩
    · rw [he, card_empty, Nat.cast_zero]
      have : 0 ≤ D ^ (-s) := Real.rpow_nonneg hD0.le _
      have := hnc.2.2.1
      positivity
    have hT0S := hFS hT0
    have hT0q := hFq T0 hT0
    set ℓ : ℕ := ⌈(16 * 2 ^ n : ℝ) / D⌉₊ with hℓ
    have hℓlt : (ℓ : ℝ) < 16 * 2 ^ n / D + 1 := Nat.ceil_lt_add_one (by positivity)
    have hsub : F ⊆
        S.filter (fun T => T0.1 - ℓ ≤ T.1 ∧ T.1 ≤ (T0.1 - ℓ) + ((2 * ℓ : ℕ) : ℤ)) := by
      intro T hT
      have hTS := hFS hT
      have hTq := hFq T hT
      refine mem_filter.mpr ⟨hTS, ?_⟩
      have hc := slope_close hq (hS T hTS).1 (hS T0 hT0S).1 (hS T hTS).2 hTq (hS T0 hT0S).2 hT0q
        (by have h8 := hD8; rw [hD] at h8; exact_mod_cast h8)
      have hlt : (|T.1 - T0.1| : ℝ) < ℓ + 1 := by
        have : (|T.1 - T0.1| : ℝ) < 16 * 2 ^ n / D + 1 := by
          have : (|T.1 - T0.1| : ℝ) - 1 < 16 * 2 ^ n / D := by
            rw [lt_div_iff₀ hD0]; linarith
          linarith
        linarith [Nat.le_ceil ((16 * 2 ^ n : ℝ) / D)]
      have hlt' : |T.1 - T0.1| < (ℓ : ℤ) + 1 := by exact_mod_cast hlt
      rw [abs_lt] at hlt'
      push_cast; constructor <;> omega
    have hw := card_slopeWindow_le_nc hp hS hs0 hC hnc (T0.1 - ℓ) (2 * ℓ)
    have hδ := osSide_mul_two_pow n
    have hside : 0 < FrostmanDyadic.side n := FrostmanDyadic.side_pos n
    -- `2 (2 · 2ℓ + 6) δ ≤ 148 / D`
    have hwin : 2 * (2 * ((2 * ℓ : ℕ) : ℝ) + 6) * FrostmanDyadic.side n ≤ 148 / D := by
      push_cast
      have hδD : FrostmanDyadic.side n * D < 1 := by
        calc FrostmanDyadic.side n * D < FrostmanDyadic.side n * 2 ^ n := by gcongr
          _ = 1 := hδ
      rw [le_div_iff₀ hD0]
      have e : (ℓ : ℝ) * FrostmanDyadic.side n * D < 16 + FrostmanDyadic.side n * D := by
        have := mul_lt_mul_of_pos_right hℓlt (mul_pos hside hD0)
        calc (ℓ : ℝ) * FrostmanDyadic.side n * D = ℓ * (FrostmanDyadic.side n * D) := by ring
          _ < (16 * 2 ^ n / D + 1) * (FrostmanDyadic.side n * D) := this
          _ = 16 * (FrostmanDyadic.side n * 2 ^ n) + FrostmanDyadic.side n * D := by
              field_simp
          _ = 16 + FrostmanDyadic.side n * D := by rw [hδ]; ring
      nlinarith
    have hpow : (2 * (2 * ((2 * ℓ : ℕ) : ℝ) + 6) * FrostmanDyadic.side n) ^ s ≤ 148 * D ^ (-s) := by
      calc _ ≤ (148 / D) ^ s := Real.rpow_le_rpow (by positivity) hwin hs0
        _ = 148 ^ s * D ^ (-s) := by
            rw [Real.div_rpow (by norm_num) hD0.le, Real.rpow_neg hD0.le, div_eq_mul_inv]
        _ ≤ 148 * D ^ (-s) := by
            gcongr
            calc (148 : ℝ) ^ s ≤ 148 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
              _ = 148 := Real.rpow_one _
    calc (F.card : ℝ)
        ≤ (S.filter (fun T => T0.1 - ℓ ≤ T.1 ∧ T.1 ≤ (T0.1 - ℓ) + ((2 * ℓ : ℕ) : ℤ))).card := by
          exact_mod_cast card_le_card hsub
      _ ≤ 4 * C * (2 * (2 * ((2 * ℓ : ℕ) : ℝ) + 6) * FrostmanDyadic.side n) ^ s * S.card := hw
      _ ≤ 4 * C * (148 * D ^ (-s)) * S.card := by gcongr
      _ ≤ 640 * C * D ^ (-s) * S.card := by
          have : 0 ≤ C * D ^ (-s) * S.card :=
            mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hD0.le _)) (Nat.cast_nonneg _)
          nlinarith

end

end Kolmogorov.PointToSet
