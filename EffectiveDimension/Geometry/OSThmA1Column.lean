/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSThmA1Incidence

/-!
# Orponen–Shmerkin, Theorem A.1: one column of the product set (§A.4–A.6)

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, Appendix A, (A.23)–(A.24) and §A.6
(text l. 2620–2850).

Fix a `Δ`-square `Q` with `T₀ ∈ T_Δ^π(Q)`. By (H2) the incidences between `P ∩ Q` and the
`δ`-tubes inside `T₀` number `⪆ Δ^{-s-t}`; a Markov argument gives `P_Q ⊂ P ∩ Q` with
`|P_Q| ⪆ |P ∩ Q|` and `|T(p) ∩ T₀| ⪆ Δ^{-s}` for `p ∈ P_Q` (A.24). Since the slope of `T₀` is good
(Lemma A.6, `os_kaufman_tubes`), the projection of the rescaled `P_Q` contains a `(Δ, s)`-set `X`;
for each `x ∈ X` the rescaled tubes `T(p_x) ∩ T₀` of one `p_x` over `x` form a `(Δ, s)`-set `T_z`,
all incident to `z = (x, Q.1)` in the sense of Proposition A.7 (`os_A1_incidence`).
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

private theorem column_projection_constant (m : ℕ) {Λ L : ℝ}
  (hΛ : 2 ^ 20 * (2 * (m : ℝ) + 5) ≤ Λ) (hΛ1 : 1 ≤ Λ)
  (hL : L = 128 * Λ ^ 14) :
2 * (52800 * Λ ^ 4 * (448 * (2 * Λ ^ 3)) * ((m : ℝ) + 2) ^ 2 * L ^ 2 * ((m : ℝ) + 5))
    ≤ Λ ^ 38 := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm5 : 2 ^ 20 * ((m : ℝ) + 5) ≤ Λ := by nlinarith
  have hm5' : 0 ≤ (m : ℝ) + 5 := by linarith
  have hcube : (2 ^ 20) ^ 3 * ((m : ℝ) + 5) ^ 3 ≤ Λ ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hm5 3
  have hm2 : ((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 5) ≤ ((m : ℝ) + 5) ^ 3 := by
    have : ((m : ℝ) + 2) ^ 2 ≤ ((m : ℝ) + 5) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc ((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 5) ≤ ((m : ℝ) + 5) ^ 2 * ((m : ℝ) + 5) := by gcongr
      _ = ((m : ℝ) + 5) ^ 3 := by ring
  have hΛ35 : 0 ≤ Λ ^ 35 := pow_nonneg (by linarith only [hΛ1]) _
  calc 2 * (52800 * Λ ^ 4 * (448 * (2 * Λ ^ 3)) * ((m : ℝ) + 2) ^ 2 * L ^ 2 * ((m : ℝ) + 5))
      = 1550214758400 * Λ ^ 35 * (((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 5)) := by rw [hL]; ring
    _ ≤ 1550214758400 * Λ ^ 35 * ((m : ℝ) + 5) ^ 3 := by gcongr
    _ ≤ (2 ^ 20) ^ 3 * Λ ^ 35 * ((m : ℝ) + 5) ^ 3 := by gcongr; norm_num
    _ = Λ ^ 35 * ((2 ^ 20) ^ 3 * ((m : ℝ) + 5) ^ 3) := by ring
    _ ≤ Λ ^ 35 * Λ ^ 3 := by gcongr
    _ = Λ ^ 38 := by ring

private theorem column_markov_subset {m n : ℕ} (hmn : m ≤ n)
    {s Λ M Mb : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hΛ1 : 1 ≤ Λ)
    (hM : 0 < M) (hMb0 : 0 < Mb)
    (hΔMb : FrostmanDyadic.side m ^ s * Mb ≤ Λ ^ 11)
    {U0 : ℤ × ℤ} {PQ : Finset (ℤ × ℤ)} {Tf : ℤ × ℤ → Finset (ℤ × ℤ)}
    (hPQne : PQ.Nonempty)
    (hPQ : ∀ p ∈ PQ, OSUnitCell n p ∧ ((Tf p).card : ℝ) ≤ M)
    (hT : ∀ p ∈ PQ, ∀ T ∈ Tf p, OSSlopeOK n T ∧ osMeets n p T)
    (hTnc : ∀ p ∈ PQ, IsDyadicNonconcentrated n s Λ (Tf p))
    (hH2 : M * PQ.card ≤ Λ ^ 2 * Mb * ∑ p ∈ PQ, (osFib m n (Tf p) U0 : ℝ)) :
    ∃ A' ⊆ PQ, A'.Nonempty ∧ (PQ.card : ℝ) ≤ (128 * Λ ^ 14) * A'.card ∧
      ∀ p ∈ A', M ≤ 2 * Λ ^ 2 * Mb * (osFib m n (Tf p) U0 : ℝ) := by
  classical
  let Δ := FrostmanDyadic.side m
  have hΔ0 : 0 < Δ := FrostmanDyadic.side_pos m
  have hΔs : 0 < Δ ^ s := Real.rpow_pos_of_pos hΔ0 s
  have hΛ0 : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
  set w : ℤ × ℤ → ℝ := fun p => (osFib m n (Tf p) U0 : ℝ) with hw
  set W : ℝ := 64 * Λ * Δ ^ s * M with hW
  set H : ℝ := M * PQ.card / (Λ ^ 2 * Mb) with hH
  have hPQpos : (0 : ℝ) < PQ.card := by exact_mod_cast hPQne.card_pos
  have hH0 : 0 < H := by positivity
  have hwW : ∀ p ∈ PQ, w p ≤ W := by
    intro p hp
    obtain ⟨hpc, hpM⟩ := hPQ p hp
    have := osFib_le_nc hmn hpc (hT p hp) hs0.le hs1.le hΛ1 (hTnc p hp) U0
    calc w p ≤ 64 * Λ * Δ ^ s * (Tf p).card := this
      _ ≤ 64 * Λ * Δ ^ s * M := by gcongr
  have hHsum : H ≤ ∑ p ∈ PQ, w p := by
    rw [hH, div_le_iff₀ (by positivity)]
    calc M * PQ.card ≤ Λ ^ 2 * Mb * ∑ p ∈ PQ, w p := hH2
      _ = (∑ p ∈ PQ, w p) * (Λ ^ 2 * Mb) := by ring
  obtain ⟨A', hA'sub, hA'card, hA'w⟩ := exists_markov_subset PQ w W H hwW hHsum hH0
  have hW0 : 0 < W := by positivity
  have hA'pos : (0 : ℝ) < A'.card := by
    by_contra h; push Not at h
    have : (A'.card : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [this, mul_zero] at hA'card; linarith
  have hA'ne : A'.Nonempty := by rw [← card_pos]; exact_mod_cast hA'pos
  -- `|P_Q| ≤ L |A'|` with `L = 128 Λ¹⁴`
  set L : ℝ := 128 * Λ ^ 14 with hL
  have hPQL : (PQ.card : ℝ) ≤ L * A'.card := by
    have h1 : M * PQ.card ≤ (Λ ^ 2 * Mb) * (2 * W * A'.card) := by
      rw [hH, div_le_iff₀ (by positivity)] at hA'card; linarith
    have h2 : M * PQ.card ≤ M * (128 * Λ ^ 3 * (Δ ^ s * Mb) * A'.card) := by
      calc M * PQ.card ≤ (Λ ^ 2 * Mb) * (2 * W * A'.card) := h1
        _ = M * (128 * Λ ^ 3 * (Δ ^ s * Mb) * A'.card) := by rw [hW]; ring
    have h3 := le_of_mul_le_mul_left h2 hM
    calc (PQ.card : ℝ) ≤ 128 * Λ ^ 3 * (Δ ^ s * Mb) * A'.card := h3
      _ ≤ 128 * Λ ^ 3 * Λ ^ 11 * A'.card := by gcongr
      _ = L * A'.card := by rw [hL]; ring
  -- each `p ∈ A'` has `|T(p) ∩ T₀| ≥ M / (2 Λ² M̄)`
  have hwlow : ∀ p ∈ A', M ≤ 2 * Λ ^ 2 * Mb * w p := by
    intro p hp
    have h := hA'w p hp
    rw [hH, div_le_iff₀ (by positivity)] at h
    have h' : M * PQ.card ≤ (2 * Λ ^ 2 * Mb * w p) * PQ.card := by linarith
    exact le_of_mul_le_mul_right h' hPQpos
  exact ⟨A', hA'sub, hA'ne, hPQL, hwlow⟩

private theorem column_tube_constant {Λ d M Mb a b : ℝ}
    (hΛ2 : 2 ≤ Λ) (hd : 0 < d) (hb : 0 < b)
    (ha : a ≤ M) (hM : M ≤ 2 * Λ ^ 2 * Mb * b)
    (hMb : d * Mb ≤ Λ ^ 11) :
    Λ * d * a ≤ Λ ^ 15 * b := by
  have hΛ0 : 0 ≤ Λ := by linarith only [hΛ2]
  calc Λ * d * a ≤ Λ * d * M := by gcongr
    _ ≤ Λ * d * (2 * Λ ^ 2 * Mb * b) := by gcongr
    _ = 2 * Λ ^ 3 * (d * Mb) * b := by ring
    _ ≤ 2 * Λ ^ 3 * Λ ^ 11 * b := by gcongr
    _ ≤ Λ ^ 15 * b := by
        have : 2 * Λ ^ 3 * Λ ^ 11 ≤ Λ ^ 15 := by
          have : 2 ≤ Λ := hΛ2
          calc 2 * Λ ^ 3 * Λ ^ 11 ≤ Λ * Λ ^ 3 * Λ ^ 11 := by gcongr
            _ = Λ ^ 15 := by ring
        gcongr

/-- **One column `X_y × {y}` of the product set (§A.6).** -/
theorem os_A1_column {m : ℕ} (hm : 3 ≤ m) {s Λ M Mb : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hΛ : 2 ^ 20 * (((2 * m : ℕ) : ℝ) + 5) ≤ Λ) (hM : 0 < M) (hMb0 : 0 < Mb)
    (hMb : Mb ≤ Λ ^ 11 * FrostmanDyadic.side m ^ (-s))
    {Q U0 : ℤ × ℤ} {PQ 𝒯 : Finset (ℤ × ℤ)} {Tf : ℤ × ℤ → Finset (ℤ × ℤ)} (hPQne : PQ.Nonempty)
    (hPQ : ∀ p ∈ PQ, OSUnitCell (2 * m) p ∧ osAnc m (2 * m) p = Q ∧ ((Tf p).card : ℝ) ≤ M ∧
      Tf p ⊆ 𝒯)
    (hT : ∀ p ∈ PQ, ∀ T ∈ Tf p, OSSlopeOK (2 * m) T ∧ osMeets (2 * m) p T)
    (hTnc : ∀ p ∈ PQ, IsDyadicNonconcentrated (2 * m) s Λ (Tf p))
    (hH2 : M * PQ.card ≤ Λ ^ 2 * Mb * ∑ p ∈ PQ, (osFib m (2 * m) (Tf p) U0 : ℝ))
    (hK : ∀ P' ⊆ PQ.image (osResc m (2 * m) Q), P'.Nonempty → ∀ L : ℝ,
      ((PQ.image (osResc m (2 * m) Q)).card : ℝ) ≤ L * P'.card → ∃ V ⊆ P'.image (osProj m U0.1),
        IsDyadicNonconcentrated m s
          (52800 * Λ ^ 4 * (448 * (2 * Λ ^ 3)) * ((m : ℝ) + 2) ^ 2 * L ^ 2 * ((m : ℝ) + 5))
          (V.image fun u => (u, (0 : ℤ)))) :
    ∃ (X : Finset ℤ) (Tz : ℤ → Finset (ℤ × ℤ)),
      IsDyadicNonconcentrated m s (Λ ^ 38) (X.image fun x => (x, (0 : ℤ))) ∧
      ∀ x ∈ X, (0 ≤ x ∧ x < 4 * 2 ^ m) ∧ IsDyadicNonconcentrated m s (Λ ^ 15) (Tz x) ∧
        Tz x ⊆ (𝒯.filter fun T => osAnc m (2 * m) T = U0).image (osResc m (2 * m) U0) ∧
        ∀ T ∈ Tz x, |T.1| ≤ 2 ^ m ∧ |T.2| ≤ 6 * 2 ^ m ∧
          |T.1 * Q.1 + T.2 * 2 ^ m - x * 2 ^ m| ≤ 10 * 2 ^ m := by
  classical
  set n := 2 * m with hn
  have hmn : m ≤ n := by omega
  have hnm : n - m = m := by omega
  set Δ := FrostmanDyadic.side m with hΔ
  have hΔ0 : 0 < Δ := FrostmanDyadic.side_pos m
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn' : ((n : ℕ) : ℝ) = 2 * m := by rw [hn]; push_cast; ring
  rw [hn'] at hΛ
  have hΛ1 : 1 ≤ Λ := by nlinarith
  have hΛ0 : 0 < Λ := by linarith
  have hΔs : 0 < Δ ^ s := Real.rpow_pos_of_pos hΔ0 s
  have hΔMb : Δ ^ s * Mb ≤ Λ ^ 11 := by
    have := mul_le_mul_of_nonneg_left hMb hΔs.le
    calc Δ ^ s * Mb ≤ Δ ^ s * (Λ ^ 11 * Δ ^ (-s)) := this
      _ = Λ ^ 11 * (Δ ^ s * Δ ^ (-s)) := by ring
      _ = Λ ^ 11 := by rw [rpow_neg_mul_self hΔ0 s, mul_one]
  obtain ⟨A', hA'sub, hA'ne, hPQL, hwlow⟩ :=
    column_markov_subset hmn hs0 hs1 hΛ1 hM hMb0 hΔMb hPQne
      (fun p hp => ⟨(hPQ p hp).1, (hPQ p hp).2.2.1⟩) hT hTnc hH2
  set L : ℝ := 128 * Λ ^ 14 with hL
  ---------------------------------------------------------------- Lemma A.6 on `S_Q(A')`
  have hresc_card : ∀ S : Finset (ℤ × ℤ), (S.image (osResc m n Q)).card = S.card := fun S =>
    card_image_of_injective _ (osResc_injective m n Q)
  obtain ⟨V, hVsub, hVnc⟩ := hK (A'.image (osResc m n Q)) (image_subset_image hA'sub)
    (hA'ne.image _) L (by rw [hresc_card, hresc_card]; exact hPQL)
  set c := osA1Shift m Q U0 with hc
  set X := V.image (· + c) with hX
  have hXnc := nonconc_translate hVnc c
  -- the constant
  have hKc := column_projection_constant m hΛ hΛ1 hL
  refine ⟨X, fun x => ?Tz, hXnc.mono_const hKc, ?_⟩
  case Tz =>
    exact if h : ∃ p ∈ A', osProj m U0.1 (osResc m n Q p) + c = x then
      ((Tf h.choose).filter fun T => osAnc m n T = U0).image (osResc m n U0) else ∅
  intro x hx
  -- the point `p_x`
  have hex : ∃ p ∈ A', osProj m U0.1 (osResc m n Q p) + c = x := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp (hVsub hv)
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact ⟨p, hp, rfl⟩
  simp only [hex, ↓reduceDIte]
  set px := hex.choose with hpx
  obtain ⟨hpxA, hpxx⟩ := hex.choose_spec
  rw [← hpx] at hpxA hpxx
  have hpxPQ := hA'sub hpxA
  obtain ⟨hpxc, hpxQ, hpxM, hpx𝒯⟩ := hPQ px hpxPQ
  set F := (Tf px).filter fun T => osAnc m n T = U0 with hF
  have hFcard : (F.card : ℝ) = (osFib m n (Tf px) U0 : ℝ) := rfl
  have hFlow : M ≤ 2 * Λ ^ 2 * Mb * F.card := by rw [hFcard]; exact hwlow px hpxA
  have hFpos : (0 : ℝ) < F.card := by
    by_contra h; push Not at h
    have : (F.card : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [this, mul_zero] at hFlow; linarith
  have hFne : F.Nonempty := by rw [← card_pos]; exact_mod_cast hFpos
  -- incidences
  have hinc : ∀ T ∈ F, 0 ≤ x ∧ x < 4 * 2 ^ m ∧ 0 ≤ (osResc m n U0 T).1 ∧
      (osResc m n U0 T).1 < 2 ^ m ∧ 0 ≤ (osResc m n U0 T).2 ∧ (osResc m n U0 T).2 < 2 ^ m ∧
      |(osResc m n U0 T).1 * Q.1 + (osResc m n U0 T).2 * 2 ^ m - x * 2 ^ m| ≤ 10 * 2 ^ m := by
    intro T hTF
    obtain ⟨hTf, hTU⟩ := mem_filter.mp hTF
    have h := os_A1_incidence hm hpxc (hT px hpxPQ T hTf).1 (hT px hpxPQ T hTf).2 hpxQ hTU
    rw [hc] at hpxx
    rw [← hpxx]
    exact h
  obtain ⟨T0, hT0F⟩ := hFne
  refine ⟨⟨(hinc T0 hT0F).1, (hinc T0 hT0F).2.1⟩, ?_, ?_, ?_⟩
  · -- `T_z` is a `(Δ, s)`-set
    have h := nonconc_resc hmn (hTnc px hpxPQ) (filter_subset _ (Tf px)) U0 ⟨T0, hT0F⟩
    rw [hnm] at h
    refine h.mono_const ?_
    rw [div_le_iff₀ hFpos]
    exact column_tube_constant (by nlinarith only [hΛ, hm0]) hΔs hFpos hpxM hFlow hΔMb
  · intro T' hT'
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hT'
    obtain ⟨hTf, hTU⟩ := mem_filter.mp hT
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hpx𝒯 hTf, hTU⟩)
  · intro T' hT'
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hT'
    obtain ⟨-, -, h1, h2, h3, h4, h5⟩ := hinc T hT
    have hD : (0 : ℤ) < 2 ^ m := by positivity
    refine ⟨?_, ?_, h5⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith

end

end Kolmogorov.PointToSet
