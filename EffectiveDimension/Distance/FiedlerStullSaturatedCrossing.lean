/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullSelectedTealIntervals
import EffectiveDimension.Distance.ProfilePartitionShort

/-!
# The selected teal interval of a marker stage

Fiedler–Stull (2309.11701), Lemma 28, strict saturation.

An integer profile `G` that jumps by more than one bit at precision `M+1`,
keeps its excess over the unit slope above the level `H = G M - M + 1` on the
whole range `[M+1, 2(M+1))`, and falls back to that level before `k`, has a
right endpoint `b` at which the interpolated profile returns to the level `H`
exactly. The left endpoint `a` is the greatest unit crossing strictly before
`b`, it lies strictly between `M` and `M+1`, and the pair `(a,b)` is the
selected teal interval of the partition: there is no yellow suffix on the
upper half, and the tilted crossing lies strictly before `a`.
-/

namespace Kolmogorov.PointToSet

open Set
open EffectiveDimension.Distance.ProfilePartitionInteger

noncomputable section

/-- Affine formula for the excess `f x - x` of the interpolated profile on
the cell `[n, n+1]`. -/
private theorem saturated_cell_gain (G : ℕ → ℕ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
    rinterpolate (fun m => (G m : ℝ)) x - x =
      (1 - (x - n)) * ((G n : ℝ) - n) +
        (x - n) * ((G (n + 1) : ℝ) - ((n : ℝ) + 1)) := by
  have h := rinterpolate_cell_nat (fun m => (G m : ℝ)) n hx
  rw [h]
  ring

/-- Fiedler–Stull (2309.11701), Lemma 28, strict saturation: a profile that
jumps at precision `M+1` and returns to its level before `2.1 (M+1)` has an
actual selected teal interval `[a,b]` with `⌈a⌉ = M+1`, `b ≥ 2(M+1)` and
`G b - G M = b - M + 1`. The dimension parameter `d` may be any value in
`[141/100, 2]`, and the upper dimension parameter is `2`. -/
theorem fs2309_saturated_crossing (G : ℕ → ℕ) (hmono : Monotone G)
    {d : ℝ} (hd1 : 141 / 100 ≤ d) (hd2 : d ≤ 2) (M k : ℕ) (hM : 6 ≤ M)
    (hk0 : 2 * (M + 1) ≤ k) (hk : 10 * k ≤ 21 * (M + 1))
    (h1 : G M + 2 < G (M + 1))
    (h2 : ∀ u : ℕ, M + 1 ≤ u → u < 2 * (M + 1) → G M + (u - (M + 1)) + 2 < G u)
    (h3 : G k + (M + 1) < G M + k + 2)
    (h4 : G 0 + (M + 1) < G M + 2) :
    ∃ (a : ℝ) (b : ℕ), (M : ℝ) < a ∧ a < (M : ℝ) + 1 ∧ 2 * (M + 1) ≤ b ∧
      b ≤ k ∧ G b + (M + 1) = G M + b + 2 ∧
      FS2309SelectedTeal (rinterpolate (fun n => (G n : ℝ))) d 2 a b := by
  classical
  have hex : ∃ u : ℕ, M + 1 ≤ u ∧ G u + (M + 1) ≤ G M + u + 2 :=
    ⟨k, by omega, h3.le⟩
  obtain ⟨b, hb, hbmin, hbk⟩ : ∃ b : ℕ, (M + 1 ≤ b ∧ G b + (M + 1) ≤ G M + b + 2) ∧
      (∀ u : ℕ, M + 1 ≤ u → u < b → G M + u + 2 < G u + (M + 1)) ∧ b ≤ k := by
    refine ⟨Nat.find hex, Nat.find_spec hex, fun u hu hub => ?_,
      Nat.find_min' hex ⟨by omega, h3.le⟩⟩
    have := Nat.find_min hex hub
    omega
  have hb2 : 2 * (M + 1) ≤ b := by
    by_contra hn
    have := h2 b hb.1 (by omega)
    omega
  have hbeq : G b + (M + 1) = G M + b + 2 := by
    have h5 := hbmin (b - 1) (by omega) (by omega)
    have h6 := hmono (show b - 1 ≤ b by omega)
    omega
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℝ, f = rinterpolate (fun n => (G n : ℝ)) := ⟨_, rfl⟩
  rw [← hfdef]
  have hf : Continuous f := by rw [hfdef]; exact continuous_rinterpolate _
  have hfnat : ∀ n : ℕ, f n = G n := fun n => by
    rw [hfdef]; exact rinterpolate_natCast (fun n => (G n : ℝ)) n
  have hcellN : ∀ (n : ℕ) (s : ℝ), (n : ℝ) ≤ s → s ≤ (n : ℝ) + 1 →
      f s - s = (1 - (s - n)) * ((G n : ℝ) - n) +
        (s - n) * ((G (n + 1) : ℝ) - ((n : ℝ) + 1)) := by
    intro n s h0 h1'
    rw [hfdef]
    exact saturated_cell_gain G n ⟨h0, h1'⟩
  have hbR : (2 : ℝ) * ((M : ℝ) + 1) ≤ b := by exact_mod_cast hb2
  have hbkR : (b : ℝ) ≤ k := by exact_mod_cast hbk
  have hkR : 10 * (k : ℝ) ≤ 21 * ((M : ℝ) + 1) := by exact_mod_cast hk
  have hMR : (6 : ℝ) ≤ M := by exact_mod_cast hM
  have hb0 : (0 : ℝ) ≤ b := by linarith
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = (G M : ℝ) - M + 1 := ⟨_, rfl⟩
  have hgb : f b - b = H := by
    have h' : (G b : ℝ) + ((M : ℝ) + 1) = G M + b + 2 := by exact_mod_cast hbeq
    rw [hfnat, hH]; linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = (G (M + 1) : ℝ) - G M := ⟨_, rfl⟩
  have hδ : 2 < δ := by
    have : (G M : ℝ) + 2 < G (M + 1) := by exact_mod_cast h1
    rw [hδdef]; linarith
  have hne : δ - 1 ≠ 0 := by intro h; linarith
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = M + 1 / (δ - 1) := ⟨_, rfl⟩
  have hθpos : 0 < 1 / (δ - 1) := one_div_pos.mpr (by linarith)
  have hθlt : 1 / (δ - 1) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have haM : (M : ℝ) < a := by rw [hadef]; linarith
  have haM1 : a < (M : ℝ) + 1 := by rw [hadef]; linarith
  have hmul : (a - M) * (δ - 1) = 1 := by
    have : a - M = 1 / (δ - 1) := by rw [hadef]; ring
    rw [this]; field_simp
  have hcell : ∀ s : ℝ, (M : ℝ) ≤ s → s ≤ (M : ℝ) + 1 →
      f s - s = ((G M : ℝ) - M) + (s - M) * (δ - 1) := by
    intro s h0 h1'
    rw [hcellN M s h0 h1', hδdef]; ring
  have hga : f a - a = H := by
    rw [hcell a haM.le haM1.le, hH]; linarith [hmul]
  have hgap1 : ∀ s : ℝ, a < s → s ≤ (M : ℝ) + 1 → H < f s - s := by
    intro s h0 h1'
    rw [hcell s (haM.le.trans h0.le) h1', hH]
    linarith [hmul, mul_pos (sub_pos.mpr h0) (show 0 < δ - 1 by linarith)]
  have hgap2 : ∀ s : ℝ, (M : ℝ) + 1 ≤ s → s < b → H < f s - s := by
    intro s h0 hsb
    have hs0 : 0 ≤ s := by linarith
    obtain ⟨u, hu⟩ : ∃ u : ℕ, u = ⌊s⌋₊ := ⟨_, rfl⟩
    have hu1 : (u : ℝ) ≤ s := by rw [hu]; exact Nat.floor_le hs0
    have hu2 : s < (u : ℝ) + 1 := by rw [hu]; exact Nat.lt_floor_add_one s
    have hMu : M + 1 ≤ u := by
      have : ((M + 1 : ℕ) : ℝ) ≤ s := by push_cast; exact h0
      rw [hu]; exact Nat.le_floor this
    have hub : u < b := by
      have : (u : ℝ) < b := lt_of_le_of_lt hu1 hsb
      exact_mod_cast this
    have gu : H < (G u : ℝ) - u := by
      have := hbmin u hMu hub
      have h' : (G M : ℝ) + u + 2 < G u + ((M : ℝ) + 1) := by exact_mod_cast this
      rw [hH]; linarith
    have gu1 : H ≤ (G (u + 1) : ℝ) - ((u : ℝ) + 1) := by
      rcases Nat.lt_or_ge (u + 1) b with hlt | hge
      · have := hbmin (u + 1) (by omega) hlt
        have h' : (G M : ℝ) + ((u : ℝ) + 1) + 2 < G (u + 1) + ((M : ℝ) + 1) := by
          exact_mod_cast this
        rw [hH]; linarith
      · have he : u + 1 = b := by omega
        have h' : (G b : ℝ) + ((M : ℝ) + 1) = G M + b + 2 := by exact_mod_cast hbeq
        have hbu : (b : ℝ) = (u : ℝ) + 1 := by exact_mod_cast he.symm
        rw [he, hH]
        rw [hbu] at h'
        linarith
    rw [hcellN u s hu1 hu2.le]
    have hP1 := mul_pos (show 0 < 1 - (s - u) by linarith) (sub_pos.mpr gu)
    have hP2 := mul_nonneg (show 0 ≤ s - u by linarith) (sub_nonneg.mpr gu1)
    linarith
  have hgap : ∀ s : ℝ, a < s → s < b → H < f s - s := by
    intro s h0 hsb
    rcases le_or_gt s ((M : ℝ) + 1) with h | h
    · exact hgap1 s h0 h
    · exact hgap2 s h.le hsb
  have ha0 : 0 ≤ a := by linarith
  have hab : a < b := by linarith
  have hnoy : ∀ u : ℝ, (b : ℝ) / 2 ≤ u → u < b → ¬ Yellow f u b := by
    intro u hu hub hy
    have h := hy (show (b : ℝ) ∈ Icc u b from ⟨hub.le, le_rfl⟩)
    have hua : a < u := by linarith
    have := hgap u hua hub
    linarith
  have hunit : IsGreatest {u : ℝ | 0 ≤ u ∧ u < b ∧ f b = f u + (b - u)} a := by
    refine ⟨⟨ha0, hab, by linarith⟩, ?_⟩
    rintro u ⟨hu0, hub, he⟩
    by_contra! hn
    have := hgap u hn hub
    linarith
  have ha4 : 2 * (b : ℝ) < 5 * a := by linarith
  have hkey : ∀ u : ℝ, 2 * (b : ℝ) < 5 * u → 0 < (d - 2) * b + (3 - d) * u := by
    intro u hu
    have hP := mul_pos (show 0 < 3 - d by linarith) (show 0 < 5 * u - 2 * b by linarith)
    have hQ := mul_nonneg (show 0 ≤ 3 * d - 4 by linarith) hb0
    linarith
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : ℝ → ℝ,
      ψ = fun u => f u + (d * b - (d + 1 - 2) * u) / 2 - f b := ⟨_, rfl⟩
  have hψc : Continuous ψ := by rw [hψdef]; fun_prop
  have hψ : ∀ u : ℝ, ψ u = f u + (d * b - (d + 1 - 2) * u) / 2 - f b :=
    fun u => by rw [hψdef]
  have hψ0 : ψ 0 < 0 := by
    have e0 : f 0 = G 0 := by simpa using hfnat 0
    have h' : (G b : ℝ) + ((M : ℝ) + 1) = G M + b + 2 := by exact_mod_cast hbeq
    have h4' : (G 0 : ℝ) + ((M : ℝ) + 1) < G M + 2 := by exact_mod_cast h4
    have hdb : d * (b : ℝ) ≤ 2 * b := mul_le_mul_of_nonneg_right hd2 hb0
    rw [hψ, e0, hfnat]
    linarith
  have hψa : 0 < ψ a := by
    have hfa : f b = f a + (b - a) := by linarith
    have := hkey a ha4
    rw [hψ]
    linarith
  have hψpos : ∀ u : ℝ, a < u → u < b → 0 < ψ u := by
    intro u h0 hub
    have hg := hgap u h0 hub
    have := hkey u (by linarith)
    rw [hψ]
    linarith
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ha0 hψc.continuousOn
    (show (0 : ℝ) ∈ Icc (ψ 0) (ψ a) from ⟨hψ0.le, hψa.le⟩)
  have hK : IsCompact (Icc (0 : ℝ) a ∩ {u : ℝ | ψ u = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hψc continuous_const)
  obtain ⟨t, ht, hmax⟩ := hK.exists_isMaxOn ⟨s, hs, hs0⟩
    (continuous_id : Continuous (fun x : ℝ => x)).continuousOn
  have hta : t ≤ a := ht.1.2
  have htilt : IsGreatest {u : ℝ | 0 ≤ u ∧ u < b ∧
      f b = f u + (d * b - (d + 1 - 2) * u) / 2} t := by
    have hψt : ψ t = 0 := ht.2
    refine ⟨⟨ht.1.1, by linarith, ?_⟩, ?_⟩
    · rw [hψ] at hψt
      linarith
    · rintro u ⟨hu0, hub, he⟩
      by_contra! hn
      rcases le_or_gt u a with hua | hua
      · have hmem : u ∈ Icc (0 : ℝ) a ∩ {u : ℝ | ψ u = 0} := by
          refine ⟨⟨hu0, hua⟩, ?_⟩
          show ψ u = 0
          rw [hψ]
          linarith
        have h : u ≤ t := hmax hmem
        linarith
      · have := hψpos u hua hub
        rw [hψ] at this
        linarith
  exact ⟨a, b, haM, haM1, hb2, hbk, hbeq, ha0, hab, hnoy, t, a, htilt, hunit,
    (max_eq_right hta).symm⟩

/-- The hypotheses of `fs2309_saturated_crossing` on the profile `G` at the marker
level `M + 1` and ceiling `k`, bundled. -/
def SaturatedProfileStage (G : ℕ → ℕ) (M k : ℕ) : Prop :=
  6 ≤ M ∧ 2 * (M + 1) ≤ k ∧ 10 * k ≤ 21 * (M + 1) ∧ G M + 2 < G (M + 1) ∧
  (∀ u : ℕ, M + 1 ≤ u → u < 2 * (M + 1) → G M + (u - (M + 1)) + 2 < G u) ∧
  G k + (M + 1) < G M + k + 2 ∧ G 0 + (M + 1) < G M + 2

/-- Fiedler–Stull (2309.11701), Lemma 28, strict saturation, with the hypotheses
bundled as `SaturatedProfileStage`. -/
theorem fs2309_saturated_crossing_of_stage (G : ℕ → ℕ) (hmono : Monotone G)
    {d : ℝ} (hd1 : 141 / 100 ≤ d) (hd2 : d ≤ 2) {M k : ℕ}
    (hs : SaturatedProfileStage G M k) :
    ∃ (a : ℝ) (b : ℕ), (M : ℝ) < a ∧ a < (M : ℝ) + 1 ∧ 2 * (M + 1) ≤ b ∧
      b ≤ k ∧ G b + (M + 1) = G M + b + 2 ∧
      FS2309SelectedTeal (rinterpolate (fun n => (G n : ℝ))) d 2 a b := by
  obtain ⟨hM, hk0, hk, h1, h2, h3, h4⟩ := hs
  exact fs2309_saturated_crossing G hmono hd1 hd2 M k hM hk0 hk h1 h2 h3 h4

end

end Kolmogorov.PointToSet
