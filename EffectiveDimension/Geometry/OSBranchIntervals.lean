/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSPiecewiseLinear
import EffectiveDimension.Geometry.OSIntervalBlocks
import EffectiveDimension.Geometry.OSRealBranchDecomp

/-!
# Orponen–Shmerkin, Proposition 8.1: integer intervals from the real Lemma 8.5

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, proof of Proposition 8.1 (text l. 2021–2085).

The branching function `f` of an `m`-step uniform set is interpolated piecewise linearly
(`osInterp`), the real Lemma 8.5 (`os_real_branch_decomp_lengths`) is applied, and the endpoints of
the resulting real intervals are rounded inwards to integers ("perturbing the endpoints a little").
The result is a family of non-overlapping integer intervals, each structured in the sense of
`OSGoodInterval` with tolerance `θ`, of length `≥ τ m`, covering all but `β m` of `[0, m]`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset MeasureTheory

/-- Non-overlapping real intervals in `[0, b]` have total length at most `b`. -/
theorem os_real_family_sum_le {b : ℝ} (hb : 0 ≤ b) (A : Finset (ℝ × ℝ))
    (hA : ∀ u ∈ A, 0 ≤ u.1 ∧ u.1 ≤ u.2 ∧ u.2 ≤ b)
    (hd : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → u.2 ≤ v.1 ∨ v.2 ≤ u.1) :
    ∑ u ∈ A, (u.2 - u.1) ≤ b := by
  have hD : (A : Set (ℝ × ℝ)).PairwiseDisjoint (fun u => Set.Ico u.1 u.2) := by
    intro u hu v hv huv
    have horder := hd u hu v hv huv
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    rcases horder with h | h
    · exact (not_lt_of_ge (h.trans hx'.1)) hx.2
    · exact (not_lt_of_ge (h.trans hx.1)) hx'.2
  have hU : (⋃ u ∈ A, Set.Ico u.1 u.2) ⊆ Set.Icc 0 b := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨u, hu, hx⟩ := hx
    exact ⟨(hA u hu).1.trans hx.1, hx.2.le.trans (hA u hu).2.2⟩
  have hv : volume (⋃ u ∈ A, Set.Ico u.1 u.2) = ENNReal.ofReal (∑ u ∈ A, (u.2 - u.1)) := by
    rw [measure_biUnion_finset hD fun _ _ => measurableSet_Ico]
    simp only [Real.volume_Ico]
    rw [ENNReal.ofReal_sum_of_nonneg (fun u hu => sub_nonneg.mpr (hA u hu).2.1)]
  have h := measure_mono (μ := volume) hU
  rw [hv, Real.volume_Icc, sub_zero] at h
  exact (ENNReal.ofReal_le_ofReal_iff hb).1 h

/-- **Rounding one interval inwards.** A real interval of length `≥ 8/θ + 4` on which `F`
is `εr`-linear (chord slope `≥ s`) or `εr`-superlinear (chord slope `s`), `εr ≤ θ/8`, rounds to
an integer interval on which `f` is structured with tolerance `θ`. -/
theorem os_round_good {f : ℕ → ℝ} {F : ℝ → ℝ} {m : ℕ}
    (hFnat : ∀ k : ℕ, k ≤ m → F k = f k)
    (hF : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ m → 0 ≤ F y - F x ∧ F y - F x ≤ 2 * (y - x))
    {s θ εr : ℝ} (hs : 0 < s) (hs1 : s < 1) (hθ : 0 < θ) (hεr : εr ≤ θ / 8)
    {a b : ℝ} (ha : 0 ≤ a) (hbm : b ≤ m) (hlen : 8 / θ + 4 ≤ b - a)
    (hdata : (OSRealEpsLinear F εr a b ∧ s ≤ (F b - F a) / (b - a)) ∨
      (OSRealEpsSuperlinear F εr a b ∧ (F b - F a) / (b - a) = s)) :
    ⌈a⌉₊ < ⌊b⌋₊ ∧ ⌊b⌋₊ ≤ m ∧ b - a - 2 ≤ (⌊b⌋₊ : ℝ) - ⌈a⌉₊ ∧
      OSGoodInterval f s θ ((F b - F a) / (b - a)) ⌈a⌉₊ ⌊b⌋₊ := by
  have hθ8 : 0 < 8 / θ := by positivity
  have hba : 0 < b - a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hA1 : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
  have hA2 : (⌈a⌉₊ : ℝ) < a + 1 := Nat.ceil_lt_add_one ha
  have hB1 : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le hb0
  have hB2 : b - 1 < (⌊b⌋₊ : ℝ) := Nat.sub_one_lt_floor b
  have hBm : ⌊b⌋₊ ≤ m := by exact_mod_cast hB1.trans hbm
  have hAB : (⌈a⌉₊ : ℝ) < ⌊b⌋₊ := by linarith
  have hABnat : ⌈a⌉₊ < ⌊b⌋₊ := by exact_mod_cast hAB
  have hlenAB : b - a - 2 ≤ (⌊b⌋₊ : ℝ) - ⌈a⌉₊ := by linarith
  refine ⟨hABnat, hBm, hlenAB, ?_⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℕ, A = ⌈a⌉₊ := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ, B = ⌊b⌋₊ := ⟨_, rfl⟩
  rw [← hAdef] at hA1 hA2 hAB hABnat hlenAB ⊢
  rw [← hBdef] at hB1 hB2 hBm hAB hABnat hlenAB ⊢
  have hAm : A ≤ m := by omega
  have hAmR : (A : ℝ) ≤ m := by exact_mod_cast hAm
  have hLpos : 8 / θ + 2 ≤ (B : ℝ) - A := by linarith
  have hθL : 8 + 2 * θ ≤ θ * ((B : ℝ) - A) := by
    have h1 := mul_le_mul_of_nonneg_left hLpos hθ.le
    have e : θ * (8 / θ + 2) = 8 + 2 * θ := by field_simp
    linarith
  have hbL : b - a ≤ 2 * ((B : ℝ) - A) := by linarith
  have hL0 : (0 : ℝ) ≤ (B : ℝ) - A := by linarith
  have hεb : εr * (b - a) ≤ θ / 8 * (2 * ((B : ℝ) - A)) :=
    mul_le_mul hεr hbL hba.le (by positivity)
  have hεb' : εr * (b - a) ≤ θ * ((B : ℝ) - A) / 4 := by linarith
  have hFA := hFnat A hAm
  have hFB := hFnat B hBm
  have hFaA := hF a A ha hA1 hAmR
  have hFBb := hF B b (Nat.cast_nonneg B) hB1 hbm
  have hFab := hF a b ha (by linarith) hbm
  have hσ2 : (F b - F a) / (b - a) ≤ 2 := by
    rw [div_le_iff₀ hba]
    linarith [hFab.2]
  rcases hdata with ⟨hlin, hsσ⟩ | ⟨hsup, hσeq⟩
  · have key : ∀ x : ℕ, A ≤ x → x ≤ B →
        |f x - f A - (F b - F a) / (b - a) * ((x : ℝ) - A)| ≤ θ * ((B : ℝ) - A) := by
      intro x hx1 hx2
      have hxm : x ≤ m := hx2.trans hBm
      have hx1' : (A : ℝ) ≤ x := by exact_mod_cast hx1
      have hx2' : (x : ℝ) ≤ B := by exact_mod_cast hx2
      have h1 := hlin x ⟨hA1.trans hx1', hx2'.trans hB1⟩
      have h2 := hlin A ⟨hA1, (hAB.le).trans hB1⟩
      have e : f x - f A - (F b - F a) / (b - a) * ((x : ℝ) - A) =
          (F x - F a - (F b - F a) / (b - a) * (x - a)) -
            (F A - F a - (F b - F a) / (b - a) * (A - a)) := by
        rw [hFnat x hxm, hFA]
        ring
      rw [e]
      calc _ ≤ |F x - F a - (F b - F a) / (b - a) * (x - a)| +
            |F A - F a - (F b - F a) / (b - a) * (A - a)| := abs_sub _ _
        _ ≤ εr * (b - a) + εr * (b - a) := add_le_add h1 h2
        _ ≤ θ * ((B : ℝ) - A) := by
          have := mul_nonneg hθ.le hL0
          linarith
    refine ⟨hsσ, hσ2, ?_, ?_, fun _ => key⟩
    · intro x hx1 hx2
      have := (abs_le.1 (key x hx1 hx2)).1
      linarith
    · have := (abs_le.1 (key B hABnat.le le_rfl)).2
      linarith
  · have hch : F b - F a = s * (b - a) := by
      have h : (F b - F a) / (b - a) = s := hσeq
      rwa [div_eq_iff hba.ne'] at h
    rw [hσeq]
    refine ⟨le_rfl, by linarith, ?_, ?_, fun h => absurd h (lt_irrefl _)⟩
    · intro x hx1 hx2
      have hxm : x ≤ m := hx2.trans hBm
      have hx1' : (A : ℝ) ≤ x := by exact_mod_cast hx1
      have hx2' : (x : ℝ) ≤ B := by exact_mod_cast hx2
      have h1 : F a + (F b - F a) / (b - a) * (x - a) - εr * (b - a) ≤ F x :=
        hsup x ⟨hA1.trans hx1', hx2'.trans hB1⟩
      rw [hσeq] at h1
      have h2 : s * ((x : ℝ) - A) ≤ s * (x - a) :=
        mul_le_mul_of_nonneg_left (by linarith) hs.le
      rw [hFnat x hxm] at h1
      rw [hFA] at hFaA
      have := mul_nonneg hθ.le hL0
      linarith [hFaA.2]
    · have hmono : F B - F A ≤ F b - F a := by linarith [hFBb.1, hFaA.1]
      have h2 : s * (b - a) ≤ s * ((B : ℝ) - A + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hs.le
      rw [← hFA, ← hFB]
      linarith

/-- **Proposition 8.1, interval form.** For a branching function `f` on `{0, …, m}` with increments
in `[0, 2]`, `f 0 = 0` and `f i ≥ t i - ε m`, there are non-overlapping integer intervals, each of
length `≥ τ m` and structured with tolerance `θ` for a slope in `[s, 2]`, covering all of `[0, m]`
but `β m`. -/
theorem os_branch_intervals {s t : ℝ} (hs : 0 < s) (hs1 : s < 1) (hst : s < t) (ht : t ≤ 2)
    {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ τ : ℝ, 0 < τ ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ f : ℕ → ℝ, f 0 = 0 →
      (∀ i < m, 0 ≤ f (i + 1) - f i ∧ f (i + 1) - f i ≤ 2) → (∀ i ≤ m, t * i - ε * m ≤ f i) →
      ∃ (W : Finset (ℕ × ℕ)) (σf : ℕ × ℕ → ℝ),
        (∀ w ∈ W, w.1 < w.2 ∧ w.2 ≤ m ∧ τ * m ≤ (w.2 : ℝ) - w.1 ∧
          OSGoodInterval f s θ (σf w) w.1 w.2) ∧
        (∀ u ∈ W, ∀ v ∈ W, u ≠ v → u.2 ≤ v.1 ∨ v.2 ≤ u.1) ∧
        (m : ℝ) - ∑ w ∈ W, ((w.2 : ℝ) - w.1) ≤ β * m := by
  classical
  obtain ⟨C, hC, hreal⟩ := os_real_branch_decomp_lengths hs hs1 hst ht
  obtain ⟨εr, hεr⟩ : ∃ εr : ℝ, εr = min (θ / 8) (β / (2 * C)) := ⟨_, rfl⟩
  have hεr0 : 0 < εr := by
    rw [hεr]
    exact lt_min (by positivity) (by positivity)
  have hεr1 : εr ≤ θ / 8 := by
    rw [hεr]
    exact min_le_left _ _
  have hεr2 : C * εr ≤ β / 2 := by
    have h : εr ≤ β / (2 * C) := by
      rw [hεr]
      exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨τr, hτr, hτ⟩ := hreal εr hεr0
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 8 / θ + 4 + 4 / β := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    rw [hKdef]
    positivity
  refine ⟨εr, hεr0, τr / 2, by positivity, ⌈K / τr⌉₊, ?_⟩
  intro m hm f hf0 hinc hlow
  have hmK : K ≤ τr * m := by
    have h1 : K / τr ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
    have h2 := (div_le_iff₀ hτr).1 h1
    linarith
  have hmpos : (0 : ℝ) < m := by
    by_contra h
    have h' : (m : ℝ) ≤ 0 := not_lt.mp h
    nlinarith
  have h8 : 0 < 8 / θ := by positivity
  have h4β : 0 < 4 / β := by positivity
  have hK8 : 8 / θ + 4 ≤ τr * m := by
    rw [hKdef] at hmK
    linarith
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℝ, F = osInterp (fun i => f (i + 1) - f i) m := ⟨_, rfl⟩
  have hFnat : ∀ k : ℕ, k ≤ m → F k = f k := fun k hk => by
    rw [hFdef]
    exact osInterp_nat_eq hf0 hk
  have hF : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ m → 0 ≤ F y - F x ∧ F y - F x ≤ 2 * (y - x) := by
    intro x y hx hxy hy
    rw [hFdef]
    exact osInterp_sub_bounds (d := fun i => f (i + 1) - f i) hinc hx hxy hy
  have hF0 : F 0 = 0 := by
    have := hFnat 0 (Nat.zero_le m)
    simpa [hf0] using this
  have hFlip : ∀ x ∈ Set.Icc (0 : ℝ) m, ∀ y ∈ Set.Icc (0 : ℝ) m, |F x - F y| ≤ 2 * |x - y| := by
    intro x hx y hy
    rcases le_total x y with h | h
    · have h1 := hF x y hx.1 h hy.2
      have h2 : 0 ≤ F y - F x := h1.1
      have h3 : 0 ≤ y - x := sub_nonneg.2 h
      rw [abs_sub_comm, abs_of_nonneg h2, abs_sub_comm, abs_of_nonneg h3]
      linarith [h1.2]
    · have h1 := hF y x hy.1 h hx.2
      have h2 : 0 ≤ F x - F y := h1.1
      have h3 : 0 ≤ x - y := sub_nonneg.2 h
      rw [abs_of_nonneg h2, abs_of_nonneg h3]
      linarith [h1.2]
  have hFlow : ∀ x ∈ Set.Icc (0 : ℝ) m, t * x - εr * m ≤ F x := fun x hx => by
    rw [hFdef]
    exact osInterp_lower hf0 hlow hx.1 hx.2
  obtain ⟨A, hA, hAd, hAsum⟩ := hτ (m : ℝ) (Nat.cast_nonneg m) F hFlip hF0 hFlow
  have hAlen : ∀ u ∈ A, 0 ≤ u.1 ∧ u.2 ≤ m ∧ u.1 < u.2 ∧ τr * m ≤ u.2 - u.1 := fun u hu => by
    obtain ⟨h1, h2, h3, h4, -⟩ := hA u hu
    exact ⟨h1, h2, h3, h4⟩
  have hsumA : ∑ u ∈ A, (u.2 - u.1) ≤ m :=
    os_real_family_sum_le (Nat.cast_nonneg m) A
      (fun u hu => ⟨(hAlen u hu).1, (hAlen u hu).2.2.1.le, (hAlen u hu).2.1⟩) hAd
  have hcard : (A.card : ℝ) * (τr * m) ≤ m := by
    have := card_nsmul_le_sum A (fun u => u.2 - u.1) (τr * m) (fun u hu => (hAlen u hu).2.2.2)
    rw [nsmul_eq_mul] at this
    linarith
  have hcard' : (A.card : ℝ) ≤ β * m / 4 := by
    have h1 : (A.card : ℝ) * τr * m ≤ 1 * m := by linarith
    have h2 : (A.card : ℝ) * τr ≤ 1 := le_of_mul_le_mul_right h1 hmpos
    have h3 : 4 / β ≤ τr * m := by
      rw [hKdef] at hmK
      linarith
    have h4 : 4 ≤ β * (τr * m) := by
      calc (4 : ℝ) = β * (4 / β) := by field_simp
        _ ≤ β * (τr * m) := mul_le_mul_of_nonneg_left h3 hβ.le
    have h5 : (A.card : ℝ) * τr ≤ (β * m / 4) * τr := by linarith
    exact le_of_mul_le_mul_right h5 hτr
  have hpoint : ∀ u ∈ A, ⌈u.1⌉₊ < ⌊u.2⌋₊ ∧ ⌊u.2⌋₊ ≤ m ∧
      u.2 - u.1 - 2 ≤ (⌊u.2⌋₊ : ℝ) - ⌈u.1⌉₊ ∧
      OSGoodInterval f s θ ((F u.2 - F u.1) / (u.2 - u.1)) ⌈u.1⌉₊ ⌊u.2⌋₊ := by
    intro u hu
    obtain ⟨h0, hm', hlt, hl, hdata⟩ := hA u hu
    exact os_round_good hFnat hF hs hs1 hθ hεr1 h0 hm' (hK8.trans hl) hdata
  obtain ⟨rnd, hrnd⟩ : ∃ rnd : ℝ × ℝ → ℕ × ℕ, rnd = fun u => (⌈u.1⌉₊, ⌊u.2⌋₊) := ⟨_, rfl⟩
  have hrnd1 : ∀ u, (rnd u).1 = ⌈u.1⌉₊ := by
    intro u
    simp [hrnd]
  have hrnd2 : ∀ u, (rnd u).2 = ⌊u.2⌋₊ := by
    intro u
    simp [hrnd]
  have hinjA : ∀ u ∈ A, ∀ v ∈ A, rnd u = rnd v → u = v := by
    intro u hu v hv h
    by_contra hne
    have h1 : ⌈u.1⌉₊ = ⌈v.1⌉₊ := by rw [← hrnd1 u, ← hrnd1 v, h]
    have hu' := hpoint u hu
    have hv' := hpoint v hv
    have hu1 := hAlen u hu
    have hv1 := hAlen v hv
    have hlu : (⌈u.1⌉₊ : ℝ) < ⌊u.2⌋₊ := by exact_mod_cast hu'.1
    have hlv : (⌈v.1⌉₊ : ℝ) < ⌊v.2⌋₊ := by exact_mod_cast hv'.1
    have hfu : (⌊u.2⌋₊ : ℝ) ≤ u.2 := Nat.floor_le (by linarith [hu1.2.2.1, hu1.1])
    have hfv : (⌊v.2⌋₊ : ℝ) ≤ v.2 := Nat.floor_le (by linarith [hv1.2.2.1, hv1.1])
    have hcv : v.1 ≤ (⌈v.1⌉₊ : ℝ) := Nat.le_ceil _
    have hcu : u.1 ≤ (⌈u.1⌉₊ : ℝ) := Nat.le_ceil _
    rcases hAd u hu v hv hne with h' | h'
    · have : (⌊u.2⌋₊ : ℝ) ≤ ⌈u.1⌉₊ := by
        rw [h1]
        exact hfu.trans (h'.trans hcv)
      linarith
    · have : (⌊v.2⌋₊ : ℝ) ≤ ⌈v.1⌉₊ := by
        rw [← h1]
        exact hfv.trans (h'.trans hcu)
      linarith
  obtain ⟨W, hW⟩ : ∃ W : Finset (ℕ × ℕ), W = A.image rnd := ⟨_, rfl⟩
  have hWmem : ∀ w ∈ W, ∃ u ∈ A, rnd u = w := by
    intro w hw
    rw [hW] at hw
    exact mem_image.1 hw
  have hex : ∀ w ∈ W, ∃ σ : ℝ, ∃ u ∈ A, rnd u = w ∧ σ = (F u.2 - F u.1) / (u.2 - u.1) := by
    intro w hw
    obtain ⟨u, hu, hu'⟩ := hWmem w hw
    exact ⟨_, u, hu, hu', rfl⟩
  choose! σf hσf using hex
  refine ⟨W, σf, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨u, hu, hu', hσ⟩ := hσf w hw
    obtain ⟨h1, h2, h3, h4⟩ := hpoint u hu
    have hl := (hAlen u hu).2.2.2
    subst hu'
    rw [hσ]
    simp only [hrnd1, hrnd2]
    exact ⟨h1, h2, by linarith, h4⟩
  · intro u' hu' v' hv' huv
    obtain ⟨u, hu, rfl⟩ := hWmem u' hu'
    obtain ⟨v, hv, rfl⟩ := hWmem v' hv'
    have hne : u ≠ v := fun h => huv (by rw [h])
    simp only [hrnd1, hrnd2]
    have hu1 := hAlen u hu
    have hv1 := hAlen v hv
    rcases hAd u hu v hv hne with h | h
    · left
      have : (⌊u.2⌋₊ : ℝ) ≤ ⌈v.1⌉₊ :=
        (Nat.floor_le (by linarith [hu1.2.2.1, hu1.1])).trans (h.trans (Nat.le_ceil _))
      exact_mod_cast this
    · right
      have : (⌊v.2⌋₊ : ℝ) ≤ ⌈u.1⌉₊ :=
        (Nat.floor_le (by linarith [hv1.2.2.1, hv1.1])).trans (h.trans (Nat.le_ceil _))
      exact_mod_cast this
  · have hsumW : ∑ w ∈ W, ((w.2 : ℝ) - w.1) = ∑ u ∈ A, (((rnd u).2 : ℝ) - (rnd u).1) := by
      rw [hW]
      exact sum_image (by intro x hx y hy h; exact hinjA x hx y hy h)
    rw [hsumW]
    have hle : ∑ u ∈ A, ((u.2 - u.1) - 2) ≤ ∑ u ∈ A, (((rnd u).2 : ℝ) - (rnd u).1) := by
      refine sum_le_sum fun u hu => ?_
      rw [hrnd1, hrnd2]
      exact (hpoint u hu).2.2.1
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hle
    have h6 : C * εr * m ≤ β / 2 * m := mul_le_mul_of_nonneg_right hεr2 hmpos.le
    linarith

end

end Kolmogorov.PointToSet
