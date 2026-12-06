/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSProjFrame

/-!
# Orponen–Shmerkin 2301.10199, Proposition 4.17: projections of high multiplicity sets

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, proof of Proposition 4.17, estimate (4.19)
(text l. 1230–1240; the paper leaves the details to the reader).

`osPiB l p = p.1 + l p.2` is `π_λ` in level-`n` units.
* `os_bins_card_mul_le`: if every cell of `G ⊆ [0,1)²` has multiplicity `≥ M` at `[δ, 1]` and width
  `ω`, then the number of unit bins `⌊π_λ p⌋` met by `G` is at most `(2⌈ω⌉ + 1) C 2^{t(n+1)} / M`
  (each width-`ω` fibre neighbourhood holds `≥ M` cells of the window of radius `2^{n+1}`, and a cell
  lies in at most `2⌈ω⌉ + 1` of them).
* `projVol_le_bins`: for `|λ' − λ| ≤ δ`, `|λ'| ≤ 1`, the projection `π_{λ'}` of the cells of `G` has
  length at most `7 δ` times the number of bins.
* `card_corner_ball_le`: regularity at level `n` bounds the cells with corner in a ball of radius
  `r ≥ δ` by `C (4r/δ)^t`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset MeasureTheory Metric

/-- `π_λ` in level-`n` units. -/
def osPiB (l : ℝ) (p : ℤ × ℤ) : ℝ := p.1 + l * p.2

theorem mem_osWin_self {n j : ℕ} {P : Finset (ℤ × ℤ)} {c q : ℤ × ℤ} :
    q ∈ osWin n n P c j ↔ q ∈ P ∧ osInWin c j q := by
  rw [osWin, image_osAnc_self, mem_filter]

/-- **The bins of a high multiplicity set.** -/
theorem os_bins_card_mul_le {n : ℕ} {t C ω l M : ℝ} {P G : Finset (ℤ × ℤ)} (hR : OSRegW n t C P)
    (hG : ∀ p ∈ G, p ∈ P ∧ osAnc 0 n p = (0, 0) ∧ M ≤ osMult ω n n n l P p) :
    ((G.image fun p => ⌊osPiB l p⌋).card : ℝ) * M ≤
      ((2 * ⌈ω⌉₊ + 1 : ℕ) : ℝ) * (C * (2 : ℝ) ^ (t * (n + 1 : ℕ))) := by
  classical
  set S := G.image fun p => ⌊osPiB l p⌋
  have hpick : ∀ i ∈ S, ∃ p ∈ G, ⌊osPiB l p⌋ = i := fun i hi => by
    obtain ⟨p, hp, h⟩ := mem_image.mp hi; exact ⟨p, hp, h⟩
  let pk : ℤ → ℤ × ℤ := fun i => if h : ∃ p ∈ G, ⌊osPiB l p⌋ = i then h.choose else (0, 0)
  have hpk : ∀ i ∈ S, pk i ∈ G ∧ ⌊osPiB l (pk i)⌋ = i := fun i hi => by
    have h := hpick i hi
    simp only [pk, h, ↓reduceDIte]
    exact h.choose_spec
  let Mi : ℤ → Finset (ℤ × ℤ) := fun i => (osWin n n P (pk i) n).filter (osLineNbr ω l (pk i))
  set K := ⌈ω⌉₊
  have hωK : ω ≤ K := Nat.le_ceil ω
  set W := osWin n n P (0, 0) (n + 1)
  have hMi_card : ∀ i ∈ S, M ≤ (Mi i).card := fun i hi => by
    have h := (hG _ (hpk i hi).1).2.2
    simp only [osMult, osAnc_self] at h
    exact h
  have hMiW : ∀ i ∈ S, Mi i ⊆ W := fun i hi q hq => by
    obtain ⟨hp, hp0, -⟩ := hG _ (hpk i hi).1
    rw [osAnc_zero_eq_zero_iff] at hp0
    rw [mem_filter, mem_osWin_self] at hq
    rw [mem_osWin_self]
    obtain ⟨⟨hqP, h1, h2⟩, -⟩ := hq
    refine ⟨hqP, ?_, ?_⟩ <;> simp only [sub_zero, pow_succ] <;> rw [abs_le] at h1 h2 ⊢ <;>
      constructor <;> omega
  have hbin : ∀ q ∈ W, (S.filter fun i => q ∈ Mi i).card ≤ 2 * K + 1 := fun q _ => by
    have hsub : (S.filter fun i => q ∈ Mi i) ⊆ Icc (⌊osPiB l q⌋ - K) (⌊osPiB l q⌋ + K) := by
      intro i hi
      rw [mem_filter] at hi
      obtain ⟨hiS, hq⟩ := hi
      rw [mem_filter] at hq
      have hl : |((q.1 - (pk i).1 : ℤ) : ℝ) + l * ((q.2 - (pk i).2 : ℤ) : ℝ)| ≤ ω := hq.2
      have hfl := (hpk i hiS).2
      have e : ((q.1 - (pk i).1 : ℤ) : ℝ) + l * ((q.2 - (pk i).2 : ℤ) : ℝ) =
          osPiB l q - osPiB l (pk i) := by
        simp only [osPiB]; push_cast; ring
      rw [e, abs_le] at hl
      have f1 := Int.floor_le (osPiB l (pk i))
      have f2 := Int.lt_floor_add_one (osPiB l (pk i))
      rw [hfl] at f1 f2
      have h1 : ((i - K : ℤ) : ℝ) ≤ osPiB l q := by push_cast; linarith
      have h2 := Int.le_floor.mpr h1
      have h3 : ⌊osPiB l q⌋ < i + K + 1 := by
        rw [Int.floor_lt]; push_cast; linarith
      rw [mem_Icc]
      constructor <;> omega
    refine (card_le_card hsub).trans ?_
    rw [Int.card_Icc]; omega
  have hdouble : ∑ i ∈ S, ((Mi i).card : ℝ) ≤ ((2 * K + 1 : ℕ) : ℝ) * W.card := by
    have h1 : ∑ i ∈ S, (Mi i).card = ∑ i ∈ S, ∑ q ∈ W, if q ∈ Mi i then 1 else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_boole, Nat.cast_id]
      congr 1
      ext q; simp only [mem_filter]
      exact ⟨fun h => ⟨hMiW i hi h, h⟩, fun h => h.2⟩
    have h2 : ∑ i ∈ S, ∑ q ∈ W, (if q ∈ Mi i then 1 else 0) =
        ∑ q ∈ W, (S.filter fun i => q ∈ Mi i).card := by
      rw [sum_comm]; refine sum_congr rfl fun q _ => ?_
      rw [sum_boole, Nat.cast_id]
    have h3 : ∑ q ∈ W, (S.filter fun i => q ∈ Mi i).card ≤ W.card * (2 * K + 1) := by
      rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum hbin
    have : ∑ i ∈ S, (Mi i).card ≤ (2 * K + 1) * W.card := by rw [h1, h2]; linarith
    exact_mod_cast this
  have hW := hR n le_rfl (0, 0) (n + 1)
  calc (S.card : ℝ) * M = ∑ _i ∈ S, M := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, ((Mi i).card : ℝ) := sum_le_sum hMi_card
    _ ≤ ((2 * K + 1 : ℕ) : ℝ) * W.card := hdouble
    _ ≤ ((2 * K + 1 : ℕ) : ℝ) * (C * (2 : ℝ) ^ (t * (n + 1 : ℕ))) := by gcongr

/-- **Projections of cells: bins.** -/
theorem projVol_le_bins {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hδn : δ * 2 ^ n ≤ 1) {l l' : ℝ}
    {G : Finset (ℤ × ℤ)} (hG : ∀ p ∈ G, osAnc 0 n p = (0, 0)) (hl : |l' - l| ≤ δ)
    (hl' : |l'| ≤ 1) :
    projVol δ G l' ≤ 7 * δ * (G.image fun p => ⌊osPiB l p⌋).card := by
  classical
  set S := G.image fun p => ⌊osPiB l p⌋
  have hsub : bourgainProj l' '' cellUnion2 δ G ⊆
      ⋃ i ∈ S, Set.Icc ((i : ℝ) * δ - 3 * δ) ((i : ℝ) * δ + 4 * δ) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨p, hp, hzp⟩ := mem_cellUnion2.1 hz
    have hp0 := hG p hp
    rw [osAnc_zero_eq_zero_iff] at hp0
    obtain ⟨-, ⟨h3, h4⟩⟩ := hp0
    obtain ⟨⟨z1a, z1b⟩, ⟨z2a, z2b⟩⟩ := hzp
    simp only [Set.mem_iUnion]
    refine ⟨⌊osPiB l p⌋, mem_image_of_mem _ hp, ?_⟩
    have f1 := Int.floor_le (osPiB l p)
    have f2 := Int.lt_floor_add_one (osPiB l p)
    have g1 : (⌊osPiB l p⌋ : ℝ) * δ ≤ δ * osPiB l p := by nlinarith
    have g2 : δ * osPiB l p ≤ (⌊osPiB l p⌋ : ℝ) * δ + δ := by nlinarith
    have hp2 : (0 : ℝ) ≤ p.2 := by exact_mod_cast h3
    have hp2' : (p.2 : ℝ) * δ ≤ 1 := by
      have : (p.2 : ℝ) ≤ 2 ^ n := by exact_mod_cast h4.le
      nlinarith
    rw [abs_le] at hl hl'
    have e : bourgainProj l' z = δ * osPiB l p + (z.1 - p.1 * δ) + l' * (z.2 - p.2 * δ) +
        (l' - l) * (p.2 * δ) := by simp only [bourgainProj, osPiB]; ring
    have hz2 : 0 ≤ z.2 - p.2 * δ := by linarith
    have hz2' : z.2 - p.2 * δ ≤ δ := by linarith
    have b1 : |l' * (z.2 - p.2 * δ)| ≤ δ := by
      rw [abs_mul, abs_of_nonneg hz2]
      have : |l'| ≤ 1 := abs_le.2 hl'
      nlinarith [abs_nonneg l']
    have b2 : |(l' - l) * (p.2 * δ)| ≤ δ := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hp2 hδ.le)]
      have : |l' - l| ≤ δ := abs_le.2 hl
      nlinarith [abs_nonneg (l' - l)]
    rw [abs_le] at b1 b2
    rw [Set.mem_Icc, e]
    constructor <;> linarith
  have hvol : volume (bourgainProj l' '' cellUnion2 δ G) ≤ ENNReal.ofReal (7 * δ * S.card) := by
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    rw [sum_congr rfl fun i _ => Real.volume_Icc]
    calc ∑ i ∈ S, ENNReal.ofReal ((i : ℝ) * δ + 4 * δ - ((i : ℝ) * δ - 3 * δ))
        = ∑ _i ∈ S, ENNReal.ofReal (7 * δ) := sum_congr rfl fun i _ => by congr 1; ring
      _ = ENNReal.ofReal (7 * δ * S.card) := by
        rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          mul_comm]
      _ ≤ _ := le_rfl
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hvol

/-- A ball of radius `r ≥ δ` around `x` meets the corners of at most `C (4r/δ)^t` cells of `P`. -/
theorem card_corner_ball_le {n : ℕ} {t C : ℝ} (ht : 0 ≤ t) {P F : Finset (ℤ × ℤ)}
    (hR : OSRegW n t C P) (hFP : F ⊆ P) {δ : ℝ} (hδ : 0 < δ) (x : ℝ × ℝ) {r : ℝ} (hr : δ ≤ r) :
    ((F.filter fun a => dist (corner2 δ a) x < r).card : ℝ) ≤ C * (4 * r / δ) ^ t := by
  classical
  set m := ⌊r / δ⌋₊
  have hrδ : 1 ≤ r / δ := (one_le_div hδ).2 hr
  have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hrδ)
  set L := Nat.log 2 m
  set j := L + 2
  have hL1 : 2 ^ L ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hL2 : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hmr : (m : ℝ) ≤ r / δ := Nat.floor_le (by positivity)
  have hrm : r / δ < m + 1 := Nat.lt_floor_add_one _
  have h2L1 : ((2 : ℝ) ^ L) ≤ m := by exact_mod_cast hL1
  have h2L2 : (m : ℝ) + 1 ≤ 2 ^ (L + 1) := by exact_mod_cast hL2
  have hj1 : r / δ + 1 ≤ (2 : ℝ) ^ j := by
    have : (2 : ℝ) ^ j = 2 * 2 ^ (L + 1) := by simp only [j]; ring
    rw [this]; have : (1 : ℝ) ≤ 2 ^ (L + 1) := one_le_pow₀ (by norm_num); linarith
  have hj2 : (2 : ℝ) ^ j ≤ 4 * r / δ := by
    have : (2 : ℝ) ^ j = 4 * 2 ^ L := by simp only [j]; ring
    rw [this, mul_div_assoc]; linarith
  set c : ℤ × ℤ := (⌊x.1 / δ⌋, ⌊x.2 / δ⌋)
  have hsub : (F.filter fun a => dist (corner2 δ a) x < r) ⊆ osWin n n P c j := by
    intro a ha
    rw [mem_filter] at ha
    rw [mem_osWin_self]
    refine ⟨hFP ha.1, ?_⟩
    have hd := ha.2
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hd
    simp only [corner2] at hd
    have key : ∀ (u : ℤ) (v : ℝ), |(u : ℝ) * δ - v| < r → |u - ⌊v / δ⌋| ≤ 2 ^ j := by
      intro u v huv
      have f1 := Int.floor_le (v / δ)
      have f2 := Int.lt_floor_add_one (v / δ)
      rw [abs_lt] at huv
      have eq : (u : ℝ) - v / δ = ((u : ℝ) * δ - v) / δ := by field_simp
      have e1 : (u : ℝ) - v / δ < r / δ := by
        rw [eq]; exact div_lt_div_of_pos_right huv.2 hδ
      have e2 : -(r / δ) < (u : ℝ) - v / δ := by
        rw [eq, ← neg_div]; exact div_lt_div_of_pos_right huv.1 hδ
      have : |((u - ⌊v / δ⌋ : ℤ) : ℝ)| < (2 : ℝ) ^ j := by
        rw [abs_lt]; push_cast; constructor <;> linarith
      have : |u - ⌊v / δ⌋| < 2 ^ j := by exact_mod_cast this
      exact this.le
    exact ⟨key a.1 x.1 hd.1, key a.2 x.2 hd.2⟩
  have hC : 0 ≤ C := by
    have := hR n le_rfl c 0
    simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one] at this
    exact (Nat.cast_nonneg _).trans this
  calc ((F.filter fun a => dist (corner2 δ a) x < r).card : ℝ) ≤ (osWin n n P c j).card := by
        exact_mod_cast card_le_card hsub
    _ ≤ C * (2 : ℝ) ^ (t * j) := hR n le_rfl c j
    _ = C * ((2 : ℝ) ^ j) ^ t := by
        rw [mul_comm t, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ C * (4 * r / δ) ^ t := by gcongr

/-- The smoothed measure of slopes `kδ ∈ [-1, 1)` lives on `[-1, 1]`. -/
theorem smoothMeasure_compl_Icc_one {δ : ℝ} (hδ : 0 < δ) {A : Finset ℤ}
    (hA : ∀ k ∈ A, -1 ≤ (k : ℝ) * δ ∧ ((k : ℝ) + 1) * δ ≤ 1) :
    smoothMeasure δ A (Set.Icc (-1) 1)ᶜ = 0 := by
  rw [smoothMeasure_apply]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun k hk => ?_)
  rw [cellUnif_apply]
  have : (Set.Icc (-1 : ℝ) 1)ᶜ ∩ lineCell δ k = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hy hl
    rw [lineCell_eq_Ico hδ, Set.mem_Ico] at hl
    obtain ⟨h1, h2⟩ := hA k hk
    exact hy (by linarith) (by linarith)
  rw [this, measure_empty, mul_zero]

end

end Kolmogorov.PointToSet
