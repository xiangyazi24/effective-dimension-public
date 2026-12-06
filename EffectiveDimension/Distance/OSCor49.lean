/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSThm47

/-!
# Orponen–Shmerkin 2301.10199, Corollary 4.9 and Remark 4.11

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, Corollary 4.9, Remark 4.11 and the proof of
Corollary 4.9 (text l. 1154–1189).

`os_cor_49` is Corollary 4.9 in the form of Remark 4.11, for `s ≤ t ≤ 2 - s` (the range of
Ren–Wang Theorem 6.1, where `min((s + t)/2, 1) = (s + t)/2`), in cell form at level `n`
(`δ = 2^{-n}`): `P` is a set of level-`n` cells of `[0,1)²` that is `(δ, t, δ^{-ε})`-regular in the
window form `OSRegW` and has at least `δ^{-t} δ^{ε}` cells, and `E ⊆ [0, 2^n)` is a
`(δ, s, δ^{-ε})`-set of slopes `kδ`. Then at least half of `E` consists of slopes `kδ` such that
every `P' ⊆ P` with `|P'| ≥ δ^ε |P|` meets at least `δ^{-u}` unit bins `⌊π_{kδ}(p)⌋`.

As in the paper, the special cases are removed by lowering `s` to `s̄ < s` (`E` is also a
`(δ, s̄, δ^{-ε})`-set), and Theorem 4.7 is applied to the uniform weight `δ^t` on `P` with
`σ > (t - s̄)/2` and `t - σ > u`. Remark 4.11: the slopes where Theorem 4.7 fails would form a
`(δ, s̄, 2δ^{-ε})`-set if they were more than half of `E`, and Theorem 4.7 applies to them.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- In the counting step of Orponen–Shmerkin, Corollary 4.9, the cells
of a low-multiplicity subset `G` of the unit square occupy at most `M` cells
per unit projection bin; hence `|G| ≤ M * |osBins l G|`. -/
theorem os_card_le_bins_mul {n : ℕ} {l M : ℝ} {P G : Finset (ℤ × ℤ)}
    (hG : ∀ p ∈ G, p ∈ P ∧ osAnc 0 n p = (0, 0) ∧ (osMult 1 n n n l P p : ℝ) < M)
    (hP : ∀ p ∈ P, osAnc 0 n p = (0, 0)) :
    (G.card : ℝ) ≤ M * (osBins l G).card := by
  classical
  -- each bin holds fewer than `M` cells of `G`
  have hbin : ∀ b ∈ G.image (fun p => ⌊osPi l p⌋),
      ((G.filter fun p => ⌊osPi l p⌋ = b).card : ℝ) ≤ M := by
    intro b hb
    obtain ⟨p, hpG, rfl⟩ := mem_image.1 hb
    obtain ⟨_, hp0, hpM⟩ := hG p hpG
    refine le_trans ?_ hpM.le
    rw [osMult_self_eq]
    refine Nat.cast_le.2 (card_le_card fun q hq => ?_)
    rw [mem_filter] at hq ⊢
    obtain ⟨hqG, hqb⟩ := hq
    have hqP := (hG q hqG).1
    have h0p := (osAnc_zero_eq_zero_iff n p).1 hp0
    have h0q := (osAnc_zero_eq_zero_iff n q).1 (hP q hqP)
    refine ⟨hqP, ⟨?_, ?_⟩, ?_⟩
    · rw [abs_le]; constructor <;> omega
    · rw [abs_le]; constructor <;> omega
    · rw [osLineNbr_iff]
      have f1 := Int.floor_le (osPi l q)
      have f2 := Int.lt_floor_add_one (osPi l q)
      have f3 := Int.floor_le (osPi l p)
      have f4 := Int.lt_floor_add_one (osPi l p)
      rw [hqb] at f1 f2
      rw [abs_le]; constructor <;> linarith only [f1, f2, f3, f4]
  -- sum over bins
  have hsum := card_eq_sum_card_image (fun p => ⌊osPi l p⌋) G
  have h1 : (G.card : ℝ) = ∑ b ∈ G.image (fun p => ⌊osPi l p⌋),
      ((G.filter fun p => ⌊osPi l p⌋ = b).card : ℝ) := by
    rw [hsum]; push_cast; rfl
  rw [h1, osBins]
  calc _ ≤ ∑ _b ∈ G.image (fun p => ⌊osPi l p⌋), M := sum_le_sum hbin
    _ = M * (G.image fun p => ⌊osPi l p⌋).card := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Projection-bin occupancy is monotone under inclusion, as used in the
counting step of Orponen–Shmerkin, Corollary 4.9. -/
theorem osBins_mono {l : ℝ} {S S' : Finset (ℤ × ℤ)} (h : S ⊆ S') : osBins l S ⊆ osBins l S' :=
  image_subset_image h

/-- The two exponential error allowances and the multiplicity gap absorb
the fixed constants in the proof of Orponen–Shmerkin, Corollary 4.9. -/
private theorem os_cor_scale_slack {n : ℕ} {t u σ g ε ε₀ : ℝ}
    (hε1 : ε ≤ ε₀ / 4) (hε2 : ε ≤ g / 4) (ht0 : 0 ≤ t)
    (hnε₀ : 2 * t + 8 ≤ (n : ℝ) * ε₀)
    (hng : 4 ≤ (n : ℝ) * g) (htσ : t - σ - u = g) :
    ε * n + t ≤ ε₀ * n ∧
    ε * n + 1 ≤ ε₀ * n ∧
    -(ε₀ * n) + ε * n + 1 ≤ -(ε * n) ∧
    u * n + σ * n + 1 ≤ -(ε * n) + (t * n + -(ε * n)) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 := mul_le_mul_of_nonneg_right hε1 hn0
  have h2 := mul_le_mul_of_nonneg_right hε2 hn0
  have h3 := congrArg (fun z : ℝ => z * (n : ℝ)) htσ
  have h4 : 2 * t + 8 ≤ ε₀ * n := by
    rw [mul_comm ε₀]
    exact hnε₀
  have h5 : 4 ≤ g * n := by
    rw [mul_comm g]
    exact hng
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [h1, h4, ht0]
  · linarith only [h1, h4, ht0]
  · linarith only [h1, h4, ht0]
  · linarith only [h2, h3, h5]

/-- The uniform cell weight has the enlarged Frostman constant required
by Theorem 4.7, in the proof of Orponen–Shmerkin, Corollary 4.9. -/
private theorem os_cor_uniform_frost {n : ℕ} {t ε ε₀ : ℝ} {P : Finset (ℤ × ℤ)}
    (hR : OSRegW n t ((2 : ℝ) ^ (ε * n)) P)
    (hscale : ε * n + t ≤ ε₀ * n) :
    OSFrostW n t ((2 : ℝ) ^ (ε₀ * n)) P (fun _ => (2 : ℝ) ^ (-(t * n))) := by
  refine (hR.frost_unif).mono_const ?_
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2) t]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hscale])

/-- Remark 4.11 of Orponen–Shmerkin: more than half bad slopes would
form an admissible slope set for Theorem 4.7 with the enlarged constant.
Thus a single subset containing at least half the slopes has small
high-multiplicity mass in every one of its directions. -/
private theorem os_cor_majority_low_mass {n : ℕ} {s sb σ t ε ε₀ : ℝ}
    {P : Finset (ℤ × ℤ)} {E : Finset ℤ}
    (hproj : OSProjAt 1 sb σ t ε₀ n) (hsbs : sb ≤ s)
    (hF : OSFrostW n t ((2 : ℝ) ^ (ε₀ * n)) P (fun _ => (2 : ℝ) ^ (-(t * n))))
    (hR : OSRegW n t ((2 : ℝ) ^ (ε₀ * n)) P)
    (hE : ∀ k ∈ E, 0 ≤ k ∧ k < 2 ^ n)
    (hEs : IsDeltaSetZ ((2 : ℝ) ^ (-(n : ℝ))) s ((2 : ℝ) ^ (ε * n)) E)
    (hscale : ε * n + 1 ≤ ε₀ * n) :
    ∃ E' ⊆ E, E.card ≤ 2 * E'.card ∧ ∀ k ∈ E',
      osUnitMass n
        (osHigh 1 n n n (k * (2 : ℝ) ^ (-(n : ℝ))) ((2 : ℝ) ^ (σ * n)) P)
        (fun _ => (2 : ℝ) ^ (-(t * n))) ≤ (2 : ℝ) ^ (-(ε₀ * n)) := by
  classical
  set δ : ℝ := (2 : ℝ) ^ (-(n : ℝ)) with hδ
  have hδ0 : 0 < δ := by positivity
  set C : ℝ := (2 : ℝ) ^ (ε * n) with hC
  have hC0 : 0 < C := by positivity
  let w : ℤ × ℤ → ℝ := fun _ => (2 : ℝ) ^ (-(t * n))
  let High : ℤ → Finset (ℤ × ℤ) := fun k =>
    osHigh 1 n n n (k * δ) ((2 : ℝ) ^ (σ * n)) P
  set E' := E.filter fun k => osUnitMass n (High k) w ≤ (2 : ℝ) ^ (-(ε₀ * n)) with hE'
  refine ⟨E', filter_subset _ _, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    set Eb := E.filter fun k => ¬ osUnitMass n (High k) w ≤ (2 : ℝ) ^ (-(ε₀ * n)) with hEb
    have hsplit : E'.card + Eb.card = E.card := card_filter_add_card_filter_not _
    have hEbne : Eb.Nonempty := by
      rw [← card_pos]
      omega
    have hEbcard : E.card ≤ 2 * Eb.card := by omega
    have hEbsub : Eb ⊆ E := filter_subset _ _
    have hEbs : IsDeltaSetZ δ sb ((2 : ℝ) ^ (ε₀ * n)) Eb := by
      have h1 := (hEs.mono_exp hδ0 hC0.le hsbs).subset_dense hδ0 hC0.le hEbsub
        hEbne (D := 2) (by exact_mod_cast hEbcard)
      refine h1.mono_const hδ0 ?_
      rw [hC, show (2 : ℝ) ^ (ε * n) * 2 = (2 : ℝ) ^ (ε * n + 1) by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hscale
    obtain ⟨k, hk, hkm⟩ := hproj P w Eb hF hR (fun k hk => hE k (hEbsub hk)) hEbs
    exact (mem_filter.1 hk).2 hkm
  · intro k hk
    exact (mem_filter.1 hk).2

/-- The mass estimate of Theorem 4.7 bounds the cardinality of the high
multiplicity set by half the minimum permitted subset size in the proof
of Orponen–Shmerkin, Corollary 4.9. -/
private theorem os_cor_high_card {n : ℕ} {l M t ε ε₀ : ℝ} {P : Finset (ℤ × ℤ)}
    (hP : ∀ p ∈ P, osAnc 0 n p = (0, 0))
    (hPc : (2 : ℝ) ^ (t * n) ≤ (2 : ℝ) ^ (ε * n) * P.card)
    (hscale : -(ε₀ * n) + ε * n + 1 ≤ -(ε * n))
    (hkm : osUnitMass n (osHigh 1 n n n l M P)
      (fun _ => (2 : ℝ) ^ (-(t * n))) ≤ (2 : ℝ) ^ (-(ε₀ * n))) :
    ((osHigh 1 n n n l M P).card : ℝ) ≤
      (2 : ℝ) ^ (-(ε * n)) / 2 * P.card := by
  classical
  let H := osHigh 1 n n n l M P
  have hHP : H ⊆ P := filter_subset _ _
  have hmass : osUnitMass n H (fun _ => (2 : ℝ) ^ (-(t * n))) =
      H.card * (2 : ℝ) ^ (-(t * n)) := by
    rw [osUnitMass, filter_true_of_mem fun p hp => hP p (hHP hp), sum_const, nsmul_eq_mul]
  change osUnitMass n H (fun _ => (2 : ℝ) ^ (-(t * n))) ≤ _ at hkm
  rw [hmass] at hkm
  have hinv : (2 : ℝ) ^ (-(t * n)) * (2 : ℝ) ^ (t * n) = 1 := by
    rw [← Real.rpow_add (by norm_num)]
    simp
  have hratio : (2 : ℝ) ^ (-(ε₀ * n)) * (2 : ℝ) ^ (ε * n) ≤
      (2 : ℝ) ^ (-(ε * n)) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc
      _ = (2 : ℝ) ^ (-(ε₀ * n) + ε * n + 1) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ 1, Real.rpow_one,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2) (-(ε₀ * n)) (ε * n)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hscale
  change (H.card : ℝ) ≤ _
  calc
    (H.card : ℝ) = H.card * (2 : ℝ) ^ (-(t * n)) * (2 : ℝ) ^ (t * n) := by
      rw [mul_assoc, hinv, mul_one]
    _ ≤ (2 : ℝ) ^ (-(ε₀ * n)) * (2 : ℝ) ^ (t * n) :=
      mul_le_mul_of_nonneg_right hkm (by positivity)
    _ ≤ (2 : ℝ) ^ (-(ε₀ * n)) * ((2 : ℝ) ^ (ε * n) * P.card) :=
      mul_le_mul_of_nonneg_left hPc (by positivity)
    _ = ((2 : ℝ) ^ (-(ε₀ * n)) * (2 : ℝ) ^ (ε * n)) * P.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)

/-- Removing the high multiplicity cells leaves at least half the
prescribed size, and the remaining cells occupy at most M cells per
bin. This is the counting argument in Orponen–Shmerkin, Corollary 4.9. -/
private theorem os_cor_low_bins {n : ℕ} {l M L : ℝ} {P P' : Finset (ℤ × ℤ)}
    (hM : 0 ≤ M) (hP : ∀ p ∈ P, osAnc 0 n p = (0, 0))
    (hP' : P' ⊆ P) (hsize : L ≤ (P'.card : ℝ))
    (hhigh : ((osHigh 1 n n n l M P).card : ℝ) ≤ L / 2) :
    L / 2 ≤ M * (osBins l P').card := by
  classical
  let H := osHigh 1 n n n l M P
  let G := P' \ H
  have hsplit : (P'.card : ℝ) ≤ G.card + H.card := by
    have h := card_le_card_sdiff_add_card (s := P') (t := H)
    exact_mod_cast h
  have hGc : L / 2 ≤ (G.card : ℝ) := by
    change (H.card : ℝ) ≤ L / 2 at hhigh
    linarith only [hsize, hhigh, hsplit]
  have hGb : (G.card : ℝ) ≤ M * (osBins l G).card := by
    refine os_card_le_bins_mul (fun p hp => ?_) hP
    change p ∈ P' \ H at hp
    rw [mem_sdiff] at hp
    refine ⟨hP' hp.1, hP p (hP' hp.1), ?_⟩
    by_contra h
    push Not at h
    exact hp.2 (mem_filter.2 ⟨hP' hp.1, h⟩)
  have hGsub : G ⊆ P' := sdiff_subset
  have hbins : ((osBins l G).card : ℝ) ≤ (osBins l P').card := by
    exact_mod_cast card_le_card (osBins_mono hGsub)
  exact hGc.trans (hGb.trans (mul_le_mul_of_nonneg_left hbins hM))

/-- The gap between u and t minus σ pays for the two density losses and
the factor of two in the bin count of Orponen–Shmerkin, Corollary 4.9. -/
private theorem os_cor_bin_budget {n : ℕ} {u σ t ε : ℝ} {P : Finset (ℤ × ℤ)}
    (hPc : (2 : ℝ) ^ (t * n) ≤ (2 : ℝ) ^ (ε * n) * P.card)
    (hscale : u * n + σ * n + 1 ≤ -(ε * n) + (t * n + -(ε * n))) :
    (2 : ℝ) ^ (u * n) * (2 : ℝ) ^ (σ * n) * 2 ≤
      (2 : ℝ) ^ (-(ε * n)) * P.card := by
  have hC0 : 0 < (2 : ℝ) ^ (ε * n) := by positivity
  have hPl : (2 : ℝ) ^ (t * n) * (2 : ℝ) ^ (-(ε * n)) ≤ P.card := by
    rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv]
    exact (div_le_iff₀' hC0).2 hPc
  calc
    _ = (2 : ℝ) ^ (u * n + σ * n + 1) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ 1, Real.rpow_one,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2) (u * n) (σ * n)]
    _ ≤ (2 : ℝ) ^ (-(ε * n) + (t * n + -(ε * n))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hscale
    _ = (2 : ℝ) ^ (-(ε * n)) * ((2 : ℝ) ^ (t * n) * (2 : ℝ) ^ (-(ε * n))) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2) (-(ε * n)) (t * n + -(ε * n)),
        Real.rpow_add (by norm_num : (0 : ℝ) < 2) (t * n) (-(ε * n))]
    _ ≤ _ := mul_le_mul_of_nonneg_left hPl (by positivity)

/-- **Orponen–Shmerkin, arXiv:2301.10199, Corollary 4.9 with Remark 4.11.**
In the range `0 < s ≤ t ≤ 2 - s`, for every `u < (s + t)/2` there are
uniform `ε > 0` and a scale threshold such that every admissible pair of
cell and slope sets has a subset of at least half the slopes, each of
which projects every subset of at least `δ^ε |P|` cells onto at least
`δ^{-u}` unit bins, where `δ = 2^{-n}`. -/
theorem os_cor_49 {s t u : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht2 : t ≤ 2 - s)
    (hu : u < (s + t) / 2) :
    ∃ ε > (0 : ℝ), ∃ m₀ : ℕ, ∀ n : ℕ, m₀ ≤ n → ∀ (P : Finset (ℤ × ℤ)) (E : Finset ℤ),
      (∀ p ∈ P, osAnc 0 n p = (0, 0)) → OSRegW n t ((2 : ℝ) ^ (ε * n)) P →
      (2 : ℝ) ^ (t * n) ≤ (2 : ℝ) ^ (ε * n) * P.card →
      (∀ k ∈ E, 0 ≤ k ∧ k < 2 ^ n) →
      IsDeltaSetZ ((2 : ℝ) ^ (-(n : ℝ))) s ((2 : ℝ) ^ (ε * n)) E →
      ∃ E' ⊆ E, E.card ≤ 2 * E'.card ∧ ∀ k ∈ E', ∀ P' ⊆ P,
        (2 : ℝ) ^ (-(ε * n)) * P.card ≤ P'.card →
        (2 : ℝ) ^ (u * n) ≤ (osBins (k * (2 : ℝ) ^ (-(n : ℝ))) P').card := by
  classical
  -- the lowered exponent `s̄` and the multiplicity exponent `σ`
  set a := max (2 * u - t) 0 with ha
  have ha0 : 0 ≤ a := le_max_right _ _
  have has : a < s := max_lt (by linarith only [hu]) hs0
  set sb := (a + s) / 2 with hsb
  have hsb0 : 0 < sb := by rw [hsb]; linarith only [ha0, hs0]
  have hsbs : sb < s := by rw [hsb]; linarith only [has]
  set g := (sb - (2 * u - t)) / 4 with hg
  have hg0 : 0 < g := by
    have hta : 2 * u - t ≤ a := le_max_left _ _
    rw [hg, hsb]; linarith only [hta, has]
  set σ := (t - sb) / 2 + g with hσ
  have hσsb : (t - sb) / 2 < σ := by rw [hσ]; linarith only [hg0]
  have htσ : t - σ - u = g := by rw [hσ, hg]; ring
  obtain ⟨ε₀, hε₀, m₁, hproj⟩ :=
    os_thm_47 (s := sb) (t := t) hsb0 (by linarith only [hsbs, hst]) (by linarith only [hsbs, ht2]) hσsb 1
  set ε := min (ε₀ / 4) (g / 4) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : ε ≤ ε₀ / 4 := min_le_left _ _
  have hε2 : ε ≤ g / 4 := min_le_right _ _
  have ht0 : 0 ≤ t := by linarith only [hs0, hst]
  refine ⟨ε, hε0, max m₁ (max ⌈(2 * t + 8) / ε₀⌉₊ ⌈4 / g⌉₊), fun n hn P E hP hR hPc hE hEs => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨hn1, hn2, hn3⟩ := hn
  have hnε₀ : (2 * t + 8) / ε₀ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn2)
  rw [div_le_iff₀ hε₀] at hnε₀
  have hng : 4 / g ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn3)
  rw [div_le_iff₀ hg0] at hng
  obtain ⟨hscaleF, hscaleE, hscaleH, hscaleU⟩ :=
    os_cor_scale_slack hε1 hε2 ht0 hnε₀ hng htσ
  have hF := os_cor_uniform_frost hR hscaleF
  have hR' : OSRegW n t ((2 : ℝ) ^ (ε₀ * n)) P :=
    hR.mono_const (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [hscaleE]))
  obtain ⟨E', hE'sub, hE'card, hgood⟩ :=
    os_cor_majority_low_mass (hproj n hn1) hsbs.le hF hR' hE hEs hscaleE
  refine ⟨E', hE'sub, hE'card, ?_⟩
  intro k hk P' hP' hP'c
  have hhigh := os_cor_high_card hP hPc hscaleH (hgood k hk)
  have hσpos : 0 < (2 : ℝ) ^ (σ * n) := by positivity
  have hhigh' : ((osHigh 1 n n n (k * (2 : ℝ) ^ (-(n : ℝ)))
      ((2 : ℝ) ^ (σ * n)) P).card : ℝ) ≤
      (2 : ℝ) ^ (-(ε * n)) * P.card / 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (-(ε * n)) / 2 * P.card := hhigh
      _ = _ := by ring
  have hlow := os_cor_low_bins (l := k * (2 : ℝ) ^ (-(n : ℝ)))
    hσpos.le hP hP' hP'c hhigh'
  have hbudget := os_cor_bin_budget hPc hscaleU
  have hbudget' : (2 : ℝ) ^ (u * n) * (2 : ℝ) ^ (σ * n) ≤
      (2 : ℝ) ^ (-(ε * n)) * P.card / 2 :=
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 hbudget
  exact le_of_mul_le_mul_right (hbudget'.trans (by
    simpa only [mul_comm ((2 : ℝ) ^ (σ * n))] using hlow)) hσpos

end

end Kolmogorov.PointToSet
