/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStull2408TealGrowth
import EffectiveDimension.Distance.FiedlerStull2408TealRounded
import EffectiveDimension.Distance.FiedlerStull2408Theorem31Algebra
import EffectiveDimension.Distance.FiedlerStull2408PartitionEndpoints
import EffectiveDimension.Distance.FiedlerStullTheorem32
import EffectiveDimension.Distance.PinnedDistanceConditionalChain
import EffectiveDimension.Distance.PinnedTheorem28DistanceCondition
import EffectiveDimension.Distance.StullPinnedLemmas23and24
import EffectiveDimension.Projections.FiedlerStull2408ProjectionPartition

/-!
# Fiedler–Stull (arXiv:2408.00889v2), Lemma 30

The greatest-crossing selection gives the two real profile baselines.
Their ceiling-rounded versions have logarithmic deficits, while the
projection inequality keeps a positive linear margin. The actual
finite advice is paid before using the reconstruction in the
max-over-conditions complexity of the target.
-/

namespace Kolmogorov.PointToSet

open Set EffectiveDimension.Distance.ProfilePartitionInteger
open scoped ENNReal Computability

noncomputable section

private theorem no_yellow_suffix_strict
    {f : ℝ → ℝ} (hf : Continuous f) {σ b c : ℝ}
    (hNo : ∀ t : ℝ, b / 2 ≤ t → t < b →
      ¬ (∀ s ∈ Icc t b, σ * (s - t) ≤ f s - f t))
    (hc : b / 2 ≤ c) (hcb : c < b) :
    f b - σ * b < f c - σ * c := by
  let g : ℝ → ℝ := fun s => f s - σ * s
  have hg : Continuous g := hf.sub (continuous_id.const_mul σ)
  by_contra h
  have hbad : g c ≤ g b := le_of_not_gt h
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc c b).Nonempty from ⟨c, le_rfl, hcb.le⟩) hg.continuousOn
  rcases lt_or_eq_of_le hm.2 with hmb | rfl
  · apply hNo m (hc.trans hm.1) hmb
    intro s hs
    have h := hmin (show s ∈ Icc c b from ⟨hm.1.trans hs.1, hs.2⟩)
    change f m - σ * m ≤ f s - σ * s at h
    linarith only [h]
  · apply hNo c hc hcb
    intro s hs
    have h := hbad.trans (hmin hs)
    change f c - σ * c ≤ f s - σ * s at h
    linarith only [h]

-- The root set in a closed bounded interval is compact. Select its
-- greatest element, rather than just an arbitrary intermediate-value root.
private theorem greatest_zero_on_Icc (G : ℝ → ℝ) (hG : Continuous G)
    {t : ℝ} (ht : 0 ≤ t) (h0 : G 0 ≤ 0) (htG : 0 ≤ G t) :
    ∃ u ∈ Icc 0 t, G u = 0 ∧
      ∀ w ∈ Icc 0 t, G w = 0 → w ≤ u := by
  let Z : Set ℝ := Icc 0 t ∩ {w : ℝ | G w = 0}
  have hclosed : IsClosed {w : ℝ | G w = 0} :=
    isClosed_eq hG continuous_const
  have hcompact : IsCompact Z := isCompact_Icc.inter_right hclosed
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht hG.continuousOn
    (show 0 ∈ Icc (G 0) (G t) from ⟨h0, htG⟩)
  have hnonempty : Z.Nonempty := ⟨s, hs, hs0⟩
  obtain ⟨u, hu⟩ := hcompact.exists_isGreatest hnonempty
  have humem : u ∈ Icc 0 t ∩ {w : ℝ | G w = 0} := hu.1
  refine ⟨u, humem.1, humem.2, ?_⟩
  intro w hw hw0
  exact hu.2 (show w ∈ Z from ⟨hw, hw0⟩)

/-- Fiedler–Stull (arXiv:2408.00889v2), Observation 24 and Lemmas
26–27, equations (17)–(18): on the strict lower-dimension domain,
every sufficiently large real right endpoint without a positive
doubling yellow suffix has a selected teal left endpoint. The two
crossings are greatest among all nonterminal nonnegative solutions.
The threshold depends on the base oracle, target and slope, not on
the upper-dimension bound (uniform form of
`fiedlerStull2408_selected_teal_exists`, which uses the predicate
`FS2408SelectedTeal` defined there). -/
theorem fiedlerStull2408_selected_teal_exists_uniform_upper
    (A : Set ℕ) (y : PlanePoint) {σ : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hdim : ENNReal.ofReal σ <
      (staticPointDimensions (euclideanPresentation 2) A y).1) :
    ∃ R : ℕ, ∀ D : ℝ,
      (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D →
      ∀ b : ℝ, (R : ℝ) ≤ b →
      (∀ c : ℝ, b / 2 ≤ c → c < b →
        ¬ (∀ s ∈ Icc c b, σ * (s - c) ≤
          rinterpolate (pinnedDistancePrecisionProfile A y) s -
            rinterpolate (pinnedDistancePrecisionProfile A y) c)) →
      ∃ a : ℝ, FS2408SelectedTeal
        (rinterpolate (pinnedDistancePrecisionProfile A y)) σ D a b := by
  let F := pinnedDistancePrecisionProfile A y
  let f := rinterpolate F
  obtain ⟨q, hσq, hq⟩ := exists_between hdim
  have hqt : q ≠ ⊤ := ne_top_of_lt hq
  let d := q.toReal
  have hdq : ENNReal.ofReal d = q := ENNReal.ofReal_toReal hqt
  have hσd : σ < d := (ENNReal.ofReal_lt_ofReal_iff'.mp (show
    ENNReal.ofReal σ < ENNReal.ofReal d by rw [hdq]; exact hσq)).1
  have hd0 : 0 ≤ d := hσ.le.trans hσd.le
  obtain ⟨N, hN⟩ := pinnedDyadicEventually_of_dimension_gt
    (euclideanPresentation 2) A y (b := d) (hdq.symm ▸ hq)
  have hstrip (n : ℕ) : d * (n : ℝ) - d * N ≤ F n := by
    by_cases hn : N ≤ n
    · have hD := hN n hn
      change d * (n : ℝ) ≤ F n at hD
      linarith only [hD, mul_nonneg hd0 (Nat.cast_nonneg (α := ℝ) N)]
    · have hn' : (n : ℝ) ≤ N := by exact_mod_cast (le_of_lt (lt_of_not_ge hn))
      exact (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hn' hd0)).trans
        (Nat.cast_nonneg (α := ℝ) _)
  obtain ⟨R, hR⟩ := exists_nat_gt (max (1 : ℝ) ((f 0 + d * N) / (d - σ)))
  refine ⟨R, ?_⟩
  intro D hDim b hb hNo
  let κ := fs2408Kappa σ D
  have hκ : 0 < κ :=
    (fs2408_kappa_bounds hσ hσ1 (fs2408_sigma_lt_D hdim hDim)).1
  have hb1 : (1 : ℝ) < b := (le_max_left _ _).trans_lt (hR.trans_le hb)
  have hb0 : 0 < b := by linarith only [hb1]
  have hhalf0 : 0 ≤ b / 2 := by linarith only [hb0]
  have hhalf : b / 2 < b := by linarith only [hb0]
  have hf : Continuous f := continuous_rinterpolate F
  have hL : d * b - d * N ≤ f b := by
    simpa only [sub_eq_add_neg] using
      rinterpolate_affine_le (F := F) (m := d) (c := -(d * N))
        (fun n => by simpa only [sub_eq_add_neg] using hstrip n) hb0.le
  have hGrowth : f 0 < f b - σ * b := by
    have hThreshold : (f 0 + d * N) / (d - σ) < b :=
      (le_max_right _ _).trans_lt (hR.trans_le hb)
    have hGap := (div_lt_iff₀ (sub_pos.mpr hσd)).mp hThreshold
    nlinarith only [hL, hGap]
  let G : ℝ → ℝ := fun s => f s - f b + σ * (b - s)
  let H : ℝ → ℝ := fun s => G s - κ * (b - 2 * s)
  have hG : Continuous G := by dsimp only [G]; fun_prop
  have hH : Continuous H := by dsimp only [H]; fun_prop
  have hG0 : G 0 ≤ 0 := by
    dsimp only [G]
    linarith only [hGrowth]
  have hH0 : H 0 ≤ 0 := by
    dsimp only [H]
    nlinarith only [hG0, mul_pos hκ hb0]
  -- No root can lie between the midpoint and the right endpoint,
  -- except the ordinary chord's terminal root at b itself.
  have hGtop (s : ℝ) (hs : b / 2 ≤ s) (hsb : s < b) : 0 < G s := by
    have hh := no_yellow_suffix_strict hf hNo hs hsb
    dsimp only [G]
    linarith only [hh]
  have hHtop (s : ℝ) (hs : b / 2 ≤ s) (hsb : s < b) : 0 < H s := by
    have hp : κ * (b - 2 * s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hκ.le (by linarith only [hs])
    change 0 < G s - κ * (b - 2 * s)
    linarith only [hGtop s hs hsb, hp]
  obtain ⟨u, hu, hu0, hUmax⟩ := greatest_zero_on_Icc H hH hhalf0 hH0
    (hHtop (b / 2) le_rfl hhalf).le
  obtain ⟨v, hv, hv0, hVmax⟩ := greatest_zero_on_Icc G hG hhalf0 hG0
    (hGtop (b / 2) le_rfl hhalf).le
  have hUeq : f u = f b - σ * (b - u) + κ * (b - 2 * u) := by
    dsimp only [H, G] at hu0
    linarith only [hu0]
  have hVeq : f v = f b - σ * (b - v) := by
    dsimp only [G] at hv0
    linarith only [hv0]
  have hUlast (w : ℝ) (hw0 : 0 ≤ w) (hwb : w < b)
      (hw : f w = f b - σ * (b - w) + κ * (b - 2 * w)) : w ≤ u := by
    have hz : H w = 0 := by
      dsimp only [H, G]
      linarith only [hw]
    have hwHalf : w ≤ b / 2 := by
      by_contra hn
      exact (hHtop w (le_of_lt (lt_of_not_ge hn)) hwb).ne' hz
    exact hUmax w ⟨hw0, hwHalf⟩ hz
  have hVlast (w : ℝ) (hw0 : 0 ≤ w) (hwb : w < b)
      (hw : f w = f b - σ * (b - w)) : w ≤ v := by
    have hz : G w = 0 := by
      dsimp only [G]
      linarith only [hw]
    have hwHalf : w ≤ b / 2 := by
      by_contra hn
      exact (hGtop w (le_of_lt (lt_of_not_ge hn)) hwb).ne' hz
    exact hVmax w ⟨hw0, hwHalf⟩ hz
  exact ⟨max u v, hu.1.trans (le_max_left _ _),
    (max_le hu.2 hv.2).trans_lt hhalf, hNo,
    u, v, hu.1, hu.2.trans_lt hhalf, hv.1, hv.2.trans_lt hhalf,
    hUeq, hVeq, hUlast, hVlast, rfl⟩

-- A negative value after the last zero would force a later zero
-- before a point of strictly positive value.
private theorem nonneg_after_last_crossing
    (G : ℝ → ℝ) (hG : Continuous G) {v s t b : ℝ}
    (hLast : ∀ w : ℝ, 0 ≤ w → w < b → G w = 0 → w ≤ v)
    (hvs : v ≤ s) (hs : 0 ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (ht : 0 < G t) : 0 ≤ G s := by
  by_contra hn
  have hneg : G s < 0 := lt_of_not_ge hn
  obtain ⟨w, hw, hwzero⟩ := intermediate_value_Icc hst hG.continuousOn
    (show 0 ∈ Icc (G s) (G t) from ⟨hneg.le, ht.le⟩)
  have hsw : s < w := by
    apply lt_of_le_of_ne hw.1
    intro h
    rw [← h] at hwzero
    exact hneg.ne hwzero
  have hwt : w < t := by
    apply lt_of_le_of_ne hw.2
    intro h
    rw [h] at hwzero
    exact ht.ne' hwzero
  exact (not_lt_of_ge (hLast w (hs.trans hw.1) (hwt.trans_le htb) hwzero))
    (hvs.trans_lt hsw)

private theorem selected_teal_baselines
    {f : ℝ → ℝ} (hf : Continuous f) {σ D a b : ℝ}
    (hκ : 0 < fs2408Kappa σ D)
    (hsel : FS2408SelectedTeal f σ D a b) :
    a ≤ b / 2 ∧
      (∀ s ∈ Icc a b, f b - f s ≤ σ * (b - s)) ∧
      (∀ s ∈ Icc a (b / 2),
        f b - σ * (b - s) + fs2408Kappa σ D * (b - 2 * s) ≤ f s) := by
  obtain ⟨ha, hab, hNo, u, v, _, hu, _, hv, hUeq, hVeq,
    hUmax, hVmax, hae⟩ := hsel
  have hb : 0 < b := ha.trans_lt hab
  have hhalf : a ≤ b / 2 := by
    rw [hae]
    exact fiedlerStull2408_lemma26 hf hκ hNo hu hv hUeq hVeq
  have hua : u ≤ a := by rw [hae]; exact le_max_left _ _
  have hva : v ≤ a := by rw [hae]; exact le_max_right _ _
  let G : ℝ → ℝ := fun s => f s - f b + σ * (b - s)
  let H : ℝ → ℝ := fun s =>
    f s - f b + σ * (b - s) - fs2408Kappa σ D * (b - 2 * s)
  have hG : Continuous G := by dsimp only [G]; fun_prop
  have hH : Continuous H := by dsimp only [H]; fun_prop
  have hGLast (w : ℝ) (hw0 : 0 ≤ w) (hwb : w < b) (hw : G w = 0) :
      w ≤ v := by
    apply hVmax w hw0 hwb
    dsimp only [G] at hw
    linarith only [hw]
  have hHLast (w : ℝ) (hw0 : 0 ≤ w) (hwb : w < b) (hw : H w = 0) :
      w ≤ u := by
    apply hUmax w hw0 hwb
    dsimp only [H] at hw
    linarith only [hw]
  have hGtop (s : ℝ) (hs : b / 2 ≤ s) (hsb : s < b) : 0 < G s := by
    have hh := no_yellow_suffix_strict hf hNo hs hsb
    dsimp only [G]
    linarith only [hh]
  have hGb : 0 < G (b / 2) := hGtop _ le_rfl (by linarith only [hb])
  have hHb : 0 < H b := by
    have hh : 0 < fs2408Kappa σ D * b := mul_pos hκ hb
    dsimp only [H]
    nlinarith only [hh]
  refine ⟨hhalf, ?_, ?_⟩
  · intro s hs
    have hnon : 0 ≤ G s := by
      rcases lt_or_eq_of_le hs.2 with hsb | heq
      · by_cases htop : b / 2 ≤ s
        · exact (hGtop s htop hsb).le
        · exact nonneg_after_last_crossing G hG hGLast (hva.trans hs.1)
            (ha.trans hs.1) (le_of_lt (lt_of_not_ge htop))
            (by linarith only [hb]) hGb
      · rw [heq]
        simp [G]
    change 0 ≤ f s - f b + σ * (b - s) at hnon
    linarith only [hnon]
  · intro s hs
    have hnon := nonneg_after_last_crossing H hH hHLast (hua.trans hs.1)
      (ha.trans hs.1) (hs.2.trans (by linarith only [hb])) le_rfl hHb
    change 0 ≤ f s - f b + σ * (b - s) -
      fs2408Kappa σ D * (b - 2 * s) at hnon
    linarith only [hnon]

private theorem selected_teal_endpoint_ratio
    (A : Set ℕ) (y : PlanePoint) {σ D : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσD : σ < D)
    (hdy : ENNReal.ofReal σ ≤
      (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤
      ENNReal.ofReal D)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ R : ℕ, ∀ a b : ℝ, (R : ℝ) ≤ b →
      FS2408SelectedTeal (rinterpolate (pinnedDistancePrecisionProfile A y))
        σ D a b →
      (fs2408C σ D - ξ) * b ≤ a := by
  obtain ⟨γ₀, hγ₀, hAlg⟩ := fs2408_lemma27_algebra hσ hσ1 hσD hξ
  let γ := min γ₀ (σ / 2)
  have hγ : 0 < γ := lt_min hγ₀ (by positivity)
  have hγσ : γ < σ :=
    (min_le_right γ₀ (σ / 2)).trans_lt (by linarith only [hσ])
  obtain ⟨c₀, hc₀, hstrip⟩ :=
    fiedlerStull_profile_strips A y hγ hγσ hσD.le hdy hDy
  obtain ⟨B₀, hB₀⟩ := hAlg c₀ hc₀
  let F := pinnedDistancePrecisionProfile A y
  let f := rinterpolate F
  refine ⟨⌈B₀⌉₊, ?_⟩
  intro a b hR hsel
  obtain ⟨ha, hab, _, u, v, hu0, _, _, _, hCross, _, _, _, hae⟩ := hsel
  have hb0 := ha.trans hab.le
  have hFu : f u ≤ (D + γ) * u + c₀ :=
    rinterpolate_le_affine (F := F) (fun n => (hstrip n).2) hu0
  have hFb : (σ - γ) * b - c₀ ≤ f b := by
    simpa only [sub_eq_add_neg] using
      rinterpolate_affine_le (F := F) (m := σ - γ) (c := -c₀)
        (fun n => by simpa only [sub_eq_add_neg] using (hstrip n).1) hb0
  change f u = f b - σ * (b - u) + fs2408Kappa σ D * (b - 2 * u) at hCross
  have hLower := hB₀ u b (f u) (f b) γ hγ.le (min_le_left _ _)
    ((Nat.le_ceil B₀).trans hR) hu0 hFu hFb hCross.ge
  exact hLower.trans (by rw [hae]; exact le_max_left u v)

-- Ceiling rounding preserves the two required inequalities with a
-- single logarithmic deficit, not necessarily with the original colors.
private theorem rounded_teal_baselines
    (F : ℕ → ℝ) {σ κ P a b : ℝ}
    (hσ : 0 ≤ σ) (hκ : 0 ≤ κ) (hP : 0 ≤ P) (hb : 4 ≤ b)
    (hOrd : ∀ s ∈ Icc a b, rinterpolate F b - rinterpolate F s ≤ σ * (b - s))
    (hEnh : ∀ s ∈ Icc a (b / 2),
      rinterpolate F b - σ * (b - s) + κ * (b - 2 * s) ≤ rinterpolate F s)
    (hRound : F ⌈b⌉₊ - rinterpolate F b ≤ P * finiteFibreAllowance ⌈b⌉₊) :
    let i := ⌈a⌉₊
    let j := ⌈b⌉₊
    let L := (P + κ) * (Real.logb 2 ((j : ℝ) + 2) + 1)
    (∀ s : ℕ, i ≤ s → s ≤ j →
      F j ≤ F s + σ * ((j : ℝ) - s) + L) ∧
    (∀ s : ℕ, i ≤ s → 2 * s ≤ j + 1 →
      F j - σ * ((j : ℝ) - s) + κ * ((j : ℝ) - 2 * s) ≤ F s + L) := by
  intro i j L
  have hai : a ≤ (i : ℝ) := Nat.le_ceil a
  have hbj : b ≤ (j : ℝ) := Nat.le_ceil b
  have hjlt : (j : ℝ) < b + 1 := Nat.ceil_lt_add_one (by linarith only [hb])
  have hLog : 0 ≤ Real.logb 2 ((j : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by
      linarith only [Nat.cast_nonneg (α := ℝ) j])
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hPay : P * finiteFibreAllowance j + κ ≤ L := by
    change P * (Real.logb 2 ((j : ℝ) + 2) + 1) + κ ≤
      (P + κ) * (Real.logb 2 ((j : ℝ) + 2) + 1)
    nlinarith only [mul_nonneg hκ hLog]
  change F j - rinterpolate F b ≤ P * finiteFibreAllowance j at hRound
  constructor
  · intro s his hsj
    by_cases hsb : (s : ℝ) ≤ b
    · have hsa := hai.trans (show (i : ℝ) ≤ s by exact_mod_cast his)
      have hprof := hOrd s ⟨hsa, hsb⟩
      rw [rinterpolate_natCast] at hprof
      have hsig := mul_le_mul_of_nonneg_left hbj hσ
      linarith only [hprof, hRound, hPay, hsig, hκ]
    · have hjs : j ≤ s := Nat.ceil_le.mpr (le_of_lt (lt_of_not_ge hsb))
      have heq : s = j := le_antisymm hsj hjs
      subst s
      simpa only [sub_self, mul_zero, add_zero] using
        (le_add_of_nonneg_right (a := F j) hL)
  · intro s his hs2
    have hs2R : 2 * (s : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hs2
    have hsb : (s : ℝ) ≤ b := by linarith only [hb, hjlt, hs2R]
    have hsa := hai.trans (show (i : ℝ) ≤ s by exact_mod_cast his)
    have hsig := mul_le_mul_of_nonneg_left hbj hσ
    by_cases hsh : (s : ℝ) ≤ b / 2
    · have hprof := hEnh s ⟨hsa, hsh⟩
      rw [rinterpolate_natCast] at hprof
      have hkap := mul_le_mul_of_nonneg_left hjlt.le hκ
      nlinarith only [hprof, hRound, hPay, hsig, hkap]
    · have hprof := hOrd s ⟨hsa, hsb⟩
      rw [rinterpolate_natCast] at hprof
      -- Above the real midpoint, the enhanced term costs at most κ:
      -- j < b + 1 and b < 2s imply j - 2s < 1.
      have hmid : b / 2 < (s : ℝ) := lt_of_not_ge hsh
      have hgap : (j : ℝ) - 2 * (s : ℝ) ≤ 1 := by
        linarith only [hjlt, hmid]
      have hkap : κ * ((j : ℝ) - 2 * (s : ℝ)) ≤ κ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hgap hκ
      nlinarith only [hprof, hRound, hPay, hsig, hkap]

-- The prefix chain uses the spatial condition first. The reconstruction
-- convention uses the scalar condition first and an empty advice slot.
private def distanceReconstructionCondition (p : BitString) : BitString :=
  pairCode (pairCode (decodeSecond p) (decodeFirst p)) []

private theorem distanceReconstructionCondition_computable :
    Computable distanceReconstructionCondition := by
  have hp := pairCode_computable.comp
    (decodeSecond_computable.pair decodeFirst_computable)
  have hn := Computable.const (α := BitString) ([] : BitString)
  exact (pairCode_computable.comp (hp.pair hn)).of_eq (fun _ => rfl)

private theorem distance_reconstruction_conditional (B : Set ℕ) :
    ∃ c : ℕ, ∀ (y : PlanePoint) (d : ℝ) (a b M : ℕ),
      stullThreePrecisionComplexity B y d b b a [] ≤ (M : ENat) →
      conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) B y y b a ≤
        conditionalPrecisionComplexityNat 1 2 (by decide) (by decide)
          B (euclideanOne d) y b a + M + c := by
  obtain ⟨c, hc⟩ := oraclePrefixComplexityNat_trans_condition B
  obtain ⟨e, he⟩ := oracle_condition_map_le B distanceReconstructionCondition
    distanceReconstructionCondition_computable
  refine ⟨c + e, ?_⟩
  intro y d a b M hM
  apply conditionalPrecisionComplexityNat_le_of_approximants
    2 2 (by decide) (by decide) B y y b a
  intro j hj
  obtain ⟨k, hk, hkK⟩ := conditionalPrecisionComplexityNat_output_at_approximation
    1 2 (by decide) (by decide) B (euclideanOne d) y b a j hj
  have hk' : dist ((euclideanPresentation 1).ι k) (stullScalarPoint d) <
      dyadicRadius b := hk
  obtain ⟨i, hi, hiK⟩ := stullThreePrecisionComplexity_output_at_approximations
    B y d b b a M [] hM j k hj hk'
  refine ⟨i, hi, ?_⟩
  let u := natBits (euclideanCanonicalIndex 2 i)
  let v := natBits (euclideanCanonicalIndex 1 k)
  let q := natBits (euclideanCanonicalIndex 2 j)
  change oraclePrefixComplexityNat B u q ≤ _
  change oraclePrefixComplexityNat B v q ≤ _ at hkK
  change oraclePrefixComplexityNat B u (pairCode (pairCode v q) []) ≤ M at hiK
  have hm : oraclePrefixComplexityNat B u (pairCode q v) ≤
      oraclePrefixComplexityNat B u (pairCode (pairCode v q) []) + e := by
    simpa only [distanceReconstructionCondition, decodeFirst_pairCode,
      decodeSecond_pairCode] using he u (pairCode q v)
  have hchain := hc v u q
  omega

-- Pay the actual advice once, then use the direct conditional chain
-- and the existing scalar condition map for the joined oracle.
private theorem paid_teal_reconstruction (A : Set ℕ) (x y : PlanePoint) :
    let B := oracleJoin A (pointOracle x)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i j M : ℕ) (τ : BitString), i < j →
      stullThreePrecisionComplexity B y (dist x y) j j i τ ≤ (M : ENat) →
      ∃ N : ℕ,
        stullThreePrecisionComplexity B y (dist x y) j j i [] ≤ (N : ENat) ∧
        (N : ℝ) ≤ (M : ℝ) + (oracleComplexity B τ : ℝ) + pinned28Log C j ∧
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) B y y j i : ℝ) ≤
          pinned28DistanceSelf A x y j i + (M : ℝ) +
            (oracleComplexity B τ : ℝ) + pinned28Log C j := by
  let B := oracleJoin A (pointOracle x)
  obtain ⟨p, hp⟩ := stullThreePrecisionComplexity_remove_advice B
  obtain ⟨q, hq⟩ := distance_reconstruction_conditional B
  obtain ⟨c, hc, hMap⟩ := pinned28DistanceConditionMap_proved A x y
  let C : ℝ := c + (p : ℝ) + (q : ℝ)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro i j M τ hij hM
  let N := M + oracleComplexity B τ + p
  have hN : stullThreePrecisionComplexity B y (dist x y) j j i [] ≤ (N : ENat) :=
    hp y (dist x y) j j i τ M hM
  have hNval : (N : ℝ) = (M : ℝ) + (oracleComplexity B τ : ℝ) + (p : ℝ) := by
    dsimp only [N]
    push_cast
    rfl
  have hChain :
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) B y y j i : ℝ) ≤
        pinned28DistanceOnPoint A x y j i + (N : ℝ) + (q : ℝ) := by
    unfold pinned28DistanceOnPoint
    exact_mod_cast hq y (dist x y) i j N hN
  have hDist := hMap j i hij
  have hLog : 0 ≤ Real.logb 2 ((j : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by
      linarith only [Nat.cast_nonneg (α := ℝ) j])
  have hPay : (p : ℝ) + (q : ℝ) + pinned28Log c j ≤ pinned28Log C j := by
    dsimp only [pinned28Log, C]
    have hmul := mul_nonneg (show 0 ≤ (p : ℝ) + (q : ℝ) by positivity) hLog
    nlinarith only [hmul]
  have hLogc : 0 ≤ pinned28Log c j :=
    add_nonneg (mul_nonneg hc hLog) hc
  exact ⟨N, hN, by linarith only [hNval, hPay, hLogc, Nat.cast_nonneg (α := ℝ) q],
    by linarith only [hChain, hDist, hNval, hPay]⟩

/-- Fiedler–Stull (arXiv:2408.00889v2), Lemma 30:
on every sufficiently large selected real teal interval the
three-precision reconstruction, after paying its finite advice,
has the prescribed sublinear budget. The distance's mixed
self-information bounds the target's mixed self-information
in the same joined oracle, with the stated linear error. -/
theorem fiedlerStull2408_lemma30_selected
    (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ D : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hσD : σ < D)
    (hc2 : FiedlerStull2408C2 A σ x y)
    (hc3 : PinnedConditionC4 A x y)
    (hc4 : FiedlerStull2408C4 A σ x y)
    (hdx : ENNReal.ofReal σ <
      (staticPointDimensions (euclideanPresentation 2) A x).1)
    (hdy : ENNReal.ofReal σ ≤
      (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤
      ENNReal.ofReal D)
    (hDy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤
      ENNReal.ofReal D) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ a b : ℝ, (R : ℝ) ≤ b →
      FS2408SelectedTeal (rinterpolate (pinnedDistancePrecisionProfile A y))
        σ D a b →
      stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y
        (dist x y) ⌈b⌉₊ ⌈b⌉₊ ⌈a⌉₊ [] ≤ (⌊ε*b⌋₊ : ℕ) ∧
      pinned28DistanceSelf A x y ⌈b⌉₊ ⌈a⌉₊ ≥
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          (oracleJoin A (pointOracle x)) y y ⌈b⌉₊ ⌈a⌉₊ : ℝ) - ε*b := by
  intro ε hε
  let B := oracleJoin A (pointOracle x)
  let F := pinnedDistancePrecisionProfile A y
  let κ := fs2408Kappa σ D
  have hκ : 0 < κ := (fs2408_kappa_bounds hσ hσ1 hσD).1
  obtain ⟨hCmin, hCgap⟩ := fs2408Cmin_lt_C hσ hσ1 hσD
  let ξ := (fs2408C σ D - fs2408Cmin σ D) / 4
  let c := fs2408C σ D - ξ
  have hξ : 0 < ξ := div_pos (sub_pos.mpr hCgap) (by norm_num)
  have hcMargin : fs2408Cmin σ D + ξ ≤ c := by
    dsimp only [c, ξ]
    linarith only [hCgap]
  have hcPos : 0 < c := by linarith only [hcMargin, hCmin, hξ]
  let S := fs2408Slope σ D
  let W := fs2408Weight σ D
  have hS : 0 ≤ S := fs2408_slope_nonneg hσ
  have hW : 0 < W := (fs2408_weight_pos hσ hσ1 hσD).1
  let m := (W + S) * ξ
  have hm : 0 < m := mul_pos (add_pos_of_pos_of_nonneg hW hS) hξ
  let μ := m / 2
  have hμ : 0 < μ := div_pos hm (by norm_num)
  let C₀ : ℕ := ⌈2 / c⌉₊
  have hC₀ : 2 ≤ (C₀ : ℝ) * c :=
    (div_le_iff₀ hcPos).mp (Nat.le_ceil (2 / c))
  obtain ⟨Rsel, hRatio⟩ :=
    selected_teal_endpoint_ratio A y hσ hσ1 hσD hdy hDy hξ
  obtain ⟨P, hP, hRound⟩ := fiedlerStull2408_profile_ceil_error A y
  obtain ⟨Rrec, hRec⟩ :=
    fiedlerStull2408_teal_reconstruction_with_deficit
      A x y hxy hσ hσ1 hc2 hc3 hc4 hdx hDx C₀ μ hμ
      (P + κ) (add_nonneg hP hκ.le) (ε / 8) (by positivity)
  obtain ⟨C, hC, hPay⟩ := paid_teal_reconstruction A x y
  obtain ⟨Rlog, hLog⟩ := pinnedLemma31LogAbsorption_proved C C
    (ε / 8) hC hC (by positivity)
  let Rratio : ℕ := ⌈1 / c⌉₊
  let Rmargin : ℕ := ⌈1 + S / μ⌉₊
  let R : ℕ := Rsel + Rrec + Rlog + Rratio + Rmargin + 4
  refine ⟨R, ?_⟩
  intro a b hR hsel
  have hBound (k : ℕ) (hk : k ≤ R) : (k : ℝ) ≤ b :=
    (Nat.cast_le.mpr hk).trans hR
  have hb4 : 4 ≤ b := by
    exact_mod_cast hBound 4 (by dsimp only [R]; omega)
  have hb0 : 0 ≤ b := by linarith only [hb4]
  have ha0 : 0 ≤ a := hsel.1
  have hcb : c * b ≤ a := hRatio a b
    (hBound Rsel (by dsimp only [R]; omega)) hsel
  have hcb1 : 1 ≤ c * b := by
    have hh : 1 / c ≤ b := (Nat.le_ceil (1 / c)).trans
      (hBound Rratio (by dsimp only [R]; omega))
    simpa only [mul_comm] using (div_le_iff₀ hcPos).mp hh
  have ha1 : 1 ≤ a := hcb1.trans hcb
  obtain ⟨hhalf, hOrd, hEnh⟩ :=
    selected_teal_baselines (continuous_rinterpolate F) hκ hsel
  let i := ⌈a⌉₊
  let j := ⌈b⌉₊
  have hi : 1 ≤ i := by
    simpa only [i, Nat.ceil_one] using Nat.ceil_mono ha1
  have hai : a ≤ (i : ℝ) := Nat.le_ceil a
  have hia : (i : ℝ) < a + 1 := Nat.ceil_lt_add_one ha0
  have hbj : b ≤ (j : ℝ) := Nat.le_ceil b
  have hjb : (j : ℝ) < b + 1 := Nat.ceil_lt_add_one hb0
  have hRj : R ≤ j := by exact_mod_cast hR.trans hbj
  have hij : i < j := by
    exact_mod_cast (show (i : ℝ) < (j : ℝ) by
      linarith only [hia, hhalf, hb4, hbj])
  have h2i : 2 * i ≤ j + 1 := by
    have hh : 2 * (i : ℝ) < (j : ℝ) + 2 := by
      linarith only [hia, hhalf, hbj]
    have hnat : 2 * i < j + 2 := by exact_mod_cast hh
    omega
  have hj2 : (j : ℝ) ≤ 2 * b := by linarith only [hjb, hb4]
  have hratio : j ≤ C₀ * i := by
    have h₁ := mul_le_mul_of_nonneg_right hC₀ hb0
    have h₂ := mul_le_mul_of_nonneg_left (hcb.trans hai)
      (Nat.cast_nonneg (α := ℝ) C₀)
    exact_mod_cast (show (j : ℝ) ≤ (C₀ : ℝ) * (i : ℝ) by
      nlinarith only [h₁, h₂, hj2])
  have hMargin := fs2408_margin hσ hσ1 hσD hcMargin hb0 hcb
  change S * (b - a) + m * b ≤ W * a at hMargin
  have hThreshold : 1 + S / μ ≤ b :=
    (Nat.le_ceil (1 + S / μ)).trans
      (hBound Rmargin (by dsimp only [R]; omega))
  have hμB : μ + S ≤ μ * b := by
    have h := mul_le_mul_of_nonneg_left hThreshold hμ.le
    have heq : μ * (1 + S / μ) = μ + S := by
      field_simp [hμ.ne']
    rwa [heq] at h
  have hμj : μ * (j : ℝ) + S ≤ m * b := by
    have h := mul_le_mul_of_nonneg_left hjb.le hμ.le
    dsimp only [μ] at h hμB ⊢
    nlinarith only [h, hμB]
  have hRoundedMargin : S * ((j : ℝ) - i) + μ * (j : ℝ) ≤ W * (i : ℝ) := by
    have hd : (j : ℝ) - i ≤ b - a + 1 := by linarith only [hjb, hai]
    have hs := mul_le_mul_of_nonneg_left hd hS
    have hw := mul_le_mul_of_nonneg_left hai hW.le
    linarith only [hs, hw, hMargin, hμj]
  have hRoundB : F j - rinterpolate F b ≤ P * finiteFibreAllowance j :=
    (hRound b hb0).2
  obtain ⟨hTeal, hEnhanced⟩ :=
    rounded_teal_baselines F hσ.le hκ.le hP hb4 hOrd hEnh hRoundB
  have hRrec : Rrec ≤ j := by dsimp only [R] at hRj; omega
  obtain ⟨τ, M, hThree, hBudget⟩ :=
    hRec i j hi hij h2i hratio hRrec hRoundedMargin hTeal hEnhanced
  obtain ⟨N, hN, hNcost, hK⟩ := hPay i j M τ hij hThree
  have hRlog : Rlog ≤ j := by dsimp only [R] at hRj; omega
  have hSmall : pinned28Log C j ≤ ε / 8 * (j : ℝ) := hLog j hRlog
  have hεj : ε / 4 * (j : ℝ) ≤ ε * b := by
    have h := mul_le_mul_of_nonneg_left hj2 (show 0 ≤ ε / 4 by positivity)
    nlinarith only [h, mul_nonneg hε.le hb0]
  have hNsmall : (N : ℝ) ≤ ε * b := by
    linarith only [hNcost, hBudget, hSmall, hεj]
  have hFloor : N ≤ ⌊ε*b⌋₊ := Nat.le_floor hNsmall
  constructor
  · exact hN.trans (ENat.natCast_le_natCast.mpr hFloor)
  · change pinned28DistanceSelf A x y j i ≥
      (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
        B y y j i : ℝ) - ε*b
    linarith only [hK, hBudget, hSmall, hεj]

/-- **Fiedler–Stull (arXiv:2408.00889v2), display (19)** and the teal property used in the
proof of Lemma 30. On a selected teal interval `[a, b]` of a continuous profile `f`
(`FS2408SelectedTeal`), `a ≤ b / 2`; the chord bound `f b - f s ≤ σ (b - s)` holds for every
`s ∈ [a, b]`; and the enhanced bound
`f b - σ (b - s) + κ (b - 2 s) ≤ f s` holds for every `s ∈ [a, b / 2]`, with
`κ = (α - σ) σ / α`. At `s = a` the last bound is display (19). -/
theorem fiedlerStull2408_equation19
    {f : ℝ → ℝ} (hf : Continuous f) {σ D a b : ℝ}
    (hκ : 0 < fs2408Kappa σ D)
    (hsel : FS2408SelectedTeal f σ D a b) :
    a ≤ b / 2 ∧
      (∀ s ∈ Icc a b, f b - f s ≤ σ * (b - s)) ∧
      (∀ s ∈ Icc a (b / 2),
        f b - σ * (b - s) + fs2408Kappa σ D * (b - 2 * s) ≤ f s) ∧
      f b - σ * (b - a) + fs2408Kappa σ D * (b - 2 * a) ≤ f a := by
  obtain ⟨hhalf, hchord, henh⟩ := selected_teal_baselines hf hκ hsel
  exact ⟨hhalf, hchord, henh, henh a ⟨le_rfl, hhalf⟩⟩

end

end Kolmogorov.PointToSet
