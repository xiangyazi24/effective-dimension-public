/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStull2408PartitionEndpoints
import EffectiveDimension.Distance.FiedlerStull2408Theorem31Algebra
import EffectiveDimension.Distance.FiedlerStullTheorem32
import EffectiveDimension.Projections.FiedlerStull2408ProjectionPartition

/-!
# Fiedler–Stull (arXiv:2408.00889v2), Lemma 28

The selected real teal interval has the growth rate from Lemma 28,
with mixed self-information measured at the natural ceilings.
The selection predicate records the two greatest crossings of
equations (17) and (18), without assuming an endpoint bound.
The endpoint estimates use the existing Lemmas 26 and 27 algebra.
The logarithmic rounding loss is absorbed by the actual real length.
The selected-interval declarations here are needed in the pinned checkout;
when the shared SelectedTeal module is introduced, it owns them instead.
-/

namespace Kolmogorov.PointToSet

open Set EffectiveDimension.Distance.ProfilePartitionInteger
open scoped ENNReal Computability

noncomputable section

/-- Fiedler–Stull (arXiv:2408.00889v2), equations (17) and (18):
a selected teal piece has no doubling yellow suffix, has greatest
enhanced and ordinary chord crossings below the right endpoint,
and selects the larger of the two crossing points. -/
def FS2408SelectedTeal (f : ℝ → ℝ) (σ D a b : ℝ) : Prop :=
  0 ≤ a ∧ a < b ∧
  (∀ c : ℝ, b/2 ≤ c → c < b →
    ¬ (∀ s ∈ Set.Icc c b, σ*(s-c) ≤ f s-f c)) ∧
  ∃ u v : ℝ, 0 ≤ u ∧ u < b ∧ 0 ≤ v ∧ v < b ∧
    f u = f b - σ*(b-u) + fs2408Kappa σ D*(b-2*u) ∧
    f v = f b - σ*(b-v) ∧
    (∀ w : ℝ, 0 ≤ w → w < b →
      f w = f b - σ*(b-w) + fs2408Kappa σ D*(b-2*w) → w ≤ u) ∧
    (∀ w : ℝ, 0 ≤ w → w < b →
      f w = f b - σ*(b-w) → w ≤ v) ∧
    a = max u v

-- No doubling yellow suffix forces strict positivity of the
-- ordinary chord residual throughout the nonterminal right half.
private theorem selected_teal_suffix_strict {f : ℝ → ℝ} (hf : Continuous f)
    {σ b : ℝ}
    (hNo : ∀ c : ℝ, b / 2 ≤ c → c < b →
      ¬ (∀ s ∈ Set.Icc c b, σ * (s-c) ≤ f s-f c))
    {c : ℝ} (hc : b / 2 ≤ c) (hcb : c < b) :
    f b - σ * b < f c - σ * c := by
  let g : ℝ → ℝ := fun s => f s - σ * s
  have hg : Continuous g := hf.sub (continuous_id.const_mul σ)
  change g b < g c
  by_contra! hbad
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Set.Icc c b).Nonempty from ⟨c, le_rfl, hcb.le⟩) hg.continuousOn
  rcases lt_or_eq_of_le hm.2 with hmb | rfl
  · apply hNo m (hc.trans hm.1) hmb
    intro s hs
    have h := hmin (show s ∈ Set.Icc c b from ⟨hm.1.trans hs.1, hs.2⟩)
    change f m - σ * m ≤ f s - σ * s at h
    linarith only [h]
  · apply hNo c hc hcb
    intro s hs
    have h := hbad.trans (hmin hs)
    change f c - σ * c ≤ f s - σ * s at h
    linarith only [h]

-- A continuous residual with opposite signs at zero and the midpoint
-- and no zeros in the remaining half has a greatest nonterminal zero.
private theorem greatest_half_crossing (G : ℝ → ℝ) (hG : Continuous G)
    {b : ℝ} (hb : 0 < b) (h0 : G 0 < 0)
    (htop : ∀ s : ℝ, b / 2 ≤ s → s < b → 0 < G s) :
    ∃ v : ℝ, 0 ≤ v ∧ v < b ∧ G v = 0 ∧
      ∀ w : ℝ, 0 ≤ w → w < b → G w = 0 → w ≤ v := by
  have hhalf0 : 0 ≤ b / 2 := by linarith only [hb]
  have hhalfb : b / 2 < b := by linarith only [hb]
  have hmid := htop (b / 2) le_rfl hhalfb
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hhalf0 hG.continuousOn
    (show 0 ∈ Set.Icc (G 0) (G (b / 2)) from ⟨h0.le, hmid.le⟩)
  let T : Set ℝ := Set.Icc 0 (b / 2) ∩ G ⁻¹' ({0} : Set ℝ)
  have hclosed : IsClosed (G ⁻¹' ({0} : Set ℝ)) :=
    isClosed_singleton.preimage hG
  have hcompact : IsCompact T := isCompact_Icc.inter_right hclosed
  have hnon : T.Nonempty := by
    refine ⟨z, hz, ?_⟩
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hz0
  obtain ⟨v, hv, hmax⟩ := hcompact.exists_isMaxOn hnon
    (continuous_id.continuousOn : ContinuousOn (fun s : ℝ => s) T)
  have hvI : v ∈ Set.Icc (0 : ℝ) (b / 2) := hv.1
  have hvzero : G v = 0 := by
    have h : v ∈ G ⁻¹' ({0} : Set ℝ) := hv.2
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using h
  refine ⟨v, hvI.1, hvI.2.trans_lt hhalfb, hvzero, ?_⟩
  intro w hw0 hwb hwzero
  have hwhalf : w ≤ b / 2 := by
    by_contra! h
    exact (htop w h.le hwb).ne' hwzero
  have hwT : w ∈ T := by
    refine ⟨⟨hw0, hwhalf⟩, ?_⟩
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hwzero
  exact hmax hwT

/-- Fiedler–Stull (arXiv:2408.00889v2), §4.1, Observation 24
and equations (17)–(18): if the initial ordinary chord residual is
negative and there is no doubling yellow suffix, both greatest
nonterminal crossings exist. Their maximum is a selected teal
endpoint. This constructs the predicate without assuming the
endpoint-ratio or complexity-growth estimates of Lemmas 27–28. -/
theorem fs2408_selected_teal_exists_of_no_yellow
    {f : ℝ → ℝ} (hf : Continuous f) {σ D b : ℝ}
    (hb : 0 < b) (hκ : 0 < fs2408Kappa σ D)
    (hStart : f 0 < f b - σ * b)
    (hNo : ∀ c : ℝ, b / 2 ≤ c → c < b →
      ¬ (∀ s ∈ Set.Icc c b, σ * (s-c) ≤ f s-f c)) :
    ∃ a : ℝ, FS2408SelectedTeal f σ D a b := by
  let G : ℝ → ℝ := fun s => f s - σ * s - (f b - σ * b)
  let H : ℝ → ℝ := fun s => G s - fs2408Kappa σ D * (b - 2 * s)
  have hG : Continuous G := by dsimp only [G]; fun_prop
  have hH : Continuous H := by dsimp only [H]; fun_prop
  have hG0 : G 0 < 0 := by
    dsimp only [G]
    linarith only [hStart]
  have hH0 : H 0 < 0 := by
    dsimp only [H]
    have hpos := mul_pos hκ hb
    linarith only [hG0, hpos]
  have hGtop (s : ℝ) (hs : b / 2 ≤ s) (hsb : s < b) : 0 < G s := by
    have h := selected_teal_suffix_strict hf hNo hs hsb
    dsimp only [G]
    linarith only [h]
  have hHtop (s : ℝ) (hs : b / 2 ≤ s) (hsb : s < b) : 0 < H s := by
    have h := hGtop s hs hsb
    have hn := mul_nonneg hκ.le (show 0 ≤ 2 * s - b by linarith only [hs])
    dsimp only [H]
    linarith only [h, hn]
  obtain ⟨u, hu0, hu, huZero, huMax⟩ := greatest_half_crossing H hH hb hH0 hHtop
  obtain ⟨v, hv0, hv, hvZero, hvMax⟩ := greatest_half_crossing G hG hb hG0 hGtop
  refine ⟨max u v, hu0.trans (le_max_left u v), max_lt_iff.mpr ⟨hu, hv⟩,
    hNo, u, v, hu0, hu, hv0, hv, ?_, ?_, ?_, ?_, rfl⟩
  · dsimp only [H, G] at huZero
    linarith only [huZero]
  · dsimp only [G] at hvZero
    linarith only [hvZero]
  · intro w hw0 hwb hw
    apply huMax w hw0 hwb
    dsimp only [H, G]
    linarith only [hw]
  · intro w hw0 hwb hw
    apply hvMax w hw0 hwb
    dsimp only [G]
    linarith only [hw]

/-- Fiedler–Stull (arXiv:2408.00889v2), §4.1 and Observation 24:
at every sufficiently large real right endpoint with no doubling
yellow suffix, the actual interpolated precision profile has a
selected teal endpoint. The strict lower dimension hypothesis
ensures the initial chord inequality. The threshold is chosen
before the endpoint; no assertion that every endpoint is teal
is made. -/
theorem fiedlerStull2408_selected_teal_exists
    (A : Set ℕ) (y : PlanePoint) {σ D : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hdy : ENNReal.ofReal σ <
      (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤
      ENNReal.ofReal D) :
    ∃ R : ℕ, ∀ b : ℝ, (R : ℝ) ≤ b →
      let f := rinterpolate (pinnedDistancePrecisionProfile A y)
      (∀ c : ℝ, b / 2 ≤ c → c < b →
        ¬ (∀ s ∈ Set.Icc c b, σ * (s-c) ≤ f s-f c)) →
      ∃ a : ℝ, FS2408SelectedTeal f σ D a b := by
  let F := pinnedDistancePrecisionProfile A y
  let f := rinterpolate F
  obtain ⟨q, hσq, hq⟩ := exists_between hdy
  let d := q.toReal
  have hdq : ENNReal.ofReal d = q := ENNReal.ofReal_toReal (ne_top_of_lt hq)
  have hσd : σ < d := (ENNReal.ofReal_lt_ofReal_iff'.mp (show
    ENNReal.ofReal σ < ENNReal.ofReal d by rw [hdq]; exact hσq)).1
  let γ := (d - σ) / 2
  have hγ : 0 < γ := by dsimp only [γ]; linarith only [hσd]
  have hγd : γ < d := by dsimp only [γ]; linarith only [hσ, hσd]
  have hSlope : 0 < d - γ - σ := by dsimp only [γ]; linarith only [hσd]
  have hdim : ENNReal.ofReal d ≤
      (staticPointDimensions (euclideanPresentation 2) A y).1 := hdq.symm ▸ hq.le
  have hDim : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤
      ENNReal.ofReal (max D d) :=
    hDy.trans (ENNReal.ofReal_le_ofReal (le_max_left D d))
  obtain ⟨c₀, _, hStrip⟩ :=
    fiedlerStull_profile_strips A y hγ hγd (le_max_right D d) hdim hDim
  obtain ⟨R, hR⟩ := exists_nat_gt ((f 0 + c₀) / (d - γ - σ))
  refine ⟨R + 1, ?_⟩
  intro b hb
  dsimp only
  intro hNo
  have hbR : (R : ℝ) + 1 ≤ b := by
    simpa only [Nat.cast_add, Nat.cast_one] using hb
  have hb0 : 0 < b := by linarith only [hbR, Nat.cast_nonneg (α := ℝ) R]
  have hbR' : (R : ℝ) < b := by linarith only [hbR]
  have hL : (d - γ) * b - c₀ ≤ f b := by
    simpa only [sub_eq_add_neg] using
      rinterpolate_affine_le (F := F) (m := d - γ) (c := -c₀)
        (fun n => by simpa only [sub_eq_add_neg] using (hStrip n).1) hb0.le
  have hGap := (div_lt_iff₀ hSlope).mp (hR.trans hbR')
  have hStart : f 0 < f b - σ * b := by linarith only [hL, hGap]
  have hκ := (fs2408_kappa_bounds hσ hσ1 (fs2408_sigma_lt_D hdy hDy)).1
  exact fs2408_selected_teal_exists_of_no_yellow
    (continuous_rinterpolate F) hb0 hκ hStart hNo

-- Both crossings lie at or below half the right endpoint by Lemma 26.
-- For the growth lower bound the ordinary chord branch is at least as
-- strong as the enhanced branch; we do not need an ordering of the roots.
private theorem selected_teal_growth_baseline {f : ℝ → ℝ} (hf : Continuous f)
    {σ D a b : ℝ} (hκ : 0 < fs2408Kappa σ D)
    (hsel : FS2408SelectedTeal f σ D a b) :
    a ≤ b / 2 ∧
      σ * (b - a) - fs2408Kappa σ D * (b - 2 * a) ≤ f b - f a := by
  unfold FS2408SelectedTeal at hsel
  obtain ⟨-, -, hNo, u, v, -, hu, -, hv, hCross, hChord, -, -, rfl⟩ := hsel
  have hhalf := fiedlerStull2408_lemma26 hf hκ hNo hu hv hCross hChord
  refine ⟨hhalf, ?_⟩
  rcases le_total u v with huv | hvu
  · rw [max_eq_right huv] at hhalf ⊢
    have hnon := mul_nonneg hκ.le (show 0 ≤ b - 2 * v by linarith only [hhalf])
    linarith only [hChord, hnon]
  · rw [max_eq_left hvu]
    linarith only [hCross]

-- Apply Lemma 27 to the actual enhanced crossing, not to an assumed
-- lower bound on the selected endpoint. The selected maximum dominates it.
private theorem selected_teal_ratio
    (A : Set ℕ) (y : PlanePoint) {σ D : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσD : σ < D)
    (hdy : ENNReal.ofReal σ ≤
      (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤
      ENNReal.ofReal D) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ a b : ℝ, (R : ℝ) ≤ b →
      FS2408SelectedTeal (rinterpolate (pinnedDistancePrecisionProfile A y))
        σ D a b →
      (fs2408C σ D - ε) * b ≤ a := by
  obtain ⟨γ₀, hγ₀, hAlg⟩ := fs2408_lemma27_algebra hσ hσ1 hσD hε
  let γ : ℝ := min γ₀ (σ / 2)
  have hγ : 0 < γ := lt_min hγ₀ (by positivity)
  have hγσ : γ < σ := (min_le_right γ₀ (σ / 2)).trans_lt (by linarith only [hσ])
  obtain ⟨c₀, hc₀, hStrips⟩ :=
    fiedlerStull_profile_strips A y hγ hγσ hσD.le hdy hDy
  obtain ⟨B₀, hB₀⟩ := hAlg c₀ hc₀
  obtain ⟨R, hR⟩ := exists_nat_gt B₀
  let F := pinnedDistancePrecisionProfile A y
  let f := rinterpolate F
  have hReal (s : ℝ) (hs : 0 ≤ s) :
      (σ - γ) * s - c₀ ≤ f s ∧ f s ≤ (D + γ) * s + c₀ := by
    constructor
    · simpa only [sub_eq_add_neg] using
        rinterpolate_affine_le (F := F) (m := σ - γ) (c := -c₀)
          (fun n => by simpa only [sub_eq_add_neg] using (hStrips n).1) hs
    · exact rinterpolate_le_affine (F := F) (m := D + γ) (c := c₀)
        (fun n => (hStrips n).2) hs
  refine ⟨R, ?_⟩
  intro a b hb hsel
  unfold FS2408SelectedTeal at hsel
  obtain ⟨ha, hab, -, u, v, hu0, -, -, -, hCross, -, -, -, haEq⟩ := hsel
  have hb0 : 0 ≤ b := ha.trans hab.le
  change f u = f b - σ * (b-u) + fs2408Kappa σ D * (b-2*u) at hCross
  have hLower := hB₀ u b (f u) (f b) γ hγ.le (min_le_left _ _)
    (hR.le.trans hb) hu0 (hReal u hu0).2 (hReal b hb0).1 hCross.ge
  exact hLower.trans (by rw [haEq]; exact le_max_left u v)

/-- The growth rate of Lemma 28 is approximated from below by the
growth rates at slightly smaller admissible left-endpoint ratios. -/
private theorem teal_growth_slack {σ D ε : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσD : σ < D) (hε : 0 < ε) :
    ∃ ξ : ℝ, 0 < ξ ∧ 0 ≤ fs2408C σ D - ξ ∧
      fs2408C σ D - ξ ≤ 1 / 2 ∧
      fs2408Growth σ D (fs2408C σ D) - ε / 2 ≤
        fs2408Growth σ D (fs2408C σ D - ξ) := by
  obtain ⟨hC0, hC1⟩ := fs2408C_bounds hσ hσ1 hσD
  obtain ⟨-, hκσ, -⟩ := fs2408_kappa_bounds hσ hσ1 hσD
  let ξ : ℝ := min (fs2408C σ D / 2) (ε / 8)
  have hξ0 : 0 < ξ := lt_min (by linarith only [hC0]) (by positivity)
  have hξC : ξ ≤ fs2408C σ D / 2 := min_le_left _ _
  have hξε : ξ ≤ ε / 8 := min_le_right _ _
  let c : ℝ := fs2408C σ D - ξ
  have hc0 : 0 ≤ c := by
    dsimp only [c]
    linarith only [hC0, hξC]
  have hc1 : c ≤ 1 / 2 := by
    dsimp only [c]
    linarith only [hC1, hξ0]
  have hCden : (1 / 2 : ℝ) ≤ 1 - fs2408C σ D := by
    linarith only [hC1]
  have hcden : (1 / 2 : ℝ) ≤ 1 - c := by
    linarith only [hc1]
  have hDen : (1 / 4 : ℝ) ≤ (1 - fs2408C σ D) * (1 - c) := by
    calc
      (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2) := by norm_num
      _ ≤ _ := mul_le_mul hCden hcden (by norm_num) (by linarith only [hCden])
  have hIdC := (fs2408Growth_identities (σ := σ) (D := D)
    (c := fs2408C σ D) (by linarith only [hC1])).1
  have hIdc := (fs2408Growth_identities (σ := σ) (D := D)
    (c := c) (by linarith only [hc1])).1
  have hdiff : fs2408C σ D - c = ξ := by
    dsimp only [c]
    ring
  have hEq :
      (fs2408Growth σ D (fs2408C σ D) - fs2408Growth σ D c) *
        ((1 - fs2408C σ D) * (1 - c)) = fs2408Kappa σ D * ξ := by
    linear_combination (1 - c) * hIdC - (1 - fs2408C σ D) * hIdc +
      fs2408Kappa σ D * hdiff
  have hκξ : fs2408Kappa σ D * ξ ≤ ε / 8 := by
    calc
      fs2408Kappa σ D * ξ ≤ 1 * ξ :=
        mul_le_mul_of_nonneg_right (hκσ.le.trans hσ1) hξ0.le
      _ = ξ := one_mul _
      _ ≤ ε / 8 := hξε
  refine ⟨ξ, hξ0, hc0, hc1, ?_⟩
  change fs2408Growth σ D (fs2408C σ D) - ε / 2 ≤ fs2408Growth σ D c
  by_contra! hBad
  have hpos : 0 ≤ fs2408Growth σ D (fs2408C σ D) - fs2408Growth σ D c := by
    linarith only [hBad, hε]
  have hmul := mul_le_mul_of_nonneg_right hDen hpos
  rw [mul_comm ((1 - fs2408C σ D) * (1 - c))
    (fs2408Growth σ D (fs2408C σ D) - fs2408Growth σ D c), hEq] at hmul
  linarith only [hmul, hκξ, hBad]

/-- Fiedler–Stull (arXiv:2408.00889v2), Lemma 28: on a selected real
teal interval of sufficiently large right endpoint, the finite-conditioned
self-information at the two ceiling precisions, divided by the real
interval length, is at least the printed growth rate minus any prescribed
positive error. The threshold is uniform over the selected endpoints. -/
theorem fiedlerStull2408_lemma28_selected
    (A : Set ℕ) (y : PlanePoint) {σ D : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσD : σ < D)
    (hdy : ENNReal.ofReal σ ≤
      (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤
      ENNReal.ofReal D) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ a b : ℝ, (R : ℝ) ≤ b →
      FS2408SelectedTeal (rinterpolate (pinnedDistancePrecisionProfile A y))
        σ D a b →
      (finiteFibreConditionCost A y y ⌈b⌉₊ ⌈a⌉₊) / (b-a) ≥
        σ^2 * (D + fs2408Alpha σ D - 2*σ) /
          (fs2408Alpha σ D * D - σ^2) - ε := by
  intro ε hε
  obtain ⟨ξ, hξ, hc0, hc1, hg⟩ := teal_growth_slack hσ hσ1 hσD hε
  obtain ⟨hκ, -, -⟩ := fs2408_kappa_bounds hσ hσ1 hσD
  obtain ⟨R₁, hRatio⟩ :=
    selected_teal_ratio A y hσ hσ1 hσD hdy hDy ξ hξ
  obtain ⟨P, hP, hRound⟩ := fiedlerStull2408_profile_ceil_error A y
  obtain ⟨L, hSelf⟩ := precisionComplexity_le_coarse_add_conditional 2 (by decide) A
  let H : ℝ := P + |L|
  obtain ⟨R₂, hLog⟩ :=
    eventually_logarithmic_precision_bound H (ε / 8) (by positivity)
  let R : ℕ := max R₁ (max R₂ 1)
  have hR₁ : R₁ ≤ R := le_max_left _ _
  have hR₂ : R₂ ≤ R := (le_max_left R₂ 1).trans (le_max_right R₁ _)
  have hRpos : 1 ≤ R := (le_max_right R₂ 1).trans (le_max_right R₁ _)
  refine ⟨R, ?_⟩
  intro a b hb hsel
  let F := pinnedDistancePrecisionProfile A y
  let f := rinterpolate F
  let i := ⌈a⌉₊
  let j := ⌈b⌉₊
  have ha0 : 0 ≤ a := hsel.1
  have hab : a < b := hsel.2.1
  have hb0 : 0 ≤ b := ha0.trans hab.le
  have hb₁ : (1 : ℝ) ≤ b :=
    (show (1 : ℝ) ≤ (R : ℝ) by exact_mod_cast hRpos).trans hb
  have hSelBound : (R₁ : ℝ) ≤ b :=
    (show (R₁ : ℝ) ≤ (R : ℝ) by exact_mod_cast hR₁).trans hb
  have hleft := hRatio a b hSelBound hsel
  obtain ⟨hhalf, hBase⟩ :=
    selected_teal_growth_baseline (continuous_rinterpolate F) hκ hsel
  change σ * (b - a) - fs2408Kappa σ D * (b - 2 * a) ≤ f b - f a at hBase
  have hGrowth := fs2408_lemma28_algebra hσ hσ1 hσD hc0 hc1 hleft
  have hProfile : fs2408Growth σ D (fs2408C σ D - ξ) * (b - a) ≤ f b - f a :=
    hGrowth.trans hBase
  -- Only the coarse ceiling's upward error needs to be paid.
  have hij : i ≤ j := Nat.ceil_mono hab.le
  have hbj : b ≤ (j : ℝ) := Nat.le_ceil b
  have hjb : (j : ℝ) < b + 1 := Nat.ceil_lt_add_one hb0
  have hLogBound : R₂ ≤ j := by
    have h : (R₂ : ℝ) ≤ (j : ℝ) :=
      ((show (R₂ : ℝ) ≤ (R : ℝ) by exact_mod_cast hR₂).trans hb).trans hbj
    exact_mod_cast h
  have hRa := (hRound a ha0).2
  have hRb := (hRound b hb0).1
  change F i - f a ≤ P * finiteFibreAllowance i at hRa
  change 0 ≤ F j - f b at hRb
  have hRa' : F i - f a ≤ P * finiteFibreAllowance j :=
    hRa.trans (mul_le_mul_of_nonneg_left
      (add_le_add (stullLocal_log_mono i j hij) (le_rfl (a := (1 : ℝ)))) hP)
  have hChain := hSelf y j i
  change F j ≤ F i + finiteFibreConditionCost A y y j i + L at hChain
  have hAllow : 1 ≤ finiteFibreAllowance j := by
    change 1 ≤ finiteConditionedLog j + 1
    linarith only [finiteConditionedLog_one_le j]
  have hLpay : |L| ≤ |L| * finiteFibreAllowance j := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hAllow (abs_nonneg L)
  have hTotal : P * finiteFibreAllowance j + L ≤ H * finiteFibreAllowance j := by
    dsimp only [H]
    rw [add_mul]
    linarith only [hLpay, le_abs_self L]
  -- Lemma 26 gives a ≤ b/2, so the logarithmic allowance is small
  -- relative to the real interval length, even after taking ceilings.
  have hJlen : (j : ℝ) ≤ 4 * (b - a) := by
    linarith only [hjb, hb₁, hhalf]
  have hLog' := hLog j hLogBound
  change H * finiteConditionedLog j + H ≤ (ε / 8) * (j : ℝ) at hLog'
  have hBudget : H * finiteFibreAllowance j ≤ (ε / 2) * (b - a) := by
    calc
      H * finiteFibreAllowance j = H * finiteConditionedLog j + H := by
        change H * (finiteConditionedLog j + 1) = _
        ring
      _ ≤ (ε / 8) * (j : ℝ) := hLog'
      _ ≤ (ε / 8) * (4 * (b - a)) :=
        mul_le_mul_of_nonneg_left hJlen (by positivity)
      _ = (ε / 2) * (b - a) := by ring
  have hCost : f b - f a - (ε / 2) * (b - a) ≤ finiteFibreConditionCost A y y j i := by
    linarith only [hRa', hRb, hChain, hTotal, hBudget]
  rw [← fs2408Growth_C hσ hσ1 hσD]
  apply (le_div_iff₀ (sub_pos.mpr hab)).2
  calc
    (fs2408Growth σ D (fs2408C σ D) - ε) * (b - a) =
        (fs2408Growth σ D (fs2408C σ D) - ε / 2) * (b - a) -
          (ε / 2) * (b - a) := by ring
    _ ≤ fs2408Growth σ D (fs2408C σ D - ξ) * (b - a) -
          (ε / 2) * (b - a) :=
      sub_le_sub_right (mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hab.le)) _
    _ ≤ f b - f a - (ε / 2) * (b - a) := sub_le_sub_right hProfile _
    _ ≤ finiteFibreConditionCost A y y j i := hCost

/-- **Fiedler–Stull (arXiv:2408.00889v2), Lemma 27**, for the real partition of Section 4.1.
For every `ε > 0` there is a threshold `R`, depending only on the oracle and the target,
such that every selected teal interval `[a, b]` (`FS2408SelectedTeal`: the right endpoint
chosen by the greatest crossings of (17) and (18)) with left endpoint `a ≥ R` satisfies
`a ≥ (c - ε) b`, where `c = (α - σ) σ / (α D + α σ - 2 σ²)` (`fs2408C`). -/
theorem fiedlerStull2408_lemma27_real
    (A : Set ℕ) (y : PlanePoint) {σ D : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσD : σ < D)
    (hdy : ENNReal.ofReal σ ≤
      (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hDy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤
      ENNReal.ofReal D) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ a b : ℝ, (R : ℝ) ≤ a →
      FS2408SelectedTeal (rinterpolate (pinnedDistancePrecisionProfile A y))
        σ D a b →
      (fs2408C σ D - ε) * b ≤ a := by
  intro ε hε
  obtain ⟨R, hR⟩ := selected_teal_ratio A y hσ hσ1 hσD hdy hDy ε hε
  exact ⟨R, fun a b ha hsel => hR a b (ha.trans hsel.2.1.le) hsel⟩

end

end Kolmogorov.PointToSet
