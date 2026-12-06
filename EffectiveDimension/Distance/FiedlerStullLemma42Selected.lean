/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullLemma42
import EffectiveDimension.Distance.StullPinnedLemmas23and24
import EffectiveDimension.Distance.FiedlerStullTealDistanceTransfer
import EffectiveDimension.Distance.FiedlerStullProfileLemmas
import EffectiveDimension.Distance.PinnedTheorem28Limit
import EffectiveDimension.Projections.FiedlerStullRegularProjection

/-!
# Fiedler–Stull (2309.11701v1), Lemma 42

The real teal interval supplies a logarithmically relaxed integer
baseline at floor(a), ceil(b). Lowering the cap baseline absorbs that
loss. The fine reconstruction is first obtained with the weaker
floor(a) condition and then restricted to the requested ceil(a)
condition. Thus even equal rounded endpoints require no separate
positive-length assumption.
-/

namespace Kolmogorov.PointToSet

open Set
open EffectiveDimension.Distance.ProfilePartitionInteger
open scoped ENNReal Computability

noncomputable section

private def tealEndpointLog (b : ℕ) : ℝ := Real.logb 2 ((b : ℝ) + 2)

private theorem tealEndpointLog_nonneg (b : ℕ) : 0 ≤ tealEndpointLog b :=
  Real.logb_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) b])

-- Specialize the general paid baseline reconstruction to slope one.
private theorem teal_reconstruction_log_slack (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) (hc4 : PinnedConditionC4 A x y)
    (hC5 : PinnedConditionC5 A (pinnedRadialDirection x y) y) (C₀ : ℕ)
    (hProj : FiedlerStullProjectionRow A x C₀) (K : ℝ) (hK : 0 ≤ K) :
    ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ C₀ * a → R ≤ b →
      (∀ s : ℕ, a ≤ s → s ≤ b →
        pinnedDistancePrecisionProfile A y b ≤ pinnedDistancePrecisionProfile A y s +
          ((b : ℝ) - s) + K * Real.logb 2 ((b : ℝ) + 2) + K) →
      ∃ (σ : BitString) (M : ℕ),
        stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y)
          b b a σ ≤ (M : ENat) ∧
        (M : ℝ) + (oracleComplexity (oracleJoin A (pointOracle x)) σ : ℝ) ≤
          δ * (b : ℝ) := by
  intro δ hδ
  obtain ⟨ε, hε₀, hε₁⟩ := exists_rat_btwn
    (show (0 : ℝ) < δ / 16 by positivity)
  have hε : 0 < ε := by exact_mod_cast hε₀
  obtain ⟨C, hC, N, hRec⟩ := pinnedDistance_baseline_reconstruction A x y ε hε
  obtain ⟨NH, hNH⟩ :=
    fiedlerStullCapCompetitors A x y hxy hc2 hc4 hC5 C₀ hProj ε hε
  obtain ⟨NL, hNL⟩ := pinnedLemma31LogAbsorption_proved
    (K + C) (K + C) (δ / 2) (add_nonneg hK hC) (add_nonneg hK hC)
    (by positivity)
  refine ⟨max N (max NH NL), ?_⟩
  intro a b ha hab hbC hR hteal
  have hNb : N ≤ b := (le_max_left _ _).trans hR
  have hNHb : NH ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hNLb : NL ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  let P : ℝ := pinnedDistancePrecisionProfile A y b -
    K * Real.logb 2 ((b : ℝ) + 2) - K
  have hbase : ∀ s : ℕ, a ≤ s → s ≤ b →
      P ≤ pinnedDistancePrecisionProfile A y s + (1 : ℝ) * ((b : ℝ) - s) := by
    intro s hs ht
    dsimp only [P]
    rw [one_mul]
    linarith only [hteal s hs ht]
  have hcomp : ∀ η : ℚ, 0 ≤ η →
      let σ := advisedCapAdvice 2 (by decide) A y (η : ℝ) b
      ∀ w : PlanePoint, w ≠ y → dist w y < stullRadius a →
        dist x w = dist x y → -Real.logb 2 (dist w y) ≤ (b : ℝ) →
        ∃ s : ℕ, a ≤ s ∧ s ≤ b ∧ -Real.logb 2 (dist w y) ≤ (s : ℝ) ∧
          min (pinnedDistancePrecisionProfile A y s) ((η : ℝ) * (b : ℝ)) +
            (1 : ℝ) * ((b : ℝ) + Real.logb 2 (dist w y)) - (ε : ℝ) * (b : ℝ) ≤
            (advisedPrecisionComplexityNat 2 A w b σ : ℝ) := by
    intro η hη σ w hwy hnear hcircle hdeep
    have hη' : 0 ≤ (η : ℝ) := by exact_mod_cast hη
    simpa only [one_mul] using
      hNH a b ha hab.le hbC hNHb (η : ℝ) hη' w hwy hnear hcircle hdeep
  obtain ⟨σ, M, hM, hCost⟩ := hRec 1 a b P one_pos le_rfl hab hNb hbase hcomp
  refine ⟨σ, M, hM, ?_⟩
  simp only [div_one] at hCost
  dsimp only [P] at hCost
  have hlog := hNL b hNLb
  have hsmall : 7 * (ε : ℝ) ≤ δ / 2 := by linarith only [hε₁, hδ]
  have hlin := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α := ℝ) b)
  nlinarith only [hCost, hlog, hlin]

private theorem rounded_teal_baseline (F : ℕ → ℝ) (hF : Monotone F)
    (G : ℝ) (hG : 0 ≤ G)
    (hGrowth : ∀ i j : ℕ, i ≤ j → F j - F i ≤
      2 * ((j : ℝ) - i) + G * Real.logb 2 ((j : ℝ) + 2) + G)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hteal : Teal (rinterpolate F) a b) :
    ∀ s : ℕ, ⌊a⌋₊ ≤ s → s ≤ ⌈b⌉₊ →
      F ⌈b⌉₊ ≤ F s + ((⌈b⌉₊ : ℝ) - (s : ℝ)) +
        (2 * (G + 2)) * Real.logb 2 ((⌈b⌉₊ : ℝ) + 2) +
        2 * (G + 2) := by
  let i := ⌊a⌋₊
  let j := ⌈b⌉₊
  let L := Real.logb 2 ((j : ℝ) + 2)
  let E := (G + 2) * (L + 1)
  have hL : 0 ≤ L := tealEndpointLog_nonneg j
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hb : 0 ≤ b := ha.trans hab.le
  have hbceil : b ≤ (j : ℝ) := Nat.le_ceil b
  have haj : (i : ℝ) ≤ a := Nat.floor_le ha
  have hbErr : F j - rinterpolate F b ≤ E :=
    fiedlerStull_ceil_profile_error F hF G hG hGrowth hb (r := j) le_rfl
  have hceil : ⌈a⌉₊ ≤ j := Nat.ceil_mono hab.le
  have hfloorceil : i ≤ ⌈a⌉₊ := by
    simpa only [Nat.floor_natCast] using Nat.floor_mono (Nat.le_ceil a)
  have hceilfloor : ⌈a⌉₊ ≤ i + 1 := by
    apply Nat.ceil_le.mpr
    push_cast
    exact (Nat.lt_floor_add_one a).le
  have hgap : (⌈a⌉₊ : ℝ) - (i : ℝ) ≤ 1 := by
    have hh : (⌈a⌉₊ : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast hceilfloor
    push_cast at hh
    linarith only [hh]
  have hlog : Real.logb 2 ((⌈a⌉₊ : ℝ) + 2) ≤ L := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast Nat.add_le_add_right hceil 2
  have hleft : rinterpolate F a ≤ F i + E := by
    have h1 := rinterpolate_le_ceil hF ha
    have h2 := hGrowth i ⌈a⌉₊ hfloorceil
    dsimp only [E]
    nlinarith only [h1, h2, hgap, mul_le_mul_of_nonneg_left hlog hG, hL]
  intro s his hsj
  change i ≤ s at his
  change s ≤ j at hsj
  change F j ≤ F s + ((j : ℝ) - (s : ℝ)) + (2 * (G + 2)) * L +
    2 * (G + 2)
  rcases eq_or_lt_of_le hsj with heq | hlt
  · subst s
    dsimp only [E] at hE
    nlinarith only [hE]
  · have hs1 : (s : ℝ) + 1 ≤ j := by
      exact_mod_cast (show s + 1 ≤ j by omega)
    have hjlt : (j : ℝ) < b + 1 := Nat.ceil_lt_add_one hb
    have hsb : (s : ℝ) ≤ b := by linarith only [hs1, hjlt]
    by_cases hsa : a ≤ (s : ℝ)
    · have hT := hteal (show (s : ℝ) ∈ Icc a b from ⟨hsa, hsb⟩)
      rw [rinterpolate_natCast] at hT
      dsimp only [E] at hbErr hE
      nlinarith only [hT, hbErr, hbceil, hE]
    · have hsi : s ≤ i := Nat.le_floor (le_of_lt (lt_of_not_ge hsa))
      have hEq : s = i := le_antisymm hsi his
      subst s
      have hT := hteal (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)
      dsimp only [E] at hbErr hleft
      nlinarith only [hT, hbErr, hleft, haj, hbceil]

private theorem three_precision_condition_mono
    (J : Set ℕ) (y : PlanePoint) (D : ℝ) (r s a a' : ℕ) (σ : BitString)
    (haa' : a ≤ a') :
    stullThreePrecisionComplexity J y D r s a' σ ≤
      stullThreePrecisionComplexity J y D r s a σ := by
  unfold stullThreePrecisionComplexity
  refine iSup_le fun j => iSup_le fun hj => ?_
  have hj' : dist ((euclideanPresentation 2).ι j) y < dyadicRadius a :=
    hj.trans_le (dyadicRadius_antitone haa')
  exact le_iSup_of_le j (le_iSup_of_le hj' le_rfl)

/-- Fiedler–Stull (arXiv:2309.11701v1), Lemma 42, p. 35:
for a uniformly near-regular pin above the fixed cutoff dx > 1,
a target with the fixed lower dimension cutoff dy > 1 (C3),
and the radial-information and oracle-retention hypotheses C2, C4
and C5, paid reconstruction holds on every sufficiently late real
teal interval of the target profile. The three-precision budget has
no advice slot cost left unpaid, and the second inequality compares
actual mixed distance information with mixed planar information.
Rounding uses a logarithmic loss rather than an exact integer
colour assumption. -/
theorem fs2309_lemma42 {dx dy : ℝ} (hdx : 1 < dx) (hdy : 1 < dy) :
    ∃ γ : ℝ, 0 < γ ∧
    ∀ (A : Set ℕ) (x y : PlanePoint) (d : ℝ), x ≠ y → dx ≤ d →
      (staticPointDimensions (euclideanPresentation 2) A x).1 = ENNReal.ofReal d →
      (staticPointDimensions (euclideanPresentation 2) A x).2 <
        ENNReal.ofReal (d+γ) →
      PinnedConditionC3 dy A y → PinnedConditionC2 A x y →
      PinnedConditionC4 A x y →
      PinnedConditionC5 A (pinnedRadialDirection x y) y →
      let f := rinterpolate (pinnedDistancePrecisionProfile A y)
      let J := oracleJoin A (pointOracle x)
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ a b : ℝ, R ≤ a → a < b →
        Teal f a b →
        (∃ M : ℕ, stullThreePrecisionComplexity J y (dist x y)
          ⌈b⌉₊ ⌈b⌉₊ ⌈a⌉₊ [] ≤ (M : ENat) ∧ (M : ℝ) ≤ ε*b) ∧
        (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide)
          J y y ⌈b⌉₊ ⌈a⌉₊ : ℝ) ≤
        (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
          J (euclideanOne (dist x y)) (euclideanOne (dist x y))
          ⌈b⌉₊ ⌈a⌉₊ : ℝ) + ε*b := by
  let θ : ℝ := (dy - 1) / 4
  have hθ : 0 < θ := by dsimp [θ]; linarith only [hdy]
  let C₀ : ℕ := ⌈2 / θ⌉₊
  have hC₀ : 2 ≤ θ * (C₀ : ℝ) := by
    have h := Nat.le_ceil (2 / θ)
    rw [div_le_iff₀ hθ] at h
    dsimp only [C₀]
    linarith only [h]
  obtain ⟨γ, hγ, hReg⟩ := fiedlerStullRegularProjection (2 * C₀) hdx
  refine ⟨γ, hγ, ?_⟩
  intro A x y d hxy hd hdim hDim hc3 hc2 hc4 hc5 f J ε hε
  let F := pinnedDistancePrecisionProfile A y
  have hFmono : Monotone F := pinnedDistancePrecisionProfile_monotone A y
  have hF₀ : 0 ≤ F 0 := by dsimp [F, pinnedDistancePrecisionProfile]; positivity
  have hProj : FiedlerStullProjectionRow A x C₀ := hReg A x d hd hdim hDim
  have hlowF : ∃ N : ℕ, ∀ u : ℕ, N ≤ u →
      (1 + 2 * θ) * (u : ℝ) ≤ F u := by
    have hb : ENNReal.ofReal (1 + 2 * θ) <
        (staticPointDimensions (euclideanPresentation 2) A y).1 := by
      refine lt_of_lt_of_le ?_ hc3
      rw [ENNReal.ofReal_lt_ofReal_iff (by linarith only [hdy])]
      dsimp [θ]
      linarith only [hdy]
    obtain ⟨N, hN⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) A y hb
    exact ⟨N, fun u hu => hN u hu⟩
  obtain ⟨Nlow, hNlow⟩ := hlowF
  obtain ⟨G, hG, hGrowth⟩ := intervalPrecisionGrowth_le A y
  have hGrowth' : ∀ i j : ℕ, i ≤ j → F j - F i ≤
      2 * ((j : ℝ) - i) + G * Real.logb 2 ((j : ℝ) + 2) + G := hGrowth
  let K : ℝ := 2 * (G + 2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨Nratio, hNratio⟩ := pinnedLemma31LogAbsorption_proved
    (G + K) (G + K + F 0) θ (by positivity) (by positivity) hθ
  obtain ⟨Nrec, hRec⟩ :=
    teal_reconstruction_log_slack A x y hxy hc2 hc4 hc5 C₀ hProj K hK
      (ε / 4) (by positivity)
  have hpin : charOracle (pointOracle x) ≤ᵀ charOracle J :=
    oracle_joins_right A (pointOracle x)
  obtain ⟨C, hC, hPay⟩ := fs2309_paid_recovery_transfer J x y hpin
  obtain ⟨Npay, hNpay⟩ := pinnedLemma31LogAbsorption_proved C C
    (ε / 4) hC hC (by positivity)
  let N := max 1 (max Nlow (max Nratio (max Nrec Npay)))
  refine ⟨(N : ℝ), ?_⟩
  intro a b ha hab hteal
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have ha1 : 1 ≤ a := hN1R.trans ha
  have ha0 : 0 ≤ a := by linarith only [ha1]
  have hb1 : 1 ≤ b := ha1.trans hab.le
  have hb0 : 0 ≤ b := by linarith only [hb1]
  let i := ⌊a⌋₊
  let j := ⌈b⌉₊
  let k := ⌈a⌉₊
  have hi : 1 ≤ i := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using ha1
  have hij : i < j := by
    have h : (i : ℝ) < (j : ℝ) :=
      lt_of_le_of_lt (Nat.floor_le ha0) (hab.trans_le (Nat.le_ceil b))
    exact_mod_cast h
  have hjN : N ≤ j := by
    have h : (N : ℝ) ≤ (j : ℝ) := ha.trans (hab.le.trans (Nat.le_ceil b))
    exact_mod_cast h
  have hNs : max Nlow (max Nratio (max Nrec Npay)) ≤ j :=
    (le_max_right _ _).trans hjN
  have hNl : Nlow ≤ j := (le_max_left _ _).trans hNs
  have hNr : Nratio ≤ j := (le_max_left _ _).trans ((le_max_right _ _).trans hNs)
  have hNt : Nrec ≤ j := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hNs))
  have hNp : Npay ≤ j := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hNs))
  have hik : i ≤ k := by
    simpa only [Nat.floor_natCast] using Nat.floor_mono (Nat.le_ceil a)
  have hkj : k ≤ j := Nat.ceil_mono hab.le
  change Teal (rinterpolate F) a b at hteal
  have hbase : ∀ s : ℕ, i ≤ s → s ≤ j →
      F j ≤ F s + ((j : ℝ) - s) +
        K * Real.logb 2 ((j : ℝ) + 2) + K := by
    intro s hs ht
    exact rounded_teal_baseline F hFmono G hG hGrowth' ha0 hab hteal s hs ht
  have hlog : Real.logb 2 ((i : ℝ) + 2) ≤ Real.logb 2 ((j : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij.le 2)
  have hupper : F i ≤ 2 * (i : ℝ) + F 0 +
      G * Real.logb 2 ((j : ℝ) + 2) + G := by
    have h := hGrowth' 0 i (Nat.zero_le i)
    push_cast at h
    linarith only [h, mul_le_mul_of_nonneg_left hlog hG]
  have hratio : θ * (j : ℝ) ≤ (i : ℝ) := by
    have h₁ := hNlow j hNl
    have h₂ := hbase i le_rfl hij.le
    have h₃ := hNratio j hNr
    nlinarith only [h₁, h₂, hupper, h₃]
  have hratioNat : j ≤ C₀ * i := by
    have h : (j : ℝ) ≤ (C₀ : ℝ) * (i : ℝ) := by
      have hjR : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg (α := ℝ) C₀)
      have hmul' := mul_le_mul_of_nonneg_right hC₀ hjR
      nlinarith only [hmul, hmul', hjR]
    exact_mod_cast h
  obtain ⟨σ, M, hM, hCost⟩ := hRec i j hi hij hratioNat hNt hbase
  have hM' : stullThreePrecisionComplexity J y (dist x y) j j k σ ≤ (M : ENat) :=
    (three_precision_condition_mono J y (dist x y) j j i k σ hik).trans hM
  obtain ⟨hUnadvised, hMixed⟩ := hPay k j M σ hkj hM'
  have hlogpay := hNpay j hNp
  have hjb : (j : ℝ) ≤ 2 * b := by
    have hjlt : (j : ℝ) < b + 1 := Nat.ceil_lt_add_one hb0
    linarith only [hjlt, hb1]
  have hCost' : (M : ℝ) + (oracleComplexity J σ : ℝ) +
      C * Real.logb 2 ((j : ℝ) + 2) + C ≤ ε * b := by
    change (M : ℝ) + (oracleComplexity J σ : ℝ) ≤ ε / 4 * (j : ℝ) at hCost
    have hmul := mul_le_mul_of_nonneg_left hjb (show 0 ≤ ε / 2 by positivity)
    nlinarith only [hCost, hlogpay, hmul]
  change
    (∃ M : ℕ, stullThreePrecisionComplexity J y (dist x y) j j k [] ≤ (M : ENat) ∧
      (M : ℝ) ≤ ε*b) ∧
    (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) J y y j k : ℝ) ≤
      (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
        J (euclideanOne (dist x y)) (euclideanOne (dist x y)) j k : ℝ) + ε*b
  constructor
  · obtain ⟨L, hL, hLcost⟩ := hUnadvised
    exact ⟨L, hL, hLcost.trans hCost'⟩
  · linarith only [hMixed, hCost']

end

end Kolmogorov.PointToSet
