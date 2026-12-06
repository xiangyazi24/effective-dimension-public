/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullTheorem32
import EffectiveDimension.Distance.FiedlerStullTheorem7

/-!
# Fiedler–Stull (2309.11701), Theorem 5

**Theorem 5.** Let `Y ⊆ ℝ²` be analytic with `dim_H Y ≥ d_y > 1`, let `X ⊆ ℝ²`
be any set, and let `1 < d_x`. If `dim_P X, dim_P Y ≤ D ≤ 2`, then there is
`F ⊆ X` with `dim_H(X \ F) ≤ d_x` and

  dim_H(Δ_x Y) ≥ β(min{1, ρ}),   ρ = d(2D - d - 1)/(D² + D - Dd - 1),

for every `x ∈ F`, where `d = min{d_x, d_y}` and `β(ρ) = (d(1 - ρ) + ρ)/(2 - ρ)`.
For `ρ < 1` the bound is (29) of the paper (`fiedlerStullBeta_closed`), and it
is `1` when `D ≤ ((3 + √5)d - 1 - √5)/2` (`fiedlerStull_observation29`).

The reduction is the one of the paper (§5.1): for `d' < d` a compact Frostman
piece of `Y` of dimension above `d'`, one oracle above packing oracles for `X`
and `Y` that gives C1–C4 off a set of dimension one (Stull's Lemma 30 with
Orponen's radial theorem, `pinnedCompactWitness_above`), C5 from the uniform
projection theorem, removal of the pins with `dim^A x ≤ d_x`, and Theorem 32.
The exceptional sets for a sequence `d' ↑ d` are united, and the bound passes
to the limit by continuity in `d`.

The printed statement has `d_y = dim_H Y`; any `d_y ≤ dim_H Y` is allowed here.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Filter
open scoped ENNReal NNReal Computability Topology

noncomputable section

/-- The Fiedler–Stull pinned distance bound `β(min{1, ρ})`. -/
def fiedlerStullBound (d D : ℝ) : ℝ :=
  fiedlerStullBeta d (min 1 (d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1)))

/-- The bound is continuous in `d` for `1 < d ≤ D`. -/
theorem fiedlerStullBound_continuousAt {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) :
    ContinuousAt (fun e => fiedlerStullBound e D) d := by
  have hQ : D ^ 2 + D - D * d - 1 ≠ 0 := by nlinarith
  have hρ : ContinuousAt (fun e : ℝ => e * (2 * D - e - 1) / (D ^ 2 + D - D * e - 1)) d := by
    apply ContinuousAt.div (f := fun e : ℝ => e * (2 * D - e - 1))
      (g := fun e : ℝ => D ^ 2 + D - D * e - 1) _ _ hQ
    · exact continuousAt_id.mul ((continuousAt_const.sub continuousAt_id).sub continuousAt_const)
    · exact (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).sub
        continuousAt_const
  have hm : ContinuousAt
      (fun e : ℝ => min 1 (e * (2 * D - e - 1) / (D ^ 2 + D - D * e - 1))) d :=
    continuousAt_const.min hρ
  have hden : 2 - min 1 (d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1)) ≠ 0 := by
    have := min_le_left 1 (d * (2 * D - d - 1) / (D ^ 2 + D - D * d - 1)); linarith
  unfold fiedlerStullBound fiedlerStullBeta
  apply ContinuousAt.div
    (f := fun e : ℝ => e * (1 - min 1 (e * (2 * D - e - 1) / (D ^ 2 + D - D * e - 1))) +
      min 1 (e * (2 * D - e - 1) / (D ^ 2 + D - D * e - 1)))
    (g := fun e : ℝ => 2 - min 1 (e * (2 * D - e - 1) / (D ^ 2 + D - D * e - 1))) _ _ hden
  · exact (continuousAt_id.mul (continuousAt_const.sub hm)).add hm
  · exact continuousAt_const.sub hm

/-- `dim_H ≤ dim_P` in the plane. -/
theorem plane_dimH_le_packing (E : Set PlanePoint) : dimH E ≤ metricPackingDimension E := by
  rw [classicalPointToSet (euclideanPresentation 2) E,
    classicalPointToSet_upper (euclideanPresentation 2) E]
  refine iInf_mono fun A => iSup_mono fun x => iSup_mono fun _ => ?_
  exact staticPointDimensions_fst_le_snd_plane A x

/-- `dim_P ≤ 2` in the plane. -/
theorem plane_packing_le_two (E : Set PlanePoint) : metricPackingDimension E ≤ 2 := by
  rw [classicalPointToSet_upper (euclideanPresentation 2) E]
  refine (iInf_le _ ∅).trans (iSup₂_le fun x _ => ?_)
  exact_mod_cast euclidean_upper_relative_dimension_le_ambient 2 ∅ x

/-- `dim_H ≤ 2` in the plane. -/
theorem plane_dimH_le_two (E : Set PlanePoint) : dimH E ≤ 2 :=
  (plane_dimH_le_packing E).trans (plane_packing_le_two E)

/-- One step of the reduction: the bound with `d' < dim_H Y`, off a set of
dimension at most `d_x`. -/
theorem fiedlerStull_theorem5_step (X Y : Set PlanePoint) (hY : AnalyticSet Y)
    {dx d D : ℝ} (hd1 : 1 < d) (hdx : d ≤ dx) (hdY : ENNReal.ofReal d < dimH Y)
    (hdD : d ≤ D) (hD2 : D ≤ 2)
    (hDX : metricPackingDimension X ≤ ENNReal.ofReal D)
    (hDY : metricPackingDimension Y ≤ ENNReal.ofReal D) :
    ∃ G : Set PlanePoint, dimH G ≤ ENNReal.ofReal dx ∧ ∀ x ∈ X, x ∉ G →
      ENNReal.ofReal (fiedlerStullBound d D) ≤ dimH (pinnedDistanceSet x Y) := by
  have hfin : dimH Y ≠ ⊤ := ((plane_dimH_le_two Y).trans_lt (by norm_num)).ne
  set sY : ℝ := (dimH Y).toReal with hsY_def
  have hsYY : dimH Y = ENNReal.ofReal sY := (ENNReal.ofReal_toReal hfin).symm
  have hdsY : d < sY := by
    rw [hsYY] at hdY
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hdY).1
  have hsY2 : sY ≤ 2 := by
    have h := plane_dimH_le_two Y
    rw [hsYY, ← ENNReal.ofReal_ofNat] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h
  let t : ℝ≥0 := ⟨(d + sY) / 2, by linarith⟩
  have ht₁ : 1 < (t : ℝ) := by change 1 < (d + sY) / 2; linarith
  have ht₂ : (t : ℝ) ≤ 2 := by change (d + sY) / 2 ≤ 2; linarith
  have htpos : 0 < t := by exact_mod_cast (show (0 : ℝ) < t by linarith)
  have htdef : (t : ℝ≥0∞) = ENNReal.ofReal ((d + sY) / 2) :=
    (ENNReal.ofReal_coe_nnreal (p := t)).symm
  have htY : (t : ℝ≥0∞) < dimH Y := by
    rw [htdef, hsYY]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hdt : ENNReal.ofReal d ≤ (t : ℝ≥0∞) := by
    rw [htdef]; exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨K, hKY, hK, _, hμ⟩ := exists_compact_frostman_of_analytic hY htpos htY
  -- The common oracle: above packing oracles for `X` and `Y`.
  obtain ⟨PX, hPX⟩ := packingAchievingOracle (euclideanPresentation 2) X
  obtain ⟨PY, hPY⟩ := packingAchievingOracle (euclideanPresentation 2) Y
  obtain ⟨A, B₁, hPA, hAK, hB₁, hW⟩ :=
    pinnedCompactWitness_above hK hμ ht₁ ht₂ hdt (oracleJoin PX PY)
  have hpackX := packingAchievingOracle_stable (euclideanPresentation 2) X PX A hPX
    ((oracle_joins PX PY).trans hPA)
  have hpackY := packingAchievingOracle_stable (euclideanPresentation 2) Y PY A hPY
    ((oracle_joins_right PX PY).trans hPA)
  let Bad : Set PlanePoint :=
    {x | (staticPointDimensions (euclideanPresentation 2) A x).1 ≤ ENNReal.ofReal dx}
  have hBad : dimH Bad ≤ ENNReal.ofReal dx :=
    (hausdorffLeSupPointDimension (euclideanPresentation 2) Bad A).trans
      (iSup₂_le fun x hx => hx)
  refine ⟨B₁ ∪ Bad, ?_, ?_⟩
  · rw [dimH_union]
    refine max_le (hB₁.trans ?_) hBad
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  intro x hxX hxG
  have hxB₁ : x ∉ B₁ := fun h => hxG (Or.inl h)
  have hxBad : ENNReal.ofReal dx < (staticPointDimensions (euclideanPresentation 2) A x).1 :=
    lt_of_not_ge fun h => hxG (Or.inr h)
  obtain ⟨y, hyK, hC⟩ := hW x hxB₁
  have hPC := pinned28Lemma31_of_projection hC (stullProjectionUniform A x)
  have hdimx : ENNReal.ofReal d ≤ (staticPointDimensions (euclideanPresentation 2) A x).1 :=
    (ENNReal.ofReal_le_ofReal hdx).trans hxBad.le
  have hDimx : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal D :=
    ((le_iSup₂ (f := fun x (_ : x ∈ X) =>
      (staticPointDimensions (euclideanPresentation 2) A x).2) x hxX).trans hpackX).trans hDX
  have hDimy : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤ ENNReal.ofReal D :=
    ((le_iSup₂ (f := fun y (_ : y ∈ Y) =>
      (staticPointDimensions (euclideanPresentation 2) A y).2) y (hKY hyK)).trans
        hpackY).trans hDY
  have hlow := fiedlerStullTheorem32 A x y hC.1 hC.2.2.1 hC.2.2.2.2 hPC.2 hd1 hdD hD2
    hdimx hDimx hC.2.2.2.1 hDimy
  calc ENNReal.ofReal (fiedlerStullBound d D)
      ≤ (staticPointDimensions (euclideanPresentation 1) (oracleJoin A (pointOracle x))
          (euclideanOne (dist x y))).1 :=
        pinnedDyadicLowerDimension_of_eventual _ _ _ _ hlow
    _ ≤ dimH (pinnedDistanceSet x K) := by
        rw [pinnedDistanceSet_pointToSet A x K hAK]
        exact le_iSup_of_le y (le_iSup_of_le hyK le_rfl)
    _ ≤ _ := dimH_mono (pinnedDistanceSet_mono x hKY)

/-- **Fiedler–Stull (2309.11701), Theorem 5.** -/
theorem fiedlerStullTheorem5 (X Y : Set PlanePoint) (hY : AnalyticSet Y)
    {dx dy D : ℝ} (hdx : 1 < dx) (hdy : 1 < dy) (hdyY : ENNReal.ofReal dy ≤ dimH Y)
    (hD2 : D ≤ 2)
    (hDX : metricPackingDimension X ≤ ENNReal.ofReal D)
    (hDY : metricPackingDimension Y ≤ ENNReal.ofReal D) :
    ∃ F ⊆ X, dimH (X \ F) ≤ ENNReal.ofReal dx ∧ ∀ x ∈ F,
      ENNReal.ofReal (fiedlerStullBound (min dx dy) D) ≤ dimH (pinnedDistanceSet x Y) := by
  set d := min dx dy with hd_def
  have hd1 : 1 < d := lt_min hdx hdy
  have hdD : d ≤ D := by
    have h : ENNReal.ofReal dy ≤ ENNReal.ofReal D :=
      hdyY.trans ((plane_dimH_le_packing Y).trans hDY)
    rcases ENNReal.ofReal_le_ofReal_iff'.mp h with h | h
    · exact (min_le_right _ _).trans h
    · linarith
  -- The sequence `dᵢ ↑ d`.
  let ds : ℕ → ℝ := fun i => d - (d - 1) / 2 * (1 / ((i : ℝ) + 1))
  have hi : ∀ i : ℕ, 0 < 1 / ((i : ℝ) + 1) ∧ 1 / ((i : ℝ) + 1) ≤ 1 := fun i =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) i]⟩
  have hds1 : ∀ i, 1 < ds i := fun i => by
    have := hi i; dsimp [ds]; nlinarith
  have hdsd : ∀ i, ds i < d := fun i => by
    have := hi i; dsimp [ds]; nlinarith
  have hdsY : ∀ i, ENNReal.ofReal (ds i) < dimH Y := fun i =>
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
      ((hdsd i).trans_le (min_le_right _ _))) hdyY
  have step := fun i => fiedlerStull_theorem5_step X Y hY (hds1 i)
    ((hdsd i).le.trans (min_le_left _ _)) (hdsY i) ((hdsd i).le.trans hdD) hD2 hDX hDY
  choose G hG hGx using step
  refine ⟨X \ ⋃ i, G i, Set.sdiff_subset, ?_, ?_⟩
  · refine (dimH_mono (fun z hz => ?_)).trans ((dimH_iUnion G).le.trans (iSup_le hG))
    by_contra h
    exact hz.2 ⟨hz.1, h⟩
  intro x hx
  obtain ⟨hxX, hxG⟩ := hx
  have hall : ∀ i, ENNReal.ofReal (fiedlerStullBound (ds i) D) ≤
      dimH (pinnedDistanceSet x Y) := fun i =>
    hGx i x hxX (fun h => hxG (Set.mem_iUnion.mpr ⟨i, h⟩))
  have hlim : Tendsto ds atTop (𝓝 d) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul ((d - 1) / 2)
    rw [mul_zero] at h
    have h' := h.const_sub d
    rw [sub_zero] at h'
    exact h'
  have htend : Tendsto (fun i => fiedlerStullBound (ds i) D) atTop
      (𝓝 (fiedlerStullBound d D)) :=
    (fiedlerStullBound_continuousAt hd1 hdD).tendsto.comp hlim
  have hclosed : IsClosed {b : ℝ | ENNReal.ofReal b ≤ dimH (pinnedDistanceSet x Y)} :=
    isClosed_le ENNReal.continuous_ofReal continuous_const
  exact hclosed.mem_of_tendsto htend (Eventually.of_forall hall)

/-- Below the threshold of Observation 29 the bound is `1`. -/
theorem fiedlerStullBound_eq_one {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D)
    (hD : D ≤ ((3 + Real.sqrt 5) * d - 1 - Real.sqrt 5) / 2) : fiedlerStullBound d D = 1 := by
  unfold fiedlerStullBound
  rw [min_eq_left (fiedlerStull_observation29 hd hdD hD), fiedlerStullBeta_one]

/-- **Fiedler–Stull, Theorem 5, second part**: below the threshold of
Observation 29, `dim_H(Δ_x Y) = 1` for `x ∈ F`. -/
theorem fiedlerStullTheorem5_eq_one (X Y : Set PlanePoint) (hY : AnalyticSet Y)
    {dx dy D : ℝ} (hdx : 1 < dx) (hdy : 1 < dy) (hdyY : ENNReal.ofReal dy ≤ dimH Y)
    (hD2 : D ≤ 2)
    (hDX : metricPackingDimension X ≤ ENNReal.ofReal D)
    (hDY : metricPackingDimension Y ≤ ENNReal.ofReal D)
    (hD : D ≤ ((3 + Real.sqrt 5) * min dx dy - 1 - Real.sqrt 5) / 2) :
    ∃ F ⊆ X, dimH (X \ F) ≤ ENNReal.ofReal dx ∧ ∀ x ∈ F, dimH (pinnedDistanceSet x Y) = 1 := by
  obtain ⟨F, hFX, hdim, hF⟩ := fiedlerStullTheorem5 X Y hY hdx hdy hdyY hD2 hDX hDY
  have hdD : min dx dy ≤ D := by
    have h : ENNReal.ofReal dy ≤ ENNReal.ofReal D :=
      hdyY.trans ((plane_dimH_le_packing Y).trans hDY)
    rcases ENNReal.ofReal_le_ofReal_iff'.mp h with h | h
    · exact (min_le_right _ _).trans h
    · linarith
  refine ⟨F, hFX, hdim, fun x hx => le_antisymm (pinnedDistanceSet_dimH_le_one x Y) ?_⟩
  have h := hF x hx
  rwa [fiedlerStullBound_eq_one (lt_min hdx hdy) hdD hD, ENNReal.ofReal_one] at h

/-- The packing dimension of a plane set as a real number. -/
private theorem plane_packing_toReal (E : Set PlanePoint) :
    metricPackingDimension E = ENNReal.ofReal (metricPackingDimension E).toReal ∧
      (metricPackingDimension E).toReal ≤ 2 := by
  have hfin : metricPackingDimension E ≠ ⊤ :=
    ((plane_packing_le_two E).trans_lt (by norm_num)).ne
  have heq := (ENNReal.ofReal_toReal hfin).symm
  refine ⟨heq, ?_⟩
  have h : ENNReal.ofReal (metricPackingDimension E).toReal ≤ ENNReal.ofReal 2 := by
    rw [← heq, ENNReal.ofReal_ofNat]; exact plane_packing_le_two E
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h

/-- **Fiedler–Stull (2309.11701), Theorem 1**: Theorem 5 with `X = Y = E`;
here `D = dim_P E`. -/
theorem fiedlerStullPinnedTheorem1 (E : Set PlanePoint) (hE : AnalyticSet E) {d : ℝ} (hd : 1 < d)
    (hdE : ENNReal.ofReal d ≤ dimH E) :
    ∃ F ⊆ E, dimH (E \ F) ≤ ENNReal.ofReal d ∧ ∀ x ∈ F,
      ENNReal.ofReal (fiedlerStullBound d (metricPackingDimension E).toReal) ≤
        dimH (pinnedDistanceSet x E) := by
  obtain ⟨heq, hD2⟩ := plane_packing_toReal E
  have h := fiedlerStullTheorem5 E E hE hd hd hdE hD2 heq.le heq.le
  rwa [min_self] at h

/-- **Fiedler–Stull, Theorem 1, second part.** -/
theorem fiedlerStullPinnedTheorem1_eq_one (E : Set PlanePoint) (hE : AnalyticSet E) {d : ℝ}
    (hd : 1 < d) (hdE : ENNReal.ofReal d ≤ dimH E)
    (hD : (metricPackingDimension E).toReal ≤ ((3 + Real.sqrt 5) * d - 1 - Real.sqrt 5) / 2) :
    ∃ F ⊆ E, dimH (E \ F) ≤ ENNReal.ofReal d ∧ ∀ x ∈ F, dimH (pinnedDistanceSet x E) = 1 := by
  obtain ⟨heq, hD2⟩ := plane_packing_toReal E
  exact fiedlerStullTheorem5_eq_one E E hE hd hd hdE hD2 heq.le heq.le (by rwa [min_self])

/-- **Fiedler–Stull (2309.11701), Corollary 2**, with `min {1, ·}`. -/
theorem fiedlerStullPinnedCorollary2 (E : Set PlanePoint) (hE : AnalyticSet E) {d : ℝ} (hd : 1 < d)
    (hdE : ENNReal.ofReal d ≤ dimH E) :
    ∃ F ⊆ E, dimH (E \ F) ≤ ENNReal.ofReal d ∧ ∀ x ∈ F,
      ENNReal.ofReal (min 1 (d * (d - 4) / (d - 5))) ≤ dimH (pinnedDistanceSet x E) := by
  have h2 : metricPackingDimension E ≤ ENNReal.ofReal 2 := by
    rw [ENNReal.ofReal_ofNat]; exact plane_packing_le_two E
  have hd2 : d ≤ 2 := by
    have h := hdE.trans (plane_dimH_le_two E)
    rw [← ENNReal.ofReal_ofNat] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h
  obtain ⟨F, hFE, hdim, hF⟩ := fiedlerStullTheorem5 E E hE hd hd hdE le_rfl h2 h2
  refine ⟨F, hFE, hdim, fun x hx => le_trans ?_ (hF x hx)⟩
  rw [min_self]
  exact ENNReal.ofReal_le_ofReal (fiedlerStull_corollary33_algebra hd hd2)

/-- **Fiedler–Stull (2309.11701), Corollary 3**: if `dim_H E > 1`, then
`dim_H(Δ_x E) ≥ (D + 1)/(2D)` with `D = dim_P E`, for every `x ∈ E` outside a
set of Hausdorff dimension at most one. -/
theorem fiedlerStullPinnedCorollary3 (E : Set PlanePoint) (hE : AnalyticSet E) (hE1 : 1 < dimH E) :
    ∃ G : Set PlanePoint, dimH G ≤ 1 ∧ ∀ x ∈ E, x ∉ G →
      ENNReal.ofReal (((metricPackingDimension E).toReal + 1) /
        (2 * (metricPackingDimension E).toReal)) ≤ dimH (pinnedDistanceSet x E) := by
  obtain ⟨heq, hD2⟩ := plane_packing_toReal E
  set D := (metricPackingDimension E).toReal with hD_def
  have hfin : dimH E ≠ ⊤ := ((plane_dimH_le_two E).trans_lt (by norm_num)).ne
  set s : ℝ := (dimH E).toReal with hs_def
  have hsE : dimH E = ENNReal.ofReal s := (ENNReal.ofReal_toReal hfin).symm
  have hs1 : 1 < s := by
    rw [hsE, ← ENNReal.ofReal_one] at hE1
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hE1).1
  have hsD : s ≤ D := by
    have h : ENNReal.ofReal s ≤ ENNReal.ofReal D := by
      rw [← hsE, ← heq]; exact plane_dimH_le_packing E
    rcases ENNReal.ofReal_le_ofReal_iff'.mp h with h | h
    · exact h
    · linarith
  let ds : ℕ → ℝ := fun j => 1 + (s - 1) / 2 * (1 / ((j : ℝ) + 1))
  have hj : ∀ j : ℕ, 0 < 1 / ((j : ℝ) + 1) ∧ 1 / ((j : ℝ) + 1) ≤ 1 := fun j =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]⟩
  have hds1 : ∀ j, 1 < ds j := fun j => by
    have := hj j; dsimp [ds]; nlinarith
  have hdss : ∀ j, ds j < s := fun j => by
    have := hj j; dsimp [ds]; nlinarith
  have hdsE : ∀ j, ENNReal.ofReal (ds j) ≤ dimH E := fun j => by
    rw [hsE]; exact ENNReal.ofReal_le_ofReal (hdss j).le
  have thm := fun j => fiedlerStullPinnedTheorem1 E hE (hds1 j) (hdsE j)
  choose F hFE hdim hF using thm
  refine ⟨⋂ j, E \ F j, ?_, ?_⟩
  · have hlim : Tendsto ds atTop (𝓝 1) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul ((s - 1) / 2)
      rw [mul_zero] at h
      have h' := h.const_add 1
      rw [add_zero] at h'
      exact h'
    have hlimE : Tendsto (fun j => ENNReal.ofReal (ds j)) atTop (𝓝 (ENNReal.ofReal 1)) :=
      (ENNReal.continuous_ofReal.tendsto 1).comp hlim
    rw [ENNReal.ofReal_one] at hlimE
    exact ge_of_tendsto' hlimE fun j =>
      (dimH_mono (Set.iInter_subset (fun j => E \ F j) j)).trans (hdim j)
  intro x hxE hxG
  obtain ⟨j, hxj⟩ : ∃ j, x ∉ E \ F j := by
    by_contra h
    push Not at h
    exact hxG (Set.mem_iInter.mpr h)
  have hxF : x ∈ F j := by
    by_contra h
    exact hxj ⟨hxE, h⟩
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hF j x hxF)
  exact fiedlerStull_corollary34_algebra (hds1 j) ((hdss j).le.trans hsD) hD2

end

end Kolmogorov.PointToSet
