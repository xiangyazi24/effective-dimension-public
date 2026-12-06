/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hyperspace.LutzLutzMayordomoTheorem54Suslin
import EffectiveDimension.Hyperspace.HyperspaceFiniteCovers
import EffectiveDimension.Gauge.JumpGauge

/-!
# Lutz–Lutz–Mayordomo, Theorem 5.4: the hyperspace packing bound

The final step of the proof, and the theorem.

Lutz–Lutz–Mayordomo, *Extending the Reach of the Point-to-Set Principle*
(arXiv:2004.07798v3), Theorem 5.4: for an analytic set `E` and a gauge family `φ`
with a precision family and the same-parameter doubling condition,

  `dim_P^φ(E) ≤ dim_P^{φ̃}(𝒦(E))`,

where `φ̃ = jumpGauge φ` and `𝒦(E)` is the set of nonempty compact subsets of `E` in the
Hausdorff hyperspace. The printed hypothesis `φ_s(r) = O(1 / log log (1/r))` is not used;
`lutzLutzMayordomo_theorem54` states the theorem with the printed hypotheses and
`lutzLutzMayordomo_theorem54_general` without the log-log condition. Neither separability nor
completeness of `X` is needed.

The published proof goes through Theorem 5.2, which is false in the paper's
actual-diameter packing convention. The proof here is direct:
a compact `F ⊆ E` all of whose relative balls carry fat packings
(`LutzLutzMayordomoTheorem54.exists_rich_compact`), Baire's theorem in the compact hyperspace `𝒦(F)`, and,
near a point of density of a cover member, `2^n - 1` disjoint hyperspace balls built
from the finite sets `G ∪ {z_i : i ∈ S}`.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

namespace LutzLutzMayordomoTheorem54

/-! ## The counting bound -/

theorem tendsto_mul_nhdsGT {a : ℕ → ℝ} (ha : ∀ r, 0 < a r) (ha0 : Tendsto a atTop (𝓝 0))
    {k : ℝ} (hk : 0 < k) :
    Tendsto (fun r => k * (a (r + 1) / 8)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun r => ?_⟩
  · have h := ((ha0.comp (tendsto_add_atTop_nat 1)).div_const 8).const_mul k
    simpa using h
  · show 0 < k * (a (r + 1) / 8)
    have := ha (r + 1)
    positivity

/-- With little-o between indices `v < u` and doubling at `v`, a fat packing with at least
`1 / φ_u (a (r+1))` balls has `2 ^ n - 1` times the jump weight at `a (r+1) / 8`
eventually above any bound. -/
theorem count_bound (φ : GaugeFamily) {u v : PositiveGaugeIndex} (hvu : v.1 < u.1)
    (hdbl : ∃ C : ℝ, 0 < C ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      (φ.gaugeAt v).weight (ENNReal.ofReal (2 * ρ)) ≤
        ENNReal.ofReal C * (φ.gaugeAt v).weight (ENNReal.ofReal ρ))
    (a : ℕ → ℝ) (ha : ∀ r, 0 < a r) (ha0 : Tendsto a atTop (𝓝 0)) (T : ℝ≥0) :
    ∀ᶠ r in atTop, ∀ n : ℕ,
      1 ≤ (n : ℝ≥0∞) * (φ.gaugeAt u).weight (ENNReal.ofReal (a (r + 1))) →
      (T : ℝ≥0∞) ≤ ((2 : ℝ≥0∞) ^ n - 1) *
        ((jumpGauge φ).gaugeAt v).weight (ENNReal.ofReal (a (r + 1) / 8)) := by
  obtain ⟨C, hC, hD⟩ := hdbl
  set wv := (φ.gaugeAt v).weight with hwv
  set wu := (φ.gaugeAt u).weight with hwu
  have hD1 := (tendsto_mul_nhdsGT ha ha0 one_pos).eventually hD
  have hD2 := (tendsto_mul_nhdsGT ha ha0 two_pos).eventually hD
  have hD4 := (tendsto_mul_nhdsGT ha ha0 (by norm_num : (0 : ℝ) < 4)).eventually hD
  set k : ℝ≥0 := (1 / (2 * C ^ 3)).toNNReal with hk
  have hkpos : 0 < k := by rw [hk]; exact Real.toNNReal_pos.mpr (by positivity)
  have hL : ∀ᶠ r in atTop, wu (ENNReal.ofReal (a (r + 1))) ≤
      (k : ℝ≥0∞) * wv (ENNReal.ofReal (a (r + 1))) := by
    have ht : Tendsto (fun r => ENNReal.ofReal (a (r + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (ha0.comp (tendsto_add_atTop_nat 1))
    exact ht.eventually (φ.little_o v u hvu k hkpos)
  set N : ℕ := ⌈(T : ℝ)⌉₊ with hN
  have hb0 : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  have hS : ∀ᶠ r in atTop, wv (ENNReal.ofReal (1 * (a (r + 1) / 8))) <
      ENNReal.ofReal (1 / ((N : ℝ) + 1)) :=
    ((Gauge.weight_tendsto_zero_ofReal _).comp (tendsto_mul_nhdsGT ha ha0 one_pos)).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hb0))
  filter_upwards [hD1, hD2, hD4, hL, hS] with r h1 h2 h4 hLr hSr n hn
  set c := a (r + 1) / 8 with hc
  have hcpos : 0 < c := by have := ha (r + 1); positivity
  simp only [one_mul] at h1 hSr
  have hApos := (φ.gaugeAt v).pos_finite (ENNReal.ofReal c) (ENNReal.ofReal_pos.mpr hcpos)
    ENNReal.ofReal_lt_top
  set A := wv (ENNReal.ofReal c) with hA
  -- the doubling chain
  have h8 : wv (ENNReal.ofReal (a (r + 1))) ≤ ENNReal.ofReal (C ^ 3) * A := by
    have e1 : a (r + 1) = 2 * (4 * c) := by rw [hc]; ring
    have e2 : 2 * (2 * c) = 4 * c := by ring
    rw [e1]
    refine h4.trans ?_
    rw [← e2]
    calc ENNReal.ofReal C * wv (ENNReal.ofReal (2 * (2 * c)))
        ≤ ENNReal.ofReal C * (ENNReal.ofReal C * (ENNReal.ofReal C * A)) := by
          gcongr
          exact h2.trans (by gcongr)
      _ = ENNReal.ofReal (C ^ 3) * A := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hC.le,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring
  have hkC : (k : ℝ≥0∞) * ENNReal.ofReal (C ^ 3) = ENNReal.ofReal (1 / 2) := by
    rw [hk, ENNReal.ofReal_coe_nnreal.symm, ← ENNReal.ofReal_mul (by positivity)]
    · congr 1
      rw [Real.coe_toNNReal _ (by positivity)]
      field_simp
  have hu : wu (ENNReal.ofReal (a (r + 1))) ≤ ENNReal.ofReal (1 / 2) * A := by
    refine hLr.trans ?_
    calc (k : ℝ≥0∞) * wv (ENNReal.ofReal (a (r + 1)))
        ≤ (k : ℝ≥0∞) * (ENNReal.ofReal (C ^ 3) * A) := by gcongr
      _ = _ := by rw [← mul_assoc, hkC]
  -- real form
  set A' := A.toReal with hA'
  have hA'pos : 0 < A' := ENNReal.toReal_pos hApos.1.ne' hApos.2.ne
  have hAeq : A = ENNReal.ofReal A' := (ENNReal.ofReal_toReal hApos.2.ne).symm
  have hn' : 1 ≤ (n : ℝ) * A' / 2 := by
    have h := hn.trans (by gcongr : (n : ℝ≥0∞) * wu (ENNReal.ofReal (a (r + 1))) ≤ (n : ℝ≥0∞) * (ENNReal.ofReal (1 / 2) * A))
    rw [hAeq, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)] at h
    have := (ENNReal.one_le_ofReal).mp h
    linarith
  have hA'small : A' < 1 / ((N : ℝ) + 1) := by
    have := (ENNReal.toReal_lt_toReal hApos.2.ne ENNReal.ofReal_ne_top).mpr hSr
    rwa [ENNReal.toReal_ofReal hb0.le] at this
  set Q := 1 / A' with hQ
  have hQN : (N : ℝ) + 1 < Q := by
    rw [hQ, lt_div_iff₀ hA'pos]
    rw [lt_div_iff₀ (by positivity)] at hA'small
    linarith
  have hnQ : 2 * Q ≤ n := by
    have h2 : 2 ≤ (n : ℝ) * A' := by linarith
    rw [hQ, mul_one_div, div_le_iff₀ hA'pos]
    linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  -- the jump weight
  rw [jumpGauge_weight_ofReal φ v hcpos]
  change (T : ℝ≥0∞) ≤ _ * ENNReal.ofReal (2 ^ (-1 / A'))
  rw [show -(1 : ℝ) / A' = -Q by rw [hQ]; ring]
  have h2n : (2 : ℝ≥0∞) ^ n - 1 = ENNReal.ofReal ((2 : ℝ) ^ n - 1) := by
    rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  rw [h2n, ← ENNReal.ofReal_mul (by
      have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      linarith), ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2pos : (0 : ℝ) < 2 := two_pos
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
  have hhalf : (2 : ℝ) ^ (n : ℝ) / 2 ≤ (2 : ℝ) ^ n - 1 := by
    rw [← hpow]
    have : (2 : ℝ) ≤ 2 ^ n := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by exact_mod_cast hn1)
    linarith
  have hexp : (2 : ℝ) ^ (n : ℝ) / 2 * (2 : ℝ) ^ (-Q) = (2 : ℝ) ^ ((n : ℝ) + -1 + -Q) := by
    rw [Real.rpow_add h2pos, Real.rpow_add h2pos, Real.rpow_neg_one]
    ring
  have hmono : (2 : ℝ) ^ ((N : ℝ)) ≤ (2 : ℝ) ^ ((n : ℝ) + -1 + -Q) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hTN : (T : ℝ) ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) < (2 : ℝ) ^ ((N : ℝ)) := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_two_pow_self
  calc (T : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) + -1 + -Q) := by linarith
    _ = (2 : ℝ) ^ (n : ℝ) / 2 * (2 : ℝ) ^ (-Q) := hexp.symm
    _ ≤ ((2 : ℝ) ^ n - 1) * (2 : ℝ) ^ (-Q) :=
        mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg h2pos.le _)


/-! ## Hyperspace packings near a point of density -/

variable {X : Type*} [MetricSpace X]

theorem exists_near {L K : NonemptyCompacts X} {r : ℝ} (h : dist L K < r) {x : X}
    (hx : x ∈ (L : Set X)) : ∃ y ∈ (K : Set X), dist x y < r :=
  exists_dist_lt_of_hausdorffDist_lt hx h (edist_ne_top L K)

theorem ediam_ball_le_two_mul (c : X) {σ : ℝ} :
    ediam (ball c σ) ≤ ENNReal.ofReal (2 * σ) := by
  refine ediam_le fun p hp q hq => ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have := dist_triangle p c q
  rw [mem_ball] at hp hq
  rw [dist_comm] at hq
  linarith

/-- **Step 2.** Let every relative ball of `F` carry fat packings, and let a set `V` of the
hyperspace be dense near `K₀ ⊆ F` among compact subsets of `F`. If the counting bound holds,
the packing premeasure of `V` at the gauge `gj` is infinite. -/
theorem premeasure_top_of_dense (gu gj : Gauge) (a : ℕ → ℝ) (ha : ∀ r, 0 < a r)
    (ha0 : Tendsto a atTop (𝓝 0)) {F : Set X}
    (hrich : ∀ x ∈ F, ∀ ε > 0, ∀ r₀ : ℕ, ∃ r ≥ r₀, ∃ n,
      Nonempty (FatPack a (F ∩ ball x ε) r n (1 / 4)) ∧
        1 ≤ (n : ℝ≥0∞) * gu.weight (ENNReal.ofReal (a (r + 1))))
    (hcount : ∀ T : ℝ≥0, ∀ᶠ r in atTop, ∀ n : ℕ,
      1 ≤ (n : ℝ≥0∞) * gu.weight (ENNReal.ofReal (a (r + 1))) →
        (T : ℝ≥0∞) ≤ ((2 : ℝ≥0∞) ^ n - 1) * gj.weight (ENNReal.ofReal (a (r + 1) / 8)))
    (V : Set (NonemptyCompacts X)) (K₀ : NonemptyCompacts X) (hK₀ : (K₀ : Set X) ⊆ F)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hdense : ∀ L : NonemptyCompacts X, (L : Set X) ⊆ F → dist L K₀ < ρ₀ →
      ∀ η > 0, ∃ L' ∈ V, dist L' L < η) :
    actualGaugePackingPremeasure gj V = ⊤ := by
  classical
  refine top_unique (le_iInf₂ fun δ' hδ' => ?_)
  refine (ENNReal.eq_top_of_forall_nnreal_le fun T => ?_).ge
  obtain ⟨d0, -, hd0pos, hd0lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ'
  have hd0 : 0 < d0 := ENNReal.ofReal_pos.mp hd0pos
  obtain ⟨x, hx⟩ := K₀.nonempty
  set ε := ρ₀ / 6 with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨Gs, hGsub, hGfin, hGcov⟩ := finite_cover_balls_of_compact
    (K₀.isCompact.diff (isOpen_ball (x := x) (ε := 4 * ε))) (half_pos hρ₀)
  set m := min (ε / 10) (d0 / 4) with hm
  have hmpos : 0 < m := lt_min (by positivity) (by positivity)
  have hm1 : m ≤ ε / 10 := min_le_left _ _
  have hm2 : m ≤ d0 / 4 := min_le_right _ _
  obtain ⟨R1, hR1⟩ : ∃ R, ∀ r ≥ R, a r < m :=
    eventually_atTop.mp (ha0.eventually (gt_mem_nhds hmpos))
  obtain ⟨R2, hR2⟩ := eventually_atTop.mp (hcount T)
  obtain ⟨r, hr, n, ⟨P⟩, hn⟩ := hrich x (hK₀ hx) ε hεpos (max R1 R2)
  have har : a r < m := hR1 r (by omega)
  have har1 : a (r + 1) < m := hR1 (r + 1) (by omega)
  have hTle := hR2 r (by omega) n hn
  have hρsmall : ∀ i, P.ρ i < ε / 5 := fun i => by linarith [P.rad_le i]
  have hzx : ∀ i, dist (P.z i) x < ε := fun i => (P.mem i).2
  have hzF : ∀ i, P.z i ∈ F := fun i => (P.mem i).1
  have hGfar : ∀ g ∈ Gs, 4 * ε ≤ dist g x := fun g hg => by
    have := (hGsub hg).2
    rwa [mem_ball, not_lt] at this
  have hGK : ∀ g ∈ Gs, g ∈ (K₀ : Set X) := fun g hg => (hGsub hg).1
  -- the slack
  obtain ⟨η, hηpos, hη1, hη2, hη3⟩ : ∃ η > 0, η ≤ a (r + 1) / 8 ∧ (∀ i, η < P.ρ i / 4) ∧
      ∀ i, η < (P.ρ i - dist (P.y i) (P.z i)) / 3 := by
    let mi : Fin n → ℝ := fun i => min (P.ρ i / 4) ((P.ρ i - dist (P.y i) (P.z i)) / 3)
    have hmi : ∀ i, 0 < mi i := fun i =>
      lt_min (by linarith [P.pos i]) (by linarith [P.y_mem i])
    let s : Finset ℝ := insert (a (r + 1) / 8) (Finset.univ.image mi)
    have hs : s.Nonempty := Finset.insert_nonempty _ _
    have hspos : 0 < s.min' hs := by
      obtain hmem := Finset.min'_mem s hs
      rcases Finset.mem_insert.mp hmem with h | h
      · rw [h]; have := ha (r + 1); positivity
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
        rw [← hi]; exact hmi i
    refine ⟨s.min' hs / 2, by positivity, ?_, fun i => ?_, fun i => ?_⟩
    · have := Finset.min'_le s _ (Finset.mem_insert_self _ _)
      linarith
    · have := Finset.min'_le s (mi i) (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      have : mi i ≤ P.ρ i / 4 := min_le_left _ _
      linarith
    · have := Finset.min'_le s (mi i) (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      have : mi i ≤ (P.ρ i - dist (P.y i) (P.z i)) / 3 := min_le_right _ _
      linarith
  set kset : Finset (Fin n) → Set X := fun S => Gs ∪ P.z '' (S : Set (Fin n)) with hkset
  have hz_mem : ∀ (S : Finset (Fin n)) i, i ∈ S → P.z i ∈ kset S := fun S i hi =>
    Or.inr ⟨i, Finset.mem_coe.mpr hi, rfl⟩
  -- approximating members of `V`
  have hKS : ∀ S : Finset (Fin n), S.Nonempty → ∃ L ∈ V,
      (∀ p ∈ kset S, ∃ w ∈ (L : Set X), dist p w < η) ∧
      (∀ w ∈ (L : Set X), ∃ p ∈ kset S, dist w p < η) := by
    intro S hS
    obtain ⟨i₁, hi₁⟩ := hS
    let K : NonemptyCompacts X :=
      ⟨⟨kset S, (hGfin.union ((S.finite_toSet).image _)).isCompact⟩, ⟨P.z i₁, hz_mem S i₁ hi₁⟩⟩
    have hKset : (K : Set X) = kset S := rfl
    have hKF : (K : Set X) ⊆ F := by
      rw [hKset]
      rintro p (hp | ⟨i, -, rfl⟩)
      · exact hK₀ (hGK p hp)
      · exact hzF i
    have hKd : dist K K₀ < ρ₀ := by
      rw [TopologicalSpace.NonemptyCompacts.dist_eq]
      refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (r := 5 * ε) (by positivity)
        ?_ ?_) (by rw [hε]; linarith)
      · rw [hKset]
        rintro p (hp | ⟨i, -, rfl⟩)
        · exact ⟨p, hGK p hp, by rw [dist_self]; positivity⟩
        · exact ⟨x, hx, by linarith [hzx i]⟩
      · intro q hq
        by_cases hqx : dist q x < 4 * ε
        · refine ⟨P.z i₁, by rw [hKset]; exact hz_mem S i₁ hi₁, ?_⟩
          have := dist_triangle q x (P.z i₁)
          rw [dist_comm x] at this
          linarith [hzx i₁]
        · have hq' : q ∈ (K₀ : Set X) \ ball x (4 * ε) := ⟨hq, by rwa [mem_ball]⟩
          obtain ⟨g, hg, hqg⟩ := mem_iUnion₂.mp (hGcov hq')
          refine ⟨g, by rw [hKset]; exact Or.inl hg, ?_⟩
          rw [mem_ball] at hqg
          linarith
    obtain ⟨L, hLV, hLd⟩ := hdense K hKF hKd η hηpos
    refine ⟨L, hLV, fun p hp => ?_, fun w hw => ?_⟩
    · rw [← hKset] at hp
      exact exists_near (by rwa [dist_comm]) hp
    · obtain ⟨p, hp, h⟩ := exists_near hLd hw
      exact ⟨p, by rwa [← hKset], h⟩
  choose L hLV hLnear1 hLnear2 using hKS
  have hmin : ∀ S : Finset (Fin n), S.Nonempty → ∃ i ∈ S, ∀ j ∈ S, P.ρ i ≤ P.ρ j :=
    fun S hS => S.exists_min_image P.ρ hS
  choose i0 hi0S hi0min using hmin
  let σ : ∀ S : Finset (Fin n), S.Nonempty → ℝ := fun S hS => P.ρ (i0 S hS) - 2 * η
  have hσpos : ∀ S hS, 0 < σ S hS := fun S hS => by
    have := hη2 (i0 S hS)
    show 0 < P.ρ (i0 S hS) - 2 * η
    linarith
  -- disjointness
  have hdisj_aux : ∀ (S T : Finset (Fin n)) (hS : S.Nonempty) (hT : T.Nonempty) (i : Fin n),
      i ∈ S → i ∉ T → Disjoint (ball (L S hS) (σ S hS)) (ball (L T hT) (σ T hT)) := by
    intro S T hS hT i hiS hiT
    rw [Set.disjoint_left]
    intro M hMS hMT
    rw [mem_ball] at hMS hMT
    obtain ⟨w, hwL, hzw⟩ := hLnear1 S hS (P.z i) (hz_mem S i hiS)
    obtain ⟨yy, hyyM, hwyy⟩ := exists_near (by rwa [dist_comm] : dist (L S hS) M < σ S hS) hwL
    obtain ⟨w', hw'L, hyyw'⟩ := exists_near hMT hyyM
    obtain ⟨k, hk, hw'k⟩ := hLnear2 T hT w' hw'L
    have hminS := hi0min S hS i hiS
    have h1 : dist yy (P.z i) < P.ρ i - η := by
      have := dist_triangle yy w (P.z i)
      rw [dist_comm yy w, dist_comm w (P.z i)] at this
      show dist yy (P.z i) < P.ρ i - η
      have : σ S hS = P.ρ (i0 S hS) - 2 * η := rfl
      linarith
    have h2 : dist yy k < P.ρ (i0 T hT) - η := by
      have := dist_triangle yy w' k
      have : σ T hT = P.ρ (i0 T hT) - 2 * η := rfl
      linarith
    rcases hk with hkG | ⟨j, hj, rfl⟩
    · have hfar := hGfar k hkG
      have := dist_triangle4 k yy (P.z i) x
      rw [dist_comm k yy] at this
      linarith [hzx i, hρsmall i, hρsmall (i0 T hT), hη2 i]
    · have hji : i ≠ j := fun h => hiT (h ▸ (Finset.mem_coe.mp hj))
      have hminT := hi0min T hT j (Finset.mem_coe.mp hj)
      refine (P.disj i j hji).ne_of_mem (a := yy) (b := yy) ?_ ?_ rfl
      · rw [mem_ball]; linarith
      · rw [mem_ball]; linarith
  have hdisj : ∀ (S T : Finset (Fin n)) (hS : S.Nonempty) (hT : T.Nonempty), S ≠ T →
      Disjoint (ball (L S hS) (σ S hS)) (ball (L T hT) (σ T hT)) := by
    intro S T hS hT hST
    by_cases h : S ⊆ T
    · have : ¬ T ⊆ S := fun h' => hST (Finset.Subset.antisymm h h')
      obtain ⟨i, hiT, hiS⟩ := Finset.not_subset.mp this
      exact (hdisj_aux T S hT hS i hiT hiS).symm
    · obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.mp h
      exact hdisj_aux S T hS hT i hiS hiT
  -- fatness
  have hfat : ∀ (S : Finset (Fin n)) (hS : S.Nonempty),
      ENNReal.ofReal (a (r + 1) / 8) ≤ ediam (ball (L S hS) (σ S hS)) := by
    intro S hS
    set j0 := i0 S hS with hj0
    set y := P.y j0 with hy
    have hfar : ∀ k ∈ kset S, a (r + 1) / 4 ≤ dist y k := by
      rintro k (hkG | ⟨j, hj, rfl⟩)
      · have hfk := hGfar k hkG
        have := dist_triangle4 k y (P.z j0) x
        rw [dist_comm k y] at this
        linarith [hzx j0, hρsmall j0, P.y_mem j0]
      · by_cases hjj : j = j0
        · rw [hjj]; have := P.y_far j0; linarith
        · have hρj : P.ρ j ≤ dist y (P.z j) := by
            by_contra hlt
            push Not at hlt
            exact (P.disj j0 j (Ne.symm hjj)).ne_of_mem (a := y) (b := y)
              (mem_ball.mpr (P.y_mem j0)) (mem_ball.mpr hlt) rfl
          have := hi0min S hS j (Finset.mem_coe.mp hj)
          have := P.y_far j0
          have := P.y_mem j0
          linarith
    obtain ⟨w0, hw0, hz0⟩ := hLnear1 S hS (P.z j0) (hz_mem S j0 (hi0S S hS))
    let M : NonemptyCompacts X :=
      ⟨⟨(L S hS : Set X) ∪ {y}, (L S hS).isCompact.union isCompact_singleton⟩,
        (L S hS).nonempty.mono subset_union_left⟩
    have hMset : (M : Set X) = (L S hS : Set X) ∪ {y} := rfl
    have hyw0 : dist y w0 < σ S hS := by
      have := dist_triangle y (P.z j0) w0
      have := hη3 j0
      show dist y w0 < P.ρ j0 - 2 * η
      linarith
    have hMd : dist M (L S hS) ≤ dist y w0 := by
      rw [TopologicalSpace.NonemptyCompacts.dist_eq, hMset]
      refine hausdorffDist_le_of_mem_dist dist_nonneg ?_ ?_
      · rintro p (hp | hp)
        · exact ⟨p, hp, by rw [dist_self]; exact dist_nonneg⟩
        · rw [mem_singleton_iff] at hp
          exact ⟨w0, hw0, by rw [hp]⟩
      · intro q hq
        exact ⟨q, Or.inl hq, by rw [dist_self]; exact dist_nonneg⟩
    have hMball : M ∈ ball (L S hS) (σ S hS) := mem_ball.mpr (lt_of_le_of_lt hMd hyw0)
    have hLball : L S hS ∈ ball (L S hS) (σ S hS) := mem_ball_self (hσpos S hS)
    have hlow : a (r + 1) / 8 ≤ dist M (L S hS) := by
      rw [TopologicalSpace.NonemptyCompacts.dist_eq]
      refine le_trans ?_ (infDist_le_hausdorffDist_of_mem (x := y)
        (by rw [hMset]; exact Or.inr rfl) (edist_ne_top M (L S hS)))
      by_contra hlt
      push Not at hlt
      obtain ⟨w, hw, hyw⟩ := (infDist_lt_iff (L S hS).nonempty).mp hlt
      obtain ⟨k, hk, hwk⟩ := hLnear2 S hS w hw
      have := hfar k hk
      have := dist_triangle y w k
      linarith
    calc ENNReal.ofReal (a (r + 1) / 8) ≤ ENNReal.ofReal (dist M (L S hS)) :=
          ENNReal.ofReal_le_ofReal hlow
      _ = edist M (L S hS) := (edist_dist _ _).symm
      _ ≤ _ := edist_le_ediam_of_mem hMball hLball
  have hsmall : ∀ (S : Finset (Fin n)) (hS : S.Nonempty),
      ediam (ball (L S hS) (σ S hS)) ≤ δ' := by
    intro S hS
    refine (ediam_ball_le_two_mul _ (σ := σ S hS)).trans (le_trans ?_ hd0lt.le)
    refine ENNReal.ofReal_le_ofReal ?_
    have := P.rad_le (i0 S hS)
    show 2 * (P.ρ (i0 S hS) - 2 * η) ≤ d0
    linarith
  -- the packing family
  let ι := {S : Finset (Fin n) // S.Nonempty}
  let g : ι → NonemptyCompacts X × ℝ := fun S => (L S.1 S.2, σ S.1 S.2)
  have hginj : Function.Injective g := by
    intro S T hST
    by_contra hne
    have hne' : S.1 ≠ T.1 := fun h => hne (Subtype.ext h)
    have hd := hdisj S.1 T.1 S.2 T.2 hne'
    have h1 : L S.1 S.2 = L T.1 T.2 := congrArg Prod.fst hST
    have h2 : σ S.1 S.2 = σ T.1 T.2 := congrArg Prod.snd hST
    rw [← h1, ← h2] at hd
    exact hd.ne_of_mem (mem_ball_self (hσpos S.1 S.2)) (mem_ball_self (hσpos S.1 S.2)) rfl
  have hfam : ActualGaugePackingFamily V δ' (range g) := by
    refine ⟨(finite_range g).countable, ?_, ?_⟩
    · rintro _ ⟨S, rfl⟩
      exact ⟨hLV S.1 S.2, hσpos S.1 S.2, hsmall S.1 S.2⟩
    · rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩ hne
      exact hdisj S.1 T.1 S.2 T.2 fun h => hne (congrArg g (Subtype.ext h))
  have hcard : Fintype.card ι = 2 ^ n - 1 := by
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter fun S : Finset (Fin n) => S.Nonempty) = Finset.univ.erase ∅ := by
      ext S; simp [Finset.nonempty_iff_ne_empty]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin]
  calc (T : ℝ≥0∞) ≤ ((2 : ℝ≥0∞) ^ n - 1) * gj.weight (ENNReal.ofReal (a (r + 1) / 8)) := hTle
    _ = ∑ _S : ι, gj.weight (ENNReal.ofReal (a (r + 1) / 8)) := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        congr 1
        have h1 : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
        rw [ENNReal.natCast_sub]
        simp
    _ ≤ ∑ S : ι, gj.weight (ediam (ball (g S).1 (g S).2)) :=
        Finset.sum_le_sum fun S _ => gj.mono (hfat S.1 S.2)
    _ = ∑' p : range g, gj.weight (ediam (ball p.1.1 p.1.2)) := by
        rw [tsum_range (fun p : NonemptyCompacts X × ℝ => gj.weight (ediam (ball p.1 p.2)))
          hginj, tsum_fintype]
    _ ≤ actualGaugePackingContent gj V δ' :=
        le_iSup₂ (f := fun F (_ : ActualGaugePackingFamily V δ' F) =>
          ∑' p : F, gj.weight (ediam (ball p.1.1 p.1.2))) (range g) hfam


/-! ## Baire's theorem in the compact hyperspace -/

/-- If countably many sets cover the compact hyperspace `𝒦(F)`, one of them is dense in a
relative ball of `𝒦(F)`. -/
theorem exists_dense_member {F : Set X} (hFc : IsCompact F) (hFne : F.Nonempty)
    (U : ℕ → Set (NonemptyCompacts X))
    (hU : {L : NonemptyCompacts X | (L : Set X) ⊆ F} ⊆ ⋃ n, U n) :
    ∃ n, ∃ K₀ : NonemptyCompacts X, (K₀ : Set X) ⊆ F ∧ ∃ ρ₀ > 0,
      ∀ L : NonemptyCompacts X, (L : Set X) ⊆ F → dist L K₀ < ρ₀ →
        ∀ η > 0, ∃ L' ∈ U n, dist L' L < η := by
  set KF := {L : NonemptyCompacts X | (L : Set X) ⊆ F} with hKF
  have hKc : IsCompact KF := NonemptyCompacts.isCompact_subsets_of_isCompact hFc
  have : CompactSpace KF := isCompact_iff_compactSpace.mp hKc
  obtain ⟨x, hx⟩ := hFne
  have : Nonempty KF :=
    ⟨⟨⟨⟨{x}, isCompact_singleton⟩, singleton_nonempty x⟩, by
      intro p hp
      rw [mem_singleton_iff.mp hp]
      exact hx⟩⟩
  let C : ℕ → Set KF := fun n => closure (Subtype.val ⁻¹' U n)
  have hcover : ⋃ n, C n = univ := by
    refine eq_univ_of_forall fun L => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hU L.2)
    exact mem_iUnion.mpr ⟨n, subset_closure hn⟩
  obtain ⟨n, K, hK⟩ := nonempty_interior_of_iUnion_of_closed (fun n => isClosed_closure) hcover
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.mp isOpen_interior K hK
  refine ⟨n, K.1, K.2, ρ₀, hρ₀, fun L hL hd η hη => ?_⟩
  have hmem : (⟨L, hL⟩ : KF) ∈ C n :=
    interior_subset (hball (mem_ball.mpr (by rw [Subtype.dist_eq]; exact hd)))
  obtain ⟨L', hL'U, hdist⟩ := Metric.mem_closure_iff.mp hmem η hη
  refine ⟨L'.1, hL'U, ?_⟩
  rw [dist_comm]
  exact hdist

/-! ## The main lemma and the theorem -/

/-- Positive packing outer measure of an analytic set at index `t` gives positive (indeed
infinite) packing outer measure of its hyperspace at the jump of any index `v < t`. -/
theorem om_jump_pos (φ : GaugeFamily) (α : PaperPrecisionFamily φ)
    {u v t : PositiveGaugeIndex} (hvu : v.1 < u.1) (hut : u.1 < t.1)
    (hdbl : ∃ C : ℝ, 0 < C ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      (φ.gaugeAt v).weight (ENNReal.ofReal (2 * ρ)) ≤
        ENNReal.ofReal C * (φ.gaugeAt v).weight (ENNReal.ofReal ρ))
    {E : Set X} (hE : AnalyticSet E)
    (hpos : 0 < actualGaugePackingOuterMeasure (φ.gaugeAt t) E) :
    0 < actualGaugePackingOuterMeasure ((jumpGauge φ).gaugeAt v) (hyperspaceOver E) := by
  rw [AnalyticSet] at hE
  rcases hE with rfl | ⟨f, hf, rfl⟩
  · exfalso
    rw [← packOM_apply, measure_empty] at hpos
    exact lt_irrefl _ hpos
  set a : ℕ → ℝ := fun r => (α.alpha u r : ℝ) with hadef
  have ha : ∀ r, 0 < a r := fun r => by
    show (0 : ℝ) < (α.alpha u r : ℝ); exact_mod_cast α.alpha_pos u r
  have ha0 : Tendsto a atTop (𝓝 0) := α.alpha_zero u
  have hsum := precision_tail_ne_top φ α hut
  obtain ⟨F, hFE, hFc, hFne, hrich⟩ :=
    exists_rich_compact f hf (φ.gaugeAt t) (φ.gaugeAt u) a ha ha0 hsum hpos
  have hcount := count_bound φ hvu hdbl a ha ha0
  suffices h : actualGaugePackingOuterMeasure ((jumpGauge φ).gaugeAt v)
      (hyperspaceOver (range f)) = ⊤ by
    rw [h]; exact ENNReal.zero_lt_top
  refine top_unique (le_iInf₂ fun U hU => ?_)
  have hU' : {L : NonemptyCompacts X | (L : Set X) ⊆ F} ⊆ ⋃ n, U n :=
    fun L hL => hU (show (L : Set X) ⊆ range f from hL.trans hFE)
  obtain ⟨n, K₀, hK₀, ρ₀, hρ₀, hdense⟩ := exists_dense_member hFc hFne U hU'
  have htop := premeasure_top_of_dense (φ.gaugeAt u) ((jumpGauge φ).gaugeAt v) a ha ha0
    hrich hcount (U n) K₀ hK₀ hρ₀ hdense
  rw [← htop]
  exact ENNReal.le_tsum (f := fun i => actualGaugePackingPremeasure _ (U i)) n

end LutzLutzMayordomoTheorem54

open LutzLutzMayordomoTheorem54

/-- **Lutz–Lutz–Mayordomo, Theorem 5.4, without the log-log condition.** For an analytic
subset `E` of any metric space and a gauge family with a precision family and the
same-parameter doubling condition, the actual-diameter packing dimension of the hyperspace
`𝒦(E)` at the jump gauge is at least the packing dimension of `E`. -/
theorem lutzLutzMayordomo_theorem54_general {X : Type*} [MetricSpace X] (φ : GaugeFamily)
    (hφ : HasPrecisionFamily φ)
    (hdbl : ∀ s : PositiveGaugeIndex, ∃ C : ℝ, 0 < C ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      (φ.gaugeAt s).weight (ENNReal.ofReal (2 * ρ)) ≤
        ENNReal.ofReal C * (φ.gaugeAt s).weight (ENNReal.ofReal ρ))
    {E : Set X} (hE : AnalyticSet E) :
    actualGaugePackingDimension φ E ≤
      actualGaugePackingDimension (jumpGauge φ) (hyperspaceOver E) := by
  obtain ⟨α⟩ := hφ
  refine le_iInf₂ fun s hs => ?_
  have hzero : ∀ t : PositiveGaugeIndex, s.1 < t.1 →
      actualGaugePackingOuterMeasure (φ.gaugeAt t) E = 0 := by
    intro t hst
    by_contra hne
    let u : PositiveGaugeIndex := ⟨(s.1 + t.1) / 2, by linarith [s.2, t.2]⟩
    have h := om_jump_pos φ α (u := u) (v := s) (t := t)
      (show s.1 < (s.1 + t.1) / 2 by linarith) (show (s.1 + t.1) / 2 < t.1 by linarith)
      (hdbl s) hE (pos_iff_ne_zero.mpr hne)
    rw [hs] at h
    exact lt_irrefl _ h
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  let t : PositiveGaugeIndex := ⟨s.1 + ε, by linarith [s.2, (show (0 : ℝ) < ε from hε)]⟩
  have ht := hzero t (show s.1 < s.1 + ε by linarith [(show (0 : ℝ) < ε from hε)])
  calc actualGaugePackingDimension φ E ≤ ENNReal.ofReal t.1 := iInf₂_le t ht
    _ = ENNReal.ofReal s.1 + ε := by
        show ENNReal.ofReal (s.1 + ε) = _
        rw [ENNReal.ofReal_add s.2.le (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]

/-- **Lutz–Lutz–Mayordomo, Theorem 5.4 (arXiv:2004.07798v3), with the printed hypotheses.**
`φ` has a precision family, `φ_s(2r) = O(φ_s(r))` and `φ_s(r) = O(1 / log log (1/r))` as
`r → 0⁺` for every `s`, and `E` is analytic. Then
`dim_P^φ(E) ≤ dim_P^{φ̃}(𝒦(E))`. The log-log condition is not used. -/
theorem lutzLutzMayordomo_theorem54 {X : Type*} [MetricSpace X] (φ : GaugeFamily)
    (hφ : HasPrecisionFamily φ)
    (hdbl : ∀ s : PositiveGaugeIndex, ∃ C : ℝ, 0 < C ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      (φ.gaugeAt s).weight (ENNReal.ofReal (2 * ρ)) ≤
        ENNReal.ofReal C * (φ.gaugeAt s).weight (ENNReal.ofReal ρ))
    (_hloglog : ∀ s : PositiveGaugeIndex, ∃ C : ℝ, ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ((φ.gaugeAt s).weight (ENNReal.ofReal ρ)).toReal ≤ C / Real.log (Real.log ρ⁻¹))
    {E : Set X} (hE : AnalyticSet E) :
    actualGaugePackingDimension φ E ≤
      actualGaugePackingDimension (jumpGauge φ) (hyperspaceOver E) :=
  lutzLutzMayordomo_theorem54_general φ hφ hdbl hE

end

end Kolmogorov.PointToSet
