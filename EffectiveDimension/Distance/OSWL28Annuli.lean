/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSWL28Tx
import EffectiveDimension.Distance.OSWChartGroups
import EffectiveDimension.Geometry.OSCellFrostman

/-! # OSW Lemma 2.8, the concentrated case: counting through dyadic annuli

Orponen–Shmerkin–Wang, arXiv:2209.00348v1, proof of Lemma 2.8 (text l. 575–610). Pairs `(x, y)` joined by a tube
`U(τ)` that carries `ν(U(τ) ∩ B(y, R)) ≥ b'` have small `μ × ν` measure once `R` is small:

* `oswAnn y ξ R = {z : ξ ≤ |z − y| < min(2ξ, R)}`;
* `oswAnnPiece`: the pairs whose tube carries `β` in the annulus at `ξ = 2^j ξ₀`; measurable;
* `annulus_section_le`: a section of one piece has `μ`-measure `≤ 12·2^s·1536^σ C K 2^{-nσ} R^{s−σ}/β`:
  the tubes through `y` fall into groups `(chart, level-m ancestor)` with `2^{n-m} ≈ 64/ξ`; the groups number
  at most `12 C (2ξ)^s/β` ((F6) overlap against the Frostman bound on `B(y, 2ξ)`), and each group lies in a
  pin tube of width `12·2⁻ᵐ` through `y`, of `μ`-measure `≤ K (12·2⁻ᵐ)^σ` by (2.10) and (F5);
* `annulus_bound`: `(μ × ν)(H) ≤ J · (that bound)` with `β = b'/(2J)` (pigeonhole over the `J` annuli, then a
  heavy section). -/

namespace Kolmogorov.PointToSet

open MeasureTheory Set
open scoped ENNReal

/-- The annulus `{z : ξ ≤ |z − y| < 2ξ, |z − y| < R}`. -/
def oswAnn (y : PlanePoint) (ξ R : ℝ) : Set PlanePoint :=
  {z | ξ ≤ ‖z - y‖ ∧ ‖z - y‖ < 2 * ξ ∧ ‖z - y‖ < R}

theorem measurableSet_oswAnnRel (U : Set PlanePoint) (hU : MeasurableSet U) (ξ R : ℝ) :
    MeasurableSet {p : PlanePoint × PlanePoint | p.2 ∈ U ∧ ξ ≤ ‖p.2 - p.1‖ ∧ ‖p.2 - p.1‖ < 2 * ξ ∧
      ‖p.2 - p.1‖ < R} := by
  have hf : Measurable fun p : PlanePoint × PlanePoint => ‖p.2 - p.1‖ := (measurable_snd.sub measurable_fst).norm
  exact (hU.preimage measurable_snd).inter ((measurableSet_le measurable_const hf).inter
    ((measurableSet_lt hf measurable_const).inter (measurableSet_lt hf measurable_const)))

theorem measurableSet_oswAnn (y : PlanePoint) (ξ R : ℝ) : MeasurableSet (oswAnn y ξ R) := by
  have := measurable_prodMk_left (x := y) (measurableSet_oswAnnRel univ MeasurableSet.univ ξ R)
  convert this using 1
  ext z; simp [oswAnn]

theorem measurable_measure_oswAnn (ν : Measure PlanePoint) [SFinite ν] {U : Set PlanePoint}
    (hU : MeasurableSet U) (ξ R : ℝ) : Measurable fun y => ν (U ∩ oswAnn y ξ R) := by
  have := measurable_measure_prodMk_left (ν := ν) (measurableSet_oswAnnRel U hU ξ R)
  convert this using 1
  funext y; congr 1

/-- The pairs `(x, y)` joined by a tube carrying `β` in the annulus `oswAnn y ξ R`. -/
def oswAnnPiece (ν : Measure PlanePoint) (n : ℕ) (ξ R β : ℝ) : Set (PlanePoint × PlanePoint) :=
  ⋃ τ ∈ oswTubeIdx n, (oswTube n τ ×ˢ oswTube n τ) ∩
    Prod.snd ⁻¹' {y | ENNReal.ofReal β ≤ ν (oswTube n τ ∩ oswAnn y ξ R)}

theorem measurableSet_oswAnnPiece (ν : Measure PlanePoint) [SFinite ν] (n : ℕ) (ξ R β : ℝ) :
    MeasurableSet (oswAnnPiece ν n ξ R β) :=
  Finset.measurableSet_biUnion _ fun τ _ =>
    ((measurableSet_oswTube n τ).prod (measurableSet_oswTube n τ)).inter
      ((measurableSet_le measurable_const (measurable_measure_oswAnn ν (measurableSet_oswTube n τ) ξ R)).preimage
        measurable_snd)

theorem side_sub_eq {n k : ℕ} (hk : k ≤ n) :
    FrostmanDyadic.side (n - k) = FrostmanDyadic.side n * 2 ^ k := by
  unfold FrostmanDyadic.side
  have h := pow_sub_mul_pow (1 / 2 : ℝ) hk
  have h2 : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
  calc (1 / 2 : ℝ) ^ (n - k) = (1 / 2) ^ (n - k) * ((1 / 2) ^ k * 2 ^ k) := by rw [h2, mul_one]
    _ = (1 / 2) ^ n * 2 ^ k := by rw [← mul_assoc, h]

/-- **One section of one annulus piece.** -/
theorem annulus_section_le {μ ν : Measure PlanePoint} {X Y : Set PlanePoint} {s C σ K : ℝ}
    (hS : OSWPairSetting μ ν X Y s C) {G : Set (PlanePoint × PlanePoint)} (hG : OSWGood μ ν X Y σ K G)
    (hK : 0 ≤ K) (hσ0 : 0 ≤ σ) (hσs : σ ≤ s) {n : ℕ} {ξ R β : ℝ}
    (hξ : 64 * FrostmanDyadic.side n ≤ ξ) (hR8 : R ≤ 8) (hβ : 0 < β) {E : Set (PlanePoint × PlanePoint)}
    (hE : E ⊆ G ∩ oswAnnPiece ν n ξ R β) (y : PlanePoint) :
    μ ((fun x => (x, y)) ⁻¹' E) ≤ ENNReal.ofReal (12 * 2 ^ s * 1536 ^ σ * C * K *
      FrostmanDyadic.side n ^ σ * R ^ (s - σ) / β) := by
  classical
  rcases ((fun x => (x, y)) ⁻¹' E).eq_empty_or_nonempty with hne | ⟨x₀, hx₀⟩
  · rw [hne, measure_empty]; exact zero_le
  set δ := FrostmanDyadic.side n with hδdef
  have hδ0 : 0 < δ := FrostmanDyadic.side_pos n
  have hδN : δ * (2 : ℝ) ^ n = 1 := osSide_mul_two_pow n
  have hξ0 : 0 < ξ := lt_of_lt_of_le (by positivity) hξ
  have hC0 : 0 ≤ C := zero_le_one.trans hS.one_le_C
  obtain ⟨hx₀G, hx₀P⟩ := hE hx₀
  have hyY : y ∈ Y := (hG.sub hx₀G).2
  have hyU : y ∈ oswUnitSq := hS.subY hyY
  -- the annulus is nonempty, so `ξ < R`
  obtain ⟨τ₀, -, -, hτ₀β⟩ : ∃ τ ∈ oswTubeIdx n, (x₀, y) ∈ oswTube n τ ×ˢ oswTube n τ ∧
      ENNReal.ofReal β ≤ ν (oswTube n τ ∩ oswAnn y ξ R) := by
    obtain ⟨τ, hτ, h1, h2⟩ := mem_iUnion₂.1 hx₀P
    exact ⟨τ, hτ, h1, h2⟩
  have hξR : ξ < R := by
    by_contra hc
    push Not at hc
    have : oswTube n τ₀ ∩ oswAnn y ξ R = ∅ := by
      ext z; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro _ hz; linarith [hz.1, hz.2.2]
    rw [this, measure_empty] at hτ₀β
    exact absurd (ENNReal.ofReal_pos.2 hβ) (not_lt.2 hτ₀β)
  -- the level `m = n − k` with `64/ξ ≤ 2^k < 128/ξ`
  obtain ⟨k, hk1, hk2⟩ := exists_two_pow_window (u := 64 / ξ) (by rw [lt_div_iff₀ hξ0]; linarith)
  have hkn : k ≤ n := by
    have h1 : (2 : ℝ) ^ k < 2 ^ (n + 1) := by
      calc (2 : ℝ) ^ k < 2 * (64 / ξ) := hk2
        _ ≤ 2 * (64 / (64 * δ)) := by gcongr
        _ = 2 ^ (n + 1) := by
          rw [show (64 : ℝ) / (64 * δ) = 2 ^ n by
            rw [div_eq_iff (by positivity)]; linear_combination -64 * hδN]
          ring
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
    omega
  set m := n - k with hmdef
  have hnm : n - m = k := by omega
  have hmn : m ≤ n := Nat.sub_le n k
  have hK64 : 64 / ξ ≤ (2 : ℝ) ^ (n - m) := by rw [hnm]; exact hk1
  have hK8 : 8 ≤ (2 : ℝ) ^ (n - m) := by
    rw [hnm]; refine le_trans ?_ hk1; rw [le_div_iff₀ hξ0]; linarith
  have hsm : FrostmanDyadic.side m = δ * 2 ^ k := side_sub_eq hkn
  have hd32 : 32 * δ ≤ ξ := by linarith
  -- tubes through `y` carrying `β`, and their groups
  set I := (oswTubeIdx n).filter fun τ => y ∈ oswTube n τ ∧ ENNReal.ofReal β ≤ ν (oswTube n τ ∩ oswAnn y ξ R)
  set g : Bool × (ℤ × ℤ) → Bool × (ℤ × ℤ) := fun τ => (τ.1, dyadicAncestor m n τ.2)
  set Γ := I.image g
  have hrep : ∀ γ, ∃ τ, γ ∈ Γ → τ ∈ I ∧ g τ = γ := by
    intro γ
    by_cases hγ : γ ∈ Γ
    · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hγ; exact ⟨τ, fun _ => ⟨hτ, rfl⟩⟩
    · exact ⟨γ, fun h => absurd h hγ⟩
  choose rep hrepI using hrep
  have hrepmem : ∀ γ ∈ Γ, rep γ ∈ oswTubeIdx n ∧ y ∈ oswTube n (rep γ) ∧
      ENNReal.ofReal β ≤ ν (oswTube n (rep γ) ∩ oswAnn y ξ R) := by
    intro γ hγ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (hrepI γ hγ).1
    exact ⟨h1, h2⟩
  -- (a) the number of groups
  have haux : ∀ z ∈ oswAnn y ξ R, ∀ S : Finset (Bool × (ℤ × ℤ)),
      (∀ γ ∈ S, γ ∈ Γ ∧ z ∈ oswTube n (rep γ)) → S.card ≤ 12 := by
    intro z hz S hSγ
    refine le_trans (Finset.card_le_card fun γ hγ => ?_)
      (card_oswTube_pair_groups_le (z := z) hyU hd32 hz.1 hK64 hK8)
    obtain ⟨hγΓ, hzγ⟩ := hSγ γ hγ
    obtain ⟨hI, hgγ⟩ := hrepI γ hγΓ
    obtain ⟨hidx, hyγ, -⟩ := hrepmem γ hγΓ
    exact Finset.mem_image.2 ⟨rep γ, Finset.mem_filter.2 ⟨hidx, hyγ, hzγ⟩, hgγ⟩
  have hover := sum_measure_inter_le_of_overlap ν Γ (fun γ => oswTube n (rep γ))
    (fun γ _ => measurableSet_oswTube n _) (measurableSet_oswAnn y ξ R) 12
    (fun z hz => haux z hz _ fun γ hγ => by simp only [Finset.mem_filter] at hγ; exact hγ)
  have hlowΓ : (Γ.card : ℝ≥0∞) * ENNReal.ofReal β ≤ ∑ γ ∈ Γ, ν (oswTube n (rep γ) ∩ oswAnn y ξ R) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun γ hγ => (hrepmem γ hγ).2.2
  have hann : ν (oswAnn y ξ R) ≤ ENNReal.ofReal (C * (2 * ξ) ^ s) := by
    refine (measure_mono fun z hz => ?_).trans (hS.frostν y (2 * ξ) (by positivity))
    rw [Metric.mem_ball, dist_eq_norm]; exact hz.2.1
  have hA : (Γ.card : ℝ≥0∞) * ENNReal.ofReal β ≤ (12 : ℕ) * ENNReal.ofReal (C * (2 * ξ) ^ s) :=
    hlowΓ.trans (hover.trans (by gcongr))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hA
  -- (b) the section lies in the group pin tubes
  set ρ := 12 * FrostmanDyadic.side m
  have hρ : 0 < ρ := by have := FrostmanDyadic.side_pos m; positivity
  have hsub : (fun x => (x, y)) ⁻¹' E ⊆ ⋃ γ ∈ Γ,
      pinLineTube y (chartDir (rep γ).1 ((rep γ).2.1 * δ)) ρ ∩ (fun x => (x, y)) ⁻¹' G := by
    intro x hx
    obtain ⟨hxG, hxP⟩ := hE hx
    obtain ⟨τ, hτ, ⟨hxτ, hyτ⟩, hβτ⟩ := mem_iUnion₂.1 hxP
    have hτI : τ ∈ I := Finset.mem_filter.2 ⟨hτ, hyτ, hβτ⟩
    have hγ : g τ ∈ Γ := Finset.mem_image_of_mem g hτI
    obtain ⟨-, hg⟩ := hrepI (g τ) hγ
    have hc : τ.1 = (rep (g τ)).1 := (congrArg Prod.fst hg).symm
    have hanc : dyadicAncestor m n τ.2 = dyadicAncestor m n (rep (g τ)).2 := (congrArg Prod.snd hg).symm
    have hxU : x ∈ oswUnitSq := hS.subX (hG.sub hxG).1
    exact mem_iUnion₂.2 ⟨g τ, hγ,
      oswTube_ancestor_subset hmn hc hanc (hrepmem _ hγ).2.1 ⟨hxτ, hxU⟩, hxG⟩
  have hB : μ ((fun x => (x, y)) ⁻¹' E) ≤ ENNReal.ofReal (Γ.card * (K * ρ ^ σ)) := by
    calc μ ((fun x => (x, y)) ⁻¹' E)
        ≤ ∑ γ ∈ Γ, μ (pinLineTube y (chartDir (rep γ).1 ((rep γ).2.1 * δ)) ρ ∩ (fun x => (x, y)) ⁻¹' G) :=
          (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _γ ∈ Γ, ENNReal.ofReal (K * ρ ^ σ) :=
          Finset.sum_le_sum fun γ _ => hG.bwd y _ (norm_chartDir _ _) ρ hρ
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine hB.trans (ENNReal.ofReal_le_ofReal ?_)
  -- real arithmetic
  have hρle : ρ ≤ 1536 * δ / ξ := by
    show 12 * FrostmanDyadic.side m ≤ _
    rw [hsm]
    have : (2 : ℝ) ^ k ≤ 128 / ξ := by have := hk2; linarith [show 2 * (64 / ξ) = 128 / ξ by ring]
    calc 12 * (δ * 2 ^ k) ≤ 12 * (δ * (128 / ξ)) := by gcongr
      _ = 1536 * δ / ξ := by ring
  have hρσ : ρ ^ σ ≤ 1536 ^ σ * δ ^ σ / ξ ^ σ := by
    calc ρ ^ σ ≤ (1536 * δ / ξ) ^ σ := Real.rpow_le_rpow hρ.le hρle hσ0
      _ = _ := by rw [Real.div_rpow (by positivity) hξ0.le, Real.mul_rpow (by norm_num) hδ0.le]
  have h2ξ : (2 * ξ) ^ s = 2 ^ s * ξ ^ s := Real.mul_rpow (by norm_num) hξ0.le
  have hξsσ : ξ ^ s / ξ ^ σ ≤ R ^ (s - σ) := by
    rw [← Real.rpow_sub hξ0]
    exact Real.rpow_le_rpow hξ0.le hξR.le (by linarith)
  have hΓ : (Γ.card : ℝ) ≤ 12 * (C * (2 * ξ) ^ s) / β := by push_cast at hA; rw [le_div_iff₀ hβ]; linarith
  have hξσ : 0 < ξ ^ σ := Real.rpow_pos_of_pos hξ0 σ
  have hδσ : 0 ≤ δ ^ σ := Real.rpow_nonneg hδ0.le σ
  have hKρ : 0 ≤ K * ρ ^ σ := mul_nonneg hK (Real.rpow_nonneg hρ.le σ)
  calc (Γ.card : ℝ) * (K * ρ ^ σ) ≤ 12 * (C * (2 * ξ) ^ s) / β * (K * (1536 ^ σ * δ ^ σ / ξ ^ σ)) := by
        gcongr
    _ = 12 * 2 ^ s * 1536 ^ σ * C * K * δ ^ σ * (ξ ^ s / ξ ^ σ) / β := by rw [h2ξ]; field_simp
    _ ≤ 12 * 2 ^ s * 1536 ^ σ * C * K * δ ^ σ * R ^ (s - σ) / β := by
        gcongr

/-- A distance in `[ξ₀, 2^J ξ₀)` lies in one dyadic annulus `[2^j ξ₀, 2^{j+1} ξ₀)`, `j < J`. -/
theorem exists_dyadic_annulus {ξ₀ d : ℝ} (hd : ξ₀ ≤ d) : ∀ {J : ℕ}, d < 2 ^ J * ξ₀ →
    ∃ j < J, 2 ^ j * ξ₀ ≤ d ∧ d < 2 * (2 ^ j * ξ₀)
  | 0, h => by rw [pow_zero, one_mul] at h; linarith
  | J + 1, h => by
    by_cases hJ : d < 2 ^ J * ξ₀
    · obtain ⟨j, hj, h1, h2⟩ := exists_dyadic_annulus hd hJ
      exact ⟨j, by omega, h1, h2⟩
    · push Not at hJ
      refine ⟨J, by omega, hJ, ?_⟩
      rw [pow_succ] at h; linarith

/-- **The annulus bound.** Pairs of `G` joined by a tube carrying `b'` within distance `R` of `y` have
`(μ × ν)`-measure at most `J · 12·2^s·1536^σ C K 2^{-nσ} R^{s−σ}/(b'/(2J))`, when the balls of radius `ξ₀` carry at
most `b'/2` and `R ≤ 2^J ξ₀`. -/
theorem annulus_bound {μ ν : Measure PlanePoint} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X Y : Set PlanePoint} {s C σ K : ℝ}
    (hS : OSWPairSetting μ ν X Y s C) {G : Set (PlanePoint × PlanePoint)} (hG : OSWGood μ ν X Y σ K G)
    (hK : 0 ≤ K) (hσ0 : 0 ≤ σ) (hσs : σ ≤ s) {n J : ℕ} {ξ₀ R b' : ℝ} (hJ : 0 < J)
    (hξ₀ : 64 * FrostmanDyadic.side n ≤ ξ₀) (hR : R ≤ 2 ^ J * ξ₀) (hR8 : R ≤ 8) (hb' : 0 < b')
    (hball : ∀ y, ν (Metric.ball y ξ₀) ≤ ENNReal.ofReal (b' / 2)) {H : Set (PlanePoint × PlanePoint)}
    (hH : MeasurableSet H)
    (hpt : ∀ p ∈ H, p ∈ G ∧ ∃ τ ∈ oswTubeIdx n, p.1 ∈ oswTube n τ ∧ p.2 ∈ oswTube n τ ∧
      ENNReal.ofReal b' ≤ ν (oswTube n τ ∩ Metric.ball p.2 R)) :
    μ.prod ν H ≤ ENNReal.ofReal (J * (12 * 2 ^ s * 1536 ^ σ * C * K * FrostmanDyadic.side n ^ σ *
      R ^ (s - σ) / (b' / (2 * J)))) := by
  set β := b' / (2 * J) with hβdef
  have hJR : (0 : ℝ) < J := Nat.cast_pos.2 hJ
  have hβ : 0 < β := by positivity
  have hξ0 : 0 < ξ₀ := lt_of_lt_of_le (by have := FrostmanDyadic.side_pos n; positivity) hξ₀
  have hcover : H ⊆ ⋃ j ∈ Finset.range J, oswAnnPiece ν n (2 ^ j * ξ₀) R β := by
    rintro ⟨x, y⟩ hp
    obtain ⟨-, τ, hτ, hxτ, hyτ, hb'τ⟩ := hpt _ hp
    suffices ∃ j < J, ENNReal.ofReal β ≤ ν (oswTube n τ ∩ oswAnn y (2 ^ j * ξ₀) R) by
      obtain ⟨j, hj, hβj⟩ := this
      exact mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, mem_iUnion₂.2 ⟨τ, hτ, ⟨hxτ, hyτ⟩, hβj⟩⟩
    by_contra hcon
    push Not at hcon
    have hsub : oswTube n τ ∩ Metric.ball y R ⊆ Metric.ball y ξ₀ ∪
        ⋃ j ∈ Finset.range J, oswTube n τ ∩ oswAnn y (2 ^ j * ξ₀) R := by
      rintro z ⟨hzτ, hz⟩
      rw [Metric.mem_ball, dist_eq_norm] at hz
      by_cases hz0 : ‖z - y‖ < ξ₀
      · left; rw [Metric.mem_ball, dist_eq_norm]; exact hz0
      · push Not at hz0
        obtain ⟨j, hj, h1, h2⟩ := exists_dyadic_annulus hz0 (lt_of_lt_of_le hz hR)
        exact Or.inr (mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, hzτ, h1, h2, hz⟩)
    have hlt : ∑ j ∈ Finset.range J, ν (oswTube n τ ∩ oswAnn y (2 ^ j * ξ₀) R) <
        ∑ _j ∈ Finset.range J, ENNReal.ofReal β :=
      ENNReal.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 hJ⟩ fun j hj => hcon j (Finset.mem_range.1 hj)
    have hsumβ : ∑ _j ∈ Finset.range J, ENNReal.ofReal β = ENNReal.ofReal (b' / 2) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1; rw [hβdef]; field_simp
    have h1 : ν (oswTube n τ ∩ Metric.ball y R) < ENNReal.ofReal b' := by
      calc ν (oswTube n τ ∩ Metric.ball y R)
          ≤ ν (Metric.ball y ξ₀) + ∑ j ∈ Finset.range J, ν (oswTube n τ ∩ oswAnn y (2 ^ j * ξ₀) R) :=
            (measure_mono hsub).trans ((measure_union_le _ _).trans (by gcongr; exact measure_biUnion_finset_le _ _))
        _ < ENNReal.ofReal (b' / 2) + ∑ _j ∈ Finset.range J, ENNReal.ofReal β :=
            ENNReal.add_lt_add_of_le_of_lt (measure_ne_top _ _) (hball y) hlt
        _ = ENNReal.ofReal (b' / 2) + ENNReal.ofReal (b' / 2) := by rw [hsumβ]
        _ = ENNReal.ofReal b' := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    exact absurd hb'τ (not_le.2 h1)
  obtain ⟨j, hj, hpiece⟩ := exists_finite_piece (μ.prod ν) hJ _ hcover
  have hEm : MeasurableSet (H ∩ oswAnnPiece ν n (2 ^ j * ξ₀) R β) :=
    hH.inter (measurableSet_oswAnnPiece ν n _ R β)
  obtain ⟨y, hy⟩ := exists_section_ge μ ν hEm
  have hξj : 64 * FrostmanDyadic.side n ≤ 2 ^ j * ξ₀ :=
    hξ₀.trans (le_mul_of_one_le_left hξ0.le (one_le_pow₀ (by norm_num)))
  have hsec := annulus_section_le hS hG hK hσ0 hσs hξj hR8 hβ
    (E := H ∩ oswAnnPiece ν n (2 ^ j * ξ₀) R β) (fun p hp => ⟨(hpt p hp.1).1, hp.2⟩) y
  calc μ.prod ν H ≤ J * μ.prod ν (H ∩ oswAnnPiece ν n (2 ^ j * ξ₀) R β) := hpiece
    _ ≤ J * ENNReal.ofReal (12 * 2 ^ s * 1536 ^ σ * C * K * FrostmanDyadic.side n ^ σ * R ^ (s - σ) / β) := by
        gcongr; exact hy.trans hsec
    _ = _ := by rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

end Kolmogorov.PointToSet
