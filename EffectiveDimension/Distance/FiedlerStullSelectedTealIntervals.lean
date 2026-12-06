/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullProfileLemmas
import EffectiveDimension.Distance.FiedlerStullTheorem32
import EffectiveDimension.Distance.ProfilePartitionFloor

/-!
# The selected teal intervals of Fiedler–Stull (2309.11701v1)

Observation 24 and Lemmas 25–26 concern real endpoints of the continuous
precision profile. The two crossings defining the selected left endpoint
are actual greatest crossings, not assumed baseline inequalities.

The absence of a doubling yellow suffix implies a strict profile gap
on the upper half of the interval. Compactness and the intermediate
value theorem give the greatest crossings and the two baselines.
The dimension-dependent bound uses the existing affine interpolation
lemmas and the algebra of Lemma 26.
-/

namespace Kolmogorov.PointToSet

open Set
open scoped ENNReal
open EffectiveDimension.Distance.ProfilePartitionInteger

noncomputable section

/-- The selected teal branch of the partition in Fiedler–Stull
(arXiv:2309.11701v1), p. 17, equations (10)–(11). There is no doubling
yellow suffix, and the left endpoint is the maximum of the greatest
nonnegative crossings strictly before b of the two specified baselines. -/
def FS2309SelectedTeal (f : ℝ → ℝ) (d D a b : ℝ) : Prop :=
  0 ≤ a ∧ a < b ∧
  (∀ u : ℝ, b/2 ≤ u → u < b → ¬ Yellow f u b) ∧
  ∃ t t' : ℝ,
    IsGreatest {u : ℝ | 0 ≤ u ∧ u < b ∧
      f b = f u + (d*b-(d+1-D)*u)/D} t ∧
    IsGreatest {u : ℝ | 0 ≤ u ∧ u < b ∧
      f b = f u + (b-u)} t' ∧ a = max t t'

-- If the upper half has no yellow suffix, the adjusted profile is
-- strictly greater there than its value at the right endpoint.
private theorem noYellowSuffix_strict {f : ℝ → ℝ} (hf : Continuous f)
    {b : ℝ} (h : ∀ u : ℝ, b/2 ≤ u → u < b → ¬ Yellow f u b)
    {u : ℝ} (hu : b/2 ≤ u) (hub : u < b) :
    f b - b < f u - u := by
  by_contra! hn
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨u, le_rfl, hub.le⟩ : (Icc u b).Nonempty)
    (hf.sub continuous_id).continuousOn
  rcases lt_or_eq_of_le hm.2 with hmb | hmb
  · apply h m (hu.trans hm.1) hmb
    intro v hv
    exact hmin ⟨hm.1.trans hv.1, hv.2⟩
  · apply h u hu hub
    intro v hv
    have hh := hmin hv
    change f m - m ≤ f v - v at hh
    rw [hmb] at hh
    exact hn.trans hh

private theorem upperHalf_crossing_le {g : ℝ → ℝ} {v b t : ℝ}
    (hupper : ∀ s : ℝ, b/2 ≤ s → s < b → v < g s)
    (ht : IsGreatest {s : ℝ | 0 ≤ s ∧ s < b ∧ v = g s} t) :
    t ≤ b/2 := by
  by_contra! hn
  have hh := hupper t hn.le ht.1.2.1
  exact hh.ne ht.1.2.2

-- Restrict the crossing set to the compact lower half. The strict
-- upper-half inequality excludes the potentially nonclosed endpoint b.
private theorem greatest_crossing_of_signs {g : ℝ → ℝ} (hg : Continuous g)
    {v b : ℝ} (hb : 0 < b) (hstart : g 0 < v)
    (hupper : ∀ s : ℝ, b/2 ≤ s → s < b → v < g s) :
    ∃ t, IsGreatest {s : ℝ | 0 ≤ s ∧ s < b ∧ v = g s} t := by
  have hhalf : b/2 < b := by linarith
  have hmiddle := hupper (b/2) le_rfl hhalf
  let K : Set ℝ := Icc 0 (b/2) ∩ {s : ℝ | v = g s}
  have hclosed : IsClosed K :=
    isClosed_Icc.inter (isClosed_eq continuous_const hg)
  have hK : IsCompact K :=
    isCompact_Icc.of_isClosed_subset hclosed (fun _ hs => hs.1)
  have hne : K.Nonempty := by
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc
      (show (0 : ℝ) ≤ b/2 by linarith) hg.continuousOn
      (show v ∈ Icc (g 0) (g (b/2)) from ⟨hstart.le, hmiddle.le⟩)
    exact ⟨s, hs, he.symm⟩
  have hset : {s : ℝ | 0 ≤ s ∧ s < b ∧ v = g s} = K := by
    ext s
    constructor
    · rintro ⟨hs0, hsb, he⟩
      have hsh : s ≤ b/2 := by
        by_contra! hn
        exact (hupper s hn.le hsb).ne he
      exact ⟨⟨hs0, hsh⟩, he⟩
    · rintro ⟨hs, he⟩
      exact ⟨hs.1, hs.2.trans_lt hhalf, he⟩
  rw [hset]
  obtain ⟨t, ht, hmax⟩ := hK.exists_isMaxOn hne
    (continuous_id : Continuous (fun s : ℝ => s)).continuousOn
  exact ⟨t, ht, fun _ hs => hmax hs⟩

-- After the greatest crossing a negative gap would force a later
-- zero, by continuity and the strictly positive value at the midpoint.
private theorem greatest_crossing_tail {g : ℝ → ℝ} (hg : Continuous g)
    {v b t : ℝ} (hb : 0 < b)
    (hupper : ∀ s : ℝ, b/2 ≤ s → s < b → v < g s)
    (hright : v ≤ g b)
    (ht : IsGreatest {s : ℝ | 0 ≤ s ∧ s < b ∧ v = g s} t) :
    ∀ s ∈ Icc t b, v ≤ g s := by
  intro s hs
  by_cases hsh : b/2 ≤ s
  · rcases lt_or_eq_of_le hs.2 with hsb | hsb
    · exact (hupper s hsh hsb).le
    · simpa only [hsb] using hright
  · by_contra! hn
    have htEq : v = g t := ht.1.2.2
    have hts : t < s := by
      refine lt_of_le_of_ne hs.1 ?_
      intro he
      have hEq : v = g s := htEq.trans (congrArg g he)
      exact hn.ne hEq.symm
    have hhalf : b/2 < b := by linarith
    obtain ⟨w, hw, he⟩ := intermediate_value_Icc
      (le_of_not_ge hsh) hg.continuousOn
      (show v ∈ Icc (g s) (g (b/2)) from
        ⟨hn.le, (hupper (b/2) le_rfl hhalf).le⟩)
    have hmem : w ∈ {s : ℝ | 0 ≤ s ∧ s < b ∧ v = g s} :=
      ⟨ht.1.1.trans (hs.1.trans hw.1), hw.2.trans_lt hhalf, he.symm⟩
    exact (not_lt_of_ge (ht.2 hmem)) (hts.trans_le hw.1)

private theorem tilted_upperHalf {f : ℝ → ℝ} (hf : Continuous f)
    {d D b : ℝ} (hd : 1 < d) (hdD : d ≤ D)
    (h : ∀ u : ℝ, b/2 ≤ u → u < b → ¬ Yellow f u b) :
    ∀ s : ℝ, b/2 ≤ s → s < b →
      f b < f s + (d*b-(d+1-D)*s)/D := by
  intro s hs hsb
  have hstrict := noYellowSuffix_strict hf h hs hsb
  have hline := fiedlerStull_lemma25_algebra hd hdD
    (show b ≤ 2*s by linarith) hsb.le
  linarith only [hstrict, hline]

private theorem unit_upperHalf {f : ℝ → ℝ} (hf : Continuous f)
    {b : ℝ} (h : ∀ u : ℝ, b/2 ≤ u → u < b → ¬ Yellow f u b) :
    ∀ s : ℝ, b/2 ≤ s → s < b → f b < f s + (b-s) := by
  intro s hs hsb
  have hh := noYellowSuffix_strict hf h hs hsb
  linarith only [hh]

-- The upper bound D ≤ 2 gives the explicit positive lower bound
-- (D-1)b/2 for the gap at the right endpoint of the tilted baseline.
private theorem tilted_right_gap {d D b : ℝ}
    (hd : 1 < d) (hdD : d ≤ D) (hD : D ≤ 2) (hb : 0 < b) :
    0 < (d*b-(d+1-D)*b)/D := by
  have hDpos : 0 < D := by linarith
  have hnum : 0 < (D-1)*b := mul_pos (by linarith) hb
  have hden : D * ((D-1)*b/2) ≤ (D-1)*b := by
    have hprod := mul_le_mul_of_nonneg_right hD (show 0 ≤ (D-1)*b/2 by
      linarith only [hnum])
    linarith only [hprod]
  have hbound : (D-1)*b/2 ≤ (d*b-(d+1-D)*b)/D := by
    apply (le_div_iff₀ hDpos).mpr
    nlinarith only [hden]
  exact lt_of_lt_of_le (by linarith only [hnum]) hbound

/-- Conditional greatest-crossing construction accompanying Observation 24
and Lemma 25 (Fiedler–Stull, arXiv:2309.11701v1, pp. 17–18).
For fixed data, at every sufficiently large right endpoint in the no-yellow
branch both greatest crossings exist and select a genuine real interval.
This complements fiedlerStull2309_observation24, which gives an
unconditional tilted crossing with a parameter-uniform threshold. -/
theorem fs2309_selectedTeal_exists (A : Set ℕ) (y : PlanePoint)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD : D ≤ 2)
    (hlo : ENNReal.ofReal d ≤
      (staticPointDimensions (euclideanPresentation 2) A y).1) :
    let f := rinterpolate (pinnedDistancePrecisionProfile A y)
    ∃ R : ℝ, ∀ b : ℝ, R ≤ b →
      (∀ u : ℝ, b/2 ≤ u → u < b → ¬ Yellow f u b) →
      ∃ a, FS2309SelectedTeal f d D a b := by
  let F := pinnedDistancePrecisionProfile A y
  let f := rinterpolate F
  change ∃ R : ℝ, ∀ b : ℝ, R ≤ b →
    (∀ u : ℝ, b/2 ≤ u → u < b → ¬ Yellow f u b) →
    ∃ a, FS2309SelectedTeal f d D a b
  let γ : ℝ := (d-1)/2
  have hγ : 0 < γ := by dsimp only [γ]; linarith
  have hγhi : γ ≤ 1/2 := by dsimp only [γ]; linarith
  obtain ⟨N, hN⟩ := dim_lower_eventually A y (show 0 ≤ d by linarith) hlo γ hγ
  have hf : Continuous f := continuous_rinterpolate F
  have hmono : Monotone F := pinnedDistancePrecisionProfile_monotone A y
  refine ⟨max ((N : ℝ)+1) ((F 0+2)/γ+1), ?_⟩
  intro b hb hNo
  have hbN : (N : ℝ)+1 ≤ b := (le_max_left _ _).trans hb
  have hb0 : 0 < b := by linarith only [hbN, Nat.cast_nonneg (α := ℝ) N]
  have hNb : N ≤ ⌊b⌋₊ := Nat.le_floor (by linarith only [hbN])
  have hfloor : b-1 ≤ (⌊b⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one b]
  have hlow : (d-γ)*(⌊b⌋₊ : ℝ) ≤ F ⌊b⌋₊ := hN _ hNb
  have hfine : F ⌊b⌋₊ ≤ f b := floor_le_rinterpolate hmono hb0.le
  have hγid : d-γ = 1+γ := by dsimp only [γ]; ring
  rw [hγid] at hlow
  have hmul := mul_le_mul_of_nonneg_left hfloor (show 0 ≤ 1+γ by positivity)
  have hlarge : (F 0+2)/γ < b := by
    have hh := (le_max_right ((N : ℝ)+1) ((F 0+2)/γ+1)).trans hb
    linarith only [hh]
  have hC := (div_lt_iff₀ hγ).mp hlarge
  have hf0 : f 0 = F 0 := by
    simpa only [Nat.cast_zero] using rinterpolate_natCast F 0
  have hstart : f 0 + b < f b := by
    rw [hf0]
    nlinarith only [hγhi, hmul, hC, hlow, hfine]
  have hG0 : (d*b-(d+1-D)*0)/D ≤ b := by
    apply (div_le_iff₀ (show 0 < D by linarith)).mpr
    have hp := mul_le_mul_of_nonneg_right hdD hb0.le
    simp only [mul_zero, sub_zero]
    simpa only [mul_comm D b] using hp
  have hstartG : f 0 + (d*b-(d+1-D)*0)/D < f b := by
    linarith only [hG0, hstart]
  have hG : Continuous (fun s : ℝ => f s + (d*b-(d+1-D)*s)/D) := by
    fun_prop
  have hU : Continuous (fun s : ℝ => f s + (b-s)) := by
    fun_prop
  obtain ⟨t, ht⟩ := greatest_crossing_of_signs hG hb0 hstartG
    (tilted_upperHalf hf hd hdD hNo)
  obtain ⟨t', ht'⟩ := greatest_crossing_of_signs hU hb0
    (show f 0 + (b-0) < f b by simpa only [sub_zero] using hstart)
    (unit_upperHalf hf hNo)
  exact ⟨max t t',
    ht.1.1.trans (le_max_left _ _),
    max_lt ht.1.2.1 ht'.1.2.1, hNo, t, t', ht, ht', rfl⟩

/-- Lemma 25 and the preceding selection rule (Fiedler–Stull,
arXiv:2309.11701v1, pp. 17–18). The selected left endpoint is at most
half the right endpoint, and both the unit-slope teal and tilted
baselines hold throughout the selected interval. -/
theorem fs2309_lemma25 {f : ℝ → ℝ} (hf : Continuous f)
    {d D a b : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD : D ≤ 2)
    (h : FS2309SelectedTeal f d D a b) :
    a ≤ b/2 ∧ Teal f a b ∧
      ∀ s ∈ Set.Icc a b, f b ≤ f s + (d*b-(d+1-D)*s)/D := by
  rcases h with ⟨ha, hab, hNo, t, t', ht, ht', hmax⟩
  have hb : 0 < b := ha.trans_lt hab
  have hG := tilted_upperHalf hf hd hdD hNo
  have hU := unit_upperHalf hf hNo
  have hg : Continuous (fun s : ℝ => f s + (d*b-(d+1-D)*s)/D) := by
    fun_prop
  have hu : Continuous (fun s : ℝ => f s + (b-s)) := by
    fun_prop
  have htHalf := upperHalf_crossing_le hG ht
  have ht'Half := upperHalf_crossing_le hU ht'
  have hbG : f b ≤ f b + (d*b-(d+1-D)*b)/D := by
    linarith only [tilted_right_gap hd hdD hD hb]
  have hbU : f b ≤ f b + (b-b) := by rw [sub_self, add_zero]
  have htailG := greatest_crossing_tail hg hb hG hbG ht
  have htailU := greatest_crossing_tail hu hb hU hbU ht'
  have hta : t ≤ a := by rw [hmax]; exact le_max_left _ _
  have ht'a : t' ≤ a := by rw [hmax]; exact le_max_right _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hmax]
    exact max_le htHalf ht'Half
  · intro s hs
    have hh := htailU s ⟨ht'a.trans hs.1, hs.2⟩
    change f b - b ≤ f s - s
    linarith only [hh]
  · intro s hs
    exact htailG s ⟨hta.trans hs.1, hs.2⟩

/-- Lemma 26 (Fiedler–Stull, arXiv:2309.11701v1, pp. 18–20).
For the actual selected teal intervals, the dimension strips force the
lower endpoint to be at least (c-ε)b; the strict algebraic gap c₂<c
also forces c₂ b+1 ≤ a, uniformly for large right endpoints.
This includes the boundary D=2. -/
theorem fs2309_lemma26 (A : Set ℕ) (y : PlanePoint)
    {d D : ℝ} (hd : 1 < d) (hdD : d ≤ D) (hD : D ≤ 2)
    (hlo : ENNReal.ofReal d ≤
      (staticPointDimensions (euclideanPresentation 2) A y).1)
    (hhi : (staticPointDimensions (euclideanPresentation 2) A y).2 ≤
      ENNReal.ofReal D) :
    let f := rinterpolate (pinnedDistancePrecisionProfile A y)
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ a b : ℝ, R ≤ b →
      FS2309SelectedTeal f d D a b →
      (fiedlerStullC d D - ε)*b ≤ a ∧
      fiedlerStullC2 d D*b + 1 ≤ a := by
  let F := pinnedDistancePrecisionProfile A y
  let f := rinterpolate F
  change ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ a b : ℝ, R ≤ b →
    FS2309SelectedTeal f d D a b →
    (fiedlerStullC d D - ε)*b ≤ a ∧ fiedlerStullC2 d D*b + 1 ≤ a
  intro ε hε
  have hgap := fiedlerStullC2_lt_C hd hdD hD
  let κ := min ε ((fiedlerStullC d D-fiedlerStullC2 d D)/2)
  have hκ : 0 < κ := lt_min hε (by linarith only [hgap])
  have hκε : κ ≤ ε := min_le_left _ _
  have hκgap : κ ≤ (fiedlerStullC d D-fiedlerStullC2 d D)/2 := min_le_right _ _
  obtain ⟨γ, hγ, halgebra⟩ := fiedlerStull_lemma26_algebra hd hdD hκ
  let δ := min γ (d/2)
  have hδ : 0 < δ := lt_min hγ (by linarith)
  have hδγ : δ ≤ γ := min_le_left _ _
  have hδd : δ < d :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨c, hc, hs⟩ := fiedlerStull_profile_strips A y hδ hδd hdD hlo hhi
  have hreal : ∀ x : ℝ, 0 ≤ x →
      (d-δ)*x-c ≤ f x ∧ f x ≤ (D+δ)*x+c := by
    intro x hx
    constructor
    · simpa only [sub_eq_add_neg] using
        rinterpolate_affine_le (F := F) (m := d-δ) (c := -c)
          (fun n => by simpa only [sub_eq_add_neg] using (hs n).1) hx
    · exact rinterpolate_le_affine (F := F) (m := D+δ) (c := c)
        (fun n => (hs n).2) hx
  obtain ⟨B, hB⟩ := halgebra c hc
  let σ := fiedlerStullC d D-κ-fiedlerStullC2 d D
  have hσ : 0 < σ := by dsimp only [σ]; linarith only [hgap, hκgap]
  refine ⟨max B (1/σ), ?_⟩
  intro a b hb hselected
  have ha : 0 ≤ a := hselected.1
  have hab : a < b := hselected.2.1
  have hb0 : 0 ≤ b := ha.trans hab.le
  have h25 := fs2309_lemma25 (continuous_rinterpolate F) hd hdD hD hselected
  have hbase : f b ≤ f a + (d*b-(d+1-D)*a)/D :=
    h25.2.2 a ⟨le_rfl, hab.le⟩
  have hFa : f a ≤ (D+γ)*a+c := by
    have hm := mul_le_mul_of_nonneg_right hδγ ha
    have hh := (hreal a ha).2
    nlinarith only [hm, hh]
  have hFb : (d-γ)*b-c ≤ f b := by
    have hm := mul_le_mul_of_nonneg_right hδγ hb0
    have hh := (hreal b hb0).1
    nlinarith only [hm, hh]
  have hmain := hB a b (f a) (f b) ha ((le_max_left _ _).trans hb)
    hFa hFb hbase
  constructor
  · have hm := mul_le_mul_of_nonneg_right hκε hb0
    nlinarith only [hm, hmain]
  · have hlarge : 1/σ ≤ b := (le_max_right _ _).trans hb
    have hm := (div_le_iff₀ hσ).mp hlarge
    dsimp only [σ] at hm
    nlinarith only [hm, hmain]

end

end Kolmogorov.PointToSet
