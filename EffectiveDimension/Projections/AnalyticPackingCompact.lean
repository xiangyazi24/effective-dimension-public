/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.PackingUniformCore
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Analytic sets have compact subsets of nearly full packing dimension

If `E` is an analytic subset of a separable metric space with a computable presentation and
`s < dimP E`, then `E` contains a compact set `K` with `s ≤ dimP K`. Consequently packing
dimension of analytic sets is inner regular with respect to compact sets.

This is the dimension form of the theorem of Joyce and Preiss (1995) that Stull cites as
Theorem 1(3),(4) in *Optimal Oracles for Point-to-Set Principles* (arXiv:2101.11152v2) for
Lemma 40. Only the dimension form is needed there, and it has a short direct proof, which is
the one given here (the finite positive packing measure statement is not needed):

1. `le_upperBoxDimension_of_frequently_separated`: many separated points at infinitely many
   scales bound the upper box dimension from below.
2. `le_metricPackingDimension_of_locally_separated`: a compact set in which every relative
   ball has such separated points has packing dimension at least `s` (Baire category plus the
   modified upper box description of packing dimension).
3. Suslin tree: write `E = f(ℕ^ℕ)`. Call a cylinder big if its image has packing dimension
   above `s`. Inside a big cylinder, the points all of whose further cylinders are big still
   have packing dimension above `s` (the rest is a countable union of small images), so they
   contain many separated points at arbitrarily fine scales; short cylinders around their codes
   are big and have small images. Iterating gives a finitely branching tree whose set of branches
   is compact and whose image has separated points in every relative ball.
-/

namespace Kolmogorov.PointToSet

open Filter Set Metric
open scoped ENNReal NNReal Topology

noncomputable section

private theorem apc_dyadic_succ (k : ℕ) : dyadicRadius (k + 1) = dyadicRadius k / 2 := by
  unfold dyadicRadius; rw [pow_succ]; ring

private theorem apc_dyadic_anti {a b : ℕ} (h : a ≤ b) : dyadicRadius b ≤ dyadicRadius a := by
  unfold dyadicRadius
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

section Box

variable {X : Type*} [MetricSpace X]

/-- A covering-number lower bound `2 ^ (t k) ≤ q k` bounds the projected logarithmic rate at
order `k` from below by `t`. -/
theorem le_toENNReal_pressureRate_of_two_rpow_le {q : ℕ → ℝ≥0∞} {t : ℝ≥0} {k : ℕ}
    (hk : k ≠ 0) (hq : ENNReal.ofReal (2 ^ ((t : ℝ) * k)) ≤ q k) :
    (t : ℝ≥0∞) ≤ (pressureRate q k).toENNReal := by
  have hlog : (((t : ℝ) * k * Real.log 2 : ℝ) : EReal) ≤ ENNReal.log (q k) := by
    refine le_of_eq_of_le ?_ (ENNReal.log_le_log hq)
    rw [ENNReal.log_ofReal_of_pos (Real.rpow_pos_of_pos two_pos _), Real.log_rpow two_pos]
  have hrate : ((t : ℝ) : EReal) ≤ pressureRate q k := by
    rw [pressureRate, ite_eq_right hk, pressureLog]
    calc ((t : ℝ) : EReal)
        = (((t : ℝ) * k * Real.log 2 : ℝ) : EReal) * (((Real.log 2)⁻¹ : ℝ) : EReal) *
            (((k : ℝ)⁻¹ : ℝ) : EReal) := by
          rw [← EReal.coe_mul, ← EReal.coe_mul]
          congr 1
          have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
          have hn : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
          field_simp
      _ ≤ ENNReal.log (q k) * (((Real.log 2)⁻¹ : ℝ) : EReal) * (((k : ℝ)⁻¹ : ℝ) : EReal) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlog ?_) ?_
          · exact EReal.coe_nonneg.mpr (inv_nonneg.mpr (Real.log_nonneg (by norm_num)))
          · exact EReal.coe_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg k))
  calc (t : ℝ≥0∞) = (((t : ℝ) : EReal)).toENNReal := by simp
    _ ≤ (pressureRate q k).toENNReal := EReal.toENNReal_le_toENNReal hrate

/-- **Separated points bound upper box dimension from below.** If at infinitely many scales `k`
the set `Z` contains at least `2 ^ (s k)` points that are pairwise more than `2⁻⁽ᵏ⁺²⁾` apart, then
`s ≤ dim_B⁺ Z`. -/
theorem le_upperBoxDimension_of_frequently_separated {Z : Set X} {s : ℝ≥0}
    (h : ∀ N : ℕ, ∃ k ≥ N, ∃ F : Finset X, (F : Set X) ⊆ Z ∧
      (2 : ℝ) ^ ((s : ℝ) * k) ≤ F.card ∧
      ∀ y ∈ F, ∀ z ∈ F, y ≠ z → dyadicRadius (k + 2) < dist y z) :
    (s : ℝ≥0∞) ≤ upperBoxDimension Z := by
  rw [packingEqModifiedUpperBox_coveringNumber]
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  have hbtop : b ≠ ⊤ := ne_top_of_lt hb
  set s' : ℝ≥0 := b.toNNReal with hs'
  have hbs' : b = (s' : ℝ≥0∞) := (ENNReal.coe_toNNReal hbtop).symm
  have hs's : (s' : ℝ) < (s : ℝ) := by
    rw [hbs'] at hb; exact_mod_cast hb
  rw [hbs']
  refine le_limsup_of_frequently_le ?_ (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
  rw [frequently_atTop]
  intro N
  -- a scale large enough that `s k ≥ s' (k+3)`
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (3 * (s' : ℝ) / ((s : ℝ) - s'))
  obtain ⟨k, hk, F, hFZ, hcard, hsep⟩ := h (max N K₀)
  refine ⟨k + 3, by omega, ?_⟩
  have hkK : (K₀ : ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
  have hgap : 0 < (s : ℝ) - s' := by linarith
  have hexp : (s' : ℝ) * ((k + 3 : ℕ) : ℝ) ≤ (s : ℝ) * k := by
    have h1 : 3 * (s' : ℝ) / ((s : ℝ) - s') < k := lt_of_lt_of_le hK₀ hkK
    rw [div_lt_iff₀ hgap] at h1
    push_cast; nlinarith
  apply le_toENNReal_pressureRate_of_two_rpow_le (by omega)
  -- the separated set is a packing at radius `2 * 2⁻⁽ᵏ⁺³⁾`
  set ε : ℝ≥0 := (dyadicRadius (k + 3)).toNNReal with hε
  have hε2 : ((2 * ε : ℝ≥0) : ℝ) = dyadicRadius (k + 2) := by
    rw [hε]; push_cast
    rw [Real.coe_toNNReal _ (dyadicRadius_pos _).le, apc_dyadic_succ (k + 2)]; ring
  have hpack : (F.card : ℕ∞) ≤ Metric.packingNumber (2 * ε) Z := by
    have hsepF : IsSeparated (((2 * ε : ℝ≥0)) : ℝ≥0∞) (F : Set X) := by
      intro y hy z hz hyz
      have := hsep y hy z hz hyz
      rw [edist_dist]
      have h2 : (((2 * ε : ℝ≥0)) : ℝ≥0∞) = ENNReal.ofReal (dyadicRadius (k + 2)) := by
        rw [← hε2, ENNReal.ofReal_coe_nnreal]
      rw [h2]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (dyadicRadius_pos _).le).mpr this
    have := Metric.IsSeparated.encard_le_packingNumber hFZ hsepF
    simpa [Set.encard_coe_eq_coe_finsetCard] using this
  have hcov : (F.card : ℕ∞) ≤ Metric.externalCoveringNumber ε Z :=
    hpack.trans (Metric.packingNumber_two_mul_le_externalCoveringNumber ε Z)
  calc ENNReal.ofReal (2 ^ ((s' : ℝ) * ((k + 3 : ℕ) : ℝ)))
      ≤ ENNReal.ofReal (2 ^ ((s : ℝ) * k)) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
    _ ≤ ENNReal.ofReal (F.card : ℝ) := ENNReal.ofReal_le_ofReal hcard
    _ = ((F.card : ℕ∞) : ℝ≥0∞) := by rw [ENNReal.ofReal_natCast]; rfl
    _ ≤ _ := ENat.toENNReal_le.mpr hcov

end Box

section Baire

variable {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X]

/-- **Baire step.** A compact set in which every relative ball contains, at infinitely many
scales `k`, at least `2 ^ (s k)` points pairwise more than `2⁻⁽ᵏ⁺¹⁾` apart has packing dimension at
least `s`. -/
theorem le_metricPackingDimension_of_locally_separated {K : Set X} (hK : IsCompact K)
    (hne : K.Nonempty) {s : ℝ≥0}
    (h : ∀ x ∈ K, ∀ ρ : ℝ, 0 < ρ → ∀ N : ℕ, ∃ k ≥ N, ∃ F : Finset X,
      (F : Set X) ⊆ K ∩ ball x ρ ∧ (2 : ℝ) ^ ((s : ℝ) * k) ≤ F.card ∧
      ∀ y ∈ F, ∀ z ∈ F, y ≠ z → dyadicRadius (k + 1) < dist y z) :
    (s : ℝ≥0∞) ≤ metricPackingDimension K := by
  classical
  rw [packingEqModifiedUpperBox]
  unfold modifiedUpperBoxDimension
  refine le_iInf₂ fun Y hY => ?_
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : Nonempty K := hne.to_subtype
  let C : ℕ → Set K := fun j => {p | (p : X) ∈ closure (Y j)}
  have hC : ∀ j, IsClosed (C j) := fun j => isClosed_closure.preimage continuous_subtype_val
  have hU : ⋃ j, C j = univ := by
    ext p
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hY p.2)
    exact ⟨j, subset_closure hj⟩
  obtain ⟨j, p, hp⟩ := nonempty_interior_of_iUnion_of_closed hC hU
  obtain ⟨V, hVsub, hVopen, hpV⟩ := mem_interior.mp hp
  obtain ⟨W, hWopen, hWV⟩ := isOpen_induced_iff.mp hVopen
  have hpW : (p : X) ∈ W := by rw [← hWV] at hpV; exact hpV
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hWopen p hpW
  have hcl : ∀ y ∈ K ∩ ball (p : X) ρ, y ∈ closure (Y j) := by
    intro y ⟨hyK, hyb⟩
    have : (⟨y, hyK⟩ : K) ∈ V := by rw [← hWV]; exact hball hyb
    exact hVsub this
  refine le_iSup_of_le j (le_upperBoxDimension_of_frequently_separated fun N => ?_)
  obtain ⟨k, hk, F, hFK, hcard, hsep⟩ := h p p.2 ρ hρ N
  have hpick : ∀ y ∈ F, ∃ z ∈ Y j, dist y z < dyadicRadius (k + 3) := fun y hy =>
    Metric.mem_closure_iff.mp (hcl y (hFK hy)) _ (dyadicRadius_pos _)
  choose! g hgY hgd using hpick
  have hr1 : dyadicRadius (k + 1) = 4 * dyadicRadius (k + 3) := by
    rw [apc_dyadic_succ (k + 2), apc_dyadic_succ (k + 1)]; ring
  have hr2 : dyadicRadius (k + 2) = 2 * dyadicRadius (k + 3) := by
    rw [apc_dyadic_succ (k + 2)]; ring
  have hd3 := dyadicRadius_pos (k + 3)
  have hfar : ∀ y ∈ F, ∀ z ∈ F, y ≠ z → dyadicRadius (k + 2) < dist (g y) (g z) := by
    intro y hy z hz hyz
    have h1 := hsep y hy z hz hyz
    have h2 := hgd y hy
    have h3 := hgd z hz
    have htri := dist_triangle4 y (g y) (g z) z
    rw [dist_comm (g z) z] at htri
    linarith
  have hinj : Set.InjOn g F := by
    intro y hy z hz hyz
    by_contra hne
    have := hfar y hy z hz hne
    rw [hyz, dist_self] at this
    linarith [dyadicRadius_pos (k + 2)]
  refine ⟨k, hk, F.image g, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact hgY y hy
  · rw [Finset.card_image_of_injOn hinj]; exact hcard
  · intro a ha b hb hab
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
    exact hfar y hy z hz (fun h => hab (h ▸ rfl))

end Baire

section Tree

/-- Cylinder of Baire space: sequences agreeing with `ω` below `m`. -/
def baireCyl (ω : ℕ → ℕ) (m : ℕ) : Set (ℕ → ℕ) := {η | ∀ i < m, η i = ω i}

/-- Cylinder of a finite word. -/
def baireWordCyl (w : List ℕ) : Set (ℕ → ℕ) := {η | ∀ i < w.length, η i = w.getD i 0}

theorem self_mem_baireCyl (ω : ℕ → ℕ) (m : ℕ) : ω ∈ baireCyl ω m := fun _ _ => rfl

theorem baireCyl_eq_wordCyl (ω : ℕ → ℕ) (m : ℕ) :
    baireCyl ω m = baireWordCyl (List.ofFn fun i : Fin m => ω i) := by
  ext η
  simp only [baireCyl, baireWordCyl, mem_ofPred_eq, List.length_ofFn]
  refine forall₂_congr fun i hi => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]

theorem baireCyl_mono {ω η : ℕ → ℕ} {m l : ℕ} (hml : m ≤ l) (hη : η ∈ baireCyl ω m) :
    baireCyl η l ⊆ baireCyl ω m := fun _ hζ i hi => (hζ i (lt_of_lt_of_le hi hml)).trans (hη i hi)

theorem isClosed_baireCyl (ω : ℕ → ℕ) (m : ℕ) : IsClosed (baireCyl ω m) := by
  have : baireCyl ω m = ⋂ i ∈ Finset.range m, {η : ℕ → ℕ | η i = ω i} := by
    ext η; simp [baireCyl]
  rw [this]
  exact isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const

/-- Every neighbourhood of a point of Baire space contains a cylinder around it. -/
theorem exists_baireCyl_subset {ω : ℕ → ℕ} {U : Set (ℕ → ℕ)} (hU : IsOpen U) (hω : ω ∈ U) :
    ∃ m, baireCyl ω m ⊆ U := by
  obtain ⟨I, u, hu, hIU⟩ := isOpen_pi_iff.mp hU ω hω
  refine ⟨I.sup id + 1, fun η hη => hIU ?_⟩
  intro a ha
  have hlt : a < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)
  rw [hη a hlt]
  exact (hu a ha).2

variable {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X]

/-- One splitting step of the Suslin tree: a big cylinder has, at some scale `k ≥ m`, at least
`2 ^ (s k)` big sub-cylinders of length `> m` whose images are `2⁻⁽ᵏ⁺³⁾`-small around centres that
are pairwise more than `2⁻ᵏ` apart. -/
theorem exists_suslin_split (P : Presentation X) (f : (ℕ → ℕ) → X) (hf : Continuous f)
    (s : ℝ≥0) (ω : ℕ → ℕ) (m : ℕ)
    (hbig : (s : ℝ≥0∞) < metricPackingDimension (f '' baireCyl ω m)) :
    ∃ k ≥ m, ∃ S : Finset ((ℕ → ℕ) × ℕ),
      (2 : ℝ) ^ ((s : ℝ) * k) ≤ S.card ∧
      (∀ τ ∈ S, m + 1 ≤ τ.2 ∧ baireCyl τ.1 τ.2 ⊆ baireCyl ω m ∧
        (s : ℝ≥0∞) < metricPackingDimension (f '' baireCyl τ.1 τ.2) ∧
        ∀ ζ ∈ baireCyl τ.1 τ.2, dist (f ζ) (f τ.1) < dyadicRadius (k + 3)) ∧
      ∀ τ ∈ S, ∀ τ' ∈ S, τ ≠ τ' → dyadicRadius k < dist (f τ.1) (f τ'.1) := by
  classical
  let big : List ℕ → Prop := fun w =>
    (s : ℝ≥0∞) < metricPackingDimension (f '' baireWordCyl w)
  let good : Set (ℕ → ℕ) := {η | η ∈ baireCyl ω m ∧ ∀ l ≥ m,
    (s : ℝ≥0∞) < metricPackingDimension (f '' baireCyl η l)}
  -- the bad part is a countable union of small images
  let Y : ℕ → Set X := fun i => match (Encodable.decode i : Option (List ℕ)) with
    | some w => if big w then ∅ else f '' baireWordCyl w
    | none => ∅
  have hYsmall : ∀ i, metricPackingDimension (Y i) ≤ s := by
    intro i
    dsimp only [Y]
    rcases (Encodable.decode i : Option (List ℕ)) with _ | w
    · simp [metricPackingDimension_empty_eq_zero]
    · by_cases hw : big w
      · simp [hw, metricPackingDimension_empty_eq_zero]
      · simp only [hw, ite_false]; exact not_lt.mp hw
  have hbad : f '' baireCyl ω m ⊆ f '' good ∪ ⋃ i, Y i := by
    rintro _ ⟨η, hη, rfl⟩
    by_cases hg : ∀ l ≥ m, (s : ℝ≥0∞) < metricPackingDimension (f '' baireCyl η l)
    · exact Or.inl ⟨η, ⟨hη, hg⟩, rfl⟩
    · push Not at hg
      obtain ⟨l, -, hl⟩ := hg
      refine Or.inr (mem_iUnion.mpr ⟨Encodable.encode (List.ofFn fun i : Fin l => η i), ?_⟩)
      dsimp only [Y]
      rw [Encodable.encodek]
      have hnb : ¬ big (List.ofFn fun i : Fin l => η i) := by
        dsimp only [big]; rw [← baireCyl_eq_wordCyl]; exact not_lt.mpr hl
      simp only [hnb, ite_false]
      rw [← baireCyl_eq_wordCyl]
      exact ⟨η, self_mem_baireCyl η l, rfl⟩
  have hgood : (s : ℝ≥0∞) < upperBoxDimension (f '' good) := by
    refine lt_of_lt_of_le ?_ (metricPackingDimension_le_upperBoxDimension _)
    by_contra hle
    push Not at hle
    have hunion : metricPackingDimension (⋃ i, Y i) ≤ s := by
      rw [packingDimension_iUnion_eq_iSup P]; exact iSup_le hYsmall
    have := (packingRet_set_mono P hbad).trans (metricPackingDimension_union_le P _ _)
    exact (not_le.mpr hbig) (this.trans (max_le hle hunion))
  obtain ⟨k, hk, F, hFG, hcard, hsep⟩ := exists_separated_finset_of_lt_upperBoxDimension hgood m
  have hcode : ∀ y ∈ F, ∃ η ∈ good, f η = y := fun y hy => hFG hy
  choose! η hηgood hηf using hcode
  have hlen : ∀ y ∈ F, ∃ l ≥ m + 1,
      baireCyl (η y) l ⊆ f ⁻¹' ball y (dyadicRadius (k + 3)) := by
    intro y hy
    have hopen : IsOpen (f ⁻¹' ball y (dyadicRadius (k + 3))) := isOpen_ball.preimage hf
    have hmem : η y ∈ f ⁻¹' ball y (dyadicRadius (k + 3)) := by
      simp only [mem_preimage, hηf y hy, mem_ball, dist_self]; exact dyadicRadius_pos _
    obtain ⟨l, hl⟩ := exists_baireCyl_subset hopen hmem
    refine ⟨max l (m + 1), le_max_right _ _, fun ζ hζ => hl fun i hi => hζ i ?_⟩
    exact lt_of_lt_of_le hi (le_max_left _ _)
  choose! l hlm hlsub using hlen
  let τ : X → (ℕ → ℕ) × ℕ := fun y => (η y, l y)
  have hτinj : Set.InjOn τ F := by
    intro y hy z hz hyz
    have : η y = η z := congrArg Prod.fst hyz
    rw [← hηf y hy, ← hηf z hz, this]
  refine ⟨k, hk, F.image τ, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hτinj]; exact hcard.le
  · intro t ht
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
    dsimp only [τ]
    have hg := hηgood y hy
    refine ⟨hlm y hy, baireCyl_mono (by have := hlm y hy; omega) hg.1,
      hg.2 _ (by have := hlm y hy; omega), fun ζ hζ => ?_⟩
    have := hlsub y hy hζ
    simp only [mem_preimage, mem_ball] at this
    simpa only [τ, hηf y hy] using this
  · intro t ht t' ht' htt
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht'
    have hyz : y ≠ z := fun h => htt (h ▸ rfl)
    simpa only [τ, hηf y hy, hηf z hz] using hsep y hy z hz hyz

/-- **Analytic sets have compact subsets of nearly full packing dimension.** If `f` is a
continuous map from Baire space whose range has packing dimension above `s`, then the range
contains a nonempty compact set of packing dimension at least `s`. -/
theorem exists_isCompact_subset_range_packing (P : Presentation X) (f : (ℕ → ℕ) → X)
    (hf : Continuous f) (s : ℝ≥0) (hs : (s : ℝ≥0∞) < metricPackingDimension (range f)) :
    ∃ K ⊆ range f, IsCompact K ∧ K.Nonempty ∧ (s : ℝ≥0∞) ≤ metricPackingDimension K := by
  classical
  let big : (ℕ → ℕ) × ℕ → Prop := fun p =>
    (s : ℝ≥0∞) < metricPackingDimension (f '' baireCyl p.1 p.2)
  have hsplit : ∀ p : (ℕ → ℕ) × ℕ, ∃ k : ℕ, ∃ S : Finset ((ℕ → ℕ) × ℕ), big p →
      (k ≥ p.2 ∧ (2 : ℝ) ^ ((s : ℝ) * k) ≤ S.card ∧
      (∀ τ ∈ S, p.2 + 1 ≤ τ.2 ∧ baireCyl τ.1 τ.2 ⊆ baireCyl p.1 p.2 ∧ big τ ∧
        ∀ ζ ∈ baireCyl τ.1 τ.2, dist (f ζ) (f τ.1) < dyadicRadius (k + 3)) ∧
      ∀ τ ∈ S, ∀ τ' ∈ S, τ ≠ τ' → dyadicRadius k < dist (f τ.1) (f τ'.1)) := by
    intro p
    by_cases hp : big p
    · obtain ⟨k, hk, S, h1, h2, h3⟩ := exists_suslin_split P f hf s p.1 p.2 hp
      exact ⟨k, S, fun _ => ⟨hk, h1, h2, h3⟩⟩
    · exact ⟨0, ∅, fun h => absurd h hp⟩
  choose kf Sf hSf using hsplit
  let root : (ℕ → ℕ) × ℕ := (fun _ => 0, 0)
  have hroot : big root := by
    have : baireCyl (fun _ => 0) 0 = univ := by ext η; simp [baireCyl]
    simpa only [big, root, this, image_univ] using hs
  let T : ℕ → Finset ((ℕ → ℕ) × ℕ) := fun m => Nat.rec {root} (fun _ T => T.biUnion Sf) m
  have hT0 : T 0 = {root} := rfl
  have hTs : ∀ m, T (m + 1) = (T m).biUnion Sf := fun _ => rfl
  -- invariants
  have hinv : ∀ m, ∀ p ∈ T m, big p ∧ m ≤ p.2 := by
    intro m
    induction m with
    | zero => intro p hp; rw [hT0, Finset.mem_singleton] at hp; subst hp; exact ⟨hroot, le_rfl⟩
    | succ m ih =>
      intro p hp
      rw [hTs, Finset.mem_biUnion] at hp
      obtain ⟨q, hq, hpq⟩ := hp
      obtain ⟨hbq, hmq⟩ := ih q hq
      obtain ⟨-, -, hch, -⟩ := hSf q hbq
      obtain ⟨hlev, -, hbp, -⟩ := hch p hpq
      exact ⟨hbp, by omega⟩
  have hnonempty : ∀ p : (ℕ → ℕ) × ℕ, big p → (Sf p).Nonempty := by
    intro p hp
    obtain ⟨-, hcard, -, -⟩ := hSf p hp
    rw [← Finset.card_pos]
    have : (0 : ℝ) < (Sf p).card := lt_of_lt_of_le (by positivity) hcard
    exact_mod_cast this
  -- ancestors
  have hanc : ∀ m, ∀ p ∈ T m, ∀ m' ≤ m, ∃ q ∈ T m', baireCyl p.1 p.2 ⊆ baireCyl q.1 q.2 := by
    intro m
    induction m with
    | zero => intro p hp m' hm'; exact ⟨p, by rwa [show m' = 0 by omega], subset_rfl⟩
    | succ m ih =>
      intro p hp m' hm'
      by_cases h : m' = m + 1
      · exact ⟨p, h ▸ hp, subset_rfl⟩
      · rw [hTs, Finset.mem_biUnion] at hp
        obtain ⟨q, hq, hpq⟩ := hp
        obtain ⟨r, hr, hqr⟩ := ih q hq m' (by omega)
        obtain ⟨-, -, hch, -⟩ := hSf q (hinv m q hq).1
        exact ⟨r, hr, (hch p hpq).2.1.trans hqr⟩
  let Ω : Set (ℕ → ℕ) := {ζ | ∀ m, ∃ p ∈ T m, ζ ∈ baireCyl p.1 p.2}
  -- every node carries a branch
  have hbranch : ∀ m, ∀ p ∈ T m, ∃ ζ ∈ Ω, ζ ∈ baireCyl p.1 p.2 := by
    intro m p hp
    let next : (ℕ → ℕ) × ℕ → (ℕ → ℕ) × ℕ := fun q => if h : big q then (hnonempty q h).choose else q
    let seq : ℕ → (ℕ → ℕ) × ℕ := fun j => Nat.rec p (fun _ q => next q) j
    have hseq0 : seq 0 = p := rfl
    have hseqs : ∀ j, seq (j + 1) = next (seq j) := fun _ => rfl
    have hseqT : ∀ j, seq j ∈ T (m + j) := by
      intro j
      induction j with
      | zero => exact hp
      | succ j ih =>
        have hb := (hinv _ _ ih).1
        rw [hseqs, show m + (j + 1) = m + j + 1 by omega, hTs, Finset.mem_biUnion]
        refine ⟨seq j, ih, ?_⟩
        simp only [next, dite_eq_left hb]
        exact (hnonempty _ hb).choose_spec
    have hstep : ∀ j, (seq (j + 1)).2 ≥ (seq j).2 + 1 ∧
        baireCyl (seq (j + 1)).1 (seq (j + 1)).2 ⊆ baireCyl (seq j).1 (seq j).2 := by
      intro j
      have hb := (hinv _ _ (hseqT j)).1
      have hmem : seq (j + 1) ∈ Sf (seq j) := by
        rw [hseqs]; simp only [next, dite_eq_left hb]; exact (hnonempty _ hb).choose_spec
      obtain ⟨-, -, hch, -⟩ := hSf _ hb
      exact ⟨(hch _ hmem).1, (hch _ hmem).2.1⟩
    have hnest : ∀ j J, j ≤ J →
        baireCyl (seq J).1 (seq J).2 ⊆ baireCyl (seq j).1 (seq j).2 := by
      intro j J hjJ
      induction J, hjJ using Nat.le_induction with
      | base => exact subset_rfl
      | succ J _ ih => exact (hstep J).2.trans ih
    have hlev : ∀ j, j ≤ (seq j).2 := by
      intro j
      have := (hinv _ _ (hseqT j)).2
      omega
    let ζ : ℕ → ℕ := fun i => (seq (i + 1)).1 i
    have hζ : ∀ j, ζ ∈ baireCyl (seq j).1 (seq j).2 := by
      intro j i hi
      let J := max j (i + 1)
      have h1 : (seq J).1 ∈ baireCyl (seq j).1 (seq j).2 :=
        hnest j J (le_max_left _ _) (self_mem_baireCyl _ _)
      have h2 : (seq J).1 ∈ baireCyl (seq (i + 1)).1 (seq (i + 1)).2 :=
        hnest (i + 1) J (le_max_right _ _) (self_mem_baireCyl _ _)
      have h3 := h2 i (lt_of_lt_of_le (Nat.lt_succ_self i) (hlev (i + 1)))
      rw [← h1 i hi]
      exact h3.symm
    refine ⟨ζ, fun m' => ?_, by simpa only [hseq0] using hζ 0⟩
    by_cases hm' : m ≤ m'
    · refine ⟨seq (m' - m), ?_, hζ _⟩
      have := hseqT (m' - m)
      rwa [show m + (m' - m) = m' by omega] at this
    · obtain ⟨q, hq, hpq⟩ := hanc m p hp m' (by omega)
      exact ⟨q, hq, hpq (by simpa only [hseq0] using hζ 0)⟩
  -- compactness
  have hΩclosed : IsClosed Ω := by
    have : Ω = ⋂ m, ⋃ p ∈ T m, baireCyl p.1 p.2 := by
      ext ζ; simp [Ω]
    rw [this]
    exact isClosed_iInter fun m => isClosed_biUnion_finset fun p _ => isClosed_baireCyl _ _
  have hΩsub : Ω ⊆ Set.pi univ fun i => (((T (i + 1)).image fun p => p.1 i : Finset ℕ) : Set ℕ) := by
    intro ζ hζ i _
    obtain ⟨p, hp, hζp⟩ := hζ (i + 1)
    have hlev := (hinv (i + 1) p hp).2
    simp only [Finset.coe_image, mem_image, Finset.mem_coe]
    exact ⟨p, hp, (hζp i (by omega)).symm⟩
  have hΩc : IsCompact Ω :=
    (isCompact_univ_pi fun i => (Finset.finite_toSet _).isCompact).of_isClosed_subset
      hΩclosed hΩsub
  obtain ⟨ζ₀, hζ₀, -⟩ := hbranch 0 root (by rw [hT0]; exact Finset.mem_singleton_self _)
  choose! br hbrΩ hbrcyl using hbranch
  -- the compact image
  refine ⟨f '' Ω, image_subset_range _ _, hΩc.image hf, ⟨f ζ₀, ζ₀, hζ₀, rfl⟩, ?_⟩
  · 
    refine le_metricPackingDimension_of_locally_separated (hΩc.image hf)
      ⟨f ζ₀, ζ₀, hζ₀, rfl⟩ ?_
    rintro _ ⟨ζ, hζ, rfl⟩ ρ hρ N
    obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one (half_pos hρ) (by norm_num : (2 : ℝ)⁻¹ < 1)
    let M := max M₀ N
    have hdM : dyadicRadius M < ρ / 2 :=
      lt_of_le_of_lt (apc_dyadic_anti (le_max_left _ _)) hM₀
    obtain ⟨σ, hσ, hζσ⟩ := hζ (M + 1)
    have hσ' := hσ
    rw [hTs, Finset.mem_biUnion] at hσ'
    obtain ⟨q, hq, hσq⟩ := hσ'
    obtain ⟨hbq, hMq⟩ := hinv M q hq
    obtain ⟨hkq, -, hchq, -⟩ := hSf q hbq
    obtain ⟨-, -, -, hdiamσ⟩ := hchq σ hσq
    have hdσ : ∀ ζ' ∈ baireCyl σ.1 σ.2, dist (f ζ') (f σ.1) < dyadicRadius M := fun ζ' h' =>
      lt_of_lt_of_le (hdiamσ ζ' h') (apc_dyadic_anti (by omega))
    obtain ⟨hbσ, hMσ⟩ := hinv (M + 1) σ hσ
    obtain ⟨hk, hcard, hch, hsep⟩ := hSf σ hbσ
    let k := kf σ
    have hST : ∀ τ ∈ Sf σ, τ ∈ T (M + 2) := by
      intro τ hτ
      show τ ∈ T (M + 1 + 1)
      rw [hTs (M + 1), Finset.mem_biUnion]
      exact ⟨σ, hσ, hτ⟩
    let z : (ℕ → ℕ) × ℕ → X := fun τ => f (br (M + 2) τ)
    have hzΩ : ∀ τ ∈ Sf σ, br (M + 2) τ ∈ Ω := fun τ hτ => hbrΩ (M + 2) τ (hST τ hτ)
    have hzcyl : ∀ τ ∈ Sf σ, br (M + 2) τ ∈ baireCyl τ.1 τ.2 := fun τ hτ => hbrcyl (M + 2) τ (hST τ hτ)
    have hzc : ∀ τ ∈ Sf σ, dist (z τ) (f τ.1) < dyadicRadius (k + 3) := fun τ hτ =>
      (hch τ hτ).2.2.2 _ (hzcyl τ hτ)
    have hr3 : dyadicRadius k = 8 * dyadicRadius (k + 3) := by
      rw [apc_dyadic_succ (k + 2), apc_dyadic_succ (k + 1), apc_dyadic_succ k]; ring
    have hr1 : dyadicRadius (k + 1) = 4 * dyadicRadius (k + 3) := by
      rw [apc_dyadic_succ (k + 2), apc_dyadic_succ (k + 1)]; ring
    have hpos3 := dyadicRadius_pos (k + 3)
    have hfar : ∀ τ ∈ Sf σ, ∀ τ' ∈ Sf σ, τ ≠ τ' → dyadicRadius (k + 1) < dist (z τ) (z τ') := by
      intro τ hτ τ' hτ' hne
      have h1 := hsep τ hτ τ' hτ' hne
      have h2 := hzc τ hτ
      have h3 := hzc τ' hτ'
      have htri := dist_triangle4 (f τ.1) (z τ) (z τ') (f τ'.1)
      rw [dist_comm (f τ.1) (z τ)] at htri
      linarith
    have hinj : Set.InjOn z (Sf σ) := by
      intro τ hτ τ' hτ' h
      by_contra hne
      have := hfar τ hτ τ' hτ' hne
      rw [h, dist_self] at this
      linarith [dyadicRadius_pos (k + 1)]
    refine ⟨k, by omega, (Sf σ).image z, ?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hw
      refine ⟨⟨br (M + 2) τ, hzΩ τ hτ, rfl⟩, ?_⟩
      have hin : br (M + 2) τ ∈ baireCyl σ.1 σ.2 := (hch τ hτ).2.1 (hzcyl τ hτ)
      have h1 := hdσ _ hin
      have h2 := hdσ ζ hζσ
      rw [mem_ball]
      have := dist_triangle (z τ) (f σ.1) (f ζ)
      rw [dist_comm (f σ.1) (f ζ)] at this
      change dist (f (br (M + 2) τ)) (f ζ) < ρ
      linarith
    · rw [Finset.card_image_of_injOn hinj]; exact hcard
    · intro a ha b hb hab
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨τ', hτ', rfl⟩ := Finset.mem_image.mp hb
      exact hfar τ hτ τ' hτ' (fun h => hab (h ▸ rfl))

/-- **Inner regularity of packing dimension on analytic sets.** For an analytic set `E` and
`t < dimP E` there is a compact `K ⊆ E` with `t < dimP K`. The dimension form of the
Joyce–Preiss theorem. -/
theorem exists_isCompact_subset_lt_packing_of_analyticSet (P : Presentation X) {E : Set X}
    (hE : MeasureTheory.AnalyticSet E) {t : ℝ} (ht : ENNReal.ofReal t < metricPackingDimension E) :
    ∃ K ⊆ E, IsCompact K ∧ ENNReal.ofReal t < metricPackingDimension K := by
  obtain ⟨r, hr0, htr, hrE⟩ := ENNReal.lt_iff_exists_real_btwn.mp ht
  rw [MeasureTheory.AnalyticSet] at hE
  rcases hE with rfl | ⟨f, hf, rfl⟩
  · exfalso
    rw [metricPackingDimension_empty_eq_zero] at hrE
    exact not_lt_zero hrE
  have hs : ((Real.toNNReal r : ℝ≥0) : ℝ≥0∞) < metricPackingDimension (range f) := by
    simpa [ENNReal.ofReal] using hrE
  obtain ⟨K, hKE, hKc, -, hK⟩ := exists_isCompact_subset_range_packing P f hf _ hs
  refine ⟨K, hKE, hKc, lt_of_lt_of_le htr ?_⟩
  simpa [ENNReal.ofReal] using hK

end Tree

end

end Kolmogorov.PointToSet
