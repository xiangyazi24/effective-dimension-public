/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Topology.MetricSpace.Closeds
import EffectiveDimension.Hyperspace.JumpGaugeDefinitions
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Data.Finset.Powerset

/-! # Finite cover and separation constructions for the Hausdorff metric -/

namespace Kolmogorov.PointToSet

open Metric TopologicalSpace
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

private def subsetCentre (F : Finset X) [DecidableEq X]
    (S : {S : Finset X // S ∈ F.powerset.erase ∅}) : NonemptyCompacts X where
  carrier := S.val
  isCompact' := S.val.finite_toSet.isCompact
  nonempty' := by
    have h := (Finset.mem_erase.mp S.prop).1
    exact Finset.nonempty_iff_ne_empty.mpr h

private theorem subsetCentre_injective (F : Finset X) [DecidableEq X] :
    Function.Injective (subsetCentre F) := by
  intro S T h
  apply Subtype.ext
  exact Finset.coe_injective (congrArg (fun K : NonemptyCompacts X => (K : Set X)) h)

/-- All nonempty subsets of a finite set, viewed in the Hausdorff
hyperspace. Lutz–Lutz–Mayordomo (2023), Theorem 5.1. -/
noncomputable def hyperspaceSubsetCentres (F : Finset X) : Finset (NonemptyCompacts X) := by
  classical
  exact (F.powerset.erase ∅).attach.map
    ⟨subsetCentre F, subsetCentre_injective F⟩

/-- A set of m points gives exactly 2^m−1 nonempty subset centres.
Lutz–Lutz–Mayordomo (2023), Theorem 5.1. -/
theorem hyperspaceSubsetCentres_card (F : Finset X) :
    (hyperspaceSubsetCentres F).card = 2 ^ F.card - 1 := by
  classical
  unfold hyperspaceSubsetCentres
  rw [Finset.card_map, Finset.card_attach, Finset.card_erase_of_mem, Finset.card_powerset]
  exact Finset.mem_powerset.mpr (Finset.empty_subset _)

/-- Finite closed r-covers lift to closed r-covers by subset
centres. If all base inequalities are strict, any larger Hausdorff
radius is available without changing the count.
Lutz–Lutz–Mayordomo (2023), Theorem 5.1. -/
theorem hyperspaceSubsetCentres_cover (F : Finset X) (E : Set X) {r : ℝ}
    (hr : 0 ≤ r) (hF : ∀ x ∈ E, ∃ y ∈ F, dist x y ≤ r)
    (K : NonemptyCompacts X) (hK : (K : Set X) ⊆ E) :
    ∃ L ∈ hyperspaceSubsetCentres F, dist K L ≤ r := by
  classical
  let S := F.filter (fun y => ∃ x ∈ (K : Set X), dist x y ≤ r)
  have hSF : S ⊆ F := Finset.filter_subset _ _
  have hSn : S.Nonempty := by
    obtain ⟨x,hx⟩ := K.nonempty
    obtain ⟨y,hy,hxy⟩ := hF x (hK hx)
    exact ⟨y,Finset.mem_filter.mpr ⟨hy,x,hx,hxy⟩⟩
  have hSm : S ∈ F.powerset.erase ∅ := Finset.mem_erase.mpr
    ⟨hSn.ne_empty, Finset.mem_powerset.mpr hSF⟩
  let L := subsetCentre F ⟨S,hSm⟩
  refine ⟨L, ?_, ?_⟩
  · exact Finset.mem_map.mpr ⟨⟨S,hSm⟩, Finset.mem_attach _ _, rfl⟩
  · rw [TopologicalSpace.NonemptyCompacts.dist_eq]
    apply hausdorffDist_le_of_mem_dist hr
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := hF x (hK hx)
      exact ⟨y, Finset.mem_filter.mpr ⟨hy,x,hx,hxy⟩, hxy⟩
    · intro y hy
      change y ∈ S at hy
      obtain ⟨x,hx,hxy⟩ := (Finset.mem_filter.mp hy).2
      exact ⟨x,hx, by rwa [dist_comm]⟩

/-- Strictly r-separated base points give strictly r-separated
distinct nonempty subsets in the Hausdorff metric.
Lutz–Lutz–Mayordomo (2023), Theorem 5.1. -/
theorem hyperspaceSubsetCentres_separated (F : Finset X) {r : ℝ}
    (hF : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → r < dist x y) :
    ∀ K ∈ hyperspaceSubsetCentres F, ∀ L ∈ hyperspaceSubsetCentres F,
      K ≠ L → r < dist K L := by
  classical
  intro K hK L hL hneq
  change K ∈ (F.powerset.erase ∅).attach.map
    ⟨subsetCentre F, subsetCentre_injective F⟩ at hK
  change L ∈ (F.powerset.erase ∅).attach.map
    ⟨subsetCentre F, subsetCentre_injective F⟩ at hL
  obtain ⟨S,_,rfl⟩ := Finset.mem_map.mp hK
  obtain ⟨T,_,rfl⟩ := Finset.mem_map.mp hL
  have hST : S.val ≠ T.val := by
    intro h
    exact hneq (congrArg (subsetCentre F) (Subtype.ext h))
  have hsub (U : {S : Finset X // S ∈ F.powerset.erase ∅}) : U.val ⊆ F :=
    Finset.mem_powerset.mp (Finset.mem_of_mem_erase U.prop)
  have oneWay (U V : {S : Finset X // S ∈ F.powerset.erase ∅})
      (hx : ∃ x ∈ U.val, x ∉ V.val) :
      r < dist (subsetCentre F U) (subsetCentre F V) := by
    obtain ⟨x,hx,hxV⟩ := hx
    let D := dist (subsetCentre F U) (subsetCentre F V)
    have hBound : r < infDist x (V.val : Set X) := by
      have hcompact := V.val.finite_toSet.isCompact
      have hne : (V.val : Set X).Nonempty := (subsetCentre F V).nonempty
      obtain ⟨y,hy,hyEq⟩ := hcompact.exists_infDist_eq_dist hne x
      rw [hyEq]
      exact hF x (hsub U hx) y (hsub V hy) (fun h => hxV (h.symm ▸ hy))
    have hLe : infDist x (V.val : Set X) ≤ D := by
      change _ ≤ hausdorffDist (U.val : Set X) (V.val : Set X)
      apply infDist_le_hausdorffDist_of_mem hx
      exact hausdorffEDist_ne_top_of_nonempty_of_bounded
        (subsetCentre F U).nonempty (subsetCentre F V).nonempty
        (subsetCentre F U).isCompact.isBounded (subsetCentre F V).isCompact.isBounded
    exact hBound.trans_le hLe
  by_cases h : S.val ⊆ T.val
  · have h₂ : ¬ T.val ⊆ S.val := fun ht => hST (Finset.Subset.antisymm h ht)
    rw [dist_comm]
    exact oneWay T S (Finset.not_subset.mp h₂)
  · exact oneWay S T (Finset.not_subset.mp h)

/-- Nonempty compact subsets of E, as a subset of the ambient
Hausdorff hyperspace. Lutz–Lutz–Mayordomo (2023), §5. -/
def hyperspaceOver (E : Set X) : Set (NonemptyCompacts X) :=
  {K | (K : Set X) ⊆ E}

/-- A witnessed finite open-ball cover bounds the extended covering
number by its number of centres. Lutz–Lutz–Mayordomo (2023), §2. -/
theorem openBallCoveringNumber_le_finset_card
    (E : Set X) (r : ℝ) (F : Finset X)
    (hF : ∀ x ∈ E, ∃ c ∈ F, dist x c < r) :
    openBallCoveringNumber E r ≤ (F.card : ℝ≥0∞) := by
  classical
  have h : E ⊆ ⋃ c ∈ (F : Set X), Metric.ball c r := by
    intro x hx
    obtain ⟨c,hc,hd⟩ := hF x hx
    exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hc, hd⟩⟩
  unfold openBallCoveringNumber
  refine iInf_le_of_le (F : Set X) (iInf_le_of_le h ?_)
  simp

/-- A finite numerical covering number is attained by a finite
open-ball cover. Lutz–Lutz–Mayordomo (2023), §2. -/
theorem openBallCoveringNumber_finset_attained
    (E : Set X) (r : ℝ) (h : openBallCoveringNumber E r ≠ ⊤) :
    ∃ F : Finset X,
      (∀ x ∈ E, ∃ c ∈ F, dist x c < r) ∧
      openBallCoveringNumber E r = (F.card : ℝ≥0∞) := by
  classical
  let good (F : Finset X) := ∀ x ∈ E, ∃ c ∈ F, dist x c < r
  have hc (C : Set X) (hC : E ⊆ ⋃ c ∈ C, Metric.ball c r)
      (hCf : C.Finite) : good hCf.toFinset := by
    intro x hx
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hC hx)
    obtain ⟨hm, hB⟩ := Set.mem_iUnion.mp hc
    exact ⟨c, hCf.mem_toFinset.mpr hm, hB⟩
  have hx : ∃ n : ℕ, ∃ F : Finset X, good F ∧ F.card = n := by
    by_contra! hn
    apply h
    apply top_unique
    unfold openBallCoveringNumber
    refine le_iInf fun C => le_iInf fun hC => ?_
    by_cases hCf : C.Finite
    · exact (hn hCf.toFinset.card hCf.toFinset (hc C hC hCf) rfl).elim
    · rw [Set.encard_eq_top (show C.Infinite from hCf)]
      simp
  obtain ⟨F,hF,hn⟩ := Nat.find_spec hx
  refine ⟨F,hF,le_antisymm (openBallCoveringNumber_le_finset_card E r F hF) ?_⟩
  unfold openBallCoveringNumber
  refine le_iInf fun C => le_iInf fun hC => ?_
  by_cases hCf : C.Finite
  · have hh := Nat.find_min' hx ⟨hCf.toFinset,hc C hC hCf,rfl⟩
    rw [Set.Finite.encard_eq_coe_toFinset_card hCf, hn]
    exact_mod_cast hh
  · rw [Set.encard_eq_top (show C.Infinite from hCf)]
    simp

/-- At a positive radius, the hyperspace covering number is at most
the nonempty power-set count of a finite base cover at half that
radius. Lutz–Lutz–Mayordomo (2023), Theorem 5.1. -/
theorem hyperspace_openCover_le_of_baseCover
    (E : Set X) (F : Finset X) {r : ℝ} (hr : 0 < r)
    (hF : ∀ x ∈ E, ∃ c ∈ F, dist x c < r/2) :
    openBallCoveringNumber (hyperspaceOver E) r ≤
      ((2 ^ F.card - 1 : ℕ) : ℝ≥0∞) := by
  rw [← hyperspaceSubsetCentres_card F]
  apply openBallCoveringNumber_le_finset_card
  intro K hK
  obtain ⟨L,hL,hd⟩ := hyperspaceSubsetCentres_cover F E (r := r/2)
    (by linarith) (fun x hx => by
      obtain ⟨c,hc,hd⟩ := hF x hx
      exact ⟨c,hc,hd.le⟩) K hK
  exact ⟨L,hL,hd.trans_lt (by linarith)⟩

/-- Every finite set of base points separated by more than 2r
forces at least its nonempty power-set count of centres in any
hyperspace r-cover. Lutz–Lutz–Mayordomo (2023), Theorem 5.1. -/
theorem hyperspace_openCover_card_ge_of_separated
    (E : Set X) (F : Finset X) (C : Finset (NonemptyCompacts X)) (r : ℝ)
    (hF : (F : Set X) ⊆ E)
    (hSep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 2*r < dist x y)
    (hC : ∀ K ∈ hyperspaceOver E, ∃ L ∈ C, dist K L < r) :
    2 ^ F.card - 1 ≤ C.card := by
  classical
  let S := hyperspaceSubsetCentres F
  have hSE : ∀ K ∈ S, K ∈ hyperspaceOver E := by
    intro K hK
    change K ∈ (F.powerset.erase ∅).attach.map
      ⟨subsetCentre F, subsetCentre_injective F⟩ at hK
    obtain ⟨A,_,rfl⟩ := Finset.mem_map.mp hK
    exact fun x hx => hF ((Finset.mem_powerset.mp (Finset.mem_of_mem_erase A.prop)) hx)
  choose f hf hdist using fun K : S => hC K (hSE K K.prop)
  have hinj : Function.Injective (fun K : S => (⟨f K, hf K⟩ : C)) := by
    intro K L h
    by_contra! hne
    have hne' : K.val ≠ L.val := fun he => hne (Subtype.ext he)
    have hf' : f K = f L := congrArg Subtype.val h
    have hh := hyperspaceSubsetCentres_separated F hSep K.val K.prop L.val L.prop hne'
    have hu := dist_triangle K.val (f K) L.val
    rw [dist_comm (f K) L.val, hf'] at hu
    have hk := hdist K
    rw [hf'] at hk
    linarith only [hh, hu, hk, hdist L]
  have hu := Fintype.card_le_of_injective _ hinj
  simpa only [Fintype.card_coe, S, hyperspaceSubsetCentres_card] using hu


/-- Any finite hyperspace cover at radius r supplies a finite base
cover at radius 4r whose power-set count does not exceed the
hyperspace cover size plus one.
Lutz–Lutz–Mayordomo (2023), Theorem 5.1. -/
theorem hyperspace_baseCover_of_openCover
    (E : Set X) (C : Finset (NonemptyCompacts X)) {r : ℝ} (hr : 0 < r)
    (hC : ∀ K ∈ hyperspaceOver E, ∃ L ∈ C, dist K L < r) :
    ∃ F : Finset X, (∀ x ∈ E, ∃ y ∈ F, dist x y < 4*r) ∧
      2 ^ F.card ≤ C.card + 1 := by
  classical
  let ε := Real.toNNReal r
  have hε : (ε : ℝ) = r := Real.coe_toNNReal r hr.le
  let chooseCentre (K : NonemptyCompacts X) := Classical.choose K.nonempty
  let G := C.image chooseCentre
  have hG : IsCover ε E (G : Set X) := by
    intro x hx
    let K : NonemptyCompacts X := {x}
    have hK : K ∈ hyperspaceOver E := by
      change (K : Set X) ⊆ E
      simp [K, hx]
    obtain ⟨L,hL,hKL⟩ := hC K hK
    have hmem : chooseCentre L ∈ (L : Set X) := Classical.choose_spec L.nonempty
    have hdist : dist x (chooseCentre L) < r := by
      rw [TopologicalSpace.NonemptyCompacts.dist_eq] at hKL
      obtain ⟨y,hy,hd⟩ := exists_dist_lt_of_hausdorffDist_lt' hmem hKL
        (hausdorffEDist_ne_top_of_nonempty_of_bounded K.nonempty L.nonempty
          K.isCompact.isBounded L.isCompact.isBounded)
      have hy' : y = x := by simpa [K] using hy
      simpa only [hy', dist_comm] using hd
    refine ⟨chooseCentre L, Finset.mem_image.mpr ⟨L,hL,rfl⟩, ?_⟩
    change edist x (chooseCentre L) ≤ ↑ε
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, hε]
    exact ENNReal.ofReal_le_ofReal hdist.le
  have hpack : packingNumber (2*ε) E ≠ ⊤ := by
    have hh := (packingNumber_two_mul_le_externalCoveringNumber ε E).trans
      hG.externalCoveringNumber_le_encard
    exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr G.finite_toSet) hh
  let D := maximalSeparatedSet (2*ε) E
  have hDfin : D.Finite := Set.encard_ne_top_iff.mp
    ((encard_maximalSeparatedSet hpack).trans_ne hpack)
  let F := hDfin.toFinset
  have hsub : (F : Set X) ⊆ E := by
    change (hDfin.toFinset : Set X) ⊆ E
    rw [hDfin.coe_toFinset]
    exact maximalSeparatedSet_subset
  have hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 2*r < dist x y := by
    intro x hx y hy hxy
    have hs : IsSeparated (↑(2*ε)) D := isSeparated_maximalSeparatedSet
    have he := hs (hDfin.mem_toFinset.mp hx) (hDfin.mem_toFinset.mp hy) hxy
    change (↑(2*ε) : ℝ≥0∞) < edist x y at he
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_ofNat, hε] at he
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp he
  have hcount := hyperspace_openCover_card_ge_of_separated E F C r hsub hsep hC
  refine ⟨F, ?_, ?_⟩
  · intro x hx
    obtain ⟨y,hy,hd⟩ := isCover_maximalSeparatedSet hpack hx
    have hd' : edist x y ≤ ↑(2*ε) := hd
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_ofNat, hε] at hd'
    have hd₀ : dist x y ≤ 2*r :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hd'
    exact ⟨y,hDfin.mem_toFinset.mpr hy,hd₀.trans_lt (by linarith)⟩
  · have hpos : 0 < 2 ^ F.card := by positivity
    omega

end Kolmogorov.PointToSet
