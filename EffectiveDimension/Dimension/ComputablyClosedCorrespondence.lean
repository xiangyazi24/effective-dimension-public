/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.GaleClassical
import EffectiveDimension.Dimension.MayordomoTheorem
import KolmogorovMathlib.AlgorithmicRandomness.EffectiveOpenNormalForm
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import KolmogorovMathlib.MonotoneComplexity.ComputableListTools
import KolmogorovMathlib.MonotoneComplexity.Dimension.AlphaNullCriterion
import KolmogorovMathlib.Prefix.OptimalExistence
import Mathlib.Computability.RE
import Mathlib.Computability.Primrec.List
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Constructive dimension of computably closed Cantor classes

Finite cylinder-cover certificates yield effective null covers of each
computably closed piece. Absolute stability then treats arbitrary unions.
Reference: Lutz–Mayordomo, Theorem 3.8 and equations (1.3)–(1.4).
-/

namespace Kolmogorov.PointToSet

noncomputable section
open Kolmogorov Filter
open scoped Computability ENNReal Topology BigOperators

/-- The first-difference metric on binary sequences. Lutz–Mayordomo, Theorem 3.8. -/
local instance cantorCorrespondenceMetric : MetricSpace CantorSeq := PiNat.metricSpace

/-- Constructive set dimension is the supremum of the constructive
dimensions of its binary sequences. Lutz–Mayordomo, equation (1.3). -/
noncomputable def constructiveSetDimension (X : Set CantorSeq) : ℝ≥0∞ :=
  ⨆ x ∈ X, Gale.cdim x

/-- A computably closed Cantor set has an effectively open complement.
Lutz–Mayordomo, Theorem 3.8. -/
def ComputablyClosedCantor (X : Set CantorSeq) : Prop :=
  IsEffectiveOpen Xᶜ

/-- A computably closed Cantor set is topologically closed.
Lutz–Mayordomo, Theorem 3.8. -/
theorem ComputablyClosedCantor.isClosed
    {X : Set CantorSeq} (hX : ComputablyClosedCantor X) : IsClosed X := by
  simpa only [compl_compl] using (IsEffectiveOpen.isOpen hX).isClosed_compl

/-- A computably closed Cantor set is compact in the first-difference
metric. Lutz–Mayordomo, Theorem 3.8. -/
theorem ComputablyClosedCantor.isCompact
    {X : Set CantorSeq} (hX : ComputablyClosedCantor X) : IsCompact X :=
  hX.isClosed.isCompact


private theorem cantorCapital_eventually_ge
    (δ : ℝ) (hδ : 0 < δ) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (B : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (δ * (n : ℝ)) := by
  have hlinear : Tendsto (fun n : ℕ => δ * (n : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt (b / δ)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnreal : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hdiv : b / δ ≤ (n : ℝ) := (hN.trans_le hnreal).le
    have hmul := (div_le_iff₀ hδ).mp hdiv
    simpa only [mul_comm] using hmul
  have hgrowth : Tendsto
      (fun n : ℕ => (2 : ℝ≥0∞) ^ (δ * (n : ℝ))) atTop (𝓝 ⊤) :=
    (ENNReal.tendsto_rpow_atTop_of_one_lt_base
      (by norm_num : (1 : ℝ≥0∞) < 2)).comp hlinear
  exact ((ENNReal.tendsto_nhds_top_iff_nat.mp hgrowth) B).mono
    (fun n hn => hn.le)

private theorem prefixGale_succeeds_of_cdim_lt
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (s : ℚ) (x : CantorSeq)
    (hx : Gale.cdim x < ENNReal.ofReal (s : ℝ)) :
    Gale.Succeeds (Gale.prefixGale U s) x := by
  have hfinite : Gale.cdim x ≠ ⊤ := ne_top_of_lt hx
  have hreal : (Gale.cdim x).toReal < (s : ℝ) :=
    (ENNReal.lt_ofReal_iff_toReal_lt hfinite).mp hx
  obtain ⟨q, hq, hqs⟩ := exists_between hreal
  have hlim : Gale.lowerComplexityRate U x < ENNReal.ofReal q := by
    rw [← Gale.cdim_eq_lowerComplexityRate U hU x]
    exact (ENNReal.lt_ofReal_iff_toReal_lt hfinite).mpr hq
  have hfrequency := Gale.frequently_real_lt_of_liminf_natRate_lt
    (fun n => Gale.wordComplexity U (cantorPrefix x n)) q hlim
  intro B N
  have hgrowth := cantorCapital_eventually_ge
    ((s : ℝ) - q) (sub_pos.mpr hqs) B
  obtain ⟨n, hsmall, hcapital, hlength⟩ :=
    (hfrequency.and_eventually (hgrowth.and (eventually_ge_atTop N))).exists
  refine ⟨n, hlength, ?_⟩
  have hlinear : (Gale.wordComplexity U (cantorPrefix x n) : ℝ) +
      (((s : ℝ) - q) * (n : ℝ)) ≤ (s : ℝ) * (n : ℝ) := by
    nlinarith [hsmall]
  have hgain := Gale.prefixGale_ge_two_rpow_of_complexity_le
    U hU s (cantorPrefix x n) (((s : ℝ) - q) * (n : ℝ))
    (by simpa only [cantorPrefix_length] using hlinear)
  exact hcapital.trans hgain

/-- Classical Hausdorff dimension is bounded by constructive set dimension
in Cantor space. Lutz–Mayordomo, Theorem 3.8 and equation (1.3). -/
theorem dimH_le_constructiveSetDimension (X : Set CantorSeq) :
    dimH X ≤ constructiveSetDimension X := by
  obtain ⟨U, hU⟩ := exists_isOptimalPrefixConditional
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  rcases eq_top_or_lt_top b with rfl | hbtop
  · exact le_top
  have hsup : constructiveSetDimension X ≠ ⊤ := ne_top_of_lt hb
  have hreal : (constructiveSetDimension X).toReal < b.toReal := by
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mp
    simpa only [ENNReal.ofReal_toReal hsup,
      ENNReal.ofReal_toReal hbtop.ne] using hb
  obtain ⟨s, hslo, hshi⟩ := exists_rat_btwn hreal
  have hsD : constructiveSetDimension X < ENNReal.ofReal (s : ℝ) :=
    (ENNReal.lt_ofReal_iff_toReal_lt hsup).mpr hslo
  have hsreal : (0 : ℝ) ≤ (s : ℝ) :=
    (lt_of_le_of_lt ENNReal.toReal_nonneg hslo).le
  have hs : (0 : ℚ) ≤ s := by exact_mod_cast hsreal
  have hg := (Gale.prefixGale_isGale U hU.isPrefixDecompressor s hs).isSupergale
  have hgclassical : Kolmogorov.IsSupergale (s : ℝ) (Gale.prefixGale U s) := by
    refine ⟨hg.2.1.ne, ?_⟩
    intro w
    simpa only [Gale.scale, pow_one, galeScale] using hg.2.2 w
  have hdim : dimH X ≤ ENNReal.ofReal (s : ℝ) :=
    hgclassical.dimH_le_of_succeeds hsreal X (fun x hx =>
      prefixGale_succeeds_of_cdim_lt U hU s x
        ((le_iSup₂_of_le x hx le_rfl :
          Gale.cdim x ≤ constructiveSetDimension X).trans_lt hsD))
  exact hdim.trans (ENNReal.ofReal_le_of_le_toReal hshi.le)

/-- Effective cylinder nullity at a positive rational exponent bounds each
constructive point dimension. Lutz–Mayordomo, Theorem 3.8. -/
theorem cdim_le_of_isEffectiveAlphaNull
    {x : CantorSeq} {a : ℚ} (ha : 0 < a)
    (hx : IsEffectiveAlphaNull (a : ℝ) {x}) :
    Gale.cdim x ≤ ENNReal.ofReal (a : ℝ) := by
  obtain ⟨U, hU⟩ := exists_isOptimalPrefixConditional
  rw [Gale.cdim_eq_lowerComplexityRate U hU x]
  apply Gale.liminf_nat_ratio_le_of_frequently_linear
    (fun n => Gale.wordComplexity U (cantorPrefix x n)) (a : ℝ)
  intro u hau
  apply frequently_atTop.2
  intro N
  obtain ⟨n, hn⟩ := exists_lt_alpha_mul_sub_KPPlain_of_isEffectiveAlphaNull
    U hU a ha hx ((a : ℝ) * (N : ℝ))
  change (a : ℝ) * (N : ℝ) < (a : ℝ) * (n : ℝ) -
    (Gale.wordComplexity U (cantorPrefix x n) : ℝ) at hn
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hK : (0 : ℝ) ≤ (Gale.wordComplexity U (cantorPrefix x n) : ℝ) :=
    Nat.cast_nonneg _
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hNn : N ≤ n := by
    by_contra hbad
    have hnN : (n : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hbad))
    nlinarith
  refine ⟨n, hNn, ?_⟩
  nlinarith


private def cantorRoundedCost (a : ℚ) (L : List BitString) : ℚ :=
  (L.map (fun w => ((2 : ℚ)⁻¹) ^ alphaFloor a w.length)).sum

private theorem cantorRoundedCost_nonneg (a : ℚ) (L : List BitString) :
    0 ≤ cantorRoundedCost a L := by
  induction L with
  | nil => simp [cantorRoundedCost]
  | cons w L ih =>
      simpa only [cantorRoundedCost, List.map_cons, List.sum_cons] using
        add_nonneg (by positivity :
          (0 : ℚ) ≤ ((2 : ℚ)⁻¹) ^ alphaFloor a w.length) ih

private theorem cantorRoundedCost_ofReal (a : ℚ) (L : List BitString) :
    ENNReal.ofReal (cantorRoundedCost a L : ℝ) =
      (L.map (alphaFloorMass a)).sum := by
  induction L with
  | nil => simp [cantorRoundedCost]
  | cons w L ih =>
      have hL : (0 : ℝ) ≤ (cantorRoundedCost a L : ℝ) := by
        exact_mod_cast cantorRoundedCost_nonneg a L
      have hw : (0 : ℝ) ≤
          ((((2 : ℚ)⁻¹) ^ alphaFloor a w.length : ℚ) : ℝ) := by positivity
      have hcost : cantorRoundedCost a (w :: L) =
          ((2 : ℚ)⁻¹) ^ alphaFloor a w.length + cantorRoundedCost a L := by
        simp only [cantorRoundedCost, List.map_cons, List.sum_cons]
      rw [hcost, Rat.cast_add, ENNReal.ofReal_add hw hL, ih]
      simp only [List.map_cons, List.sum_cons]
      congr 1
      rw [ofReal_pow_half_eq_dyadicValue]
      simp only [dyadicValue, Nat.cast_one, one_div, ENNReal.inv_pow, alphaFloorMass]

private theorem cantorRoundedCost_filterMap (a : ℚ)
    (I : ℕ → Option BitString) (J : List ℕ) :
    ENNReal.ofReal (cantorRoundedCost a (J.filterMap I) : ℝ) =
      (J.map (fun j => (I j).elim 0 (alphaFloorMass a))).sum := by
  rw [cantorRoundedCost_ofReal]
  induction J with
  | nil => simp
  | cons j J ih => cases h : I j <;> simp [h, ih]

private theorem exists_small_rounded_cylinder_cover
    {X : Set CantorSeq} (hX : IsCompact X)
    (a : ℚ) (ha : 0 < a) (hnull : IsAlphaNull (a : ℝ) X)
    (ε : ℚ) (hε : 0 < ε) :
    ∃ L : List BitString,
      X ⊆ ⋃ w ∈ L, cantorCylinder w ∧ cantorRoundedCost a L < ε := by
  classical
  have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨I, hcover, hmass⟩ := hnull ((ε : ℝ) / 2) (by positivity)
  have hopen : ∀ j, IsOpen ((I j).elim ∅ cantorCylinder) := by
    intro j
    cases I j with
    | none => exact isOpen_empty
    | some w => exact isOpen_cantorCylinder w
  obtain ⟨J, hJ⟩ := hX.elim_finite_subcover
    (fun j => (I j).elim ∅ cantorCylinder) hopen hcover
  refine ⟨J.toList.filterMap I, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp (hJ hx)
    cases h : I j with
    | none => simp [h] at hxj
    | some w =>
        exact Set.mem_iUnion₂.mpr
          ⟨w, List.mem_filterMap.mpr ⟨j, by simpa using hj, h⟩,
            by simpa [h] using hxj⟩
  · have hmass' :
        ENNReal.ofReal
            (cantorRoundedCost a (J.toList.filterMap I) : ℝ) <
          ENNReal.ofReal (ε : ℝ) := by
      calc
        ENNReal.ofReal
            (cantorRoundedCost a (J.toList.filterMap I) : ℝ) =
            ∑ j ∈ J, (I j).elim 0 (alphaFloorMass a) := by
              rw [cantorRoundedCost_filterMap, Finset.sum_map_toList]
        _ ≤ ∑ j ∈ J, 2 * coverAlphaMass (a : ℝ) (I j) := by
              apply Finset.sum_le_sum
              intro j hj
              cases I j with
              | none => simp
              | some w => exact alphaFloorMass_le_two_mul a ha w
        _ = 2 * ∑ j ∈ J, coverAlphaMass (a : ℝ) (I j) := by
              rw [Finset.mul_sum]
        _ ≤ 2 * ∑' j, coverAlphaMass (a : ℝ) (I j) :=
              mul_le_mul_right (ENNReal.sum_le_tsum J) 2
        _ < 2 * ENNReal.ofReal ((ε : ℝ) / 2) :=
              ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hmass
        _ = ENNReal.ofReal (ε : ℝ) := by
              rw [← ENNReal.ofReal_ofNat 2,
                ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
              congr 1
              ring
    apply lt_of_not_ge
    intro hge
    exact (not_le_of_gt hmass')
      (ENNReal.ofReal_le_ofReal (by exact_mod_cast hge))

private def cantorLevelCovered (L : List BitString) (N : ℕ) : Prop :=
  ∀ w ∈ exactLengthPrograms N, ∃ v ∈ L, v <+: w

private instance cantorLevelCoveredDecidable (L : List BitString) (N : ℕ) :
    Decidable (cantorLevelCovered L N) := by
  unfold cantorLevelCovered
  infer_instance

private theorem cantorLevelCovered_primrec : PrimrecRel cantorLevelCovered := by
  have htest := (Primrec.eq (α := Bool)).comp
    primrec₂_normalFormIsPrefixB (Primrec.const true)
  have hp : PrimrecRel (fun v w : BitString => v <+: w) :=
    PrimrecPred.of_eq htest (fun p => normalFormIsPrefixB_iff p.1 p.2)
  have hex := hp.exists_mem_list
  have hall := hex.swap.forall_mem_list
  have h := hall.comp (primrec_exactLengthPrograms.comp Primrec.snd) Primrec.fst
  exact PrimrecPred.of_eq h (fun _ => Iff.rfl)

private theorem exists_cantorLevelCovered (L : List BitString)
    (hL : (Set.univ : Set CantorSeq) ⊆ ⋃ w ∈ L, cantorCylinder w) :
    ∃ N : ℕ, cantorLevelCovered L N := by
  classical
  refine ⟨L.toFinset.sup List.length, ?_⟩
  intro w hw
  have hwlen := exactLengthPrograms_length_eq _ w hw
  obtain ⟨v, hv, hvx⟩ := Set.mem_iUnion₂.mp
    (hL (Set.mem_univ (prependCantor w (fun _ => false))))
  refine ⟨v, hv, ?_⟩
  have hvlen : v.length ≤ w.length := by
    rw [hwlen]
    exact Finset.le_sup (f := List.length) (List.mem_toFinset.mpr hv)
  have hpre := cantorPrefix_mono (prependCantor w (fun _ => false)) hvlen
  have heq := (isCantorPrefix_iff_cantorPrefix_eq v
    (prependCantor w (fun _ => false))).mp hvx
  simpa only [heq, cantorPrefix_prepend] using hpre

private theorem exists_cantorCoverCertificate
    {X : Set CantorSeq} {f : ℕ → Option BitString}
    (hcompl : Xᶜ = ⋃ i, (f i).elim ∅ cantorCylinder)
    (L : List BitString) (hL : X ⊆ ⋃ w ∈ L, cantorCylinder w) :
    ∃ t N : ℕ, cantorLevelCovered (L ++ enumValues f t) N := by
  classical
  let U : ℕ → Set CantorSeq := fun i =>
    (⋃ w ∈ L, cantorCylinder w) ∪ (f i).elim ∅ cantorCylinder
  have hopen : ∀ i, IsOpen (U i) := by
    intro i
    apply IsOpen.union
    · exact isOpen_iUnion fun w =>
        isOpen_iUnion fun _ => isOpen_cantorCylinder w
    · cases f i with
      | none => exact isOpen_empty
      | some w => exact isOpen_cantorCylinder w
  have hcover : (Set.univ : Set CantorSeq) ⊆ ⋃ i, U i := by
    intro x _
    by_cases hx : x ∈ X
    · exact Set.mem_iUnion.mpr ⟨0, Or.inl (hL hx)⟩
    · have hxc : x ∈ ⋃ i, (f i).elim ∅ cantorCylinder := by
        rw [← hcompl]
        exact hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxc
      exact Set.mem_iUnion.mpr ⟨i, Or.inr hi⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  have hwhole : (Set.univ : Set CantorSeq) ⊆
      ⋃ w ∈ L ++ enumValues f (T.sup id + 1), cantorCylinder w := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hT hx)
    rcases hxi with hleft | hright
    · obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp hleft
      exact Set.mem_iUnion₂.mpr ⟨w, List.mem_append.mpr (Or.inl hw), hxw⟩
    · cases hfi : f i with
      | none => simp [hfi] at hright
      | some w =>
          have hw : w ∈ enumValues f (T.sup id + 1) :=
            (mem_enumValues_iff f _ w).mpr
              ⟨i, lt_of_le_of_lt (Finset.le_sup (f := id) hi)
                (Nat.lt_succ_self _), hfi⟩
          exact Set.mem_iUnion₂.mpr
            ⟨w, List.mem_append.mpr (Or.inr hw), by simpa [hfi] using hright⟩
  obtain ⟨N, hN⟩ := exists_cantorLevelCovered
    (L ++ enumValues f (T.sup id + 1)) hwhole
  exact ⟨T.sup id + 1, N, hN⟩

private theorem cantorLevelCovered_sound
    {X : Set CantorSeq} {f : ℕ → Option BitString}
    (hcompl : Xᶜ = ⋃ i, (f i).elim ∅ cantorCylinder)
    {L : List BitString} {t N : ℕ}
    (hcert : cantorLevelCovered (L ++ enumValues f t) N) :
    X ⊆ ⋃ w ∈ L, cantorCylinder w := by
  intro x hx
  have hp : cantorPrefix x N ∈ exactLengthPrograms N := by
    simpa only [cantorPrefix_length] using
      mem_exactLengthPrograms_self (cantorPrefix x N)
  obtain ⟨w, hw, hwp⟩ := hcert (cantorPrefix x N) hp
  have hxp : x ∈ cantorCylinder (cantorPrefix x N) := by
    apply (isCantorPrefix_iff_cantorPrefix_eq _ _).mpr
    simp only [cantorPrefix_length]
  have hxw : x ∈ cantorCylinder w := cantorCylinder_subset_of_prefix hwp hxp
  rcases List.mem_append.mp hw with hleft | hright
  · exact Set.mem_iUnion₂.mpr ⟨w, hleft, hxw⟩
  · obtain ⟨i, _, hfi⟩ := (mem_enumValues_iff f t w).mp hright
    have hxc : x ∈ Xᶜ := by
      rw [hcompl]
      exact Set.mem_iUnion.mpr ⟨i, by simpa [hfi] using hxw⟩
    exact (hxc hx).elim

private theorem cantorRoundedWeight_computable (a : ℚ) :
    Computable (fun w : BitString => ((2 : ℚ)⁻¹) ^ alphaFloor a w.length) := by
  have hmul := Primrec.nat_mul.comp
    (Primrec.const a.num.toNat) (Primrec.list_length (α := Bool))
  have hfloor := Primrec.nat_div.comp hmul (Primrec.const a.den)
  have h := computable_pow_half.comp hfloor.to_comp
  exact h.of_eq (fun _ => rfl)

private def cantorRoundedStep (a : ℚ) (_ : List BitString) (p : ℚ × BitString) : ℚ :=
  p.1 + ((2 : ℚ)⁻¹) ^ alphaFloor a p.2.length

private theorem cantorRoundedStep_computable (a : ℚ) :
    Computable₂ (cantorRoundedStep a) := by
  have hout := Computable.snd (α := List BitString) (β := ℚ × BitString)
  have hacc := (Computable.fst (α := ℚ) (β := BitString)).comp hout
  have hword := (Computable.snd (α := ℚ) (β := BitString)).comp hout
  have hweight := (cantorRoundedWeight_computable a).comp hword
  have h := computable₂_ratAdd.comp hacc hweight
  exact (h.of_eq (fun _ => rfl)).to₂

private theorem cantorRoundedCost_computable (a : ℚ) :
    Computable (cantorRoundedCost a) := by
  have h := computable_list_foldl
    (Computable.id : Computable (fun L : List BitString => L))
    (Computable.const (0 : ℚ)) (cantorRoundedStep_computable a)
  have hfold : ∀ (L : List BitString) (q : ℚ),
      L.foldl (fun z w => z + ((2 : ℚ)⁻¹) ^ alphaFloor a w.length) q =
      q + cantorRoundedCost a L := by
    intro L
    induction L with
    | nil =>
        intro q
        simp only [List.foldl_nil, cantorRoundedCost, List.map_nil,
          List.sum_nil, add_zero]
    | cons w L ih =>
        intro q
        calc
          (w :: L).foldl
              (fun z v => z + ((2 : ℚ)⁻¹) ^ alphaFloor a v.length) q =
              L.foldl
                (fun z v => z + ((2 : ℚ)⁻¹) ^ alphaFloor a v.length)
                (q + ((2 : ℚ)⁻¹) ^ alphaFloor a w.length) := by
                rw [List.foldl_cons]
          _ = (q + ((2 : ℚ)⁻¹) ^ alphaFloor a w.length) +
                cantorRoundedCost a L := ih _
          _ = q + cantorRoundedCost a (w :: L) := by
                simp only [cantorRoundedCost, List.map_cons, List.sum_cons]
                ring
  exact h.of_eq (fun L => by
    simpa only [cantorRoundedStep, id_eq, zero_add] using hfold L 0)

private abbrev CantorCoverCertificate : Type := List BitString × (ℕ × ℕ)

private def cantorCertificateOfCode (n : ℕ) : CantorCoverCertificate :=
  (Encodable.decode n).getD ([], 0, 0)

private theorem cantorCertificateOfCode_computable : Computable cantorCertificateOfCode := by
  have h := Computable.option_getD
    (Computable.decode (α := CantorCoverCertificate)) (Computable.const ([], 0, 0))
  exact h.of_eq (fun _ => rfl)

private def cantorCertificateCovers (f : ℕ → Option BitString)
    (c : CantorCoverCertificate) : Bool :=
  decide (cantorLevelCovered (c.1 ++ enumValues f c.2.1) c.2.2)

private theorem cantorCertificateCovers_computable
    (f : ℕ → Option BitString) (hf : Computable f) :
    Computable (cantorCertificateCovers f) := by
  have hL := Computable.fst (α := List BitString) (β := ℕ × ℕ)
  have hout := Computable.snd (α := List BitString) (β := ℕ × ℕ)
  have ht := (Computable.fst (α := ℕ) (β := ℕ)).comp hout
  have hN := (Computable.snd (α := ℕ) (β := ℕ)).comp hout
  have hseq := hf.comp (Computable.snd (α := Unit) (β := ℕ))
  have hvalues := computable_enumValues hseq.to₂
  have he := hvalues.comp ((Computable.const ()).pair ht)
  have happend := Computable.list_append.comp hL he
  have htest : Computable (fun p : List BitString × ℕ =>
      decide (cantorLevelCovered p.1 p.2)) := cantorLevelCovered_primrec.decide.to_comp
  have h := htest.comp (happend.pair hN)
  exact h.of_eq (fun _ => rfl)

private def cantorCertificateBudget (a : ℚ) (p : ℚ × CantorCoverCertificate) : Bool :=
  decide (cantorRoundedCost a p.2.1 < p.1)

private theorem cantorCertificateBudget_computable (a : ℚ) :
    Computable (cantorCertificateBudget a) := by
  have heps := Computable.fst (α := ℚ) (β := CantorCoverCertificate)
  have hc := Computable.snd (α := ℚ) (β := CantorCoverCertificate)
  have hL := (Computable.fst (α := List BitString) (β := ℕ × ℕ)).comp hc
  have hcost := (cantorRoundedCost_computable a).comp hL
  have h := ComputableReals.primrec_ratLt.decide.to_comp.comp hcost heps
  exact h.of_eq (fun _ => rfl)

private def cantorCertificateTest (f : ℕ → Option BitString) (a : ℚ) (p : ℚ × ℕ) : Bool :=
  decide (p.1 ≤ 0) ||
    (cantorCertificateCovers f (cantorCertificateOfCode p.2) &&
      cantorCertificateBudget a (p.1, cantorCertificateOfCode p.2))

private theorem cantorCertificateTest_computable
    (f : ℕ → Option BitString) (hf : Computable f) (a : ℚ) :
    Computable (cantorCertificateTest f a) := by
  have heps := Computable.fst (α := ℚ) (β := ℕ)
  have hindex := Computable.snd (α := ℚ) (β := ℕ)
  have hc := cantorCertificateOfCode_computable.comp hindex
  have hcover := (cantorCertificateCovers_computable f hf).comp hc
  have hbudget := (cantorCertificateBudget_computable a).comp (heps.pair hc)
  have hnonpos := ComputableReals.primrec_ratLe.decide.to_comp.comp
    heps (Computable.const (0 : ℚ))
  have hboth := Primrec.and.to_comp.comp hcover hbudget
  have h := Primrec.or.to_comp.comp hnonpos hboth
  exact h.of_eq (fun _ => rfl)

private theorem cantorSmallCovers_computable {X : Set CantorSeq}
    (f : ℕ → Option BitString) (hf : Computable f)
    (hcompl : Xᶜ = ⋃ i, (f i).elim ∅ cantorCylinder) (a : ℚ)
    (hsmall : ∀ ε : ℚ, 0 < ε → ∃ L : List BitString,
      X ⊆ ⋃ w ∈ L, cantorCylinder w ∧ cantorRoundedCost a L < ε) :
    ∃ g : ℚ → List BitString, Computable g ∧
      ∀ ε : ℚ, 0 < ε →
        X ⊆ ⋃ w ∈ g ε, cantorCylinder w ∧ cantorRoundedCost a (g ε) < ε := by
  classical
  have hex : ∀ ε : ℚ, ∃ n : ℕ, cantorCertificateTest f a (ε, n) = true := by
    intro ε
    by_cases hε : 0 < ε
    · obtain ⟨L, hL, hcost⟩ := hsmall ε hε
      obtain ⟨t, N, hN⟩ := exists_cantorCoverCertificate hcompl L hL
      refine ⟨Encodable.encode ((L, t, N) : CantorCoverCertificate), ?_⟩
      simp [cantorCertificateTest, cantorCertificateOfCode,
        cantorCertificateCovers, cantorCertificateBudget, not_le.mpr hε, hN, hcost]
    · have hnonpos : ε ≤ 0 := le_of_not_gt hε
      exact ⟨0, by simp [cantorCertificateTest, hnonpos]⟩
  have hdecide := (cantorCertificateTest_computable f hf a).of_eq
    (g := fun p : ℚ × ℕ => decide (cantorCertificateTest f a p = true))
    (fun p => by cases h : cantorCertificateTest f a p <;> simp)
  have hfind := Computable.find hdecide.computablePred hex
  have hc := cantorCertificateOfCode_computable.comp hfind
  have hg := (Computable.fst (α := List BitString) (β := ℕ × ℕ)).comp hc
  refine ⟨fun ε => (cantorCertificateOfCode (Nat.find (hex ε))).1,
    hg.of_eq (fun _ => rfl), ?_⟩
  intro ε hε
  beta_reduce
  obtain ⟨n0, hn0⟩ : ∃ n0, n0 = Nat.find (hex ε) := ⟨_, rfl⟩
  have hs : cantorCertificateTest f a (ε, n0) = true := by
    rw [hn0]
    exact Nat.find_spec (hex ε)
  rw [← hn0]
  simp only [cantorCertificateTest, cantorCertificateCovers,
    cantorCertificateBudget, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hgood := hs.resolve_left (not_le.mpr hε)
  have hcert := hgood.1
  have hcovered := cantorLevelCovered_sound (f := f) hcompl hcert
  exact ⟨hcovered, hgood.2⟩


private theorem tsum_cantorList_mass
    (f : BitString → ℝ≥0∞) (L : List BitString) :
    (∑' j : ℕ, (L[j]?).elim 0 f) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons w L ih =>
      rw [tsum_eq_zero_add' ENNReal.summable]
      simpa using congrArg (fun z : ℝ≥0∞ => f w + z) ih

private theorem cantorList_mass_le_floorMass
    (a : ℚ) (ha : 0 < a) (L : List BitString) :
    (L.map (intervalAlphaMass (a : ℝ))).sum ≤
      (L.map (alphaFloorMass a)).sum := by
  induction L with
  | nil => simp
  | cons w L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (intervalAlphaMass_le_alphaFloorMass a ha w) ih

private theorem isEffectiveAlphaNull_of_computable_cylinder_covers
    (X : Set CantorSeq) (a : ℚ) (ha : 0 < a)
    (g : ℚ → List BitString) (hg : Computable g)
    (hcover : ∀ ε : ℚ, 0 < ε →
      X ⊆ ⋃ w ∈ g ε, cantorCylinder w)
    (hcost : ∀ ε : ℚ, 0 < ε → cantorRoundedCost a (g ε) < ε) :
    IsEffectiveAlphaNull (a : ℝ) X := by
  refine ⟨fun ε j => (g ε)[j]?, ?_, ?_⟩
  · have hlist := hg.comp (Computable.fst (α := ℚ) (β := ℕ))
    have hindex := Computable.snd (α := ℚ) (β := ℕ)
    have hget := (Primrec.list_getElem? (α := BitString)).to_comp
    have h := hget.comp hlist hindex
    exact (h.of_eq (fun _ => rfl)).to₂
  · intro ε hε
    constructor
    · intro x hx
      obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp (hcover ε hε hx)
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      simpa only [hj, Option.elim_some] using hxw
    · calc
        (∑' j : ℕ, coverAlphaMass (a : ℝ) ((g ε)[j]?)) =
            ((g ε).map (intervalAlphaMass (a : ℝ))).sum :=
          tsum_cantorList_mass (intervalAlphaMass (a : ℝ)) (g ε)
        _ ≤ ((g ε).map (alphaFloorMass a)).sum :=
          cantorList_mass_le_floorMass a ha (g ε)
        _ = ENNReal.ofReal (cantorRoundedCost a (g ε) : ℝ) :=
          (cantorRoundedCost_ofReal a (g ε)).symm
        _ < ENNReal.ofReal (ε : ℝ) := by
          apply (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hε)).mpr
          exact_mod_cast hcost ε hε


private abbrev CantorEnumeration : Type :=
  {f : ℕ → Option BitString // Computable f}

private def cantorEnumerationCode (f : CantorEnumeration) :
    {g : ℕ → ℕ // Computable g} :=
  ⟨fun n => Encodable.encode (f.1 n), Computable.encode_iff.mpr f.2⟩

private theorem cantorEnumerationCode_injective :
    Function.Injective cantorEnumerationCode := by
  intro f g h
  apply Subtype.ext
  funext n
  apply Encodable.encode_injective
  exact congrArg
    (fun q : {q : ℕ → ℕ // Computable q} => q.1 n) h

private instance : Countable CantorEnumeration :=
  Function.Injective.countable
    (f := cantorEnumerationCode) cantorEnumerationCode_injective

private def cantorClosedEnumeration (f : CantorEnumeration) :
    {X : Set CantorSeq // ComputablyClosedCantor X} :=
  ⟨(⋃ i, (f.1 i).elim ∅ cantorCylinder)ᶜ, by
    refine ⟨f.1, f.2, ?_⟩
    exact compl_compl _⟩

private theorem cantorClosedEnumeration_surjective :
    Function.Surjective cantorClosedEnumeration := by
  intro X
  obtain ⟨f, hf, hX⟩ := X.2
  refine ⟨⟨f, hf⟩, ?_⟩
  apply Subtype.ext
  change (⋃ i, (f i).elim ∅ cantorCylinder)ᶜ = X.1
  rw [← hX, compl_compl]

/-- There are countably many computably closed subsets of Cantor space.
Lutz–Mayordomo, Theorem 3.8. -/
theorem computablyClosedCantor_countable :
    {X : Set CantorSeq | ComputablyClosedCantor X}.Countable := by
  change Countable {X : Set CantorSeq // ComputablyClosedCantor X}
  exact Function.Surjective.countable
    (f := cantorClosedEnumeration) cantorClosedEnumeration_surjective

/-- Constructive set dimension is stable under arbitrary indexed unions.
Lutz–Mayordomo, equation (1.3). -/
theorem constructiveSetDimension_iUnion
    {ι : Sort*} (F : ι → Set CantorSeq) :
    constructiveSetDimension (⋃ i, F i) =
      ⨆ i, constructiveSetDimension (F i) := by
  unfold constructiveSetDimension
  apply le_antisymm
  · refine iSup₂_le fun x hx => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact le_iSup_of_le i (le_iSup₂_of_le x hi le_rfl)
  · refine iSup_le fun i => iSup₂_le fun x hx => ?_
    exact le_iSup₂_of_le x (Set.mem_iUnion.mpr ⟨i, hx⟩) le_rfl

/-- Constructive set dimension is stable under arbitrary collections of
sets. Lutz–Mayordomo, equation (1.3). -/
theorem constructiveSetDimension_sUnion (F : Set (Set CantorSeq)) :
    constructiveSetDimension (⋃₀ F) =
      ⨆ X ∈ F, constructiveSetDimension X := by
  unfold constructiveSetDimension
  apply le_antisymm
  · refine iSup₂_le fun x hx => ?_
    obtain ⟨X, hX, hx⟩ := Set.mem_sUnion.mp hx
    exact le_iSup₂_of_le X hX (le_iSup₂_of_le x hx le_rfl)
  · refine iSup₂_le fun X hX => iSup₂_le fun x hx => ?_
    exact le_iSup₂_of_le x (Set.mem_sUnion.mpr ⟨X, hX, hx⟩) le_rfl


private theorem computablyClosed_isEffectiveAlphaNull
    {X : Set CantorSeq} (hX : IsEffectiveOpen Xᶜ)
    {a : ℚ} (ha : 0 < a) (hnull : IsAlphaNull (a : ℝ) X) :
    IsEffectiveAlphaNull (a : ℝ) X := by
  have hclosed : IsClosed X := by
    simpa only [compl_compl] using hX.isOpen.isClosed_compl
  have hcompact : IsCompact X := hclosed.isCompact
  obtain ⟨f, hf, hcompl⟩ := hX
  obtain ⟨g, hg, hgood⟩ := cantorSmallCovers_computable f hf hcompl a
    (fun ε hε => exists_small_rounded_cylinder_cover hcompact a ha hnull ε hε)
  exact isEffectiveAlphaNull_of_computable_cylinder_covers X a ha g hg
    (fun ε hε => (hgood ε hε).1) (fun ε hε => (hgood ε hε).2)

/-- Constructive dimension equals Hausdorff dimension on a computably
closed Cantor set. Lutz–Mayordomo, Theorem 3.8. -/
theorem constructiveSetDimension_eq_dimH_of_computablyClosed
    (X : Set CantorSeq) (hX : ComputablyClosedCantor X) :
    constructiveSetDimension X = dimH X := by
  refine le_antisymm ?_ (dimH_le_constructiveSetDimension X)
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  rcases eq_top_or_lt_top b with rfl | hbtop
  · exact le_top
  have hdim : dimH X ≠ ⊤ := ne_top_of_lt hb
  have hreal : (dimH X).toReal < b.toReal :=
    (ENNReal.toReal_lt_toReal hdim hbtop.ne).mpr hb
  obtain ⟨a, ha, hab⟩ := exists_rat_btwn hreal
  have haR : (0 : ℝ) < (a : ℝ) :=
    lt_of_le_of_lt ENNReal.toReal_nonneg ha
  have haQ : (0 : ℚ) < a := by exact_mod_cast haR
  have hgap : dimH X < ENNReal.ofReal (a : ℝ) :=
    (ENNReal.lt_ofReal_iff_toReal_lt hdim).mpr ha
  have hnull : IsAlphaNull (a : ℝ) X := by
    apply isAlphaNull_of_hausdorffDim_lt
    apply (ENNReal.ofReal_lt_ofReal_iff haR).mp
    rw [← EffectiveDimension.CantorMetric.dimH_eq_ofReal_cylinderHausdorffDim]
    exact hgap
  have heff := computablyClosed_isEffectiveAlphaNull hX haQ hnull
  have hle : constructiveSetDimension X ≤ ENNReal.ofReal (a : ℝ) :=
    iSup₂_le fun x hx => cdim_le_of_isEffectiveAlphaNull haQ
      (heff.mono_set (Set.singleton_subset_iff.mpr hx))
  exact hle.trans (ENNReal.ofReal_le_of_le_toReal hab.le)

/-- The correspondence holds for any collection of computably closed
pieces; the collection needs no uniform enumeration.
Lutz–Mayordomo, Theorem 3.8 and equation (1.3). -/
theorem constructiveSetDimension_sUnion_eq_dimH
    (F : Set (Set CantorSeq)) (hF : ∀ X ∈ F, ComputablyClosedCantor X) :
    constructiveSetDimension (⋃₀ F) = dimH (⋃₀ F) := by
  have hcount : F.Countable :=
    computablyClosedCantor_countable.mono (fun X hX => hF X hX)
  rw [constructiveSetDimension_sUnion, dimH_sUnion hcount]
  apply le_antisymm
  · refine iSup₂_le fun X hX => ?_
    rw [constructiveSetDimension_eq_dimH_of_computablyClosed X (hF X hX)]
    exact le_iSup₂_of_le X hX le_rfl
  · refine iSup₂_le fun X hX => ?_
    rw [← constructiveSetDimension_eq_dimH_of_computablyClosed X (hF X hX)]
    exact le_iSup₂_of_le X hX le_rfl

/-- Arbitrarily indexed unions of computably closed Cantor sets satisfy
the dimension correspondence. Lutz–Mayordomo, Theorem 3.8. -/
theorem constructiveSetDimension_iUnion_eq_dimH
    {ι : Sort*} (F : ι → Set CantorSeq)
    (hF : ∀ i, ComputablyClosedCantor (F i)) :
    constructiveSetDimension (⋃ i, F i) = dimH (⋃ i, F i) := by
  have hUnion : (⋃ i, F i) = ⋃₀ Set.range F := by ext x; simp
  rw [hUnion]
  apply constructiveSetDimension_sUnion_eq_dimH
  rintro X ⟨i, rfl⟩
  exact hF i

/-- A non-uniform countable union of computably closed Cantor sets has
constructive dimension equal to Hausdorff dimension.
Lutz–Mayordomo, Theorem 3.8 and equation (1.3). -/
theorem constructiveSetDimension_eq_dimH_of_iUnion_computablyClosed
    (X : Set CantorSeq) (F : ℕ → Set CantorSeq)
    (hUnion : X = ⋃ i, F i) (hClosed : ∀ i, ComputablyClosedCantor (F i)) :
    constructiveSetDimension X = dimH X := by
  rw [hUnion]
  exact constructiveSetDimension_iUnion_eq_dimH F hClosed

end
end Kolmogorov.PointToSet

