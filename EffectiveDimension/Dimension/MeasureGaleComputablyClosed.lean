/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.MeasureGaleComplexity
import EffectiveDimension.Dimension.KaryCoverSearch

/-!
# Lutz–Mayordomo, Theorem 3.8: computably closed correspondence

Lutz and Mayordomo, *Dimensions of points in self-similar fractals*,
Theorem 3.8 (Hitchcock): if `X ⊆ Σ^∞` is any union (not necessarily
effective) of computably closed, i.e. `Π⁰₁`, sets, then
`cdim(X) = dim_H(X)`.  Here `cdim = cdim^μ` for the uniform measure `μ` on
`Σ^∞` and `dim_H` is Hausdorff dimension in the metric `ρ_μ`
(`Σ = {0,…,k-1}`, `k ≥ 2`).  A set `P` is computably closed when its
complement is the union of a computably enumerated family of cylinders.

## Proof

`dim_H(X) ≤ cdim(X)` holds for every `X`: constructive supergales are
supergales, and Theorem 3.6 identifies `dim_H` with the supergale infimum.

`cdim(X) ≤ sup_{S ∈ X} cdim({S})` for every `X` and every computable strongly
positive measure: if `cdim({S}) < s'' < s'` for all `S ∈ X`, Theorem 4.1 gives
infinitely many prefixes with `K < s'' I`, and the single prefix-mass gale
`m(w)ν(w)^{-s'}` succeeds on every `S ∈ X`.

Finally let `P` be computably closed, `S ∈ P` and `dim_H(P) < s = a/b`.
Then `H^s(P) = 0`, so `P` has countable cylinder covers of arbitrarily small
`s`-cost, finite ones by compactness, and finite ones of small rounded cost
`∑ k^{-⌊|w| a / b⌋}`.  Since `Pᶜ` is effectively open, such covers `G_n` of
rounded cost `< 2^{-n}` can be found effectively (`KaryCoverSearch`).  The
words in `⋃ G_n` form an enumerable set of finite `s`-mass, so Kraft–Chaitin
coding gives `K(w) ≤ s I(w) + C` on it.  Each `G_n` contains a prefix of `S`,
and these prefixes get arbitrarily long, so `liminf K/I ≤ s` along `S` and
`cdim({S}) ≤ s` by Theorem 4.1.  Hence `cdim({S}) ≤ dim_H(P) ≤ dim_H(X)` for
`S ∈ P ⊆ X`, and `cdim(X) ≤ dim_H(X)`.
-/

open scoped ENNReal BigOperators Topology Computability
open Filter

namespace Kolmogorov
namespace LutzMayordomo

open Kolmogorov.LSCCalculus Kolmogorov.PointToSet

noncomputable section

/-! ### Constructive dimension dominates Hausdorff dimension -/

section Lower

variable {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]

theorem dimH_le_cdimNu (μ : StronglyPositiveMeasure α) (X : Set (NuSpace μ)) :
    dimH X ≤ cdimNu μ.ν X := by
  rw [(μ.lutzMayordomo_theorem3_6_hausdorff X).2]
  refine biInf_mono fun s hs => ?_
  obtain ⟨hs0, d, hd, -, hsucc⟩ := hs
  exact ⟨hs0, d, hd, hsucc⟩

end Lower

/-! ### Point characterization of constructive dimension -/

section Point

variable {k : ℕ} [Nontrivial (Fin k)]

/-- `cdim^ν(X) ≤ sup_{S ∈ X} cdim^ν({S})`. -/
theorem cdimNu_le_iSup (μ : StronglyPositiveMeasure (Fin k)) (hc : IsComputableMeasure μ.ν)
    (X : Set (ℕ → Fin k)) :
    cdimNu μ.ν X ≤ ⨆ S ∈ X, cdimNu μ.ν {S} := by
  set M := ⨆ S ∈ X, cdimNu μ.ν {S} with hM
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hMt => ?_
  set x := M.toReal with hx
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
  have hMx : M = ENNReal.ofReal x := (ENNReal.ofReal_toReal hMt.ne).symm
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨a, b, ha, hb, hlow, hhigh⟩ :=
    exists_ratio_btwn (show 0 ≤ x + ε / 3 by positivity) (show x + ε / 3 < x + ε by linarith)
  have hlt : M < ENNReal.ofReal (x + ε / 3) := by
    rw [hMx]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have hmem : (a : ℝ) / b ∈ nuConstrSupergaleSet μ.ν X := by
    refine ⟨by positivity, pmGale μ ((a : ℝ) / b), pmGale_isSupergale μ _,
      pmGale_isConstructive μ hc ha hb, fun S hS => ?_⟩
    have hS : liminf (nuComplexityRate μ.ν S) atTop < ENNReal.ofReal (x + ε / 3) :=
      ((liminf_le_cdimNu μ hc S).trans (le_iSup₂_of_le S hS le_rfl)).trans_lt hlt
    have hfreq : ∃ᶠ m in atTop, nuComplexityRate μ.ν S m < ENNReal.ofReal (x + ε / 3) :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) hS
    exact pmGale_succeeds μ hlow S ((hfreq.and_eventually (eventually_ge_atTop 1)).mono
      fun m hm => (nuComplexityRate_lt_iff μ S hm.2 _).mp hm.1)
  calc cdimNu μ.ν X ≤ ENNReal.ofReal ((a : ℝ) / b) := iInf₂_le _ hmem
    _ ≤ ENNReal.ofReal (x + ε) := ENNReal.ofReal_le_ofReal hhigh.le
    _ = M + ε := by rw [ENNReal.ofReal_add hx0 hε'.le, ← hMx, ENNReal.ofReal_coe_nnreal]

end Point

/-! ### Coding an enumerable set of finite mass -/

section Coding

variable {k : ℕ}

/-- Binary codes of the words satisfying `D`. -/
def wordCodeDomain (D : List (Fin k) → Prop) (x : BitString) : Prop :=
  ∃ w : List (Fin k), D w ∧ wordBits (Fin k) w = x

/-- The coding cost `s · I_ν(w)` of the word coded by `x`. -/
def wordCodeCost (ν : List (Fin k) → ℝ) (s : ℚ) (D : List (Fin k) → Prop)
    (x : Subtype (wordCodeDomain D)) : ℝ :=
  (s : ℝ) * nuInfo ν (billingsleyWordCodeDecode k x.val)

theorem wordCodeDomain_decode {D : List (Fin k) → Prop} {x : BitString}
    (hx : wordCodeDomain D x) :
    wordBits (Fin k) (billingsleyWordCodeDecode k x) = x ∧ D (billingsleyWordCodeDecode k x) := by
  obtain ⟨w, hw, rfl⟩ := hx
  rw [billingsleyWordCodeDecode_wordBits]
  exact ⟨rfl, hw⟩

variable (μ : StronglyPositiveMeasure (Fin k))

theorem wordCodeCost_upperSemicomputable (hc : IsComputableMeasure μ.ν) (s : ℚ) (hs : 0 < s)
    {D : List (Fin k) → Prop} (hD : IsREIn (∅ : Set ℕ) D) :
    IsUpperSemicomputableOnIn (∅ : Set ℕ) (wordCodeDomain D) (wordCodeCost μ.ν s D) := by
  have hν : IsLowerSemicomputableIn (∅ : Set ℕ) μ.ν := hc.compReal.weak.lsc
  let E : List (Fin k) × ℚ → Prop := fun wq =>
    D wq.1 ∧ (s : ℝ) * nuInfo μ.ν wq.1 < (wq.2 : ℝ)
  have hE : IsREIn (∅ : Set ℕ) E :=
    (hD.comp (Computable.fst : Computable
      (fun wq : List (Fin k) × ℚ => wq.1)).computableIn).and (nuCost_upperCut μ hν s hs)
  have hMap := ((wordBits_computable k).comp (Computable.fst : Computable
      (fun wq : List (Fin k) × ℚ => wq.1))).pair
    (Computable.snd : Computable (fun wq : List (Fin k) × ℚ => wq.2))
  have hImage := hE.image hMap
  refine ⟨fun xq : BitString × ℚ =>
      ∃ wq : List (Fin k) × ℚ, E wq ∧ (wordBits (Fin k) wq.1, wq.2) = xq, hImage, ?_, ?_⟩
  · rintro x q ⟨⟨w, r⟩, ⟨hw, hcost⟩, hpair⟩
    have hx : wordBits (Fin k) w = x := congrArg Prod.fst hpair
    have hr : r = q := congrArg Prod.snd hpair
    subst hr
    refine ⟨⟨w, hw, hx⟩, ?_⟩
    show (s : ℝ) * nuInfo μ.ν (billingsleyWordCodeDecode k x) < (r : ℝ)
    rw [← hx, billingsleyWordCodeDecode_wordBits]
    exact hcost
  · intro x ε hε
    obtain ⟨w, hw, hx⟩ := x.property
    obtain ⟨q, hlow, hhigh⟩ :=
      exists_rat_btwn (lt_add_of_pos_right ((s : ℝ) * nuInfo μ.ν w) hε)
    refine ⟨q, ⟨(w, q), ⟨hw, hlow⟩, Prod.ext hx rfl⟩, ?_⟩
    have hDecode : billingsleyWordCodeDecode k x.val = w := by
      rw [← hx, billingsleyWordCodeDecode_wordBits]
    simpa only [wordCodeCost, hDecode] using hhigh

/-- An enumerable set of words whose finite subsets have bounded `s`-mass
consists of words of complexity at most `s I_ν(w)` up to a constant. -/
theorem coding_bound_of_domain (hc : IsComputableMeasure μ.ν) (s : ℚ) (hs : 0 < s)
    {D : List (Fin k) → Prop} (hD : IsREIn (∅ : Set ℕ) D) (M : ℝ)
    (hfin : ∀ F : Finset (List (Fin k)), (∀ w ∈ F, D w) → ∑ w ∈ F, μ.ν w ^ (s : ℝ) ≤ M) :
    ∃ C : ℕ, ∀ w, D w →
      (kAryWordComplexity k ∅ w : ℝ) ≤ (s : ℝ) * nuInfo μ.ν w + C := by
  have hupper := wordCodeCost_upperSemicomputable μ hc s hs hD
  have hterm : ∀ x : Subtype (wordCodeDomain D),
      (2 : ℝ≥0∞) ^ (-wordCodeCost μ.ν s D x) =
        ENNReal.ofReal (μ.ν (billingsleyWordCodeDecode k x.val) ^ (s : ℝ)) := by
    intro x
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [h2, ENNReal.ofReal_rpow_of_pos (by norm_num), wordCodeCost,
      μ.two_rpow_neg_mul_nuInfo]
  let φ : Subtype (wordCodeDomain D) → {w // D w} := fun x =>
    ⟨billingsleyWordCodeDecode k x.val, (wordCodeDomain_decode x.property).2⟩
  have hinj : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext
    rw [← (wordCodeDomain_decode x.property).1, ← (wordCodeDomain_decode y.property).1]
    exact congrArg (fun w : {w // D w} => wordBits (Fin k) w.val) hxy
  have hsub : (∑' w : {w // D w}, ENNReal.ofReal (μ.ν w.val ^ (s : ℝ))) ≤ ENNReal.ofReal M := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => Real.rpow_nonneg (μ.nonneg _) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := hfin (F.map ⟨Subtype.val, Subtype.val_injective⟩) (by
      intro w hw
      obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hw
      exact v.property)
    simpa using h
  have hmass : (∑' x : Subtype (wordCodeDomain D), (2 : ℝ≥0∞) ^ (-wordCodeCost μ.ν s D x)) ≤
      ENNReal.ofReal M := by
    calc (∑' x : Subtype (wordCodeDomain D), (2 : ℝ≥0∞) ^ (-wordCodeCost μ.ν s D x))
        = ∑' x : Subtype (wordCodeDomain D),
            (fun w : {w // D w} => ENNReal.ofReal (μ.ν w.val ^ (s : ℝ))) (φ x) :=
          tsum_congr hterm
      _ ≤ ∑' w : {w // D w}, ENNReal.ofReal (μ.ν w.val ^ (s : ℝ)) :=
          ENNReal.tsum_comp_le_tsum_of_injective hinj
            (fun w : {w // D w} => ENNReal.ofReal (μ.ν w.val ^ (s : ℝ)))
      _ ≤ ENNReal.ofReal M := hsub
  obtain ⟨C, hC⟩ := oracle_coding_finite_mass (∅ : Set ℕ) (wordCodeDomain D)
    (wordCodeCost μ.ν s D) hupper _ hmass ENNReal.ofReal_lt_top
  refine ⟨C, fun w hw => ?_⟩
  have h := hC ⟨wordBits (Fin k) w, ⟨w, hw, rfl⟩⟩
  simpa only [kAryWordComplexity, wordCodeCost, billingsleyWordCodeDecode_wordBits] using h

/-- Infinitely many prefixes coded at cost `s I_ν + C` force
`cdim^ν({S}) ≤ s`. -/
theorem cdimNu_singleton_le_of_frequently [Nontrivial (Fin k)] (hc : IsComputableMeasure μ.ν)
    (S : ℕ → Fin k) {s : ℝ} (hs0 : 0 ≤ s) (C : ℝ)
    (hfreq : ∃ᶠ m in atTop,
      (kAryWordComplexity k ∅ (seqPrefix S m) : ℝ) ≤ s * nuInfo μ.ν (seqPrefix S m) + C) :
    cdimNu μ.ν {S} ≤ ENNReal.ofReal s := by
  refine (cdimNu_le_liminf μ hc S).trans ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨κ, hκ, hlin⟩ := μ.exists_nuInfo_linear
  obtain ⟨N, hN⟩ := exists_nat_gt (|C| / (κ * ε))
  have hsmall : ∃ᶠ m in atTop, nuComplexityRate μ.ν S m ≤ ENNReal.ofReal (s + ε) := by
    refine (hfreq.and_eventually (eventually_ge_atTop (N + 1))).mono fun m hm => ?_
    have hm0 : 0 < m := by omega
    have hI := hlin (seqPrefix S m)
    rw [seqPrefix_length] at hI
    have hκε : 0 < κ * ε := mul_pos hκ hε'
    have hNm : (N : ℝ) ≤ m := by exact_mod_cast (show N ≤ m by omega)
    have hCI : C ≤ ε * nuInfo μ.ν (seqPrefix S m) := by
      have h1 : |C| ≤ κ * ε * m := by
        rw [div_lt_iff₀ hκε] at hN
        nlinarith
      nlinarith [le_abs_self C]
    refine nuComplexityRate_le_of μ S hm0 ?_
    nlinarith [hm.1]
  calc liminf (nuComplexityRate μ.ν S) atTop ≤ ENNReal.ofReal (s + ε) :=
        liminf_le_of_frequently_le hsmall (by isBoundedDefault)
    _ = ENNReal.ofReal s + ε := by rw [ENNReal.ofReal_add hs0 hε'.le, ENNReal.ofReal_coe_nnreal]

end Coding

/-! ### Small cylinder covers from small Hausdorff dimension -/

section Cover

open MeasureTheory

variable {α : Type*} [Fintype α] [Nontrivial α]

/-- If `dim_H(X) < a` with `a > 0`, then `X` has countable cylinder covers of
arbitrarily small `a`-cost `∑ ν(w)^a`. -/
theorem exists_cyl_cover_of_dimH_lt (μ : StronglyPositiveMeasure α) (X : Set (NuSpace μ))
    {a : ℝ} (ha : 0 < a) (h : dimH X < ENNReal.ofReal a) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ o : ℕ → Option (List α), X ⊆ ⋃ n, (o n).elim ∅ μ.nuCyl ∧
      ∑' n, (o n).elim 0 (fun w => nuE μ.ν w ^ a) < ε := by
  classical
  borelize (NuSpace μ)
  obtain ⟨δ, hδ, hδ1, hdecay⟩ := μ.exists_decay
  set η : ℝ≥0∞ := min ε 1 with hη
  have hη0 : 0 < η := lt_min hε one_pos
  have hηtop : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη0.ne'
  have hnull : μH[a] X = 0 := by
    have := hausdorffMeasure_of_dimH_lt (s := X) (d := Real.toNNReal a) h
    rwa [Real.coe_toNNReal _ ha.le] at this
  have hF : (⨅ (t : ℕ → Set (NuSpace μ)) (_ : X ⊆ ⋃ n, t n)
      (_ : ∀ n, Metric.ediam (t n) ≤ 1),
      ∑' n, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ a) = 0 := by
    apply le_antisymm _ zero_le
    rw [← hnull, Measure.hausdorffMeasure_apply]
    exact le_iSup₂_of_le (1 : ℝ≥0∞) one_pos le_rfl
  obtain ⟨t, hcov, hcost⟩ : ∃ t : ℕ → Set (NuSpace μ), X ⊆ ⋃ n, t n ∧
      ∑' n, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ a < η / 2 := by
    have hpos := hη2
    rw [← hF] at hpos
    obtain ⟨t, ht⟩ := iInf_lt_iff.mp hpos
    obtain ⟨hcov, ht⟩ := iInf_lt_iff.mp ht
    obtain ⟨-, ht⟩ := iInf_lt_iff.mp ht
    exact ⟨t, hcov, ht⟩
  have hsmall : ∀ (S : ℕ → α) (ε : ℝ≥0∞), 0 < ε →
      ∃ m, nuE μ.ν (seqPrefix S m) ^ a ≤ ε := by
    intro S ε hε
    have hlt : (1 - δ) ^ a < 1 := Real.rpow_lt_one (by linarith) (by linarith) ha
    have htend : Tendsto (fun m : ℕ => ENNReal.ofReal (((1 - δ) ^ a) ^ m)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by linarith) a) hlt)
    obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    refine ⟨m, le_trans ?_ hm.le⟩
    rw [nuE, ENNReal.ofReal_rpow_of_nonneg (μ.nonneg _) ha.le]
    apply ENNReal.ofReal_le_ofReal
    have h1 := (hdecay (seqPrefix S m)).2
    rw [seqPrefix_length] at h1
    calc μ.ν (seqPrefix S m) ^ a ≤ ((1 - δ) ^ m) ^ a :=
          Real.rpow_le_rpow (μ.nonneg _) h1 ha.le
      _ = ((1 - δ) ^ a) ^ m := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
            ← Real.rpow_mul (by linarith), mul_comm]
  let e : ℕ → ℝ≥0∞ := fun n => η / 2 * (2⁻¹ : ℝ≥0∞) ^ (n + 1)
  have hepos : ∀ n, 0 < e n := fun n =>
    ENNReal.mul_pos hη2.ne' (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _).ne'
  let cost : Option (List α) → ℝ≥0∞ := fun o => o.elim 0 fun w => nuE μ.ν w ^ a
  have hword : ∀ n, ∃ o : Option (List α), t n ⊆ o.elim ∅ μ.nuCyl ∧
      cost o ≤ (⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ a) + e n := by
    intro n
    by_cases hnt : (t n).Nontrivial
    · obtain ⟨w, hw, hwd⟩ := μ.exists_cyl_of_nontrivial _ hnt
      refine ⟨some w, hw, le_trans ?_ le_self_add⟩
      exact le_iSup_of_le hnt.nonempty (ENNReal.rpow_le_rpow hwd ha.le)
    · by_cases hne : (t n).Nonempty
      · obtain ⟨S, hS⟩ := hne
        obtain ⟨m, hm⟩ := hsmall S (e n) (hepos n)
        refine ⟨some (seqPrefix S m), ?_, hm.trans le_add_self⟩
        intro T hT
        have hTS : T = S := (Set.not_nontrivial_iff.mp hnt) hT hS
        subst hTS
        exact congrArg (seqPrefix (T : ℕ → α)) (seqPrefix_length (T : ℕ → α) m)
      · refine ⟨none, ?_, by simp [cost]⟩
        rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact le_rfl
  choose o ho hoc using hword
  refine ⟨o, fun x hx => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hcov hx)
    exact Set.mem_iUnion.mpr ⟨n, ho n hn⟩
  have hgeom : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n = 2 := by
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  have hesum : ∑' n, e n = η / 2 := by
    simp only [e, pow_succ, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hgeom]
    rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  calc ∑' n, cost (o n)
      ≤ ∑' n, ((⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ a) + e n) :=
        ENNReal.tsum_le_tsum hoc
    _ = (∑' n, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ a) + ∑' n, e n :=
        ENNReal.tsum_add
    _ < η / 2 + η / 2 := by
        rw [hesum]
        exact ENNReal.add_lt_add_right (ENNReal.div_ne_top hηtop (by norm_num)) hcost
    _ = η := ENNReal.add_halves η
    _ ≤ ε := min_le_left _ _

end Cover

/-! ### The uniform measure -/

section Uniform

variable {k : ℕ}

/-- The uniform measure `ν(w) = k^{-|w|}` on `Σ^∞`, `Σ = {0,…,k-1}`. -/
def uniformNu (k : ℕ) (w : List (Fin k)) : ℝ := ((k : ℝ)⁻¹) ^ w.length

theorem uniformNu_isProb (hk : 2 ≤ k) : IsWordProbabilityMeasure (uniformNu k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  refine ⟨fun w => ⟨pow_nonneg (inv_nonneg.mpr hk0.le) _,
    pow_le_one₀ (inv_nonneg.mpr hk0.le) (inv_le_one_of_one_le₀ hk1)⟩, by simp [uniformNu],
    fun w => ?_⟩
  simp only [uniformNu, List.length_append, List.length_singleton, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
  field_simp

/-- The uniform measure as a strongly positive probability measure. -/
def uniformMeasure (k : ℕ) (hk : 2 ≤ k) : StronglyPositiveMeasure (Fin k) where
  ν := uniformNu k
  isProb := uniformNu_isProb hk
  strong := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    refine ⟨((2 : ℝ) * k)⁻¹, by positivity, fun w a => ?_⟩
    simp only [uniformNu, List.length_append, List.length_singleton, pow_succ]
    have hp : 0 < ((k : ℝ)⁻¹) ^ w.length := by positivity
    rw [mul_comm]
    refine mul_lt_mul_of_pos_left ?_ hp
    rw [inv_lt_inv₀ (by positivity) hk0]
    linarith

theorem uniformMeasure_nu (hk : 2 ≤ k) : (uniformMeasure k hk).ν = uniformNu k := rfl

/-- The uniform measure is computable (exactly, by rationals). -/
theorem uniformMeasure_computable (hk : 2 ≤ k) : IsComputableMeasure (uniformMeasure k hk).ν := by
  refine ⟨fun p => ((k : ℚ)⁻¹) ^ p.1.length, ?_, fun w r => ?_⟩
  · have h := (karyRoundedWeight_computable k 1 1).comp
      (Computable.fst (α := List (Fin k)) (β := ℕ))
    exact h.of_eq fun p => by simp
  · have : (((((k : ℚ)⁻¹) ^ w.length : ℚ)) : ℝ) = uniformNu k w := by
      simp [uniformNu]
    rw [uniformMeasure_nu, this, sub_self, abs_zero]
    positivity

/-- The rounded weight `k^{-⌊|w| a / b⌋}` is within a factor `k` of
`ν(w)^{a/b}`. -/
theorem rounded_bounds (hk : 2 ≤ k) (a b : ℕ) (hb : 0 < b) (w : List (Fin k)) :
    uniformNu k w ^ ((a : ℝ) / b) ≤ ((((k : ℚ)⁻¹) ^ (w.length * a / b) : ℚ) : ℝ) ∧
      ((((k : ℚ)⁻¹) ^ (w.length * a / b) : ℚ) : ℝ) ≤ k * uniformNu k w ^ ((a : ℝ) / b) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hx0 : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.mpr hk0
  have hx1 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hpow : uniformNu k w ^ ((a : ℝ) / b) =
      ((k : ℝ)⁻¹) ^ (((w.length * a : ℕ) : ℝ) / b) := by
    rw [uniformNu, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 1
    push_cast
    ring
  have hcast : ((((k : ℚ)⁻¹) ^ (w.length * a / b) : ℚ) : ℝ) =
      ((k : ℝ)⁻¹) ^ (((w.length * a / b : ℕ)) : ℝ) := by
    rw [Real.rpow_natCast]
    push_cast
    rfl
  have hle : (((w.length * a / b : ℕ)) : ℝ) ≤ ((w.length * a : ℕ) : ℝ) / b := Nat.cast_div_le
  have hlt : ((w.length * a : ℕ) : ℝ) / b < (((w.length * a / b : ℕ)) : ℝ) + 1 := by
    rw [div_lt_iff₀ hbR]
    have h := Nat.lt_div_mul_add (a := w.length * a) hb
    have h' : ((w.length * a : ℕ) : ℝ) < (((w.length * a / b : ℕ)) : ℝ) * b + b := by
      exact_mod_cast h
    rw [add_mul, one_mul]
    exact h'
  refine ⟨?_, ?_⟩
  · rw [hpow, hcast]
    exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hle
  · rw [hpow, hcast]
    calc ((k : ℝ)⁻¹) ^ (((w.length * a / b : ℕ)) : ℝ)
        = k * ((k : ℝ)⁻¹) ^ ((((w.length * a / b : ℕ)) : ℝ) + 1) := by
          rw [Real.rpow_add hx0, Real.rpow_one]
          field_simp
      _ ≤ k * ((k : ℝ)⁻¹) ^ (((w.length * a : ℕ) : ℝ) / b) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hlt.le) hk0.le

end Uniform

/-! ### Computably closed sets -/

section Closed

variable {k : ℕ}

/-- `P ⊆ Σ^∞` is computably closed (`Π⁰₁`) when its complement is the union of
a computably enumerable family of cylinders. -/
def IsComputablyClosed (P : Set (ℕ → Fin k)) : Prop :=
  ∃ f : ℕ → Option (List (Fin k)), Computable f ∧ Pᶜ = ⋃ i, (f i).elim ∅ cyl

theorem IsComputablyClosed.isClosed {P : Set (ℕ → Fin k)} (hP : IsComputablyClosed P) :
    IsClosed P := by
  obtain ⟨f, -, hf⟩ := hP
  rw [← isOpen_compl_iff, hf]
  refine isOpen_iUnion fun i => ?_
  cases f i with
  | none => exact isOpen_empty
  | some w => exact isOpen_cyl w

private theorem sum_map_filterMap_range {β : Type*} (o : ℕ → Option β) (f : β → ℚ) (N : ℕ) :
    (((List.range N).filterMap o).map f).sum = ∑ n ∈ Finset.range N, (o n).elim 0 f := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filterMap_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    cases h : o N <;> simp [h]

private theorem sum_biUnion_le_of_nonneg {ι β : Type*} [DecidableEq β] (s : Finset ι)
    (t : ι → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ i ∈ s, ∑ b ∈ t i, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    calc ∑ b ∈ t i ∪ s.biUnion t, f b
        ≤ ∑ b ∈ t i ∪ s.biUnion t, f b + ∑ b ∈ t i ∩ s.biUnion t, f b :=
          le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => hf b)
      _ = ∑ b ∈ t i, f b + ∑ b ∈ s.biUnion t, f b := Finset.sum_union_inter
      _ ≤ _ := add_le_add le_rfl ih

/-- The heart of Theorem 3.8: a point of a computably closed set `P` has
constructive dimension at most `dim_H(P)`. -/
theorem cdimNu_singleton_le_dimH (hk : 2 ≤ k) {P : Set (ℕ → Fin k)}
    (hP : IsComputablyClosed P) {S : ℕ → Fin k} (hS : S ∈ P) :
    cdimNu (uniformMeasure k hk).ν {S} ≤
      dimH (X := NuSpace (uniformMeasure k hk)) P := by
  classical
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  set μ := uniformMeasure k hk with hμ
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
  obtain ⟨s, hs0, hsl, hsr⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hy
  have hsl' : dimH (X := NuSpace μ) P < ENNReal.ofReal (s : ℝ) := hsl
  have hsR : (0 : ℝ) < s :=
    ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hsl')
  have hsQ : (0 : ℚ) < s := by exact_mod_cast hsR
  refine le_trans ?_ hsr.le
  show cdimNu μ.ν {S} ≤ ENNReal.ofReal (s : ℝ)
  set a : ℕ := s.num.toNat with ha
  set b : ℕ := s.den with hbdef
  have hb : 0 < b := s.pos
  have hnum : (0 : ℤ) ≤ s.num := Rat.num_nonneg.mpr hs0
  have hab : (a : ℝ) / b = (s : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    have h1 : ((s.num.toNat : ℕ) : ℤ) = s.num := Int.toNat_of_nonneg hnum
    rw [ha, ← h1]
    push_cast
    rfl
  let R : List (Fin k) → ℚ := fun w => ((k : ℚ)⁻¹) ^ (w.length * a / b)
  have hRnn : ∀ w, (0 : ℝ) ≤ ((R w : ℚ) : ℝ) := fun w => by
    have : (0 : ℚ) ≤ R w := pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)) _
    exact_mod_cast this
  have hcostR : ∀ L, karyRoundedCost k a b L = (L.map R).sum := fun L => rfl
  -- small finite covers of small rounded cost
  have hPc := hP.isClosed
  obtain ⟨f, hf, hcompl⟩ := hP
  have hsmallQ : ∀ ε : ℚ, 0 < ε →
      ∃ L, P ⊆ ⋃ w ∈ L, cyl w ∧ karyRoundedCost k a b L < ε := by
    intro ε hε
    have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
    obtain ⟨o, hcov, hcost⟩ := exists_cyl_cover_of_dimH_lt μ (X := P) hsR hsl'
      (ε := ENNReal.ofReal ((ε : ℝ) / k)) (ENNReal.ofReal_pos.mpr (by positivity))
    have hcov' : P ⊆ ⋃ n, (o n).elim ∅ cyl := fun x hx => hcov hx
    obtain ⟨N, hN⟩ := exists_finite_cyl_subcover hPc o hcov'
    refine ⟨(List.range N).filterMap o, fun x hx => ?_, ?_⟩
    · obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp (hN hx)
      cases hon : o n with
      | none => rw [hon] at hxn; exact absurd hxn (Set.notMem_empty x)
      | some w =>
        rw [hon] at hxn
        refine Set.mem_iUnion₂.mpr ⟨w, ?_, hxn⟩
        exact List.mem_filterMap.mpr ⟨n, List.mem_range.mpr (Finset.mem_range.mp hn), hon⟩
    · rw [hcostR, sum_map_filterMap_range]
      set T : ℝ := ∑ n ∈ Finset.range N, (o n).elim 0 (fun w => μ.ν w ^ (s : ℝ)) with hT
      have helim : ∀ n, 0 ≤ (o n).elim 0 (fun w => μ.ν w ^ (s : ℝ)) := fun n => by
        cases o n with
        | none => exact le_rfl
        | some w => exact Real.rpow_nonneg (μ.nonneg w) _
      have hTlt : T < (ε : ℝ) / k := by
        have hle : ENNReal.ofReal T ≤ ∑' n, (o n).elim 0 (fun w => nuE μ.ν w ^ (s : ℝ)) := by
          rw [hT, ENNReal.ofReal_sum_of_nonneg (fun n _ => helim n)]
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
            (ENNReal.sum_le_tsum _)
          cases o n with
          | none => simp
          | some w =>
            simp only [Option.elim_some, nuE]
            rw [ENNReal.ofReal_rpow_of_nonneg (μ.nonneg _) hsR.le]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (hle.trans_lt hcost)
      have hbound : ((∑ n ∈ Finset.range N, (o n).elim 0 R : ℚ) : ℝ) ≤ k * T := by
        rw [Rat.cast_sum, hT, Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        cases o n with
        | none => simp
        | some w =>
          have h2 := (rounded_bounds hk a b hb w).2
          rw [hab] at h2
          simp only [Option.elim_some]
          exact h2
      have : ((∑ n ∈ Finset.range N, (o n).elim 0 R : ℚ) : ℝ) < ε := by
        calc _ ≤ k * T := hbound
          _ < k * ((ε : ℝ) / k) := mul_lt_mul_of_pos_left hTlt hk0
          _ = ε := by field_simp
      exact_mod_cast this
  -- effective covers of rounded cost `< 2^{-n}`
  obtain ⟨g, hg, hgcov⟩ := karySmallCovers_computable f hf hcompl a b hsmallQ
  let G : ℕ → List (List (Fin k)) := fun n => g ((1 / 2 : ℚ) ^ n)
  have hG : Computable G := (hg.comp (computable_ratPowConst (1 / 2 : ℚ))).of_eq fun _ => rfl
  have hGcov : ∀ n, P ⊆ ⋃ w ∈ G n, cyl w ∧ karyRoundedCost k a b (G n) < (1 / 2 : ℚ) ^ n :=
    fun n => hgcov _ (by positivity)
  -- the enumerable set of cover words
  let D : List (Fin k) → Prop := fun w => ∃ p : ℕ × ℕ, (G p.1)[p.2]? = some w
  have hD : IsREIn (∅ : Set ℕ) D := by
    have h1 : Computable (fun z : List (Fin k) × (ℕ × ℕ) => (G z.2.1)[z.2.2]?) :=
      Computable.list_getElem?.comp (hG.comp (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd)
    have h2 : Computable (fun z : List (Fin k) × (ℕ × ℕ) => some z.1) :=
      Computable.option_some.comp Computable.fst
    have hdec := Primrec.eq.decide.to_comp.comp h1 h2
    have hre : IsREIn (∅ : Set ℕ)
        (fun z : List (Fin k) × (ℕ × ℕ) => (G z.2.1)[z.2.2]? = some z.1) :=
      isREIn_of_computable_decide hdec
    exact hre.exists
  have hDmem : ∀ {w n}, w ∈ G n → D w := fun {w n} hw => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hw
    exact ⟨(n, i), hi⟩
  have hlevel : ∀ n, ∑ w ∈ (G n).toFinset, μ.ν w ^ (s : ℝ) ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    calc ∑ w ∈ (G n).toFinset, μ.ν w ^ (s : ℝ)
        ≤ ∑ w ∈ (G n).toFinset,
            @List.count _ instBEqOfDecidableEq w (G n) • ((R w : ℚ) : ℝ) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hc : 1 ≤ @List.count _ instBEqOfDecidableEq w (G n) :=
            (@List.count_pos_iff _ instBEqOfDecidableEq _ _ _).mpr (List.mem_toFinset.mp hw)
          rw [nsmul_eq_mul]
          have h1 := (rounded_bounds hk a b hb w).1
          rw [hab] at h1
          calc μ.ν w ^ (s : ℝ) ≤ ((R w : ℚ) : ℝ) := h1
            _ ≤ (@List.count _ instBEqOfDecidableEq w (G n) : ℝ) * ((R w : ℚ) : ℝ) :=
                le_mul_of_one_le_left (hRnn w) (by exact_mod_cast hc)
      _ = ((G n).map fun w => ((R w : ℚ) : ℝ)).sum := (Finset.sum_list_map_count _ _).symm
      _ = ((karyRoundedCost k a b (G n) : ℚ) : ℝ) := by
          rw [hcostR, Rat.cast_list_sum, List.map_map]
          rfl
      _ ≤ (1 / 2 : ℝ) ^ n := by
          have h3 : ((karyRoundedCost k a b (G n) : ℚ) : ℝ) ≤ ((((1 : ℚ) / 2) ^ n : ℚ) : ℝ) :=
            Rat.cast_le.mpr (hGcov n).2.le
          rw [Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h3
          exact h3
  have hfin : ∀ F : Finset (List (Fin k)), (∀ w ∈ F, D w) →
      ∑ w ∈ F, μ.ν w ^ (s : ℝ) ≤ 2 := by
    intro F hF
    have hF' : ∀ w ∈ F, ∃ n, w ∈ G n := by
      intro w hw
      obtain ⟨⟨n, i⟩, hi⟩ := hF w hw
      exact ⟨n, List.mem_iff_getElem?.mpr ⟨i, hi⟩⟩
    choose! idx hidx using hF'
    set N := F.sup idx + 1
    have hsub : F ⊆ (Finset.range N).biUnion (fun n => (G n).toFinset) := by
      intro w hw
      rw [Finset.mem_biUnion]
      exact ⟨idx w, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hw)),
        List.mem_toFinset.mpr (hidx w hw)⟩
    have hnn : ∀ w, 0 ≤ μ.ν w ^ (s : ℝ) := fun w => Real.rpow_nonneg (μ.nonneg w) _
    calc ∑ w ∈ F, μ.ν w ^ (s : ℝ)
        ≤ ∑ w ∈ (Finset.range N).biUnion (fun n => (G n).toFinset), μ.ν w ^ (s : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => hnn w
      _ ≤ ∑ n ∈ Finset.range N, ∑ w ∈ (G n).toFinset, μ.ν w ^ (s : ℝ) :=
          sum_biUnion_le_of_nonneg _ _ _ hnn
      _ ≤ ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n := Finset.sum_le_sum fun n _ => hlevel n
      _ ≤ 2 := sum_geometric_two_le N
  obtain ⟨C, hC⟩ := coding_bound_of_domain μ (uniformMeasure_computable hk) s hsQ hD 2 hfin
  -- the prefixes of `S` in the covers get arbitrarily long
  have hfreq : ∃ᶠ m in atTop,
      (kAryWordComplexity k ∅ (seqPrefix S m) : ℝ) ≤
        (s : ℝ) * nuInfo μ.ν (seqPrefix S m) + C := by
    rw [Filter.frequently_atTop]
    intro M
    have hx0 : (0 : ℚ) < ((k : ℚ)⁻¹) ^ (M * a / b) := by
      have : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
      positivity
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 (show (1 / 2 : ℚ) < 1 by norm_num)
    obtain ⟨w, hw, hSw⟩ := Set.mem_iUnion₂.mp ((hGcov n).1 hS)
    have hRle : R w ≤ karyRoundedCost k a b (G n) := by
      rw [hcostR]
      refine List.single_le_sum (fun x hx => ?_) _ (List.mem_map_of_mem hw)
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
      exact pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)) _
    have hlen : M ≤ w.length := by
      by_contra hlt
      push Not at hlt
      have hdiv : w.length * a / b ≤ M * a / b :=
        Nat.div_le_div_right (Nat.mul_le_mul_right a hlt.le)
      have hk1 : (k : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ k by omega))
      have hge : ((k : ℚ)⁻¹) ^ (M * a / b) ≤ R w :=
        pow_le_pow_of_le_one (inv_nonneg.mpr (Nat.cast_nonneg k)) hk1 hdiv
      linarith [(hGcov n).2]
    refine ⟨w.length, hlen, ?_⟩
    have hpre : seqPrefix S w.length = w := hSw
    rw [hpre]
    exact hC w (hDmem hw)
  exact cdimNu_singleton_le_of_frequently μ (uniformMeasure_computable hk) S hsR.le C hfreq

/-- **Lutz–Mayordomo, Theorem 3.8** (Hitchcock).  If `X ⊆ Σ^∞` is a union of
computably closed sets, then `cdim(X) = dim_H(X)`. -/
theorem lutzMayordomo_theorem3_8 (hk : 2 ≤ k) (F : Set (Set (ℕ → Fin k)))
    (hF : ∀ P ∈ F, IsComputablyClosed P) :
    cdimNu (uniformMeasure k hk).ν (⋃₀ F) =
      dimH (X := NuSpace (uniformMeasure k hk)) (⋃₀ F) := by
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  refine le_antisymm ?_ (dimH_le_cdimNu _ _)
  refine (cdimNu_le_iSup _ (uniformMeasure_computable hk) _).trans (iSup₂_le fun S hS => ?_)
  obtain ⟨P, hP, hSP⟩ := Set.mem_sUnion.mp hS
  exact (cdimNu_singleton_le_dimH hk (hF P hP) hSP).trans
    (dimH_mono (X := NuSpace (uniformMeasure k hk)) (Set.subset_sUnion_of_mem hP))

end Closed

end

end LutzMayordomo
end Kolmogorov
