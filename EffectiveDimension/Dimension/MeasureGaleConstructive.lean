/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.MeasureGalePacking
import EffectiveDimension.Oracle.LSCCalculus

/-!
# Lutz–Mayordomo, Theorem 3.7 (Fenner): constructive gales versus supergales

Lutz and Mayordomo, *Dimensions of points in self-similar fractals*,
Appendix A, Theorem A.7 (Theorem 3.7 of the manuscript): if `ν` is a strongly
positive computable probability measure on `Σ^∞`, then for all `X ⊆ Σ^∞`,
`cdim^ν(X) = inf G^ν_constr(X)`, where `cdim^ν(X) = inf Ĝ^ν_constr(X)` is
defined with constructive `ν`-supergales.

A function `d : Σ* → [0,∞)` is constructive when there is an exactly
computable `d̂ : Σ* × ℕ → ℚ` with `d̂(w,t) ≤ d̂(w,t+1) < d(w)` and
`d̂(w,t) → d(w)`.  The paper does not restate what a computable measure is in
the version read here; we use the standard notion: rational approximations
`ν̂(w,r)` with `|ν̂(w,r) - ν(w)| ≤ 2^{-r}`, computable in `(w,r)`.

## Proof

Let `d` be a constructive `ν`-`s`-supergale and let `s' > s` be rational.  Put
`ρ(w,u) = ν(u)/ν(w)` if `w ⊑ u`, `ρ(w,u) = 1` if `u ⊑ w` and `w ⋢ u`, and
`ρ(w,u) = 0` otherwise; then `∑_a ρ(w,ua) = ρ(w,u)`.  Define
`d'(u) = ν(u)^{-s'} ∑_w d(w) ν(w)^{s'} ρ(w,u)`.  The series converges: by
Lemma 3.5 applied to the prefix set of words of length `n`,
`∑_{|w|=n} d(w)ν(w)^s ≤ d(λ)`, and `ν(w)^{s'-s} ≤ (1-δ)^{n(s'-s)}`.  Exchanging
the finite sum over `a` with the series gives the `s'`-gale identity, and the
term `w = u` gives `d' ≥ d`, so `d'` succeeds (strongly) wherever `d` does.
Finally `d'` is lower semicomputable: it is a series of products of
lower-semicomputable nonnegative terms built from `d̂`, `ν̂`, rational powers
and decidable prefix tests (`Oracle/LSCCalculus`).  Since `s'` can be taken
arbitrarily close to `s`, the two infima agree.  The same construction gives
the strong-dimension analogue.
-/

open scoped ENNReal BigOperators Topology Computability
open Filter

namespace Kolmogorov
namespace LutzMayordomo

open Kolmogorov.LSCCalculus Kolmogorov.PointToSet

variable {α : Type*} [Fintype α]

/-! ### Definitions -/

section Defs

variable [Primcodable α]

/-- A computable measure: uniformly computable rational approximations with
error at most `2^{-r}`. -/
def IsComputableMeasure (ν : List α → ℝ) : Prop :=
  ∃ q : List α × ℕ → ℚ, Computable q ∧ ∀ w r, |(q (w, r) : ℝ) - ν w| ≤ (1 / 2 : ℝ) ^ r

/-- A constructive function `d : Σ* → ℝ`: an exactly computable `d̂` with
`d̂(w,t) ≤ d̂(w,t+1) < d(w)` and `lim_t d̂(w,t) = d(w)`. -/
def IsConstructive (d : List α → ℝ) : Prop :=
  ∃ dh : List α × ℕ → ℚ, Computable dh ∧ (∀ w t, dh (w, t) ≤ dh (w, t + 1)) ∧
    (∀ w t, (dh (w, t) : ℝ) < d w) ∧
    ∀ w, Tendsto (fun t => (dh (w, t) : ℝ)) atTop (𝓝 (d w))

/-- `G^ν_constr(X)`. -/
def nuConstrGaleSet (ν : List α → ℝ) (X : Set (ℕ → α)) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ d, IsMeasureGale ν s d ∧ IsConstructive d ∧ ∀ S ∈ X, NuSucceeds d S}

/-- `Ĝ^ν_constr(X)`. -/
def nuConstrSupergaleSet (ν : List α → ℝ) (X : Set (ℕ → α)) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ d, IsMeasureSupergale ν s d ∧ IsConstructive d ∧ ∀ S ∈ X, NuSucceeds d S}

/-- `G^{ν,str}_constr(X)`: constructive gales succeeding strongly. -/
def nuConstrStrongGaleSet (ν : List α → ℝ) (X : Set (ℕ → α)) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ d, IsMeasureGale ν s d ∧ IsConstructive d ∧
    ∀ S ∈ X, NuStronglySucceeds d S}

/-- `Ĝ^{ν,str}_constr(X)`. -/
def nuConstrStrongSupergaleSet (ν : List α → ℝ) (X : Set (ℕ → α)) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ d, IsMeasureSupergale ν s d ∧ IsConstructive d ∧
    ∀ S ∈ X, NuStronglySucceeds d S}

/-- `cdim^ν(X) = inf Ĝ^ν_constr(X)`. -/
noncomputable def cdimNu (ν : List α → ℝ) (X : Set (ℕ → α)) : ℝ≥0∞ :=
  ⨅ s ∈ nuConstrSupergaleSet ν X, ENNReal.ofReal s

/-- `cDim^ν(X) = inf Ĝ^{ν,str}_constr(X)`. -/
noncomputable def cDimNu (ν : List α → ℝ) (X : Set (ℕ → α)) : ℝ≥0∞ :=
  ⨅ s ∈ nuConstrStrongSupergaleSet ν X, ENNReal.ofReal s

end Defs

/-! ### The mixture gale -/

section Mixture

variable [DecidableEq α]

/-- `ρ(w,u)`. -/
noncomputable def mixRho (ν : List α → ℝ) (w u : List α) : ℝ :=
  if w <+: u then ν u / ν w else if u <+: w then 1 else 0

/-- `∑_w d(w) ν(w)^{s'} ρ(w,u)`. -/
noncomputable def mixMass (ν : List α → ℝ) (s' : ℝ) (d : List α → ℝ) (u : List α) : ℝ :=
  ∑' w, d w * ν w ^ s' * mixRho ν w u

/-- The mixture `d'(u) = ν(u)^{-s'} ∑_w d(w) ν(w)^{s'} ρ(w,u)`. -/
noncomputable def mixGale (ν : List α → ℝ) (s' : ℝ) (d : List α → ℝ) (u : List α) : ℝ :=
  mixMass ν s' d u / ν u ^ s'

namespace StronglyPositiveMeasure

variable (μ : StronglyPositiveMeasure α)

theorem mixRho_nonneg (w u : List α) : 0 ≤ mixRho μ.ν w u := by
  unfold mixRho
  split_ifs
  · exact div_nonneg (μ.nonneg _) (μ.nonneg _)
  · exact zero_le_one
  · exact le_rfl

theorem mixRho_le_one (w u : List α) : mixRho μ.ν w u ≤ 1 := by
  unfold mixRho
  split_ifs with h
  · exact (div_le_one (μ.pos w)).mpr (μ.le_of_prefix h)
  · exact le_rfl
  · exact zero_le_one

theorem mixRho_self (u : List α) : mixRho μ.ν u u = 1 := by
  simp [mixRho, div_self (μ.pos u).ne']

theorem mixRho_children (w u : List α) :
    ∑ a, mixRho μ.ν w (u ++ [a]) = mixRho μ.ν w u := by
  by_cases hwu : w <+: u
  · have h : ∀ a, w <+: u ++ [a] := fun a => hwu.trans (List.prefix_append u [a])
    simp only [mixRho, h, hwu, ite_true]
    rw [← Finset.sum_div, ← μ.isProb.2.2 u]
  · have hkey : ∀ a, mixRho μ.ν w (u ++ [a]) = if u ++ [a] <+: w then 1 else 0 := by
      intro a
      unfold mixRho
      by_cases h1 : w <+: u ++ [a]
      · rcases List.prefix_concat_iff.mp h1 with h | h
        · subst h
          simp [div_self (μ.pos _).ne']
        · exact absurd h hwu
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    rw [Finset.sum_congr rfl (fun a _ => hkey a)]
    simp only [mixRho, hwu, ite_false]
    by_cases huw : u <+: w
    · rw [ite_eq_left_of_eq_true _ _ (eq_true huw)]
      obtain ⟨t, rfl⟩ := huw
      cases t with
      | nil => exact absurd (by simp) hwu
      | cons b t' =>
        rw [Finset.sum_eq_single b]
        · simp
        · intro a _ hab
          rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
          rw [List.prefix_append_right_inj]
          simp [hab]
        · intro h; exact absurd (Finset.mem_univ b) h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false huw)]
      exact Finset.sum_eq_zero fun a _ =>
        ite_eq_right_of_eq_false _ _ (eq_false fun h => huw ((List.prefix_append u [a]).trans h))

/-- The weights `d(w) ν(w)^{s'}` are summable for a `ν`-`s`-supergale when
`s < s'`. -/
theorem summable_weight [Nontrivial α] {s s' : ℝ} (_hs : 0 ≤ s) (hss : s < s')
    {d : List α → ℝ} (hd : IsMeasureSupergale μ.ν s d) :
    Summable (fun w => d w * μ.ν w ^ s') := by
  obtain ⟨δ, hδ, hδ1, hdec⟩ := μ.exists_decay
  set θ : ℝ := (1 - δ) ^ (s' - s) with hθ
  have hδ' : 0 ≤ 1 - δ := by linarith
  have hθ0 : 0 ≤ θ := Real.rpow_nonneg hδ' _
  have hθ1 : θ < 1 := Real.rpow_lt_one hδ' (by linarith) (by linarith)
  set m : List α → ℝ := fun w => d w * μ.ν w ^ s with hm
  have hm0 : ∀ w, 0 ≤ m w := fun w => mul_nonneg (hd.1 w) (Real.rpow_nonneg (μ.nonneg w) s)
  have hbound : ∀ w, d w * μ.ν w ^ s' ≤ m w * θ ^ w.length := by
    intro w
    have hsplit : μ.ν w ^ s' = μ.ν w ^ s * μ.ν w ^ (s' - s) := by
      rw [← Real.rpow_add (μ.pos w)]; ring_nf
    have hpow : μ.ν w ^ (s' - s) ≤ θ ^ w.length := by
      calc μ.ν w ^ (s' - s) ≤ ((1 - δ) ^ w.length) ^ (s' - s) :=
            Real.rpow_le_rpow (μ.nonneg w) (hdec w).2 (by linarith)
        _ = θ ^ w.length := by
            rw [hθ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hδ',
              ← Real.rpow_mul hδ', mul_comm]
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow (hm0 w)
  have hroot : m [] = d [] := by simp [hm, μ.root]
  have hlevel : ∀ (F : Finset (List α)) (n : ℕ),
      ∑ w ∈ F.filter (fun w => w.length = n), m w ≤ d [] := by
    intro F n
    have hpre : IsPrefixSet ((F.filter (fun w => w.length = n) : Finset (List α)) :
        Set (List α)) := by
      intro u hu v hv huv
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hu hv
      exact huv.eq_of_length (hu.2.trans hv.2.symm)
    have := treeMass_finset_le' m hm0 hd.2 [] _ hpre
    simpa [hroot] using this
  have hgeo : Summable (fun n : ℕ => θ ^ n) := summable_geometric_of_lt_one hθ0 hθ1
  refine summable_of_sum_le (fun w => mul_nonneg (hd.1 w) (Real.rpow_nonneg (μ.nonneg w) _))
    (c := d [] * ∑' n : ℕ, θ ^ n) fun F => ?_
  calc ∑ w ∈ F, d w * μ.ν w ^ s' ≤ ∑ w ∈ F, m w * θ ^ w.length :=
        Finset.sum_le_sum fun w _ => hbound w
    _ = ∑ n ∈ F.image List.length, ∑ w ∈ F.filter (fun w => w.length = n),
          m w * θ ^ w.length :=
        (Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem _ hw) _).symm
    _ = ∑ n ∈ F.image List.length, θ ^ n * ∑ w ∈ F.filter (fun w => w.length = n), m w := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [(Finset.mem_filter.mp hw).2, mul_comm]
    _ ≤ ∑ n ∈ F.image List.length, θ ^ n * d [] :=
        Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hlevel F n) (pow_nonneg hθ0 _)
    _ = (∑ n ∈ F.image List.length, θ ^ n) * d [] := by rw [Finset.sum_mul]
    _ ≤ (∑' n : ℕ, θ ^ n) * d [] :=
        mul_le_mul_of_nonneg_right (hgeo.sum_le_tsum _ fun n _ => pow_nonneg hθ0 _)
          (by simpa [hroot] using hm0 [])
    _ = d [] * ∑' n : ℕ, θ ^ n := mul_comm _ _

variable [Nontrivial α] {s s' : ℝ} (hs : 0 ≤ s) (hss : s < s') {d : List α → ℝ}
  (hd : IsMeasureSupergale μ.ν s d)
include hs hss hd

theorem summable_mixTerm (u : List α) :
    Summable (fun w => d w * μ.ν w ^ s' * mixRho μ.ν w u) := by
  refine Summable.of_nonneg_of_le (fun w => mul_nonneg (mul_nonneg (hd.1 w)
    (Real.rpow_nonneg (μ.nonneg w) _)) (μ.mixRho_nonneg w u)) (fun w => ?_)
    (μ.summable_weight hs hss hd)
  exact mul_le_of_le_one_right (mul_nonneg (hd.1 w) (Real.rpow_nonneg (μ.nonneg w) _))
    (μ.mixRho_le_one w u)

omit [Nontrivial α] hs hss in
theorem mixMass_nonneg (u : List α) : 0 ≤ mixMass μ.ν s' d u :=
  tsum_nonneg fun w => mul_nonneg (mul_nonneg (hd.1 w)
    (Real.rpow_nonneg (μ.nonneg w) _)) (μ.mixRho_nonneg w u)

/-- The mixture is an `s'`-gale. -/
theorem mixGale_isGale : IsMeasureGale μ.ν s' (mixGale μ.ν s' d) := by
  have hpow : ∀ u, μ.ν u ^ s' ≠ 0 := fun u => (Real.rpow_pos_of_pos (μ.pos u) _).ne'
  refine ⟨fun u => div_nonneg (μ.mixMass_nonneg hd u)
    (Real.rpow_nonneg (μ.nonneg u) _), fun u => ?_⟩
  simp only [mixGale, div_mul_cancel₀ _ (hpow _)]
  unfold mixMass
  rw [← Summable.tsum_finsetSum (fun a _ => μ.summable_mixTerm hs hss hd (u ++ [a]))]
  refine tsum_congr fun w => ?_
  rw [← Finset.mul_sum, μ.mixRho_children]

/-- The mixture dominates `d`. -/
theorem le_mixGale (u : List α) : d u ≤ mixGale μ.ν s' d u := by
  have hpos : 0 < μ.ν u ^ s' := Real.rpow_pos_of_pos (μ.pos u) _
  unfold mixGale
  rw [le_div_iff₀ hpos]
  have h := (μ.summable_mixTerm hs hss hd u).le_tsum u (fun w _ => mul_nonneg
    (mul_nonneg (hd.1 w) (Real.rpow_nonneg (μ.nonneg w) _)) (μ.mixRho_nonneg w u))
  rw [μ.mixRho_self, mul_one] at h
  exact h

end StronglyPositiveMeasure

end Mixture

/-! ### Constructivity -/

section Constructive

variable [Primcodable α]

theorem computable_of_computableIn_empty'
    {β γ : Type*} [Primcodable β] [Primcodable γ]
    {f : β → γ} (hf : ComputableIn {charOracle (∅ : Set ℕ)} f) : Computable f := by
  have hzero : Partrec (charOracle (∅ : Set ℕ)) := by
    have heq : charOracle (∅ : Set ℕ) = ((fun _ : ℕ => Part.some 0) : ℕ →. ℕ) := by
      funext m
      simp [charOracle]
    rw [heq]
    exact (Computable.const 0).partrec
  apply hf.partrec_of_oracle
  intro g hg
  rw [Set.mem_singleton_iff.mp hg]
  exact hzero

omit [Fintype α] in
theorem IsConstructive.approx {d : List α → ℝ} (h : IsConstructive d) :
    IsLSCApproxIn (∅ : Set ℕ) d := by
  obtain ⟨dh, hc, hmono, hlt, htend⟩ := h
  refine ⟨dh, hc.computableIn, hmono, fun w t => (hlt w t).le, fun w q hq => ?_⟩
  obtain ⟨t, ht⟩ := ((htend w).eventually (lt_mem_nhds hq)).exists
  exact ⟨t, by exact_mod_cast ht⟩

omit [Fintype α] in
theorem isConstructive_of_approx {d : List α → ℝ} (h : IsLSCApproxIn (∅ : Set ℕ) d) :
    IsConstructive d := by
  obtain ⟨D, hD, hmono, hle, hsup⟩ := h
  have hdy : ∀ t, ((ratOfDyadic 1 t : ℚ) : ℝ) = (1 / 2 : ℝ) ^ t := ratOfDyadic_one_cast
  refine ⟨fun p => D p - ratOfDyadic 1 p.2, ?_, fun w t => ?_, fun w t => ?_, fun w => ?_⟩
  · exact computable_of_computableIn_empty'
      (ComputableReals.computable_ratSub.computableIn₂.comp hD
        (computable_dyadic.computableIn.comp ComputableIn.snd))
  · have h1 := hmono w t
    have h2 : ratOfDyadic 1 (t + 1) ≤ ratOfDyadic 1 t := by
      have : ((ratOfDyadic 1 (t + 1) : ℚ) : ℝ) ≤ ratOfDyadic 1 t := by
        rw [hdy, hdy]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ t)
      exact_mod_cast this
    dsimp only
    linarith
  · have h1 := hle w t
    have h2 : (0 : ℝ) < ((ratOfDyadic 1 t : ℚ) : ℝ) := by rw [hdy]; positivity
    dsimp only
    push_cast
    linarith
  · have h1 := tendsto_of_approx hmono hle hsup w
    have h2 : Tendsto (fun t => ((ratOfDyadic 1 t : ℚ) : ℝ)) atTop (𝓝 0) := by
      simp_rw [hdy]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h3 := h1.sub h2
    rw [sub_zero] at h3
    refine h3.congr fun t => ?_
    push_cast
    rfl

omit [Fintype α] in
theorem IsComputableMeasure.compReal {ν : List α → ℝ} (h : IsComputableMeasure ν) :
    IsCompRealIn (∅ : Set ℕ) ν := by
  obtain ⟨q, hq, herr⟩ := h
  exact ⟨q, hq.computableIn, herr⟩

variable [DecidableEq α]

omit [Fintype α] in
theorem computable_decide_prefix :
    Computable (fun p : List α × List α => decide (p.1 <+: p.2)) := by
  have h : Primrec (fun p : List α × List α =>
      if p.2.take p.1.length = p.1 then true else false) :=
    Primrec.ite
      (PrimrecRel.comp Primrec.eq
        (Primrec.list_take.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)
        Primrec.fst)
      (Primrec.const true) (Primrec.const false)
  refine h.to_comp.of_eq fun p => ?_
  by_cases hp : p.1 <+: p.2
  · have := List.prefix_iff_eq_take.mp hp
    simp [hp, ← this]
  · have : ¬ p.2.take p.1.length = p.1 := fun h => hp (List.prefix_iff_eq_take.mpr h.symm)
    simp [hp, this]

namespace StronglyPositiveMeasure

variable (μ : StronglyPositiveMeasure α)

theorem mixRho_isLSCApprox (hc : IsComputableMeasure μ.ν) :
    IsLSCApproxIn (∅ : Set ℕ) (fun p : List α × List α => mixRho μ.ν p.1 p.2) := by
  have hν := hc.compReal
  have hA : IsLSCApproxIn (∅ : Set ℕ) μ.ν := hν.weak.approx
  have hI : IsLSCApproxIn (∅ : Set ℕ) (fun w => (μ.ν w)⁻¹) := (hν.inv_weak μ.pos).approx
  have hR : IsLSCApproxIn (∅ : Set ℕ)
      (fun p : List α × List α => μ.ν p.2 * (μ.ν p.1)⁻¹) :=
    ((hA.comp ComputableIn.snd).mul (hI.comp ComputableIn.fst)
      (fun p => μ.nonneg _) (fun p => inv_nonneg.mpr (μ.nonneg _))).approx
  have hd1 : ComputableIn {charOracle (∅ : Set ℕ)}
      (fun p : List α × List α => decide (p.1 <+: p.2)) :=
    computable_decide_prefix.computableIn
  have hd2 : ComputableIn {charOracle (∅ : Set ℕ)}
      (fun p : List α × List α => decide (p.2 <+: p.1)) :=
    (computable_decide_prefix.comp (Computable.snd.pair Computable.fst)).computableIn
  have h := hR.ite ((isLSCApproxIn_const (∅ : Set ℕ) 1).ite (isLSCApproxIn_const (∅ : Set ℕ) 0)
    (fun p : List α × List α => p.2 <+: p.1) hd2) (fun p : List α × List α => p.1 <+: p.2) hd1
  convert h using 1
  funext p
  simp [mixRho, div_eq_mul_inv]

/-- The mixture of a constructive supergale is constructive. -/
theorem mixGale_isConstructive [Nontrivial α] (hc : IsComputableMeasure μ.ν) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) {s : ℝ} (hs : 0 ≤ s) (hss : s < (a : ℝ) / b)
    {d : List α → ℝ} (hd : IsMeasureSupergale μ.ν s d) (hdc : IsConstructive d) :
    IsConstructive (mixGale μ.ν ((a : ℝ) / b) d) := by
  set s' : ℝ := (a : ℝ) / b with hs'
  have hν := hc.compReal
  have hP : IsLSCApproxIn (∅ : Set ℕ) (fun w => μ.ν w ^ s') :=
    hν.weak.rpow μ.nonneg ha hb
  have hQ : IsLSCApproxIn (∅ : Set ℕ) (fun w => (μ.ν w)⁻¹ ^ s') :=
    (hν.inv_weak μ.pos).rpow (fun w => inv_nonneg.mpr (μ.nonneg w)) ha hb
  have hD := hdc.approx
  have hP0 : ∀ w, 0 ≤ μ.ν w ^ s' := fun w => Real.rpow_nonneg (μ.nonneg w) _
  have hQ0 : ∀ w, 0 ≤ (μ.ν w)⁻¹ ^ s' :=
    fun w => Real.rpow_nonneg (inv_nonneg.mpr (μ.nonneg w)) _
  have hF1 : IsLSCApproxIn (∅ : Set ℕ)
      (fun p : List α × List α => d p.1 * μ.ν p.1 ^ s') :=
    ((hD.comp ComputableIn.fst).mul (hP.comp ComputableIn.fst)
      (fun p => hd.1 _) (fun p => hP0 _)).approx
  have hF2 : IsLSCApproxIn (∅ : Set ℕ)
      (fun p : List α × List α => mixRho μ.ν p.1 p.2 * (μ.ν p.2)⁻¹ ^ s') :=
    ((μ.mixRho_isLSCApprox hc).mul (hQ.comp ComputableIn.snd)
      (fun p => μ.mixRho_nonneg _ _) (fun p => hQ0 _)).approx
  have hT := (hF1.mul hF2 (fun p => mul_nonneg (hd.1 _) (hP0 _))
    (fun p => mul_nonneg (μ.mixRho_nonneg _ _) (hQ0 _))).approx
  have hsum : ∀ u, Summable (fun w =>
      d w * μ.ν w ^ s' * (mixRho μ.ν w u * (μ.ν u)⁻¹ ^ s')) := by
    intro u
    refine ((μ.summable_mixTerm hs hss hd u).mul_right ((μ.ν u)⁻¹ ^ s')).congr fun w => ?_
    ring
  have hW := IsLSCApproxIn.tsum (f := fun w u =>
      d w * μ.ν w ^ s' * (mixRho μ.ν w u * (μ.ν u)⁻¹ ^ s')) hT
    (fun w u => mul_nonneg (mul_nonneg (hd.1 _) (hP0 _))
      (mul_nonneg (μ.mixRho_nonneg _ _) (hQ0 _))) hsum
  refine isConstructive_of_approx ?_
  convert hW.approx using 1
  funext u
  unfold mixGale mixMass
  rw [div_eq_mul_inv, ← tsum_mul_right, Real.inv_rpow (μ.nonneg u)]
  refine tsum_congr fun w => ?_
  ring

end StronglyPositiveMeasure

end Constructive

/-! ### Theorem 3.7 -/

theorem exists_ratio_btwn {s x : ℝ} (hs : 0 ≤ s) (hsx : s < x) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ s < (a : ℝ) / b ∧ (a : ℝ) / b < x := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hsx)
  have hb : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨⌊s * ((n : ℝ) + 1)⌋₊ + 1, n + 1, Nat.succ_pos _, Nat.succ_pos _, ?_, ?_⟩
  · rw [lt_div_iff₀ (by exact_mod_cast hb)]
    push_cast
    exact Nat.lt_floor_add_one _
  · have h1 : (⌊s * ((n : ℝ) + 1)⌋₊ : ℝ) ≤ s * ((n : ℝ) + 1) :=
      Nat.floor_le (mul_nonneg hs hb.le)
    rw [div_lt_iff₀ (by exact_mod_cast hb)]
    push_cast
    have h2 : 1 < (x - s) * ((n : ℝ) + 1) := by
      rw [one_div, inv_lt_iff_one_lt_mul₀ hb] at hn
      linarith [mul_comm ((n : ℝ) + 1) (x - s)]
    nlinarith

/-- Two infima agree when one set is contained in the other and every element of
the larger set is approached from above by elements of the smaller set. -/
theorem iInf_ofReal_eq_of_approach {G H : Set ℝ} (hsub : G ⊆ H) (hH0 : ∀ s ∈ H, 0 ≤ s)
    (happ : ∀ s ∈ H, ∀ x, s < x → ∃ s' ∈ G, s' < x) :
    ⨅ s ∈ H, ENNReal.ofReal s = ⨅ s ∈ G, ENNReal.ofReal s := by
  refine le_antisymm (le_iInf₂ fun s hs => iInf₂_le s (hsub hs)) (le_iInf₂ fun s hs => ?_)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨s', hs'G, hs'x⟩ := happ s hs (s + ε) (by simp [hε])
  calc ⨅ s ∈ G, ENNReal.ofReal s ≤ ENNReal.ofReal s' := iInf₂_le s' hs'G
    _ ≤ ENNReal.ofReal (s + ε) := ENNReal.ofReal_le_ofReal hs'x.le
    _ = ENNReal.ofReal s + ε := by
        rw [ENNReal.ofReal_add (hH0 s hs) (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]

variable [Primcodable α] [DecidableEq α] [Nontrivial α]

/-- **Lutz–Mayordomo, Theorem 3.7 (Fenner).**  For a strongly positive
computable probability measure `ν` on `Σ^∞` and every `X ⊆ Σ^∞`,
`cdim^ν(X) = inf G^ν_constr(X)`. -/
theorem lutzMayordomo_theorem3_7 (μ : StronglyPositiveMeasure α)
    (hc : IsComputableMeasure μ.ν) (X : Set (ℕ → α)) :
    cdimNu μ.ν X = ⨅ s ∈ nuConstrGaleSet μ.ν X, ENNReal.ofReal s := by
  refine iInf_ofReal_eq_of_approach ?_ (fun s hs => hs.1) ?_
  · rintro s ⟨hs0, d, hd, hdc, hX⟩
    exact ⟨hs0, d, hd.isSupergale, hdc, hX⟩
  · rintro s ⟨hs0, d, hd, hdc, hX⟩ x hsx
    obtain ⟨a, b, ha, hb, h1, h2⟩ := exists_ratio_btwn hs0 hsx
    refine ⟨(a : ℝ) / b, ⟨by positivity, mixGale μ.ν ((a : ℝ) / b) d,
      μ.mixGale_isGale hs0 h1 hd, μ.mixGale_isConstructive hc ha hb hs0 h1 hd hdc,
      fun S hS B N => ?_⟩, h2⟩
    obtain ⟨t, htN, ht⟩ := hX S hS B N
    exact ⟨t, htN, ht.trans (μ.le_mixGale hs0 h1 hd _)⟩

/-- The strong-dimension analogue: `cDim^ν(X) = inf G^{ν,str}_constr(X)`. -/
theorem lutzMayordomo_theorem3_7_strong (μ : StronglyPositiveMeasure α)
    (hc : IsComputableMeasure μ.ν) (X : Set (ℕ → α)) :
    cDimNu μ.ν X = ⨅ s ∈ nuConstrStrongGaleSet μ.ν X, ENNReal.ofReal s := by
  refine iInf_ofReal_eq_of_approach ?_ (fun s hs => hs.1) ?_
  · rintro s ⟨hs0, d, hd, hdc, hX⟩
    exact ⟨hs0, d, hd.isSupergale, hdc, hX⟩
  · rintro s ⟨hs0, d, hd, hdc, hX⟩ x hsx
    obtain ⟨a, b, ha, hb, h1, h2⟩ := exists_ratio_btwn hs0 hsx
    refine ⟨(a : ℝ) / b, ⟨by positivity, mixGale μ.ν ((a : ℝ) / b) d,
      μ.mixGale_isGale hs0 h1 hd, μ.mixGale_isConstructive hc ha hb hs0 h1 hd hdc,
      fun S hS B => ?_⟩, h2⟩
    obtain ⟨N, hN⟩ := hX S hS B
    exact ⟨N, fun t ht => (hN t ht).trans (μ.le_mixGale hs0 h1 hd _)⟩

end LutzMayordomo
end Kolmogorov
