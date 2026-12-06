/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanEntropy
import EffectiveDimension.Distance.PinnedFirstHitStage
import EffectiveDimension.Distance.PinnedMeasureDeficit
import EffectiveDimension.Distance.PinnedMeasureDyadicBudget
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import KolmogorovMathlib.Oracle.KraftChaitin
import KolmogorovMathlib.StoppingComplexity.CeilLog

/-!
# Entropy advice and retention of symbolic addresses

Fiedler–Stull, arXiv:2309.11701, Lemma 39. Certified finite scores give a
partial search relative to the fixed cover oracle. Dyadic requests for every
terminating advice are paid for by summable scale and advice budgets.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Kolmogorov.ComputableReals MeasureTheory Filter Set
open scoped BigOperators ENNReal Computability Topology

/-- Reciprocal of the dyadic grid spacing used for entropy advice. -/
def frostmanAdviceDen (r : ℕ) : ℕ := 2 ^ (10 * Nat.clog 2 (r + 2))

/-- The dyadic accuracy used at precision `r`. -/
def frostmanAdviceError (r : ℕ) : ℚ := (frostmanAdviceDen r : ℚ)⁻¹

private theorem frostmanAdviceDen_pos (r : ℕ) : 0 < frostmanAdviceDen r := by
  unfold frostmanAdviceDen
  positivity

private theorem computable_frostmanAdviceDen : Computable frostmanAdviceDen :=
  comp_pow.comp (Primrec.nat_mul.to_comp.comp (Computable.const 10)
    (clogTwo_computable.comp
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))))

/-- A rational upper certificate is tested against the strict threshold encoded
by the precision and advice. The stage supplies both a depth and an accuracy. -/
def frostmanAdviceStage (upper : ℕ × ℕ → ℚ) (a : ℕ × ℕ) (stage : ℕ) : Option ℕ :=
  let nk := Nat.unpair stage
  if a.1 ≤ nk.1 ∧ upper nk * (frostmanAdviceDen a.1 : ℚ) < ((a.2 + 1 : ℕ) : ℚ)
    then some nk.1 else none

/-- The selected depth is computed from the advice and the certificate stream. -/
noncomputable def frostmanAdviceDepth (upper : ℕ × ℕ → ℚ) : ℕ × ℕ →. ℕ :=
  pinnedFirstHitOfStage (frostmanAdviceStage upper)

/-- Searching for a certified depth is partial recursive in the prescribed oracle. -/
theorem frostmanAdviceDepth_partrec (A : Set ℕ) (upper : ℕ × ℕ → ℚ)
    (hu : ComputableIn {charOracle A} upper) :
    PartrecIn {charOracle A} (frostmanAdviceDepth upper) := by
  let X := (ℕ × ℕ) × ℕ
  have hr : Computable (fun x : X => x.1.1) := Computable.fst.comp Computable.fst
  have hj : Computable (fun x : X => x.1.2 + 1) :=
    Primrec.succ.to_comp.comp (Computable.snd.comp Computable.fst)
  have hk : Computable (fun x : X => Nat.unpair x.2) :=
    Primrec.unpair.to_comp.comp Computable.snd
  have hn := Computable.fst.comp hk
  have ha := computable_nat_to_rat.comp (computable_frostmanAdviceDen.comp hr)
  have hprod := computable₂_ratMul.computableIn₂.comp (hu.comp hk.computableIn) ha.computableIn
  have hle := (Primrec.nat_le : PrimrecRel ((· ≤ ·) : ℕ → ℕ → Prop)).decide.to_comp.comp
    hr hn
  have hlt := computable₂_ratLt.computableIn₂.comp hprod (computable_nat_to_rat.comp hj).computableIn
  have hand : Computable₂ (fun a b : Bool => a && b) :=
    Primrec.and.to_comp
  have htest := hand.computableIn₂.comp hle.computableIn hlt
  apply pinnedFirstHitOfStage_partrec
  have hcond : Computable (fun p : Bool × ℕ => cond p.1 (some p.2) none) :=
    Computable.cond Computable.fst (Computable.option_some.comp Computable.snd)
      (Computable.const (none : Option ℕ))
  have hstage : ComputableIn {charOracle A}
      (fun x : X => frostmanAdviceStage upper x.1 x.2) :=
    (hcond.computableIn.comp (htest.pair hn.computableIn)).of_eq fun x => by
      change cond (decide (x.1.1 ≤ (Nat.unpair x.2).1) &&
          decide (upper (Nat.unpair x.2) * (frostmanAdviceDen x.1.1 : ℚ) <
            ((x.1.2 + 1 : ℕ) : ℚ))) (some (Nat.unpair x.2).1) none =
        frostmanAdviceStage upper x.1 x.2
      rw [← Bool.decide_and]
      by_cases h : x.1.1 ≤ (Nat.unpair x.2).1 ∧
          upper (Nat.unpair x.2) * (frostmanAdviceDen x.1.1 : ℚ) < ((x.1.2 + 1 : ℕ) : ℚ)
      · rw [decide_eq_true h]
        simp only [Bool.cond_true, frostmanAdviceStage, ite_eq_left h]
      · rw [decide_eq_false h]
        simp only [Bool.cond_false, frostmanAdviceStage, ite_eq_right h]
  exact hstage.to₂

/-- Every returned depth really passes the strict test. -/
theorem frostmanAdviceDepth_spec (upper : ℕ × ℕ → ℚ) (U : ℕ → ℝ)
    (hupper : ∀ n k, U n ≤ (upper (n, k) : ℝ))
    {r j n : ℕ} (h : n ∈ frostmanAdviceDepth upper (r, j)) :
    r ≤ n ∧ U n < ((j + 1 : ℕ) : ℝ) * (frostmanAdviceError r : ℝ) := by
  obtain ⟨t, ht⟩ := pinnedFirstHitOfStage_sound h
  unfold frostmanAdviceStage at ht
  dsimp only at ht
  split at ht
  · rename_i hc
    injection ht with he
    subst n
    refine ⟨hc.1, (hupper (Nat.unpair t).1 (Nat.unpair t).2).trans_lt ?_⟩
    rw [frostmanAdviceError, Rat.cast_inv, Rat.cast_natCast, ← div_eq_mul_inv,
      lt_div_iff₀ (by exact_mod_cast frostmanAdviceDen_pos r)]
    exact_mod_cast hc.2
  · contradiction

/-- There is short advice whose search terminates. The two limits only provide
existence of a finite certificate, without any required rate of convergence. -/
theorem frostmanAdviceDepth_exists (upper : ℕ × ℕ → ℚ) (U : ℕ → ℝ) (L : ℝ)
    (hL : 0 ≤ L) (hLmax : L ≤ 3)
    (hU : Tendsto U atTop (𝓝 L))
    (happrox : ∀ n, Tendsto (fun k : ℕ => (upper (n, k) : ℝ)) atTop (𝓝 (U n)))
    (r : ℕ) :
    ∃ j n, n ∈ frostmanAdviceDepth upper (r, j) ∧
      j + 2 ≤ 2 ^ (10 * Nat.clog 2 (r + 2) + 3) ∧
      ((j + 1 : ℕ) : ℝ) * (frostmanAdviceError r : ℝ) <
        L + 2 * (frostmanAdviceError r : ℝ) := by
  let D := frostmanAdviceDen r
  have hD : (0 : ℝ) < D := by exact_mod_cast frostmanAdviceDen_pos r
  let j : ℕ := ⌈L * (D : ℝ)⌉₊
  have hjlow : L * (D : ℝ) ≤ j := Nat.le_ceil _
  have hjhigh : (j : ℝ) < L * D + 1 := Nat.ceil_lt_add_one (mul_nonneg hL hD.le)
  have hcap : j ≤ 3 * D := by
    apply Nat.ceil_le.mpr
    push_cast
    exact mul_le_mul_of_nonneg_right hLmax hD.le
  have herr : (frostmanAdviceError r : ℝ) = (D : ℝ)⁻¹ := by
    simp [frostmanAdviceError, D]
  let T : ℝ := ((j + 1 : ℕ) : ℝ) * (frostmanAdviceError r : ℝ)
  have hlt : L < T := by
    dsimp [T]
    rw [herr, ← div_eq_mul_inv, lt_div_iff₀ hD]
    push_cast
    linarith
  have hT : T < L + 2 * (frostmanAdviceError r : ℝ) := by
    dsimp [T]
    rw [herr, ← div_eq_mul_inv, div_lt_iff₀ hD, add_mul, mul_assoc,
      inv_mul_cancel₀ hD.ne', mul_one]
    push_cast
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hU).2 T hlt)
  let n := max r N
  have hn : U n < T := hN n (le_max_right _ _)
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((tendsto_order.1 (happrox n)).2 T hn)
  have hcert : upper (n, k) * (D : ℚ) < ((j + 1 : ℕ) : ℚ) := by
    have h := hk k le_rfl
    dsimp only [T] at h
    rw [herr, ← div_eq_mul_inv, lt_div_iff₀ hD] at h
    exact_mod_cast h
  have hstage : frostmanAdviceStage upper (r, j) (Nat.pair n k) = some n := by
    unfold frostmanAdviceStage
    rw [Nat.unpair_pair]
    exact ite_eq_left ⟨le_max_left _ _, hcert⟩
  have hdom := (pinnedFirstHitOfStage_dom (frostmanAdviceStage upper) (r, j)).2
    ⟨Nat.pair n k, n, hstage⟩
  refine ⟨j, _, Part.get_mem hdom, ?_, hT⟩
  rw [pow_add]
  change j + 2 ≤ D * 2 ^ 3
  have hDnat : 0 < D := frostmanAdviceDen_pos r
  omega

/-- The loss proportional to `(r+1)^4` times the advice accuracy is summable. -/
theorem frostmanAdviceError_mass (C : ℝ) (hC : 0 ≤ C) :
    (∑' r : ℕ, ENNReal.ofReal (C * ((r : ℝ) + 1)^4 * (frostmanAdviceError r : ℝ))) < ⊤ := by
  let f : ℕ → ℝ := fun r => (((r : ℝ) + 2)^6)⁻¹
  have hs : Summable f := by
    have h := (Real.summable_nat_pow_inv (p := 6)).2 (by decide)
    have h' := (summable_nat_add_iff 2).2 h
    simpa [f, Nat.cast_add] using h'
  have hf (r : ℕ) : ((r : ℝ) + 1)^4 * (frostmanAdviceError r : ℝ) ≤ f r := by
    have hr : 0 ≤ (r : ℝ) + 1 := by positivity
    have hpos : 0 < (r : ℝ) + 2 := by positivity
    have hbase : (r : ℝ) + 2 ≤ (2 : ℝ)^Nat.clog 2 (r + 2) := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (r + 2)
    have hpow : ((r : ℝ) + 2)^10 ≤ (frostmanAdviceDen r : ℝ) := by
      unfold frostmanAdviceDen
      push_cast
      rw [Nat.mul_comm 10, pow_mul]
      exact pow_le_pow_left₀ hpos.le hbase 10
    rw [frostmanAdviceError, Rat.cast_inv, Rat.cast_natCast]
    calc
      ((r : ℝ) + 1)^4 * (frostmanAdviceDen r : ℝ)⁻¹ ≤
          ((r : ℝ) + 2)^4 * (((r : ℝ) + 2)^10)⁻¹ :=
        mul_le_mul (pow_le_pow_left₀ hr (by linarith) 4)
          (inv_anti₀ (by positivity) hpow) (by positivity) (by positivity)
      _ = f r := by
        unfold f
        field_simp [hpos.ne']
  calc
    _ ≤ ∑' r : ℕ, ENNReal.ofReal (C * f r) := by
      apply ENNReal.tsum_le_tsum
      intro r
      exact ENNReal.ofReal_le_ofReal
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hf r) hC)
    _ < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => mul_nonneg hC (by unfold f; positivity))
        (hs.mul_left C)]
      exact ENNReal.ofReal_lt_top

/-- The two near-optimality deficits bound each depth's concavity gain.
The input identity expresses the weighted sum of all gains as the difference
between the midpoint score and the mean of the scores. -/
theorem frostmanEntropyMidpointGain_le (depths : Finset ℕ) (g : ℕ → ℝ)
    (hnonneg : ∀ d ∈ depths, 0 ≤ g d)
    (V p q midpoint ε : ℝ) (hp : V - p ≤ 2 * ε) (hq : V - q ≤ ε)
    (hmid : midpoint ≤ V)
    (hsum : (∑ d ∈ depths, ((((d : ℝ) + 1)^4)⁻¹ * g d)) = midpoint - (p + q) / 2)
    (r : ℕ) (hr : r ∈ depths) :
    g r ≤ (3 / 2 : ℝ) * ((r : ℝ) + 1)^4 * ε := by
  have hpos : 0 < ((r : ℝ) + 1)^4 := by positivity
  have hle : ((((r : ℝ) + 1)^4)⁻¹ * g r) ≤ (3 / 2 : ℝ) * ε := by
    calc
      _ ≤ ∑ d ∈ depths, ((((d : ℝ) + 1)^4)⁻¹ * g d) :=
        Finset.single_le_sum (fun d hd => mul_nonneg (by positivity) (hnonneg d hd)) hr
      _ ≤ _ := by rw [hsum]; linarith
  have hdiv : g r / ((r : ℝ) + 1)^4 ≤ (3 / 2 : ℝ) * ε := by
    simpa only [div_eq_mul_inv, mul_comm] using hle
  simpa only [mul_right_comm] using (div_le_iff₀ hpos).mp hdiv

/-- An entropy midpoint gain of order `(r+1)^4 ε_r` bounds the total measure
of the underestimated address cells by a summable sequence. -/
theorem frostmanAdvice_underestimated_mass {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (code : ℕ → Y → BitString) (q : ℕ → BitString → ℚ)
    (size : ℕ → ℕ) (word : (r : ℕ) → Fin (size r) → BitString)
    (hword : ∀ r y, ∃ i, word r i = code r y)
    (p : (r : ℕ) → Fin (size r) → ℝ) (hp : ∀ r i, 0 ≤ p r i)
    (hcell : ∀ r i, μ {y | code r y = word r i} = ENNReal.ofReal (p r i))
    (hq : ∀ r w, 0 ≤ q r w)
    (hgain : ∀ r, entropyDist (fun i => (p r i + (q r (word r i) : ℝ)) / 2) -
      (entropyDist (p r) + entropyDist (fun i => (q r (word r i) : ℝ))) / 2 ≤
        (3 / 2 : ℝ) * ((r : ℝ) + 1)^4 * (frostmanAdviceError r : ℝ)) :
    (∑' r, μ {y | 2 * ENNReal.ofReal (q r (code r y) : ℝ) <
      μ {z | code r z = code r y}}) < ⊤ := by
  classical
  let bad (r : ℕ) := {y | 2 * ENNReal.ofReal (q r (code r y) : ℝ) <
    μ {z | code r z = code r y}}
  let under (r : ℕ) : Finset (Fin (size r)) :=
    Finset.univ.filter fun i => 2 * (q r (word r i) : ℝ) < p r i
  have hcover (r : ℕ) : bad r ⊆ ⋃ i ∈ under r, {y | code r y = word r i} := by
    intro y hy
    obtain ⟨i, hi⟩ := hword r y
    have ht : 2 * ENNReal.ofReal (q r (word r i) : ℝ) < ENNReal.ofReal (p r i) := by
      change 2 * ENNReal.ofReal (q r (code r y) : ℝ) < μ {z | code r z = code r y} at hy
      rwa [← hi, hcell] at hy
    have hui : 2 * (q r (word r i) : ℝ) < p r i := by
      by_contra! hle
      have hh := ENNReal.ofReal_le_ofReal hle
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] at hh
      exact (not_le_of_gt ht) hh
    refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨?_, hi.symm⟩⟩
    simp [under, hui]
  have hbound (r : ℕ) : μ (bad r) ≤
      ENNReal.ofReal (36 * Real.log 2 * ((r : ℝ) + 1)^4 * (frostmanAdviceError r : ℝ)) := by
    have hentropy := sum_underestimated_le_entropyMidpointGain (p r)
      (fun i => (q r (word r i) : ℝ)) (hp r) (fun i => by exact_mod_cast hq r (word r i))
    have hsum : ∑ i ∈ under r, p r i ≤
        36 * Real.log 2 * ((r : ℝ) + 1)^4 * (frostmanAdviceError r : ℝ) := by
      apply hentropy.trans
      convert mul_le_mul_of_nonneg_left (hgain r) (show 0 ≤ 24 * Real.log 2 by positivity)
        using 1
      ring
    calc
      μ (bad r) ≤ μ (⋃ i ∈ under r, {y | code r y = word r i}) := measure_mono (hcover r)
      _ ≤ ∑ i ∈ under r, μ {y | code r y = word r i} := measure_biUnion_finset_le _ _
      _ = ENNReal.ofReal (∑ i ∈ under r, p r i) := by
        simp_rw [hcell]
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hp r i)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hsum
  exact (ENNReal.tsum_le_tsum hbound).trans_lt (frostmanAdviceError_mass _ (by positivity))

private noncomputable def adviceWeight (k : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ k

private theorem adviceWeight_anti : Antitone adviceWeight :=
  fun _ _ hab => pow_le_pow_of_le_one (by positivity) (by norm_num) hab

private theorem computable_adviceRatWeight : Computable (fun k : ℕ => (2 : ℚ)⁻¹ ^ k) := by
  refine computable_of_num_den (Computable.const (1 : ℤ)) comp_pow
    (fun k => by positivity) (fun k => ?_)
  rw [inv_pow, Nat.cast_pow]
  norm_num

private theorem adviceWeight_ofReal (k : ℕ) :
    adviceWeight k = ENNReal.ofReal (((2 : ℚ)⁻¹ ^ k : ℚ) : ℝ) := by
  push_cast
  unfold adviceWeight
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_pow (by positivity)]

private def frostmanDyadicStage (q : ℚ) (k : ℕ) : Option ℕ :=
  if (2 : ℚ)⁻¹ ^ k ≤ q ∧ q ≤ 2 * (2 : ℚ)⁻¹ ^ k then some k else none

private theorem frostmanDyadicStage_computable : Computable₂ frostmanDyadicStage := by
  have ha := computable_adviceRatWeight.comp (Computable.snd : Computable (Prod.snd : ℚ × ℕ → ℕ))
  have hb := computable₂_ratMul.comp (Computable.const 2) ha
  have hle : Computable₂ (fun a b : ℚ => decide (a ≤ b)) := primrec_ratLe.decide.to_comp
  have hl := hle.comp ha Computable.fst
  have hu := hle.comp Computable.fst hb
  have hand : Computable₂ (fun a b : Bool => a && b) :=
    Primrec.and.to_comp
  have hstage : Computable (fun x : ℚ × ℕ => frostmanDyadicStage x.1 x.2) :=
    (Computable.cond (hand.comp hl hu) (Computable.option_some.comp Computable.snd)
      (Computable.const (none : Option ℕ))).of_eq fun x => by
        rw [← Bool.decide_and]
        by_cases h : (2 : ℚ)⁻¹ ^ x.2 ≤ x.1 ∧ x.1 ≤ 2 * (2 : ℚ)⁻¹ ^ x.2
        · rw [decide_eq_true h]
          simp only [Bool.cond_true, frostmanDyadicStage, ite_eq_left h]
        · rw [decide_eq_false h]
          simp only [Bool.cond_false, frostmanDyadicStage, ite_eq_right h]
  exact hstage.to₂

private theorem frostmanDyadic_sound {q : ℚ} {k : ℕ}
    (h : k ∈ pinnedFirstHitOfStage frostmanDyadicStage q) :
    adviceWeight k ≤ ENNReal.ofReal (q : ℝ) ∧
      ENNReal.ofReal (q : ℝ) ≤ 2 * adviceWeight k := by
  obtain ⟨t, ht⟩ := pinnedFirstHitOfStage_sound h
  unfold frostmanDyadicStage at ht
  split at ht
  · rename_i hc
    injection ht with he
    subst k
    rw [adviceWeight_ofReal, ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact ⟨ENNReal.ofReal_le_ofReal (by exact_mod_cast hc.1),
      ENNReal.ofReal_le_ofReal (by exact_mod_cast hc.2)⟩
  · contradiction

private theorem frostmanDyadic_dom {q : ℚ} (hq : 0 < q) (hq1 : q ≤ 1) :
    (pinnedFirstHitOfStage frostmanDyadicStage q).Dom := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq1' : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
  obtain ⟨k, hkl, hku⟩ := pinnedDyadicWeightLength
    (ENNReal.ofReal_pos.mpr hq').ne' (by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq1')
  rw [show (2 : ℝ≥0∞)⁻¹ ^ k = adviceWeight k by rfl, adviceWeight_ofReal] at hkl hku
  rw [← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hku
  have hl : (2 : ℚ)⁻¹ ^ k ≤ q := by
    exact_mod_cast (ENNReal.ofReal_le_ofReal_iff hq'.le).mp hkl
  have hu : q ≤ 2 * (2 : ℚ)⁻¹ ^ k := by
    have hp : (0 : ℝ) ≤ 2 * ((((2 : ℚ)⁻¹ ^ k : ℚ) : ℝ)) := by positivity
    exact_mod_cast (ENNReal.ofReal_le_ofReal_iff hp).mp hku
  exact (pinnedFirstHitOfStage_dom _ _).2 ⟨k, k, ite_eq_left ⟨hl, hu⟩⟩

private theorem adviceGraph_isRE {X : Type*} [Primcodable X]
    (A : Set ℕ) (D : X →. ℕ) (hD : PartrecIn {charOracle A} D) :
    IsREIn A (fun p : X × ℕ => p.2 ∈ D p.1) := by
  let f : X × ℕ →. ℕ := fun p =>
    (D p.1).bind fun k => cond (decide (k = p.2)) (Part.some 0) Part.none
  have heq : Computable (fun p : ℕ × ℕ => decide (p.1 = p.2)) :=
    (Primrec.eq : PrimrecRel ((· = ·) : ℕ → ℕ → Prop)).decide.to_comp
  have ht : ComputableIn₂ {charOracle A} (fun (p : X × ℕ) (k : ℕ) => decide (k = p.2)) :=
    (heq.comp (Computable.snd.pair (Computable.snd.comp Computable.fst))).computableIn
  have h₁ : PartrecIn {charOracle A} (fun p : X × ℕ => D p.1) := hD.comp ComputableIn.fst
  have h₂ : PartrecIn₂ {charOracle A} (fun (p : X × ℕ) (k : ℕ) =>
      cond (decide (k = p.2)) (Part.some (0 : ℕ)) Part.none) :=
    PartrecIn.cond ht (ComputableIn.const (0 : ℕ)).partrecIn PartrecIn.none
  refine ⟨f, h₁.bind h₂, fun p => ?_⟩
  change p.2 ∈ D p.1 ↔ (f p).Dom
  rw [Part.dom_iff_mem]
  constructor
  · intro h
    exact ⟨0, Part.mem_bind_iff.mpr ⟨p.2, h, by simp⟩⟩
  · rintro ⟨_, h⟩
    obtain ⟨k, hk, h⟩ := Part.mem_bind_iff.mp h
    by_cases he : k = p.2
    · simpa [he] using hk
    · simp [he] at h

private theorem adviceScale_unitBudget :
    ∃ b : ℕ, (∑' r, adviceWeight (pinnedMeasureScale r + b)) ≤ 1 := by
  obtain ⟨b, hb⟩ := ENNReal.exists_nat_gt pinnedMeasureScale_mass.ne
  have hpow : (∑' r, adviceWeight (pinnedMeasureScale r)) ≤ (2 : ℝ≥0∞)^b :=
    hb.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := b)).le)
  refine ⟨b, ?_⟩
  have hcancel : adviceWeight b * 2 ^ b = 1 := by
    unfold adviceWeight
    rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  simp_rw [adviceWeight, pow_add, mul_comm _ ((2 : ℝ≥0∞)⁻¹ ^ b)]
  rw [ENNReal.tsum_mul_left, ← hcancel]
  exact mul_le_mul_right hpow _

private theorem computable_adviceScale : Computable pinnedMeasureScale :=
  Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (clogTwo_computable.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2)))

/-- A single optimal-oracle additive constant covers all precisions and all
advice on which the search terminates. Each successful optimizer supplies a
rational subprobability on the countable output alphabet. -/
theorem frostmanAdvice_coding (A : Set ℕ) (upper : ℕ × ℕ → ℚ)
    (hupper : ComputableIn {charOracle A} upper)
    (q : (ℕ × ℕ) × BitString → ℚ) (hq : ComputableIn {charOracle A} q)
    (hqsum : ∀ r n : ℕ, (∑' w : BitString, ENNReal.ofReal (q ((r, n), w) : ℝ)) ≤ 1) :
    ∃ c : ℕ, ∀ r j n : ℕ, n ∈ frostmanAdviceDepth upper (r, j) →
      ∀ w : BitString, ENNReal.ofReal (q ((r, n), w) : ℝ) ≤
        2 * (2 : ℝ≥0∞)⁻¹ ^ (oracleComplexity A w -
          (pinnedMeasureScale r + pinnedMeasureScale j + c)) := by
  classical
  let X := (ℕ × ℕ) × BitString
  let D : X →. ℕ := fun x => (frostmanAdviceDepth upper x.1).bind fun n =>
    pinnedFirstHitOfStage frostmanDyadicStage (q ((x.1.1, n), x.2))
  have hf := (frostmanAdviceDepth_partrec A upper hupper).comp
    (ComputableIn.fst : ComputableIn {charOracle A} (Prod.fst : X → ℕ × ℕ))
  have hproject : Computable (fun p : X × ℕ => ((p.1.1.1, p.2), p.1.2)) := by
    have hx : Computable (Prod.fst : X × ℕ → X) := Computable.fst
    have hr : Computable (fun p : X × ℕ => p.1.1.1) :=
      Computable.fst.comp (Computable.fst.comp hx)
    exact (hr.pair Computable.snd).pair (Computable.snd.comp hx)
  have hg := hq.comp hproject.computableIn
  have hD : PartrecIn {charOracle A} D :=
    hf.bind (((pinnedFirstHitOfStage_partrec frostmanDyadicStage_computable.computableIn₂).comp hg).to₂)
  obtain ⟨e, he, hi⟩ := relative_enumeration_injective A _ (adviceGraph_isRE A D hD)
  obtain ⟨b, hb⟩ := adviceScale_unitBudget
  let pad : ℕ × ℕ → ℕ := fun p => (pinnedMeasureScale p.1 + b) + (pinnedMeasureScale p.2 + b)
  let payload : X × ℕ → BitString × ℕ := fun p => (p.1.2, p.2 + pad p.1.1)
  let req : ℕ → Option (BitString × ℕ) := fun s => (e s).map payload
  have hpad : Computable pad := Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (computable_adviceScale.comp Computable.fst) (Computable.const b))
    (Primrec.nat_add.to_comp.comp (computable_adviceScale.comp Computable.snd) (Computable.const b))
  have hpay : Computable payload := (Computable.snd.comp Computable.fst).pair
    (Primrec.nat_add.to_comp.comp Computable.snd
      (hpad.comp (Computable.fst.comp Computable.fst)))
  have hmap : Computable (fun v : Option (X × ℕ) => v.map payload) :=
    Computable.option_map Computable.id (hpay.comp Computable.snd).to₂
  have hreq : ComputableIn {charOracle A} req := hmap.computableIn.comp he.1
  let Q : X → ℝ≥0∞ := fun x => if h : (frostmanAdviceDepth upper x.1).Dom then
    ENNReal.ofReal (q ((x.1.1, (frostmanAdviceDepth upper x.1).get h), x.2) : ℝ) else 0
  have hQ (r j : ℕ) : (∑' w : BitString, Q ((r, j), w)) ≤ 1 := by
    by_cases h : (frostmanAdviceDepth upper (r, j)).Dom
    · simpa only [Q, dite_eq_left h] using hqsum r ((frostmanAdviceDepth upper (r, j)).get h)
    · simp [Q, h]
  let S := {s : ℕ // (e s).isSome}
  let selected (s : S) := (e s.val).get s.property
  have hs (s : S) : e s.val = some (selected s) := (Option.some_get s.property).symm
  have hm (s : S) : (selected s).2 ∈ D (selected s).1 :=
    (he.2 _).mpr ⟨s.val, hs s⟩
  have hinj : Function.Injective (fun s : S => (selected s).1) := by
    intro s t hst
    apply Subtype.ext
    apply hi _ _ (selected s) (hs s)
    change (selected s).1 = (selected t).1 at hst
    have ht : (selected t).2 ∈ D (selected s).1 := by
      rw [hst]
      exact hm t
    have hk := Part.mem_unique (hm s) ht
    rw [hs t]
    exact congrArg some (Prod.ext hst.symm hk.symm)
  have hpoint (s : S) : adviceWeight (payload (selected s)).2 ≤
      adviceWeight (pad (selected s).1.1) * Q (selected s).1 := by
    obtain ⟨n, hn, hk⟩ := Part.mem_bind_iff.mp (hm s)
    have hdom := Part.dom_iff_mem.mpr ⟨n, hn⟩
    have hget : (frostmanAdviceDepth upper (selected s).1.1).get hdom = n :=
      Part.mem_unique (Part.get_mem hdom) hn
    simp only [payload, adviceWeight, pow_add, Q, dite_eq_left hdom, hget]
    rw [mul_comm]
    exact mul_le_mul_right (frostmanDyadic_sound hk).1 _
  have hmass : oracleRequestMass req ≤ 1 := by
    unfold oracleRequestMass
    rw [← tsum_subtype_eq_of_support_subset (s := {s | (e s).isSome})]
    · calc
        _ = ∑' s : S, adviceWeight (payload (selected s)).2 := by
          apply tsum_congr
          intro s
          change ((e s.val).map payload).elim 0 (fun p => adviceWeight p.2) = _
          rw [hs s]
          rfl
        _ ≤ ∑' s : S, adviceWeight (pad (selected s).1.1) * Q (selected s).1 :=
          ENNReal.tsum_le_tsum hpoint
        _ ≤ ∑' x : X, adviceWeight (pad x.1) * Q x :=
          ENNReal.tsum_comp_le_tsum_of_injective hinj (fun x => adviceWeight (pad x.1) * Q x)
        _ ≤ 1 := by
          rw [ENNReal.tsum_prod']
          simp_rw [ENNReal.tsum_mul_left]
          calc
            _ ≤ ∑' a : ℕ × ℕ, adviceWeight (pad a) := by
              apply ENNReal.tsum_le_tsum
              intro a
              exact (mul_le_mul_right (hQ a.1 a.2) _).trans_eq (mul_one _)
            _ ≤ 1 := by
              rw [ENNReal.tsum_prod']
              have hsplit (r j : ℕ) : adviceWeight (pad (r, j)) =
                  adviceWeight (pinnedMeasureScale r + b) *
                    adviceWeight (pinnedMeasureScale j + b) :=
                pow_add _ _ _
              simp_rw [hsplit, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
              simpa only [mul_one] using mul_le_mul' hb hb
    · intro s hsupp
      change ((e s).map payload).elim 0 (fun p => adviceWeight p.2) ≠ 0 at hsupp
      cases h : e s with
      | none => simp [h] at hsupp
      | some p => simp [h]
  obtain ⟨c, hc⟩ := oracle_kraftChaitin_bound A req hreq hmass
  refine ⟨2 * b + c, fun r j n hn w => ?_⟩
  by_cases hp : 0 < q ((r, n), w)
  · have hq1 : q ((r, n), w) ≤ 1 := by
      have hh := (ENNReal.le_tsum (f := fun v : BitString =>
        ENNReal.ofReal (q ((r, n), v) : ℝ)) w).trans (hqsum r n)
      rw [← ENNReal.ofReal_one] at hh
      exact_mod_cast (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp hh
    let hd := frostmanDyadic_dom hp hq1
    let k := (pinnedFirstHitOfStage frostmanDyadicStage (q ((r, n), w))).get hd
    have hk : k ∈ pinnedFirstHitOfStage frostmanDyadicStage (q ((r, n), w)) := Part.get_mem hd
    have hDk : k ∈ D ((r, j), w) := Part.mem_bind_iff.mpr ⟨n, hn, hk⟩
    obtain ⟨s, h⟩ := (he.2 (((r, j), w), k)).mp hDk
    have hreqs : req s = some (w, k + pad (r, j)) := by simp [req, payload, h]
    have hK := hc s w (k + pad (r, j)) hreqs
    have hle : oracleComplexity A w - (pinnedMeasureScale r + pinnedMeasureScale j +
        (2 * b + c)) ≤ k := by
      dsimp [pad] at hK
      omega
    exact (frostmanDyadic_sound hk).2.trans (mul_le_mul_right (adviceWeight_anti hle) _)
  · rw [ENNReal.ofReal_eq_zero.mpr (by exact_mod_cast le_of_not_gt hp)]
    exact zero_le

/-- The Kraft estimate for retention permits a summable set of discarded
cells at each precision. On kept cells the usual dyadic domination suffices. -/
theorem frostmanWordRetention_ae {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (A J : Set ℕ) (code : ℕ → Y → BitString)
    (bad : ℕ → Set BitString) (pad tail : ℕ → ℕ)
    (hbad : (∑' r, μ {y | code r y ∈ bad r}) < ⊤)
    (hdom : ∀ r w, w ∉ bad r → μ {y | code r y = w} ≤
      (2 : ℝ≥0∞)⁻¹ ^ (oracleComplexity A w - pad r))
    (htail : (∑' r, (2 : ℝ≥0∞)⁻¹ ^ tail r) < ⊤) :
    ∀ᵐ y ∂μ, ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      oracleComplexity A (code r y) ≤ oracleComplexity J (code r y) + (pad r + tail r) := by
  classical
  let lose : ℕ → Set Y := fun r => {y | code r y ∉ bad r ∧
    oracleComplexity J (code r y) + (pad r + tail r) < oracleComplexity A (code r y)}
  have hmass (r : ℕ) : μ (lose r) ≤ (2 : ℝ≥0∞)⁻¹ ^ tail r := by
    let cells : BitString → Set Y := fun w =>
      if w ∉ bad r ∧ oracleComplexity J w + (pad r + tail r) < oracleComplexity A w then
        {y | code r y = w} else ∅
    have hcover : lose r ⊆ ⋃ w, cells w := by
      intro y hy
      refine mem_iUnion.mpr ⟨code r y, ?_⟩
      simp [cells, show code r y ∉ bad r ∧
        oracleComplexity J (code r y) + (pad r + tail r) < oracleComplexity A (code r y) from hy]
    have hp (w : BitString) : μ (cells w) ≤
        (2 : ℝ≥0∞)⁻¹ ^ tail r * (2 : ℝ≥0∞)⁻¹ ^ oracleComplexity J w := by
      by_cases h : w ∉ bad r ∧ oracleComplexity J w + (pad r + tail r) < oracleComplexity A w
      · rw [show cells w = {y | code r y = w} by simp [cells, h], ← pow_add]
        have hl := h.2
        refine (hdom r w h.1).trans (adviceWeight_anti ?_)
        omega
      · simp [cells, h]
    calc
      μ (lose r) ≤ μ (⋃ w, cells w) := measure_mono hcover
      _ ≤ ∑' w, μ (cells w) := measure_iUnion_le _
      _ ≤ ∑' w : BitString,
          (2 : ℝ≥0∞)⁻¹ ^ tail r * (2 : ℝ≥0∞)⁻¹ ^ oracleComplexity J w :=
        ENNReal.tsum_le_tsum hp
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ tail r := by
        rw [ENNReal.tsum_mul_left]
        simpa only [mul_one] using
          mul_le_mul_right (pinnedWordKraft J) ((2 : ℝ≥0∞)⁻¹ ^ tail r)
  have hfiniteLose := ae_finite_setOfPred_mem (μ := μ) (s := lose)
    ((lt_of_le_of_lt (ENNReal.tsum_le_tsum hmass) htail).ne)
  have hfiniteBad := ae_finite_setOfPred_mem (μ := μ) (s := fun r => {y | code r y ∈ bad r})
    hbad.ne
  filter_upwards [hfiniteLose, hfiniteBad] with y hyl hyb
  obtain ⟨Rl, hl⟩ := hyl.bddAbove
  obtain ⟨Rb, hb⟩ := hyb.bddAbove
  refine ⟨max Rl Rb + 1, fun r hr => le_of_not_gt ?_⟩
  intro hf
  have hkeep : code r y ∉ bad r := by
    intro h
    have h' : r ≤ Rb := hb (show r ∈ {i | code i y ∈ bad i} from h)
    omega
  have h' : r ≤ Rl := hl (show r ∈ {i | y ∈ lose i} from ⟨hkeep, hf⟩)
  omega

private theorem adviceWeight_four (k : ℕ) :
    4 * adviceWeight k ≤ adviceWeight (k - 2) ∨ k < 2 := by
  by_cases h : 2 ≤ k
  · left
    have heq : k = (k - 2) + 2 := (Nat.sub_add_cancel h).symm
    nth_rw 1 [heq]
    unfold adviceWeight
    have hc : (4 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 2 = 1 := by
      rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞)^2 by norm_num, ← mul_pow,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
    rw [pow_add, mul_left_comm, hc, mul_one]
  · exact Or.inr (by omega)

/-- A summable mass of underestimated cylinders suffices for almost-everywhere
retention of the actual symbolic code relative to any fixed comparison oracle. -/
theorem frostmanAdviceRetention_ae {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (hμ : μ univ ≤ 1) (A J : Set ℕ) (code : ℕ → Y → BitString)
    (upper : ℕ × ℕ → ℚ) (hupper : ComputableIn {charOracle A} upper)
    (q : (ℕ × ℕ) × BitString → ℚ) (hq : ComputableIn {charOracle A} q)
    (hqsum : ∀ r n : ℕ, (∑' w : BitString, ENNReal.ofReal (q ((r, n), w) : ℝ)) ≤ 1)
    (j n : ℕ → ℕ) (hn : ∀ r, n r ∈ frostmanAdviceDepth upper (r, j r))
    (hj : ∀ r, j r + 2 ≤ 2 ^ (10 * Nat.clog 2 (r + 2) + 3))
    (hbad : (∑' r, μ {y | 2 * ENNReal.ofReal (q ((r, n r), code r y) : ℝ) <
      μ {z | code r z = code r y}}) < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ y ∂μ, ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      (oracleComplexity A (code r y) : ℝ) ≤ (oracleComplexity J (code r y) : ℝ) +
        C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨c, hc⟩ := frostmanAdvice_coding A upper hupper q hq hqsum
  let bad (r : ℕ) : Set BitString := {w | 2 * ENNReal.ofReal (q ((r, n r), w) : ℝ) <
    μ {z | code r z = w}}
  let pad (r : ℕ) := pinnedMeasureScale r + pinnedMeasureScale (j r) + c + 2
  have hdom (r : ℕ) (w : BitString) (hw : w ∉ bad r) :
      μ {y | code r y = w} ≤ (2 : ℝ≥0∞)⁻¹ ^ (oracleComplexity A w - pad r) := by
    let d := oracleComplexity A w - (pinnedMeasureScale r + pinnedMeasureScale (j r) + c)
    have heq : oracleComplexity A w - pad r = d - 2 := by
      dsimp only [d, pad]
      omega
    have hgood : μ {y | code r y = w} ≤ 2 * ENNReal.ofReal (q ((r, n r), w) : ℝ) :=
      le_of_not_gt hw
    have hh := mul_le_mul_right (hc r (j r) (n r) (hn r) w) (2 : ℝ≥0∞)
    change 2 * ENNReal.ofReal (q ((r, n r), w) : ℝ) ≤ 2 * (2 * adviceWeight d) at hh
    rw [← mul_assoc, show (2 : ℝ≥0∞) * 2 = 4 by norm_num] at hh
    rw [heq]
    rcases adviceWeight_four d with h | h
    · exact hgood.trans (hh.trans h)
    · rw [Nat.sub_eq_zero_of_le (by omega : d ≤ 2), pow_zero]
      exact (measure_mono (subset_univ _)).trans hμ
  refine ⟨32 + c, by positivity, ?_⟩
  filter_upwards [frostmanWordRetention_ae μ A J code bad pad pinnedMeasureScale
    hbad hdom pinnedMeasureScale_mass] with y hy
  obtain ⟨R, hR⟩ := hy
  refine ⟨R, fun r hr => ?_⟩
  have hclog : Nat.clog 2 (j r + 2) ≤ 10 * Nat.clog 2 (r + 2) + 3 :=
    Nat.clog_le_of_le_pow (hj r)
  have hjs : (pinnedMeasureScale (j r) : ℝ) ≤ 10 * (pinnedMeasureScale r : ℝ) + 6 := by
    unfold pinnedMeasureScale
    have hcast : (Nat.clog 2 (j r + 2) : ℝ) ≤ 10 * (Nat.clog 2 (r + 2) : ℝ) + 3 :=
      by exact_mod_cast hclog
    push_cast
    linarith
  have hK : (oracleComplexity A (code r y) : ℝ) ≤ (oracleComplexity J (code r y) : ℝ) +
      ((pad r : ℝ) + (pinnedMeasureScale r : ℝ)) := by exact_mod_cast hR r hr
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  dsimp only [pad] at hK
  push_cast at hK
  nlinarith only [hK, hjs, pinnedMeasureScale_log r, hL,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) c) hL]

end Kolmogorov.PointToSet
