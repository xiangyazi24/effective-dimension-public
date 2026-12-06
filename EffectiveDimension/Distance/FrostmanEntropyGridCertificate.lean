/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanEntropyGridBounds
import EffectiveDimension.Distance.FrostmanEntropyCoding
import EffectiveDimension.Distance.CholakProjectionDecoder

/-!
# Certified computation of finite Frostman entropy optima

Fiedler–Stull, arXiv:2309.11701, Lemma 39. An exhaustive rational search
returns one feasible near-maximizer and a rational upper certificate for
the finite optimum with any requested dyadic error.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Kolmogorov.ComputableReals Filter
open scoped Computability Topology

private def frostmanGridPrecision (N p : ℕ) : ℕ := p + 3*N + 3

private def frostmanGridDenominator (N p : ℕ) : ℕ :=
  2^(2*N + 2*frostmanGridPrecision N p)

private def frostmanGridTolerance (p : ℕ) : ℚ := (2 : ℚ)⁻¹^p

private def frostmanGridParameters (np : ℕ × ℕ) : (ℕ × ℕ) × ℕ :=
  ((np.1+1, frostmanGridDenominator (np.1+1) np.2), frostmanGridPrecision (np.1+1) np.2)

private theorem computable_frostmanGridParameters : Computable frostmanGridParameters := by
  have hN : Computable (fun np : ℕ × ℕ => np.1+1) := Computable.succ.comp Computable.fst
  have hm := (Primrec.nat_mul : Primrec₂ ((· * ·) : ℕ → ℕ → ℕ)).to_comp
  have ha := (Primrec.nat_add : Primrec₂ ((· + ·) : ℕ → ℕ → ℕ)).to_comp
  have hs : Computable (fun np : ℕ × ℕ => frostmanGridPrecision (np.1+1) np.2) :=
    ha.comp (ha.comp Computable.snd (hm.comp (Computable.const 3) hN)) (Computable.const 3)
  have hq : Computable (fun np : ℕ × ℕ => frostmanGridDenominator (np.1+1) np.2) :=
    comp_pow.comp (ha.comp (hm.comp (Computable.const 2) hN) (hm.comp (Computable.const 2) hs))
  exact (hN.pair hq).pair hs

private theorem computable_frostmanGridTolerance : Computable frostmanGridTolerance := by
  refine computable_of_num_den (Computable.const (1 : ℤ)) comp_pow (fun _ => by positivity)
    (fun p => ?_)
  unfold frostmanGridTolerance
  rw [inv_pow, Nat.cast_pow]
  norm_num

private theorem frostmanGridTolerance_cast (p : ℕ) :
    (frostmanGridTolerance p : ℝ) = (2 : ℝ)⁻¹^p := by
  simp only [frostmanGridTolerance, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]

private def frostmanGridAdvicePrecision (r : ℕ) : ℕ := 10 * Nat.clog 2 (r+2)

private theorem computable_frostmanGridAdvicePrecision : Computable frostmanGridAdvicePrecision :=
  Primrec.nat_mul.to_comp.comp (Computable.const 10)
    (clogTwo_computable.comp
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2)))

private theorem frostmanGridTolerance_advice (r : ℕ) :
    frostmanGridTolerance (frostmanGridAdvicePrecision r) = frostmanAdviceError r := by
  simp only [frostmanGridTolerance, frostmanAdviceError, frostmanAdviceDen,
    frostmanGridAdvicePrecision, Nat.cast_pow, Nat.cast_ofNat, inv_pow]

private theorem frostmanGridDenominator_clears (cap : ℕ × ℕ → ℚ)
    (hden : ∀ N k, k ≤ N → ∀ i < 4^k,
      ∃ z : ℤ, ((2^(2*N) : ℕ) : ℚ) * cap (k,i) = z)
    (N p k : ℕ) (hk : k ≤ N) (i : ℕ) (hi : i < 4^k) :
    ∃ z : ℤ, (frostmanGridDenominator N p : ℚ) * cap (k,i) = z := by
  obtain ⟨z, hz⟩ := hden N k hk i hi
  let d : ℕ := 2^(2*frostmanGridPrecision N p)
  have hQ : frostmanGridDenominator N p = (2^(2*N) : ℕ)*d := pow_add _ _ _
  refine ⟨(d : ℤ)*z, ?_⟩
  rw [hQ, Nat.cast_mul, mul_assoc, mul_left_comm, hz, Int.cast_mul, Int.cast_natCast]

private theorem frostmanGridSqrtStep_le (N p : ℕ) :
    Real.sqrt ((frostmanGridDenominator N p : ℝ)⁻¹) ≤
      (2 : ℝ)⁻¹ ^ frostmanGridPrecision N p := by
  let s := frostmanGridPrecision N p
  have hQ : (frostmanGridDenominator N p : ℝ) = ((2 : ℝ)^(N+s))^2 := by
    unfold frostmanGridDenominator
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    congr 1
    dsimp only [s]
    omega
  rw [hQ, Real.sqrt_inv, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity), ← inv_pow, pow_add]
  have hle : ((2 : ℝ)⁻¹)^N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact mul_le_of_le_one_left (by positivity) hle

private theorem frostmanGridScoreErrors_le (N p : ℕ) :
    (N : ℝ) * (4 : ℝ)^N * (2 : ℝ)⁻¹^(frostmanGridPrecision N p) ≤
      (frostmanGridTolerance p : ℝ) / 8 := by
  have hN : (N : ℝ) ≤ (2 : ℝ)^N := by
    exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  have hcount : (N : ℝ) * (4 : ℝ)^N ≤ (2 : ℝ)^(3*N) := by
    calc
      _ ≤ (2 : ℝ)^N * (4 : ℝ)^N := mul_le_mul_of_nonneg_right hN (by positivity)
      _ = _ := by rw [show (4 : ℝ) = (2 : ℝ)^2 by norm_num,
          ← pow_mul, ← pow_add, show N + 2*N = 3*N by omega]
  have hcancel : (2 : ℝ)^(3*N) * ((2 : ℝ)⁻¹)^(3*N) = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ ≤ (2 : ℝ)^(3*N) * (2 : ℝ)⁻¹^(frostmanGridPrecision N p) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by
      rw [frostmanGridTolerance_cast, frostmanGridPrecision, pow_add, pow_add]
      calc
        _ = (2 : ℝ)⁻¹^p * ((2 : ℝ)^(3*N) * (2 : ℝ)⁻¹^(3*N)) * (2 : ℝ)⁻¹^3 := by ring
        _ = _ := by rw [hcancel, mul_one]; ring

private def frostmanGridTailRat (n : ℕ) : ℚ := (((n+1 : ℕ) : ℚ)^2)⁻¹

private theorem computable_frostmanGridTailRat : Computable frostmanGridTailRat := by
  have hpow := computable_nat_to_rat.comp
    (nat_pow_primrec₂.to_comp.comp Computable.succ (Computable.const 2))
  have h : Computable (fun n : ℕ => (((n+1 : ℕ) : ℚ)^2)) :=
    hpow.of_eq (fun _ => Nat.cast_pow _ _)
  exact Cholak.computable_ratInv.comp h

private theorem frostmanGridTailRat_cast (n : ℕ) :
    (frostmanGridTailRat n : ℝ) = frostmanEntropyTail n := by
  simp only [frostmanGridTailRat, frostmanEntropyTail, Rat.cast_inv, Rat.cast_pow,
    Rat.cast_add, Rat.cast_one, Rat.cast_natCast, Nat.cast_add, Nat.cast_one, one_div]

private theorem frostmanGridSelected (cap : ℕ × ℕ → ℚ)
    (hden : ∀ N k, k ≤ N → ∀ i < 4^k,
      ∃ z : ℤ, ((2^(2*N) : ℕ) : ℚ) * cap (k,i) = z)
    (T : ∀ n : ℕ, FrostmanCDFLevel (n+1))
    (hT : ∀ n, FrostmanCDFFeasible (fun k i => cap (k,i.val)) (T n) ∧
      ∀ C : FrostmanCDFLevel (n+1), FrostmanCDFFeasible (fun k i => cap (k,i.val)) C →
        frostmanCDFTerminalScore C ≤ frostmanCDFTerminalScore (T n))
    (score : (ℕ × ℕ) × ℕ → ℕ → ℚ) (best : (ℕ × ℕ) × ℕ → ℕ)
    (herr : ∀ N Q p code, |(score ((N, Q), p) code : ℝ) - frostmanGridRealScore N Q code| ≤
      (N : ℝ) * (4 : ℝ)^N * (2 : ℝ)⁻¹^p)
    (hbestSpec : ∀ N Q p, (∃ code < frostmanGridCodeBound N Q,
        frostmanGridAccept cap N Q code = true) →
      best ((N, Q), p) < frostmanGridCodeBound N Q ∧
        frostmanGridAccept cap N Q (best ((N, Q), p)) = true ∧
        ∀ code < frostmanGridCodeBound N Q, frostmanGridAccept cap N Q code = true →
          score ((N, Q), p) code ≤ score ((N, Q), p) (best ((N, Q), p)) ∧
          frostmanGridRealScore N Q code ≤ frostmanGridRealScore N Q (best ((N, Q), p)) +
            2 * ((N : ℝ) * (4 : ℝ)^N * (2 : ℝ)⁻¹^p))
    (n p : ℕ) :
    let code := best (frostmanGridParameters (n,p))
    let estimate := score (frostmanGridParameters (n,p)) code
    frostmanGridAccept cap (n+1) (frostmanGridDenominator (n+1) p) code = true ∧
      |(estimate : ℝ) - frostmanCDFTerminalScore (T n)| ≤ (frostmanGridTolerance p : ℝ) ∧
      frostmanCDFTerminalScore (T n) -
        frostmanGridRealScore (n+1) (frostmanGridDenominator (n+1) p) code ≤
          (frostmanGridTolerance p : ℝ) := by
  intro code estimate
  let N := n+1
  let Q := frostmanGridDenominator N p
  let s := frostmanGridPrecision N p
  let E : ℝ := (N : ℝ) * (4 : ℝ)^N * (2 : ℝ)⁻¹^s
  let V := frostmanCDFTerminalScore (T n)
  have hQ : 0 < Q := by unfold Q frostmanGridDenominator; positivity
  obtain ⟨c, hbound, hacc, hround⟩ :=
    exists_frostmanGridAccept_of_feasible hQ cap (T n) (hT n).1
      (frostmanGridDenominator_clears cap hden N p)
  obtain ⟨_, hgood, hopt⟩ := hbestSpec N Q s ⟨c,hbound,hacc⟩
  have hE : E ≤ (frostmanGridTolerance p : ℝ) / 8 := frostmanGridScoreErrors_le N p
  have hroundScore : V - frostmanGridRealScore N Q c ≤ 4 * E := by
    have hε := frostmanCDFTerminalScore_error (T n) (frostmanGridCDF hacc)
      (show (0 : ℝ) ≤ (Q : ℝ)⁻¹ by positivity) (fun k hk i => by
        rw [frostmanGridCDF_mass hacc hk i, abs_sub_comm]
        exact (hround k hk i).le)
    rw [frostmanGridCDF_score hacc] at hε
    apply (le_abs_self _).trans (hε.trans ?_)
    have hstep := frostmanGridSqrtStep_le N p
    calc
      _ ≤ (N : ℝ) * (4 : ℝ)^N * (4 * (2 : ℝ)⁻¹^s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep (by norm_num))
          (by positivity)
      _ = _ := by unfold E; ring
  have hbScore : frostmanGridRealScore N Q code ≤ V := by
    have h1 := (hT n).2 _ (frostmanGridCDF_feasible hgood)
    rw [frostmanGridCDF_score hgood] at h1
    exact h1
  have hbErr := abs_le.mp (herr N Q s code)
  have hcErr := abs_le.mp (herr N Q s c)
  have hBetter := hopt c hbound hacc
  have hRat : (score ((N,Q),s) c : ℝ) ≤ (estimate : ℝ) := by
    exact_mod_cast hBetter.1
  change -(E) ≤ (estimate : ℝ) - frostmanGridRealScore N Q code ∧
    (estimate : ℝ) - frostmanGridRealScore N Q code ≤ E at hbErr
  change -E ≤ (score ((N,Q),s) c : ℝ) - frostmanGridRealScore N Q c ∧
    (score ((N,Q),s) c : ℝ) - frostmanGridRealScore N Q c ≤ E at hcErr
  have hReal := hBetter.2
  change frostmanGridRealScore N Q c ≤ frostmanGridRealScore N Q code + 2 * E at hReal
  change _ ∧ |(estimate : ℝ) - V| ≤ _ ∧ V - frostmanGridRealScore N Q code ≤ _
  have htol : (0 : ℝ) ≤ (frostmanGridTolerance p : ℝ) := by
    rw [frostmanGridTolerance_cast]
    positivity
  refine ⟨hgood, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · linarith only [hE, htol, hroundScore, hcErr.1, hRat]
  · linarith only [hE, htol, hbErr.2, hbScore]
  · linarith only [hE, htol, hroundScore, hReal]

private theorem computable_frostmanGridSelectedDenominator :
    Computable (fun np : ℕ × ℕ => frostmanGridDenominator (np.1+1) np.2) :=
  (Computable.snd.comp (Computable.fst.comp computable_frostmanGridParameters)).of_eq
    fun _ => rfl

private theorem computable_frostmanGridSelectedMassBase :
    Computable (fun u : ((ℕ × ℕ) × ℕ) × ℕ => frostmanGridMass (u.1.1.2+1)
      (frostmanGridDenominator (u.1.1.2+1) (frostmanGridAdvicePrecision u.1.1.1))
      u.2 (u.1.1.1+1) u.1.2) := by
  have hr : Computable (fun u : ((ℕ × ℕ) × ℕ) × ℕ => u.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hn : Computable (fun u : ((ℕ × ℕ) × ℕ) × ℕ => u.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hi : Computable (fun u : ((ℕ × ℕ) × ℕ) × ℕ => u.1.2) :=
    Computable.snd.comp Computable.fst
  have hN := Computable.succ.comp hn
  have hk := Computable.succ.comp hr
  have hQ := computable_frostmanGridSelectedDenominator.comp
    (hn.pair (computable_frostmanGridAdvicePrecision.comp hr))
  exact computable_frostmanGridMass hN hQ Computable.snd hk hi

private theorem computableIn_frostmanGridSelectedMass (A : Set ℕ) (best : (ℕ × ℕ) × ℕ → ℕ)
    (hbest : ComputableIn {charOracle A} best) :
    ComputableIn {charOracle A} (fun x : (ℕ × ℕ) × ℕ =>
      frostmanGridMass (x.1.2+1)
        (frostmanGridDenominator (x.1.2+1) (frostmanGridAdvicePrecision x.1.1))
        (best (frostmanGridParameters (x.1.2, frostmanGridAdvicePrecision x.1.1)))
        (x.1.1+1) x.2) := by
  have hr : Computable (fun x : (ℕ × ℕ) × ℕ => x.1.1) := Computable.fst.comp Computable.fst
  have hn : Computable (fun x : (ℕ × ℕ) × ℕ => x.1.2) := Computable.snd.comp Computable.fst
  have hnp := hn.pair (computable_frostmanGridAdvicePrecision.comp hr)
  have hc := hbest.comp (computable_frostmanGridParameters.comp hnp).computableIn
  have key := computable_frostmanGridSelectedMassBase.computableIn.comp
    (ComputableIn.id.pair hc)
  exact key

/-- Rational caps cleared by powers of two allow uniform computation of
finite upper certificates and arbitrarily accurate feasible near-maximizers.
The fields of the returned family are arranged for the fixed-oracle
entropy advice search. -/
theorem exists_computableIn_frostmanGridCertificates (A : Set ℕ) (cap : ℕ × ℕ → ℚ)
    (hcap : ComputableIn {charOracle A} cap)
    (hden : ∀ N k, k ≤ N → ∀ i < 4^k,
      ∃ z : ℤ, ((2^(2*N) : ℕ) : ℚ) * cap (k,i) = z)
    (T : ∀ n : ℕ, FrostmanCDFLevel (n+1))
    (hT : ∀ n, FrostmanCDFFeasible (fun k i => cap (k,i.val)) (T n) ∧
      ∀ C : FrostmanCDFLevel (n+1), FrostmanCDFFeasible (fun k i => cap (k,i.val)) C →
        frostmanCDFTerminalScore C ≤ frostmanCDFTerminalScore (T n)) :
    ∃ upper : ℕ × ℕ → ℚ, ComputableIn {charOracle A} upper ∧
      (∀ n p, frostmanCDFTerminalScore (T n) + frostmanEntropyTail n ≤ (upper (n,p) : ℝ)) ∧
      (∀ n, Tendsto (fun p : ℕ => (upper (n,p) : ℝ)) atTop
        (𝓝 (frostmanCDFTerminalScore (T n) + frostmanEntropyTail n))) ∧
      ∃ (C : ∀ _r n : ℕ, FrostmanCDFLevel (n+1)) (m : (ℕ × ℕ) × ℕ → ℚ),
        ComputableIn {charOracle A} m ∧
        (∀ r n, r ≤ n → FrostmanCDFFeasible (fun k i => cap (k,i.val)) (C r n)) ∧
        (∀ r n, r ≤ n → frostmanCDFTerminalScore (T n) -
          frostmanCDFTerminalScore (C r n) ≤ (frostmanAdviceError r : ℝ)) ∧
        ∀ r n (h : r ≤ n) (i : Fin (4^(r+1))),
          (m ((r,n),i.val) : ℝ) =
            frostmanCDFMass (frostmanCDFPrefix (Nat.succ_le_succ h) (C r n)) i := by
  obtain ⟨score, best, hscore, hbest, herr, hbestSpec⟩ :=
    exists_computableIn_frostmanGridOptimizer A cap hcap
  let code (n p : ℕ) := best (frostmanGridParameters (n,p))
  let estimate (n p : ℕ) := score (frostmanGridParameters (n,p)) (code n p)
  have hcode : ComputableIn {charOracle A} (fun np : ℕ × ℕ => code np.1 np.2) :=
    hbest.comp computable_frostmanGridParameters.computableIn
  have hestimate : ComputableIn {charOracle A} (fun np : ℕ × ℕ => estimate np.1 np.2) :=
    hscore.comp computable_frostmanGridParameters.computableIn hcode
  have hselected (n p : ℕ) :
      frostmanGridAccept cap (n+1) (frostmanGridDenominator (n+1) p) (code n p) = true ∧
      |(estimate n p : ℝ) - frostmanCDFTerminalScore (T n)| ≤ (frostmanGridTolerance p : ℝ) ∧
      frostmanCDFTerminalScore (T n) -
        frostmanGridRealScore (n+1) (frostmanGridDenominator (n+1) p) (code n p) ≤
          (frostmanGridTolerance p : ℝ) :=
    frostmanGridSelected cap hden T hT score best herr hbestSpec n p
  let upper (np : ℕ × ℕ) := estimate np.1 np.2 + frostmanGridTolerance np.2 +
    frostmanGridTailRat np.1
  have hupper : ComputableIn {charOracle A} upper := computable₂_ratAdd.computableIn₂.comp
    (computable₂_ratAdd.computableIn₂.comp hestimate
      (computable_frostmanGridTolerance.comp Computable.snd).computableIn)
    (computable_frostmanGridTailRat.comp Computable.fst).computableIn
  have hupperBounds (n p : ℕ) :
      frostmanCDFTerminalScore (T n) + frostmanEntropyTail n ≤ (upper (n,p) : ℝ) ∧
      (upper (n,p) : ℝ) ≤ frostmanCDFTerminalScore (T n) + frostmanEntropyTail n +
        2 * (frostmanGridTolerance p : ℝ) := by
    have h := abs_le.mp (hselected n p).2.1
    simp only [upper, Rat.cast_add, frostmanGridTailRat_cast]
    constructor
    · linarith only [h.1]
    · linarith only [h.2]
  have htol : Tendsto (fun p : ℕ => (frostmanGridTolerance p : ℝ)) atTop (𝓝 0) := by
    simp_rw [frostmanGridTolerance_cast]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hupperLimit (n : ℕ) : Tendsto (fun p : ℕ => (upper (n,p) : ℝ)) atTop
      (𝓝 (frostmanCDFTerminalScore (T n) + frostmanEntropyTail n)) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall (fun p => ha.trans_le (hupperBounds n p).1)
    · intro b hb
      have hpos : 0 < (b - (frostmanCDFTerminalScore (T n) + frostmanEntropyTail n)) / 2 := by
        linarith
      filter_upwards [(tendsto_order.mp htol).2 _ hpos] with p hp
      linarith only [hp, (hupperBounds n p).2]
  let C (r n : ℕ) : FrostmanCDFLevel (n+1) :=
    frostmanGridCDF (hselected n (frostmanGridAdvicePrecision r)).1
  let m (x : (ℕ × ℕ) × ℕ) : ℚ :=
    frostmanGridMass (x.1.2+1) (frostmanGridDenominator (x.1.2+1) (frostmanGridAdvicePrecision x.1.1))
      (code x.1.2 (frostmanGridAdvicePrecision x.1.1)) (x.1.1+1) x.2
  have hm : ComputableIn {charOracle A} m := computableIn_frostmanGridSelectedMass A best hbest
  refine ⟨upper, hupper, fun n p => (hupperBounds n p).1, hupperLimit, C, m, hm, ?_, ?_, ?_⟩
  · intro r n _
    exact frostmanGridCDF_feasible (hselected n (frostmanGridAdvicePrecision r)).1
  · intro r n _
    have h := (hselected n (frostmanGridAdvicePrecision r)).2.2
    rw [frostmanGridTolerance_advice] at h
    simpa only [C, frostmanGridCDF_score] using h
  · intro r n hr i
    exact (frostmanGridCDF_mass (hselected n (frostmanGridAdvicePrecision r)).1
      (Nat.succ_le_succ hr) i).symm

end Kolmogorov.PointToSet
