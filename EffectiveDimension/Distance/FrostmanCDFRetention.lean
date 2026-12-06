/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanCDFMeasure
import EffectiveDimension.Distance.FrostmanEntropyCoding

/-!
# Retention of a maximizing Frostman cylinder distribution

Fiedler–Stull, arXiv:2309.11701, Lemma 39. A feasible midpoint controls
the total mass underestimated by a rational approximation. A single
partial decoder handles the rational distributions for all advice.
-/

namespace Kolmogorov.PointToSet

open Quadtree Kolmogorov MeasureTheory Filter Finset Set
open scoped BigOperators Computability ENNReal Topology

private noncomputable def frostmanCDFMidpoint {N : ℕ} (C D : FrostmanCDFLevel N) :
    FrostmanCDFLevel N := by
  let F (i : Fin (4^N + 1)) := (frostmanCDFEval C i + frostmanCDFEval D i) / 2
  refine ⟨fun i => ⟨F i, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact div_nonneg (add_nonneg (C.1 i).2.1 (D.1 i).2.1) (by norm_num)
  · have h₁ : frostmanCDFEval C i ≤ 1 := (C.1 i).2.2
    have h₂ : frostmanCDFEval D i ≤ 1 := (D.1 i).2.2
    dsimp [F]
    linarith
  · intro i j hij
    exact div_le_div_of_nonneg_right
      (add_le_add (frostmanCDFEval_mono C hij) (frostmanCDFEval_mono D hij)) (by norm_num)
  · change F 0 = 0
    simp [F]
  · change F (Fin.last (4^N)) = 1
    simp [F]

private theorem frostmanCDFMass_prefix_midpoint {k N : ℕ} (hk : k ≤ N)
    (C D : FrostmanCDFLevel N) (i : Fin (4^k)) :
    frostmanCDFMass (frostmanCDFPrefix hk (frostmanCDFMidpoint C D)) i =
      (frostmanCDFMass (frostmanCDFPrefix hk C) i +
        frostmanCDFMass (frostmanCDFPrefix hk D) i) / 2 := by
  simp only [frostmanCDFMass, frostmanCDFEval_prefix]
  change (_ + _) / 2 - (_ + _) / 2 = _
  ring

private theorem frostmanCDFMidpoint_feasible {cap : ∀ k : ℕ, Fin (4^k) → ℚ}
    {N : ℕ} {C D : FrostmanCDFLevel N} (hC : FrostmanCDFFeasible cap C)
    (hD : FrostmanCDFFeasible cap D) : FrostmanCDFFeasible cap (frostmanCDFMidpoint C D) := by
  intro k hk i
  rw [frostmanCDFMass_prefix_midpoint]
  linarith only [hC k hk i, hD k hk i]

private theorem frostmanCDFEntropyMidpoint {cap : ∀ k : ℕ, Fin (4^k) → ℚ}
    {n r : ℕ} (hr : r ≤ n) (C D : FrostmanCDFLevel (n+1))
    (hC : FrostmanCDFFeasible cap C) (hD : FrostmanCDFFeasible cap D)
    (V ε : ℝ) (hv : ∀ E : FrostmanCDFLevel (n+1),
      FrostmanCDFFeasible cap E → frostmanCDFTerminalScore E ≤ V)
    (hc : V - frostmanCDFTerminalScore C ≤ 2 * ε)
    (hd : V - frostmanCDFTerminalScore D ≤ ε) :
    let p := frostmanCDFMass (frostmanCDFPrefix (Nat.succ_le_succ hr) C)
    let q := frostmanCDFMass (frostmanCDFPrefix (Nat.succ_le_succ hr) D)
    entropyDist (fun i => (p i + q i) / 2) - (entropyDist p + entropyDist q) / 2 ≤
      (3 / 2 : ℝ) * ((r : ℝ) + 1)^4 * ε := by
  let M := frostmanCDFMidpoint C D
  let H (E : FrostmanCDFLevel (n+1)) (j : ℕ) :=
    cylinderMarginalEntropy frostmanCDFArrayMass j (frostmanCDFExtended E)
  let g (j : ℕ) := H M j - (H C j + H D j) / 2
  have hgj (j : ℕ) (hj : j ≤ n) :
      g j = let p := frostmanCDFMass (frostmanCDFPrefix (Nat.succ_le_succ hj) C)
            let q := frostmanCDFMass (frostmanCDFPrefix (Nat.succ_le_succ hj) D)
            entropyDist (fun i => (p i + q i) / 2) - (entropyDist p + entropyDist q) / 2 := by
    simp only [g, H, cylinderMarginalEntropy, frostmanCDFArrayMass,
      frostmanCDFExtended_of_le _ (Nat.succ_le_succ hj), M]
    rw [show frostmanCDFMass (frostmanCDFPrefix (Nat.succ_le_succ hj) (frostmanCDFMidpoint C D)) =
      fun i => (frostmanCDFMass (frostmanCDFPrefix (Nat.succ_le_succ hj) C) i +
        frostmanCDFMass (frostmanCDFPrefix (Nat.succ_le_succ hj) D) i) / 2 from
      funext (frostmanCDFMass_prefix_midpoint _ C D)]
  have hnn (j : ℕ) (hj : j ∈ range (n+1)) : 0 ≤ g j := by
    have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    let p := frostmanCDFMass (frostmanCDFPrefix (Nat.succ_le_succ hj') C)
    let q := frostmanCDFMass (frostmanCDFPrefix (Nat.succ_le_succ hj') D)
    have hp : ∀ i, 0 ≤ p i := frostmanCDFMass_nonneg _
    have hq : ∀ i, 0 ≤ q i := frostmanCDFMass_nonneg _
    have hsum := sum_underestimated_le_entropyMidpointGain p q hp hq
    have hsum0 : 0 ≤ ∑ i ∈ univ.filter (fun i => 2 * q i < p i), p i :=
      sum_nonneg fun i _ => hp i
    rw [hgj j hj']
    by_contra! hneg
    exact (not_lt_of_ge hsum0) (hsum.trans_lt (mul_neg_of_pos_of_neg (by positivity) hneg))
  have hsum : (∑ j ∈ range (n+1), ((((j : ℝ)+1)^4)⁻¹ * g j)) =
      frostmanCDFTerminalScore M -
        (frostmanCDFTerminalScore C + frostmanCDFTerminalScore D) / 2 := by
    change _ = (∑ j ∈ range (n+1), H M j / ((j : ℝ)+1)^4) -
      ((∑ j ∈ range (n+1), H C j / ((j : ℝ)+1)^4) +
       (∑ j ∈ range (n+1), H D j / ((j : ℝ)+1)^4)) / 2
    have hterm (j : ℕ) : (((j : ℝ) + 1) ^ 4)⁻¹ * g j =
        H M j / ((j : ℝ) + 1) ^ 4 - (H C j / ((j : ℝ) + 1) ^ 4 + H D j / ((j : ℝ) + 1) ^ 4) / 2 := by
      dsimp only [g]
      ring
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_add_distrib, Finset.sum_div]
  have hg := frostmanEntropyMidpointGain_le (range (n+1)) g hnn V
    (frostmanCDFTerminalScore C) (frostmanCDFTerminalScore D) (frostmanCDFTerminalScore M)
    ε hc hd (hv M (frostmanCDFMidpoint_feasible hC hD)) hsum r
    (mem_range.mpr (Nat.lt_succ_of_le hr))
  rw [hgj r hr] at hg
  exact hg

private theorem frostmanCDFTerminalTail_bound {cap : ∀ k : ℕ, Fin (4^k) → ℚ}
    {P : FrostmanCDFArray} {n : ℕ} (hP : P ∈ frostmanCDFStage cap (n+1)) :
    frostmanCDFScore P ≤ frostmanCDFTerminalScore (P (n+1)) + frostmanEntropyTail n := by
  have h (k : ℕ) (A : FrostmanCDFArray) :
      0 ≤ cylinderMarginalEntropy frostmanCDFArrayMass k A ∧
        cylinderMarginalEntropy frostmanCDFArrayMass k A ≤ 2 * ((k : ℝ) + 1) := by
    let p := frostmanCDFArrayMass k A
    have hp : ∀ i, 0 ≤ p i := frostmanCDFMass_nonneg _
    have htot : ∑ i, p i = 1 := frostmanCDFMass_sum _
    constructor
    · change 0 ≤ ∑ i, negMulLog2 (p i)
      refine sum_nonneg fun i hi => negMulLog2_nonneg (hp i) ?_
      rw [← htot]
      exact single_le_sum (fun j _ => hp j) hi
    · refine (entropyDist_le_logb_card hp htot).trans_eq ?_
      rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      push_cast
      ring
  rw [← frostmanCDFStage_score_eq hP]
  exact (frostmanEntropyScore_bounds (cylinderMarginalEntropy frostmanCDFArrayMass) h n P).2

private theorem exists_frostmanAddressRank (r i : ℕ) (hi : i < 4^r) :
    ∃ a : Address, frostmanAddressRank a r = i := by
  induction r generalizing i with
  | zero =>
    have he : i = 0 := by
      simp only [pow_zero] at hi
      omega
    exact ⟨fun _ => 0, he.symm⟩
  | succ r ih =>
    have hdiv : i / 4 < 4^r :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [pow_succ] using hi)
    obtain ⟨a, ha⟩ := ih (i / 4) hdiv
    let b : Address := fun j => if j = r then ⟨i % 4, Nat.mod_lt _ (by decide)⟩ else a j
    have hb : frostmanAddressRank b r = frostmanAddressRank a r :=
      frostmanAddressRank_congr fun j hj => ite_eq_right hj.ne
    refine ⟨b, ?_⟩
    rw [frostmanAddressRank_succ, hb, ha]
    have hd : (b r).val = i % 4 := by simp [b]
    rw [hd]
    omega

private theorem frostmanCDFMeasure_codeCell {P : FrostmanCDFArray} (hP : FrostmanCDFConsistent P)
    (r : ℕ) (i : Fin (4^r)) :
    frostmanCDFMeasure P {a | natBits (frostmanAddressRank a r) = natBits i.val} =
      ENNReal.ofReal (frostmanCDFMass (P r) i) := by
  obtain ⟨a, ha⟩ := exists_frostmanAddressRank r i.val i.isLt
  let w : Word := ⟨r, fun j => a j.val⟩
  have hmem : a ∈ wordCell w := fun _ => rfl
  have hw : frostmanAddressRank (extend w) r = i.val :=
    (mem_wordCell_iff_frostmanAddressRank.mp hmem).symm.trans ha
  have hset : {y | natBits (frostmanAddressRank y r) = natBits i.val} = wordCell w := by
    ext y
    change natBits (frostmanAddressRank y r) = natBits i.val ↔ y ∈ wordCell w
    rw [mem_wordCell_iff_frostmanAddressRank, show w.1 = r from rfl, hw]
    exact ⟨fun h => natBits_injective h, congrArg natBits⟩
  rw [hset, frostmanCDFMeasure_wordCell hP]
  have hi' : (⟨frostmanAddressRank (extend w) r, frostmanAddressRank_lt _ _⟩ : Fin (4^r)) = i :=
    Fin.ext hw
  exact congrArg (fun j => ENNReal.ofReal (frostmanCDFMass (P r) j)) hi'

private def frostmanCDFCodeMass (m : (ℕ × ℕ) × ℕ → ℚ) (p : (ℕ × ℕ) × BitString) : ℚ :=
  let i := decodeBits p.2
  if p.1.1 ≤ p.1.2 ∧ i < 4^(p.1.1+1) ∧ natBits i = p.2 then m (p.1, i) else 0

private theorem computableIn_frostmanCDFCodeMass (A : Set ℕ) (m : (ℕ × ℕ) × ℕ → ℚ)
    (hm : ComputableIn {charOracle A} m) :
    ComputableIn {charOracle A} (frostmanCDFCodeMass m) := by
  let X := (ℕ × ℕ) × BitString
  have hi := decodeBits_computable.comp (Computable.snd : Computable (Prod.snd : X → BitString))
  have hr : Computable (fun x : X => x.1.1) := Computable.fst.comp Computable.fst
  have hn : Computable (fun x : X => x.1.2) := Computable.snd.comp Computable.fst
  have heq : Computable₂ (fun u v : BitString => decide (u = v)) := Primrec.eq.decide.to_comp
  have hcan := heq.comp (natBits_computable.comp hi) Computable.snd
  have hpow := nat_pow_primrec₂.to_comp.comp (Computable.const 4) (Computable.succ.comp hr)
  have hvalid := Primrec.nat_lt.decide.to_comp.comp hi hpow
  have hle := Primrec.nat_le.decide.to_comp.comp hr hn
  have hand : Computable₂ (fun x y : Bool => x && y) := Primrec.and.to_comp
  have htest := hand.comp hle (hand.comp hvalid hcan)
  have hv := hm.comp (Computable.fst.pair hi).computableIn
  have hcond : Computable (fun p : Bool × ℚ => cond p.1 p.2 0) :=
    Computable.cond Computable.fst Computable.snd (Computable.const 0)
  exact (hcond.computableIn.comp (htest.computableIn.pair hv)).of_eq fun x => by
    change cond (decide (x.1.1 ≤ x.1.2) &&
      (decide (decodeBits x.2 < 4^(x.1.1+1)) && decide (natBits (decodeBits x.2) = x.2)))
      (m (x.1, decodeBits x.2)) 0 = frostmanCDFCodeMass m x
    rw [← Bool.decide_and, ← Bool.decide_and]
    simp only [Bool.cond_decide, frostmanCDFCodeMass]

private theorem frostmanCDFCodeMass_rank (m : (ℕ × ℕ) × ℕ → ℚ) {r n : ℕ}
    (hr : r ≤ n) (i : Fin (4^(r+1))) :
    frostmanCDFCodeMass m ((r,n), natBits i.val) = m ((r,n),i.val) := by
  unfold frostmanCDFCodeMass
  dsimp only
  have hd : decodeBits (natBits i.val) = i.val := decodeBits_natBits i.val
  rw [hd]
  exact ite_eq_left ⟨hr, i.isLt, rfl⟩

private theorem frostmanCDFCodeMass_nonneg (m : (ℕ × ℕ) × ℕ → ℚ)
    (C : ∀ _r n : ℕ, FrostmanCDFLevel (n+1))
    (hm : ∀ r n (h : r ≤ n) (i : Fin (4^(r+1))),
      (m ((r,n),i.val) : ℝ) = frostmanCDFMass (frostmanCDFPrefix (Nat.succ_le_succ h) (C r n)) i) :
    ∀ r n w, 0 ≤ frostmanCDFCodeMass m ((r,n),w) := by
  intro r n w
  unfold frostmanCDFCodeMass
  dsimp only
  split
  · rename_i h
    have hnonneg := frostmanCDFMass_nonneg (frostmanCDFPrefix (Nat.succ_le_succ h.1) (C r n))
      ⟨decodeBits w, h.2.1⟩
    rw [← hm r n h.1 ⟨decodeBits w, h.2.1⟩] at hnonneg
    exact_mod_cast hnonneg
  · exact le_rfl

private theorem frostmanCDFCodeMass_sum_le (m : (ℕ × ℕ) × ℕ → ℚ)
    (C : ∀ _r n : ℕ, FrostmanCDFLevel (n+1))
    (hm : ∀ r n (h : r ≤ n) (i : Fin (4^(r+1))),
      (m ((r,n),i.val) : ℝ) = frostmanCDFMass (frostmanCDFPrefix (Nat.succ_le_succ h) (C r n)) i) :
    ∀ r n, (∑' w : BitString, ENNReal.ofReal (frostmanCDFCodeMass m ((r,n),w) : ℝ)) ≤ 1 := by
  intro r n
  classical
  by_cases hr : r ≤ n
  · let e : Fin (4^(r+1)) ↪ BitString :=
      ⟨fun i => natBits i.val, fun i j h => Fin.ext (natBits_injective h)⟩
    let S := Finset.univ.map e
    have hzero (w : BitString) (hw : w ∉ S) : frostmanCDFCodeMass m ((r,n),w) = 0 := by
      unfold frostmanCDFCodeMass
      dsimp only
      split
      · rename_i h
        exact (hw (Finset.mem_map.mpr ⟨⟨decodeBits w, h.2.1⟩, Finset.mem_univ _, h.2.2⟩)).elim
      · rfl
    rw [tsum_eq_sum (s := S) (fun w hw => by rw [hzero w hw]; simp), Finset.sum_map]
    change (∑ i : Fin (4^(r+1)), ENNReal.ofReal
      (frostmanCDFCodeMass m ((r,n),natBits i.val) : ℝ)) ≤ 1
    simp_rw [frostmanCDFCodeMass_rank m hr, hm r n hr]
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun i _ => frostmanCDFMass_nonneg (frostmanCDFPrefix (Nat.succ_le_succ hr) (C r n)) i),
      frostmanCDFMass_sum, ENNReal.ofReal_one]
  · simp [frostmanCDFCodeMass, hr]

/-- If the finite near-maximizers and their rational upper certificates are
computed in the prescribed oracle, the selected limiting cylinder law has
logarithmic retention against every fixed comparison oracle. -/
theorem frostmanCDFMeasure_wordRetention_ae
    (A J : Set ℕ) (cap : ∀ k : ℕ, Fin (4^k) → ℚ)
    (P : FrostmanCDFArray) (hP : ∀ N, P ∈ frostmanCDFStage cap N)
    (hscore : frostmanCDFScore P ∈ Set.Icc 0 3)
    (V : ℕ → ℝ) (hV : ∀ n C, FrostmanCDFFeasible cap C →
      @frostmanCDFTerminalScore n C ≤ V n)
    (hlim : Tendsto (fun n => V n + frostmanEntropyTail n) atTop (𝓝 (frostmanCDFScore P)))
    (upper : ℕ × ℕ → ℚ) (hupper : ComputableIn {charOracle A} upper)
    (hcert : ∀ n k, V n + frostmanEntropyTail n ≤ (upper (n,k) : ℝ))
    (happrox : ∀ n, Tendsto (fun k : ℕ => (upper (n,k) : ℝ)) atTop
      (𝓝 (V n + frostmanEntropyTail n)))
    (C : ∀ _r n : ℕ, FrostmanCDFLevel (n+1))
    (hfeasible : ∀ r n, r ≤ n → FrostmanCDFFeasible cap (C r n))
    (hnear : ∀ r n, r ≤ n →
      V n - frostmanCDFTerminalScore (C r n) ≤ (frostmanAdviceError r : ℝ))
    (m : (ℕ × ℕ) × ℕ → ℚ) (hm : ComputableIn {charOracle A} m)
    (hmass : ∀ r n (h : r ≤ n) (i : Fin (4^(r+1))),
      (m ((r,n),i.val) : ℝ) = frostmanCDFMass (frostmanCDFPrefix (Nat.succ_le_succ h) (C r n)) i) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᵐ a ∂frostmanCDFMeasure P, ∃ R : ℕ, ∀ r, R ≤ r →
      (oracleComplexity A (natBits (frostmanAddressRank a r)) : ℝ) ≤
        (oracleComplexity J (natBits (frostmanAddressRank a r)) : ℝ) +
          c * Real.logb 2 ((r : ℝ) + 2) + c := by
  let U (n : ℕ) := V n + frostmanEntropyTail n
  choose j n hn hj hclose using fun r =>
    frostmanAdviceDepth_exists upper U (frostmanCDFScore P) hscore.1 hscore.2 hlim happrox r
  have hst (r : ℕ) := frostmanAdviceDepth_spec upper U hcert (hn r)
  have hdepth (r : ℕ) : r ≤ n r := (hst r).1
  have hdeficit (r : ℕ) : V (n r) - frostmanCDFTerminalScore (P (n r+1)) ≤
      2 * (frostmanAdviceError r : ℝ) := by
    have hL := frostmanCDFTerminalTail_bound (hP (n r+1))
    have hU : U (n r) < frostmanCDFScore P + 2 * (frostmanAdviceError r : ℝ) :=
      (hst r).2.trans (hclose r)
    dsimp only [U] at hU
    linarith only [hL, hU]
  let q := frostmanCDFCodeMass m
  let code (r : ℕ) (a : Address) := natBits (frostmanAddressRank a (r+1))
  let p (r : ℕ) := frostmanCDFMass (P (r+1))
  let word (r : ℕ) (i : Fin (4^(r+1))) := natBits i.val
  have hword (r : ℕ) (a : Address) : ∃ i, word r i = code r a :=
    ⟨⟨frostmanAddressRank a (r+1), frostmanAddressRank_lt _ _⟩, rfl⟩
  have hμcell (r : ℕ) (i : Fin (4^(r+1))) :
      frostmanCDFMeasure P {a | code r a = word r i} = ENNReal.ofReal (p r i) :=
    frostmanCDFMeasure_codeCell (frostmanCDFConsistent_of_mem_stages hP) (r+1) i
  have hqnonneg (r : ℕ) (w : BitString) : 0 ≤ q ((r,n r),w) :=
    frostmanCDFCodeMass_nonneg m C hmass r (n r) w
  have hgain (r : ℕ) :
      entropyDist (fun i => (p r i + (q ((r,n r),word r i) : ℝ)) / 2) -
        (entropyDist (p r) + entropyDist (fun i => (q ((r,n r),word r i) : ℝ))) / 2 ≤
          (3 / 2 : ℝ) * ((r : ℝ) + 1)^4 * (frostmanAdviceError r : ℝ) := by
    have hpref := frostmanCDFStage_prefix (hP (n r+1)) (Nat.succ_le_succ (hdepth r))
    have hqeq (i : Fin (4^(r+1))) : (q ((r,n r),word r i) : ℝ) =
        frostmanCDFMass (frostmanCDFPrefix (Nat.succ_le_succ (hdepth r)) (C r (n r))) i := by
      rw [show q ((r,n r),word r i) = m ((r,n r),i.val) from
        frostmanCDFCodeMass_rank m (hdepth r) i, hmass r (n r) (hdepth r) i]
    simp only [p, hpref, hqeq]
    exact frostmanCDFEntropyMidpoint (hdepth r) (P (n r+1)) (C r (n r))
      (frostmanCDFStage_terminal_feasible (hP (n r+1)))
      (hfeasible r (n r) (hdepth r)) (V (n r)) (frostmanAdviceError r : ℝ)
      (hV (n r)) (hdeficit r) (hnear r (n r) (hdepth r))
  have hbad := frostmanAdvice_underestimated_mass (frostmanCDFMeasure P) code
    (fun r w => q ((r,n r),w)) (fun r => 4^(r+1)) word hword p
    (fun r => frostmanCDFMass_nonneg (P (r+1))) hμcell hqnonneg hgain
  obtain ⟨c, hc, hret⟩ := frostmanAdviceRetention_ae (frostmanCDFMeasure P)
    (by rw [measure_univ]) A J code upper hupper q (computableIn_frostmanCDFCodeMass A m hm)
    (frostmanCDFCodeMass_sum_le m C hmass) j n hn hj hbad
  refine ⟨c, hc, ?_⟩
  filter_upwards [hret] with a ha
  obtain ⟨R, hR⟩ := ha
  refine ⟨R+1, fun r hr => ?_⟩
  have hr' : R ≤ r-1 := by omega
  have he : r-1+1 = r := by omega
  have h := hR (r-1) hr'
  dsimp only [code] at h
  rw [he] at h
  have hlog : Real.logb 2 (((r - 1 : ℕ) : ℝ)+2) ≤ Real.logb 2 ((r : ℝ)+2) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    have h' : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
    linarith only [h']
  linarith only [h, mul_le_mul_of_nonneg_left hlog hc]

end Kolmogorov.PointToSet
