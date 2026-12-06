/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.OmittedGridRecoding
import EffectiveDimension.Projections.DirectionWordRecovery
import EffectiveDimension.Projections.EndpointGridRefinement
import EffectiveDimension.Euclidean.ConditionalOutputMap

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped BigOperators

/-- A finite family of conditional decoders using two numerical parameters
has one logarithmic overhead, uniformly across the decoder choices. -/
theorem oracle_two_parameter_condition_map_le {ι : Type*} [Fintype ι] (A : Set ℕ)
    (f : ι → ℕ → ℕ → BitString → BitString → BitString)
    (hf : ∀ a, Computable (fun p : ((ℕ × ℕ) × BitString) × BitString =>
      f a p.1.1.1 p.1.1.2 p.1.2 p.2)) :
    ∃ C : ℝ, ∀ (a : ι) (r u : ℕ) (s y : BitString), u ≤ r →
      (oraclePrefixComplexityNat A (f a r u s y) y : ℝ) ≤
        (oraclePrefixComplexityNat A s y : ℝ) + 4*Real.logb 2 ((r : ℝ)+2) + C := by
  let pack := fun r (s _y : BitString) => pairCode s (natBits r)
  have hpack : Computable (fun p : (ℕ × BitString) × BitString => pack p.1.1 p.1.2 p.2) := by
    let α := (ℕ × BitString) × BitString
    have hr : Computable (fun p : α => p.1.1) := Computable.fst.comp Computable.fst
    have hs : Computable (fun p : α => p.1.2) := Computable.snd.comp Computable.fst
    have hn : Computable (fun p : α => natBits p.1.1) := natBits_computable.comp hr
    have hh : Computable (fun p : α => (p.1.2, natBits p.1.1)) := hs.pair hn
    exact (pairCode_computable.comp hh).of_eq (fun _ => rfl)
  obtain ⟨c₁,hc₁,h₁⟩ := oracle_output_parameter_condition_map_le A pack hpack
  let g := fun a u s y => f a (decodeBits (decodeSecond s)) u (decodeFirst s) y
  have hg (a : ι) : Computable (fun p : (ℕ × BitString) × BitString =>
      g a p.1.1 p.1.2 p.2) := by
    let α := (ℕ × BitString) × BitString
    have hu : Computable (fun p : α => p.1.1) := Computable.fst.comp Computable.fst
    have hs : Computable (fun p : α => p.1.2) := Computable.snd.comp Computable.fst
    have hy : Computable (fun p : α => p.2) := Computable.snd
    have hr := decodeBits_computable.comp (decodeSecond_computable.comp hs)
    exact ((hf a).comp ((hr.pair hu).pair (decodeFirst_computable.comp hs) |>.pair hy)).of_eq
      (fun _ => rfl)
  classical
  let cost (a : ι) := Classical.choose (oracle_output_parameter_condition_map_le A (g a) (hg a))
  have hcost (a : ι) := Classical.choose_spec (oracle_output_parameter_condition_map_le A (g a) (hg a))
  refine ⟨c₁+∑ a, cost a,?_⟩
  intro a r u s y hur
  have hsum : cost a ≤ ∑ b, cost b :=
    Finset.single_le_sum (fun b _ => (hcost b).1) (Finset.mem_univ a)
  have H₁ := h₁ r s y
  have H₂ := (hcost a).2 u (pack r s y) y
  dsimp only [g, pack] at H₂
  rw [decodeSecond_pairCode, decodeFirst_pairCode] at H₂
  simp only [natBits, decodeBits_natBits] at H₂
  change (oraclePrefixComplexityNat A (f a r u s y) y : ℝ) ≤
    oraclePrefixComplexityNat A (pack r s y) y+2*Real.logb 2 ((u : ℝ)+2)+cost a at H₂
  have hlog : Real.logb 2 ((u : ℝ)+2) ≤ Real.logb 2 ((r : ℝ)+2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast Nat.add_le_add_right hur 2)
  linarith only [H₁,H₂,hsum,hlog]

/-- Finite choices for the pair, branch, two endpoint refinements, and
signed offsets on the omitted pair. -/
abbrev OmittedGridChoices (n D : ℕ) :=
  Fin n × Fin n × Bool × (Fin n → Fin (2^(3+dyadicGridShift n))) ×
    (Fin n → Fin (2^(3+dyadicGridShift n))) × (Fin 2 → Fin (2*D+1))

/-- Decode from the program's coarse competitor word and the condition
(retained word, (coarse source word, cap advice)). Refinements and signed
offsets are finite map choices; both precisions are explicit parameters. -/
noncomputable def omittedGridTransferMap {n D : ℕ} (a : OmittedGridChoices n D)
    (r u : ℕ) (w cond : BitString) : BitString :=
  let (i,j,branch,bw,bz,bo) := a
  let s := directionDecoderInput (endpointGridRefine (n := n) (k := 3+dyadicGridShift n) bw w r)
    (endpointGridRefine (n := n) (k := 3+dyadicGridShift n) bz (decodeFirst (decodeSecond cond)) r) (decodeFirst cond) r u
  omittedGridRecode D bo (directionWordDecoder i j branch s) u

/-- The finite decoder computes the omitted grid word from the encoded inputs. -/
theorem omittedGridTransferMap_computable {n D : ℕ} (a : OmittedGridChoices n D) :
    Computable (fun p : ((ℕ × ℕ) × BitString) × BitString =>
      omittedGridTransferMap a p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  rcases a with ⟨i,j,branch,bw,bz,bo⟩
  let α := ((ℕ × ℕ) × BitString) × BitString
  have hl : Computable (fun p : α => p.1) := Computable.fst
  have hparams : Computable (fun p : α => p.1.1) := Computable.fst.comp hl
  have hr : Computable (fun p : α => p.1.1.1) := Computable.fst.comp hparams
  have hu : Computable (fun p : α => p.1.1.2) := Computable.snd.comp hparams
  have hw : Computable (fun p : α => p.1.2) := Computable.snd.comp hl
  have hc : Computable (fun p : α => p.2) := Computable.snd
  have hz : Computable (fun p : α => decodeFirst (decodeSecond p.2)) :=
    decodeFirst_computable.comp (decodeSecond_computable.comp hc)
  have he : Computable (fun p : α => decodeFirst p.2) := decodeFirst_computable.comp hc
  have hrefine (b : Fin n → Fin (2^(3+dyadicGridShift n))) {f : α → BitString}
      (hf : Computable f) : Computable (fun p : α =>
        endpointGridRefine (n := n) (k := 3+dyadicGridShift n) b (f p) p.1.1.1) := by
    have H : Computable (fun p : BitString × ℕ =>
      endpointGridRefine (n := n) (k := 3+dyadicGridShift n) b p.1 p.2) :=
      endpointGridRefine_computable (n := n) (k := 3+dyadicGridShift n) b
    have args : Computable (fun p : α => (f p,p.1.1.1)) := hf.pair hr
    exact (H.comp args).of_eq (fun _ => rfl)
  have hwr := hrefine bw hw
  have hzr := hrefine bz hz
  have hpair {f g : α → BitString} (hf : Computable f) (hg : Computable g) :
      Computable (fun p => pairCode (f p) (g p)) :=
    pairCode_computable.comp (hf.pair hg)
  have hprec : Computable (fun p : α => pairCode (natBits p.1.1.1) (natBits p.1.1.2)) :=
    hpair (natBits_computable.comp hr) (natBits_computable.comp hu)
  let inp (p : α) := directionDecoderInput (endpointGridRefine (n := n) (k := 3+dyadicGridShift n) bw p.1.2 p.1.1.1)
    (endpointGridRefine (n := n) (k := 3+dyadicGridShift n) bz (decodeFirst (decodeSecond p.2)) p.1.1.1)
    (decodeFirst p.2) p.1.1.1 p.1.1.2
  have hinput : Computable inp := (hpair hwr (hpair hzr (hpair he hprec))).of_eq (fun _ => rfl)
  have hdec : Computable (fun p : α => directionWordDecoder i j branch (inp p)) :=
    (directionWordDecoder_computable i j branch).comp hinput
  exact ((omittedGridRecode_computable D bo).comp (hdec.pair hu)).of_eq (fun _ => rfl)

private theorem rational_endpoint_grid_error {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (r : ℕ) :
    ‖rationalEuclideanVector (realDyadicGrid z (r+(3+dyadicGridShift n)))-z‖ ≤
      (2 : ℝ)^(-((r+3 : ℕ) : ℤ)) := by
  have H := Metric.mem_ball.mp (realDyadicGrid_mem_ball z (r+3))
  rw [dist_eq_norm] at H
  have Hr : dyadicRadius (r+3) = (2 : ℝ)^(-((r+3 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, dyadicRadius, inv_pow]
  rw [Hr] at H
  simpa only [Nat.add_assoc, rationalEuclideanPoint, rationalEuclideanVector] using H.le

/-- Finite transfer from the competitor's coarse word under the actual cap
and source word to the omitted direction pair under retained word, source
word and the same cap. This statement holds at all fine annular scales
admitted by the chosen-direction geometric cutoff. -/
theorem oracle_annular_omitted_grid_le {n : ℕ} (hn : 0 < n) (A : Set ℕ)
    (e : EuclideanSpace ℝ (Fin n)) (hne : ∀ k, e k ≠ 0)
    (heu : ∑ k, (e k)^2 = 1) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧
      ∀ (w z : EuclideanSpace ℝ (Fin n)) (t r : ℕ),
        t ≤ r → inner ℝ (w-z) e = 0 → (2 : ℝ)^(-(t : ℤ)) ≤ ‖w-z‖ →
        (2 : ℝ)^(-((r-t : ℕ) : ℤ)) ≤ ε₀ →
        ∃ i j : Fin n, i ≠ j ∧
        ∀ (e' : Fin n → ℚ) (cap : BitString),
          (∀ k, k ≠ i → k ≠ j → |e k-(e' k : ℝ)| ≤ (2 : ℝ)^(-((r-t : ℕ) : ℤ))) →
          let wCode := rationalEuclideanVectorCode n (realDyadicGrid w r)
          let zCap := pairCode (rationalEuclideanVectorCode n (realDyadicGrid z r)) cap
          let retained := rationalEuclideanVectorCode n e'
          let pair : EuclideanSpace ℝ (Fin 2) :=
            WithLp.toLp 2 (fun k => if k = 0 then e i else e j)
          let omitted := rationalEuclideanVectorCode 2 (realDyadicGrid pair (r-t))
          (oraclePrefixComplexityNat A omitted (pairCode retained zCap) : ℝ) ≤
            (oraclePrefixComplexityNat A wCode zCap : ℝ)+4*Real.logb 2 ((r : ℝ)+2)+C := by
  obtain ⟨ε₀,G,hε₀,_,hgeo⟩ := annular_direction_word_recovery hn e hne heu
  obtain ⟨D,hD⟩ := exists_nat_ge (G+1)
  obtain ⟨c,hc⟩ := oracle_two_parameter_condition_map_le A
    (fun a : OmittedGridChoices n D => omittedGridTransferMap a) omittedGridTransferMap_computable
  obtain ⟨c₀,hc₀⟩ := oracle_condition_map_le A decodeSecond decodeSecond_computable
  refine ⟨ε₀,c+(c₀ : ℝ),hε₀,?_⟩
  intro w z t r htr horth hsep hscale
  obtain ⟨i,j,hij,hrecovery⟩ := hgeo w z t r htr horth hsep hscale
  refine ⟨i,j,hij,?_⟩
  intro e' cap he'
  let k := 3+dyadicGridShift n
  let w' := realDyadicGrid w (r+k)
  let z' := realDyadicGrid z (r+k)
  let wCode := rationalEuclideanVectorCode n (realDyadicGrid w r)
  let zCode := rationalEuclideanVectorCode n (realDyadicGrid z r)
  let eCode := rationalEuclideanVectorCode n e'
  let zCap := pairCode zCode cap
  let cond := pairCode eCode zCap
  obtain ⟨branch,hx,hy⟩ := hrecovery w' z' e'
    (rational_endpoint_grid_error w r) (rational_endpoint_grid_error z r) he'
  let pair : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun k => if k = 0 then e i else e j)
  let out := directionWordDecoder i j branch
    (directionDecoderInput (rationalEuclideanVectorCode n w')
      (rationalEuclideanVectorCode n z') eCode r (r-t))
  have herr (k : Fin 2) :
      |pair k-(rationalEuclideanVectorDecode 2 out k : ℝ)| ≤
        G*(2 : ℝ)^(-((r-t : ℕ) : ℤ)) := by
    fin_cases k
    · exact hx
    · exact hy
  obtain ⟨bo,hbo⟩ := omittedGridRecode_exists D hD pair out (r-t) herr
  obtain ⟨bw,hw⟩ := endpointGridRefine_exists w r k
  obtain ⟨bz,hz⟩ := endpointGridRefine_exists z r k
  let a : OmittedGridChoices n D := (i,j,branch,bw,bz,bo)
  have eval : omittedGridTransferMap a r (r-t) wCode cond =
      rationalEuclideanVectorCode 2 (realDyadicGrid pair (r-t)) := by
    dsimp only [a, omittedGridTransferMap, cond, zCap]
    rw [decodeFirst_pairCode, decodeSecond_pairCode, decodeFirst_pairCode, hw, hz]
    exact hbo
  have H := hc a r (r-t) wCode cond (Nat.sub_le ..)
  rw [eval] at H
  have H₀ := hc₀ wCode cond
  change oraclePrefixComplexityNat A wCode (pairCode eCode zCap) ≤
    oraclePrefixComplexityNat A wCode (decodeSecond (pairCode eCode zCap))+c₀ at H₀
  rw [decodeSecond_pairCode] at H₀
  have HR : (oraclePrefixComplexityNat A wCode cond : ℝ) ≤
      oraclePrefixComplexityNat A wCode zCap+(c₀ : ℝ) := by exact_mod_cast H₀
  change (oraclePrefixComplexityNat A
    (rationalEuclideanVectorCode 2 (realDyadicGrid pair (r-t))) cond : ℝ) ≤ _
  linarith only [H,HR]

/-- `oracle_annular_omitted_grid_le` for an arbitrary unit direction, with
constants depending only on `n` and the oracle. -/
theorem oracle_annular_omitted_grid_le_general {n : ℕ} (hn : 0 < n) (A : Set ℕ) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧
      ∀ (e : EuclideanSpace ℝ (Fin n)), (∑ k, (e k)^2) = 1 → ∀ (w z : EuclideanSpace ℝ (Fin n)) (t r : ℕ),
        t ≤ r → inner ℝ (w-z) e = 0 → (2 : ℝ)^(-(t : ℤ)) ≤ ‖w-z‖ →
        (2 : ℝ)^(-((r-t : ℕ) : ℤ)) ≤ ε₀ →
        ∃ i j : Fin n, i ≠ j ∧
        ∀ (e' : Fin n → ℚ) (cap : BitString),
          (∀ k, k ≠ i → k ≠ j → |e k-(e' k : ℝ)| ≤ (2 : ℝ)^(-((r-t : ℕ) : ℤ))) →
          let wCode := rationalEuclideanVectorCode n (realDyadicGrid w r)
          let zCap := pairCode (rationalEuclideanVectorCode n (realDyadicGrid z r)) cap
          let retained := rationalEuclideanVectorCode n e'
          let pair : EuclideanSpace ℝ (Fin 2) :=
            WithLp.toLp 2 (fun k => if k = 0 then e i else e j)
          let omitted := rationalEuclideanVectorCode 2 (realDyadicGrid pair (r-t))
          (oraclePrefixComplexityNat A omitted (pairCode retained zCap) : ℝ) ≤
            (oraclePrefixComplexityNat A wCode zCap : ℝ)+4*Real.logb 2 ((r : ℝ)+2)+C := by
  obtain ⟨ε₀,G,hε₀,_,hgeo⟩ := annular_direction_word_recovery_general hn
  obtain ⟨D,hD⟩ := exists_nat_ge (G+1)
  obtain ⟨c,hc⟩ := oracle_two_parameter_condition_map_le A
    (fun a : OmittedGridChoices n D => omittedGridTransferMap a) omittedGridTransferMap_computable
  obtain ⟨c₀,hc₀⟩ := oracle_condition_map_le A decodeSecond decodeSecond_computable
  refine ⟨ε₀,c+(c₀ : ℝ),hε₀,?_⟩
  intro e heu w z t r htr horth hsep hscale
  obtain ⟨i,j,hij,hrecovery⟩ := hgeo e heu w z t r htr horth hsep hscale
  refine ⟨i,j,hij,?_⟩
  intro e' cap he'
  let k := 3+dyadicGridShift n
  let w' := realDyadicGrid w (r+k)
  let z' := realDyadicGrid z (r+k)
  let wCode := rationalEuclideanVectorCode n (realDyadicGrid w r)
  let zCode := rationalEuclideanVectorCode n (realDyadicGrid z r)
  let eCode := rationalEuclideanVectorCode n e'
  let zCap := pairCode zCode cap
  let cond := pairCode eCode zCap
  obtain ⟨branch,hx,hy⟩ := hrecovery w' z' e'
    (rational_endpoint_grid_error w r) (rational_endpoint_grid_error z r) he'
  let pair : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun k => if k = 0 then e i else e j)
  let out := directionWordDecoder i j branch
    (directionDecoderInput (rationalEuclideanVectorCode n w')
      (rationalEuclideanVectorCode n z') eCode r (r-t))
  have herr (k : Fin 2) :
      |pair k-(rationalEuclideanVectorDecode 2 out k : ℝ)| ≤
        G*(2 : ℝ)^(-((r-t : ℕ) : ℤ)) := by
    fin_cases k
    · exact hx
    · exact hy
  obtain ⟨bo,hbo⟩ := omittedGridRecode_exists D hD pair out (r-t) herr
  obtain ⟨bw,hw⟩ := endpointGridRefine_exists w r k
  obtain ⟨bz,hz⟩ := endpointGridRefine_exists z r k
  let a : OmittedGridChoices n D := (i,j,branch,bw,bz,bo)
  have eval : omittedGridTransferMap a r (r-t) wCode cond =
      rationalEuclideanVectorCode 2 (realDyadicGrid pair (r-t)) := by
    dsimp only [a, omittedGridTransferMap, cond, zCap]
    rw [decodeFirst_pairCode, decodeSecond_pairCode, decodeFirst_pairCode, hw, hz]
    exact hbo
  have H := hc a r (r-t) wCode cond (Nat.sub_le ..)
  rw [eval] at H
  have H₀ := hc₀ wCode cond
  change oraclePrefixComplexityNat A wCode (pairCode eCode zCap) ≤
    oraclePrefixComplexityNat A wCode (decodeSecond (pairCode eCode zCap))+c₀ at H₀
  rw [decodeSecond_pairCode] at H₀
  have HR : (oraclePrefixComplexityNat A wCode cond : ℝ) ≤
      oraclePrefixComplexityNat A wCode zCap+(c₀ : ℝ) := by exact_mod_cast H₀
  change (oraclePrefixComplexityNat A
    (rationalEuclideanVectorCode 2 (realDyadicGrid pair (r-t))) cond : ℝ) ≤ _
  linarith only [H,HR]


end Kolmogorov.PointToSet
