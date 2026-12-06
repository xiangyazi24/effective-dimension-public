/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Products.ComplementaryDescriptionCost
import EffectiveDimension.Products.ComplementaryCanonicality
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonicality for legal complementary histories

N. Lutz, Section 6, Lemmas 11 and 12. A long legal block
contains a zero in each coordinate: a random block with an
all-one coordinate would have an omission description shorter
than its conditional incompressibility threshold. The growing
geometric gaps therefore imply canonical expansions for every
legal coherent family, independently of the Kraft selection.
-/

namespace Kolmogorov.PointToSet

open Filter
open Kolmogorov
open scoped Topology ENNReal Computability

noncomputable section

private def legalCoordinateMajorAllOnes
    (n : ℕ) (c : Fin n) (r : ℕ) (w : BitString) : Prop :=
  ((deinterleave n r w).drop (c.val * r)).take r =
    List.replicate r true

private def legalOmitCoordinateBlock
    (n : ℕ) (c : Fin n) (z : BitString × ℕ) : BitString :=
  let major := deinterleave n z.2 z.1
  major.take (c.val * z.2) ++
    major.drop (c.val * z.2 + z.2)

private theorem legalOmitCoordinateBlock_length
    {n : ℕ} (c : Fin n) (w : BitString) (r : ℕ) :
    (legalOmitCoordinateBlock n c (w, r)).length = n * r - r := by
  have hk : c.val * r ≤ n * r :=
    Nat.mul_le_mul_right r (Nat.le_of_lt c.isLt)
  have hkr : c.val * r + r ≤ n * r := by
    have h := Nat.mul_le_mul_right r (Nat.succ_le_of_lt c.isLt)
    simpa only [Nat.succ_mul] using h
  simp only [legalOmitCoordinateBlock, List.length_append,
    List.length_take, List.length_drop, deinterleave_length,
    min_eq_left hk]
  omega

private def legalRestoreCoordinateOnes
    (n : ℕ) (c : Fin n) (z : BitString × ℕ) : BitString :=
  interleave n z.2
    (z.1.take (c.val * z.2) ++
      List.replicate z.2 true ++
      z.1.drop (c.val * z.2))

private theorem legalRestoreCoordinateOnes_computable
    (n : ℕ) (c : Fin n) :
    Computable (legalRestoreCoordinateOnes n c) := by
  have hword : Computable (fun z : BitString × ℕ => z.1) :=
    Computable.fst
  have hscale : Computable (fun z : BitString × ℕ => z.2) :=
    Computable.snd
  have hcut := Primrec.nat_mul.to_comp.comp
    (Computable.const c.val) hscale
  have htake := Primrec.list_take.to_comp.comp hcut hword
  have hdrop := Primrec.list_drop.to_comp.comp hcut hword
  have hones :=
    (Primrec.list_replicate.comp
      (Primrec.snd : Primrec (fun z : BitString × ℕ => z.2))
      (Primrec.const true)).to_comp
  have hleft := Primrec.list_append.to_comp.comp htake hones
  have hmajor := Primrec.list_append.to_comp.comp hleft hdrop
  have hshape := (Computable.const n).pair hscale
  have harg := hshape.pair hmajor
  have h := interleave_parameters_computable.comp harg
  exact h.of_eq (fun _ => rfl)

private def legalRestoreCoordinateOnesEncoded
    (n : ℕ) (c : Fin n) (s : BitString) : BitString :=
  legalRestoreCoordinateOnes n c
    (decodeFirst s, decodeBits (decodeSecond s))

private theorem legalRestoreCoordinateOnesEncoded_computable
    (n : ℕ) (c : Fin n) :
    Computable (legalRestoreCoordinateOnesEncoded n c) := by
  have harg := decodeFirst_computable.pair
    (decodeBits_computable.comp decodeSecond_computable)
  have h := (legalRestoreCoordinateOnes_computable n c).comp harg
  exact h.of_eq (fun _ => rfl)

private theorem legalRestoreCoordinateOnesEncoded_pair
    (n : ℕ) (c : Fin n) (q : BitString) (r : ℕ) :
    legalRestoreCoordinateOnesEncoded n c
      (pairCode q (natBits r)) =
      legalRestoreCoordinateOnes n c (q, r) := by
  unfold legalRestoreCoordinateOnesEncoded
  rw [decodeFirst_pairCode, decodeSecond_pairCode]
  have h : decodeBits (natBits r) = r := decodeBits_natBits r
  rw [h]

private theorem legalRestoreCoordinateOnes_omit
    {n r : ℕ} (hn : 0 < n) (c : Fin n) (w : BitString)
    (hw : w.length = n * r)
    (hones : legalCoordinateMajorAllOnes n c r w) :
    legalRestoreCoordinateOnesEncoded n c
      (pairCode (legalOmitCoordinateBlock n c (w, r)) (natBits r)) = w := by
  rw [legalRestoreCoordinateOnesEncoded_pair]
  let major := deinterleave n r w
  let k := c.val * r
  let q := legalOmitCoordinateBlock n c (w, r)
  have hkr : k + r ≤ major.length := by
    dsimp only [k, major]
    rw [deinterleave_length]
    have h := Nat.mul_le_mul_right r (Nat.succ_le_of_lt c.isLt)
    simpa only [Nat.succ_mul] using h
  have hk : k ≤ major.length := le_trans (Nat.le_add_right k r) hkr
  have hleft : (major.take k).length = k := by
    rw [List.length_take, min_eq_left hk]
  have hq : q = major.take k ++ major.drop (k + r) := rfl
  have htake : q.take k = major.take k := by
    rw [hq]
    simpa only [hleft] using
      (List.take_left (l₁ := major.take k)
        (l₂ := major.drop (k + r)))
  have hdrop : q.drop k = major.drop (k + r) := by
    rw [hq]
    simpa only [hleft] using
      (List.drop_left (l₁ := major.take k)
        (l₂ := major.drop (k + r)))
  have hmiddle : (major.drop k).take r = List.replicate r true := by
    simpa only [major, k, legalCoordinateMajorAllOnes] using hones
  have hreconstruct :
      major.take k ++ List.replicate r true ++ major.drop (k + r) =
        major := by
    rw [← hmiddle]
    calc
      major.take k ++ (major.drop k).take r ++ major.drop (k + r) =
          major.take k ++
            ((major.drop k).take r ++ (major.drop k).drop r) := by
              rw [List.append_assoc, List.drop_drop]
      _ = major.take k ++ major.drop k := by
        rw [List.take_append_drop]
      _ = major := List.take_append_drop k major
  unfold legalRestoreCoordinateOnes
  rw [htake, hdrop, hreconstruct]
  exact interleave_deinterleave hn w hw

private theorem legalRestoreCoordinateOnes_conditional_cost
    (B : Set ℕ) (n : ℕ) (c : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (context q : BitString) (r : ℕ),
        (oraclePrefixComplexityNat B
          (legalRestoreCoordinateOnes n c (q, r)) context : ℝ) ≤
        (oraclePrefixComplexityNat B q context : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨cMap, hMap⟩ :=
    oracle_output_map_le B (legalRestoreCoordinateOnesEncoded n c)
      (legalRestoreCoordinateOnesEncoded_computable n c)
  obtain ⟨cChain, hChain⟩ :=
    oraclePrefixComplexityNat_pair_chain_upper B
  obtain ⟨cIgnore, hIgnore⟩ :=
    oracle_condition_map_le B (fun _ : BitString => ([] : BitString))
      (Computable.const [])
  obtain ⟨cLog, hLog⟩ := oracleNatComplexity_log_bound B
  let D : ℝ := (cMap + cChain + cIgnore : ℕ)
  let C : ℝ := 2 + |cLog| + D
  have hC : 0 ≤ C := by
    dsimp only [C, D]
    have h1 := abs_nonneg cLog
    have h2 : (0 : ℝ) ≤ ((cMap + cChain + cIgnore : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    linarith only [h1, h2]
  refine ⟨C, hC, ?_⟩
  intro context q r
  let stage := Kolmogorov.prefixCondComplexityContext context q
    (oraclePrefixComplexityNat B q context)
  have hMapAt := hMap (pairCode q (natBits r)) context
  rw [legalRestoreCoordinateOnesEncoded_pair] at hMapAt
  have hChainAt := hChain context q (natBits r)
  have hIgnoreAt :
      oraclePrefixComplexityNat B (natBits r) stage ≤
        oracleNatComplexity B r + cIgnore := by
    simpa only [stage, oracleNatComplexity, oracleComplexity] using
      hIgnore (natBits r) stage
  have hMapReal :
      (oraclePrefixComplexityNat B
        (legalRestoreCoordinateOnes n c (q, r)) context : ℝ) ≤
      (oraclePrefixComplexityNat B (pairCode q (natBits r)) context : ℝ) +
        (cMap : ℝ) := by
    exact_mod_cast hMapAt
  have hChainReal :
      (oraclePrefixComplexityNat B (pairCode q (natBits r)) context : ℝ) ≤
      (oraclePrefixComplexityNat B q context : ℝ) +
        (oraclePrefixComplexityNat B (natBits r) stage : ℝ) +
        (cChain : ℝ) := by
    exact_mod_cast hChainAt
  have hIgnoreReal :
      (oraclePrefixComplexityNat B (natBits r) stage : ℝ) ≤
        (oracleNatComplexity B r : ℝ) + (cIgnore : ℝ) := by
    exact_mod_cast hIgnoreAt
  have hConst : cLog + D ≤ C := by
    dsimp only [C, D]
    have hself := le_abs_self cLog
    linarith only [hself]
  have hCoeff : (2 : ℝ) ≤ C := by
    dsimp only [C, D]
    have h1 := abs_nonneg cLog
    have h2 : (0 : ℝ) ≤ ((cMap + cChain + cIgnore : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    linarith only [h1, h2]
  have hD :
      D = (cMap : ℝ) + (cChain : ℝ) + (cIgnore : ℝ) := by
    simp only [D, Nat.cast_add]
  have hError := interleaved_two_log_add_le r hConst hCoeff
  rw [hD] at hError
  have hLogAt := hLog r
  linarith only [hMapReal, hChainReal, hIgnoreReal, hLogAt, hError]

private theorem legalCoordinateOmission_compression
    (B : Set ℕ) {n : ℕ} (hn : 0 < n) (c : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (context w : BitString) (r : ℕ),
        w.length = n * r → legalCoordinateMajorAllOnes n c r w →
        (oraclePrefixComplexityNat B w context : ℝ) ≤
          ((n * r - r : ℕ) : ℝ) +
            C * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨Crestore, hCrestore, hRestore⟩ :=
    legalRestoreCoordinateOnes_conditional_cost B n c
  obtain ⟨cLiteral, hLiteral⟩ :=
    oraclePrefixComplexityNat_le_length_add_log B
  let L₀ : ℝ := Real.logb 2 ((n : ℝ) + 1)
  let E : ℝ := Crestore + 2 * L₀ + cLiteral
  let C : ℝ := Crestore + 2 + |E|
  have hC : 0 ≤ C := by
    dsimp only [C]
    have h1 := hCrestore
    have h2 := abs_nonneg E
    linarith only [h1, h2]
  refine ⟨C, hC, ?_⟩
  intro context w r hw hones
  let q := legalOmitCoordinateBlock n c (w, r)
  have hRestoreAt := hRestore context q r
  have hRound :
      legalRestoreCoordinateOnes n c (q, r) = w := by
    simpa only [q, legalRestoreCoordinateOnesEncoded_pair] using
      (legalRestoreCoordinateOnes_omit hn c w hw hones)
  rw [hRound] at hRestoreAt
  have hLiteralAt := hLiteral q context
  have hqLength : q.length = n * r - r :=
    legalOmitCoordinateBlock_length c w r
  have hqLe : q.length + 1 ≤ (n + 1) * (r + 2) := by
    rw [hqLength]
    have hsub : n * r - r ≤ n * r := Nat.sub_le _ _
    have hmul : (n + 1) * (r + 2) =
        n * r + 2 * n + r + 2 := by ring
    omega
  have hqLeReal :
      (q.length : ℝ) + 1 ≤
        ((n : ℝ) + 1) * ((r : ℝ) + 2) := by
    exact_mod_cast hqLe
  have hLogQ :
      Real.logb 2 ((q.length : ℝ) + 1) ≤
        L₀ + Real.logb 2 ((r : ℝ) + 2) := by
    calc
      Real.logb 2 ((q.length : ℝ) + 1) ≤
          Real.logb 2
            (((n : ℝ) + 1) * ((r : ℝ) + 2)) :=
        Real.logb_le_logb_of_le
          (by norm_num : (1 : ℝ) < 2) (by positivity) hqLeReal
      _ = L₀ + Real.logb 2 ((r : ℝ) + 2) := by
        dsimp only [L₀]
        rw [Real.logb_mul] <;> positivity
  have hLogNonneg : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hr]
  have hCoeff : Crestore + 2 ≤ C := by
    dsimp only [C]
    exact le_add_of_nonneg_right (abs_nonneg E)
  have hConst : E ≤ C := by
    dsimp only [C]
    have hself := le_abs_self E
    linarith only [hCrestore, hself]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hLogNonneg
  rw [hqLength] at hLiteralAt hLogQ
  have hLiteralBound :
      (oraclePrefixComplexityNat B w context : ℝ) ≤
        ((n * r - r : ℕ) : ℝ) +
          (Crestore + 2) * Real.logb 2 ((r : ℝ) + 2) + E := by
    dsimp only [E]
    linarith only [hRestoreAt, hLiteralAt, hLogQ]
  calc
    (oraclePrefixComplexityNat B w context : ℝ) ≤
        ((n * r - r : ℕ) : ℝ) +
          (Crestore + 2) * Real.logb 2 ((r : ℝ) + 2) + E := hLiteralBound
    _ ≤ ((n * r - r : ℕ) : ℝ) +
          C * Real.logb 2 ((r : ℝ) + 2) + C := by
      linarith only [hScaled, hConst]

private theorem legalLogarithmicOverhead_eventually_below_identity (C : ℝ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ r : ℕ, K ≤ r →
      C * Real.logb 2 ((r : ℝ) + 2) + C < (r : ℝ) := by
  have htop : Tendsto (fun r : ℕ => (r : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hlog :
      Tendsto (fun r : ℕ =>
        Real.log ((r : ℝ) + 2) / ((r : ℝ) + 2))
        atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto htop).tendsto_div_nhds_zero
  have hconstant :
      Tendsto (fun r : ℕ => C / ((r : ℝ) + 2)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop htop C
  have hratio :
      Tendsto (fun r : ℕ =>
        (C * Real.logb 2 ((r : ℝ) + 2) + C) /
          ((r : ℝ) + 2)) atTop (𝓝 0) := by
    have h := (hlog.const_mul (C / Real.log 2)).add hconstant
    have hzero :
        Tendsto (fun r : ℕ =>
          C / Real.log 2 *
              (Real.log ((r : ℝ) + 2) / ((r : ℝ) + 2)) +
            C / ((r : ℝ) + 2)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using h
    refine hzero.congr (fun r => ?_)
    simp only [Real.logb]
    ring
  have hevent := hratio.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
  refine ⟨max N 2, le_trans (by norm_num) (le_max_right N 2), ?_⟩
  intro r hr
  have hrN : N ≤ r := (le_max_left N 2).trans hr
  have hrTwo : 2 ≤ r := (le_max_right N 2).trans hr
  have hratioAt := hN r hrN
  have hden : (0 : ℝ) < (r : ℝ) + 2 := by positivity
  have hmul := (div_lt_iff₀ hden).1 hratioAt
  have hrTwoReal : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrTwo
  nlinarith only [hmul, hrTwoReal]

private theorem legalIncompressibleBlock_not_allOnes_eventually
    (B : Set ℕ) {n : ℕ} (hn : 0 < n) (c : Fin n) :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ (context w : BitString) (r : ℕ), K ≤ r →
        w.length = n * r →
        n * r ≤ oraclePrefixComplexityNat B w context →
        ¬ legalCoordinateMajorAllOnes n c r w := by
  obtain ⟨C, hC, hCompress⟩ :=
    legalCoordinateOmission_compression B hn c
  obtain ⟨K, hKone, hK⟩ :=
    legalLogarithmicOverhead_eventually_below_identity C
  refine ⟨K, hKone, ?_⟩
  intro context w r hKr hw hIncompressible hones
  have hUpper := hCompress context w r hw hones
  have hLower :
      ((n * r : ℕ) : ℝ) ≤
        (oraclePrefixComplexityNat B w context : ℝ) := by
    exact_mod_cast hIncompressible
  have hrle : r ≤ n * r := by
    calc
      r = 1 * r := by rw [one_mul]
      _ ≤ n * r := Nat.mul_le_mul_right r hn
  have hSub :
      (((n * r - r : ℕ) : ℝ)) =
        ((n * r : ℕ) : ℝ) - (r : ℝ) := by
    rw [Nat.cast_sub hrle]
  have hGap := hK r hKr
  rw [hSub] at hUpper
  linarith only [hUpper, hLower, hGap]

private theorem legalInterleave_getD_coordinate
    {n r : ℕ} (hn : 0 < n) (w : BitString)
    (c : Fin n) {i : ℕ} (hi : i < r) :
    (interleave n r w).getD (n * i + c.val) false =
      w.getD (c.val * r + i) false := by
  have hp : n * i + c.val < n * r := by
    have hstep : n * i + c.val < n * i + n :=
      Nat.add_lt_add_left c.isLt (n * i)
    have hnext : n * (i + 1) ≤ n * r :=
      Nat.mul_le_mul_left n (Nat.succ_le_of_lt hi)
    rw [Nat.mul_add, Nat.mul_one] at hnext
    exact hstep.trans_le hnext
  rw [List.getD_eq_getElem _ _ (by
    rw [interleave_length]
    exact hp)]
  simp only [interleave, List.getElem_map, List.getElem_range]
  change w.getD
      (((n * i + c.val) % n) * r + (n * i + c.val) / n) false =
    w.getD (c.val * r + i) false
  have hmod : (n * i + c.val) % n = c.val := by
    calc
      (n * i + c.val) % n = c.val % n := by rw [Nat.mul_add_mod]
      _ = c.val := Nat.mod_eq_of_lt c.isLt
  have hdiv : (n * i + c.val) / n = i := by
    calc
      (n * i + c.val) / n = i + c.val / n :=
        Nat.mul_add_div hn i c.val
      _ = i := by rw [Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  rw [hmod, hdiv, Nat.add_comm]

private theorem legalCoordinateMajorSegment_length
    {n : ℕ} (c : Fin n) (r : ℕ) (w : BitString) :
    (((deinterleave n r w).drop (c.val * r)).take r).length = r := by
  have hkr : c.val * r + r ≤ n * r := by
    have h := Nat.mul_le_mul_right r (Nat.succ_le_of_lt c.isLt)
    simpa only [Nat.succ_mul] using h
  rw [List.length_take, List.length_drop, deinterleave_length]
  rw [min_eq_left (by omega)]

private theorem legalCoordinateMajorSegment_getD
    {n r : ℕ} (hn : 0 < n) (c : Fin n) (w : BitString)
    (hw : w.length = n * r) {i : ℕ} (hi : i < r) :
    (((deinterleave n r w).drop (c.val * r)).take r).getD i false =
      w.getD (n * i + c.val) false := by
  let major := deinterleave n r w
  let k := c.val * r
  have hki : k + i < major.length := by
    dsimp only [k, major]
    rw [deinterleave_length]
    have hkr : c.val * r + r ≤ n * r := by
      have h := Nat.mul_le_mul_right r (Nat.succ_le_of_lt c.isLt)
      simpa only [Nat.succ_mul] using h
    omega
  have hseg :
      i < ((major.drop k).take r).length := by
    simpa only [major, k, legalCoordinateMajorSegment_length] using hi
  rw [List.getD_eq_getElem _ _ hseg]
  simp only [List.getElem_take, List.getElem_drop]
  have hround := congrArg
    (fun s : BitString => s.getD (n * i + c.val) false)
    (interleave_deinterleave hn w hw)
  rw [legalInterleave_getD_coordinate hn major c hi] at hround
  rw [List.getD_eq_getElem _ _ hki] at hround
  exact hround

private theorem legalCoordinateMajorAllOnes_bit
    {n r : ℕ} (hn : 0 < n) (c : Fin n) (w : BitString)
    (hw : w.length = n * r)
    (hones : legalCoordinateMajorAllOnes n c r w)
    {i : ℕ} (hi : i < r) :
    w.getD (n * i + c.val) false = true := by
  have h := congrArg (fun s : BitString => s.getD i false) hones
  have hleft := legalCoordinateMajorSegment_getD hn c w hw hi
  have hright : (List.replicate r true).getD i false = true := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  rw [hleft, hright] at h
  exact h

private theorem legalExists_false_of_not_coordinateMajorAllOnes
    {n r : ℕ} (hn : 0 < n) (c : Fin n) (w : BitString)
    (hw : w.length = n * r)
    (hnot : ¬ legalCoordinateMajorAllOnes n c r w) :
    ∃ i : ℕ, i < r ∧ w.getD (n * i + c.val) false = false := by
  by_contra hnone
  apply hnot
  apply List.ext_getElem
  · simp only [legalCoordinateMajorSegment_length, List.length_replicate]
  · intro i hiLeft hiRight
    have hi : i < r := by simpa using hiRight
    have hbit : w.getD (n * i + c.val) false = true := by
      cases hb : w.getD (n * i + c.val) false
      · exfalso
        apply hnone
        exact ⟨i, hi, hb⟩
      · rfl
    have hsegment := legalCoordinateMajorSegment_getD hn c w hw hi
    rw [List.getD_eq_getElem _ _ hiLeft] at hsegment
    rw [hsegment, hbit]
    simp

private theorem legalZeroBlock_not_coordinateMajorAllOnes
    {n r : ℕ} (hn : 0 < n) (c : Fin n) (hr : 0 < r) :
    ¬ legalCoordinateMajorAllOnes n c r
      (List.replicate (n * r) false) := by
  intro hones
  have hbit := legalCoordinateMajorAllOnes_bit hn c
    (List.replicate (n * r) false) (by simp) hones hr
  have hp : c.val < n * r := by
    have hnle : n ≤ n * r := by
      calc
        n = n * 1 := by rw [Nat.mul_one]
        _ ≤ n * r := Nat.mul_le_mul_left n hr
    exact c.isLt.trans_le hnle
  rw [Nat.mul_zero, Nat.zero_add,
    List.getD_eq_getElem _ _ (by simpa using hp)] at hbit
  simp at hbit

private theorem legalCoherentInterleavedWord_getD
    {n : ℕ} (hn : 0 < n) (W : CoherentInterleavedWords n)
    (r p : ℕ) (hp : p < n * r) :
    coherentInterleavedWord hn W p = (W.word r).getD p false := by
  have heq := binaryPrefix_coherentInterleavedWord hn W r
  have h := congrArg (fun s : BitString => s.getD p false) heq
  have hpLeft :
      p < (binaryPrefix (coherentInterleavedWord hn W) (n * r)).length := by
    rw [binaryPrefix_length]
    exact hp
  rw [List.getD_eq_getElem _ _ hpLeft] at h
  simp only [binaryPrefix, List.getElem_map, List.getElem_range] at h
  exact h

/-- Every sufficiently long legal stage block contains a zero
in every prescribed coordinate. The stage threshold is independent
of the context and the choice of legal block.
N. Lutz, Section 6, canonicality of the complementary construction. -/
theorem complementaryLegalBlock_coordinate_zero_eventually
    {n : ℕ} (P : ComplementaryBlockParameters n) (c : Fin n) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ u v : BitString,
      v ∈ complementaryBlockChoices P j u →
      ∃ i : ℕ, i < complementaryBlockGap P j ∧
        v.getD (n * i + c.val) false = false := by
  obtain ⟨K, hKone, hRandom⟩ :=
    legalIncompressibleBlock_not_allOnes_eventually
      (complementaryJoinedOracle P) P.positive c
  obtain ⟨J, hJ⟩ :=
    complementaryScale_gaps_eventually_large P.ratio P.ratio_pos K
  refine ⟨J, ?_⟩
  intro j hj u v hv
  have hgap : K ≤ complementaryBlockGap P j := by
    have h := hJ j hj
    unfold complementaryBlockGap complementaryStageScale
    omega
  have hlen : v.length = n * complementaryBlockGap P j :=
    complementaryBlockChoices_length P j u v hv
  have hnot : ¬ legalCoordinateMajorAllOnes n c (complementaryBlockGap P j) v := by
    by_cases hz : complementaryStageThreshold P j <
        complementaryStageJointComplexity P j u
    · have he : v = List.replicate (complementaryBlockBitLength P j) false := by
        unfold complementaryBlockChoices at hv
        simp only [hz, ↓reduceIte] at hv
        exact Finset.mem_singleton.mp hv
      rw [he]
      exact legalZeroBlock_not_coordinateMajorAllOnes P.positive c
        (lt_of_lt_of_le hKone hgap)
    · unfold complementaryBlockChoices at hv
      simp only [hz, ↓reduceIte] at hv
      have hh := (mem_complementaryAdmissibleWords
        (complementaryJoinedOracle P) u v (complementaryBlockBitLength P j)).mp hv
      exact hRandom u v (complementaryBlockGap P j) hgap hlen hh.2
  exact legalExists_false_of_not_coordinateMajorAllOnes P.positive c v hlen hnot

private theorem legalCoordinateWord_stageBlock
    {n : ℕ} (P : ComplementaryBlockParameters n)
    (W : CoherentInterleavedWords n) (c : Fin n) (j i : ℕ)
    (v : BitString)
    (he : W.word (complementaryStageScale P (j + 1)) =
      W.word (complementaryStageScale P j) ++ v)
    (hi : i < complementaryBlockGap P j) :
    coherentCoordinateWord P.positive W c (complementaryStageScale P j + i) =
      v.getD (n * i + c.val) false := by
  have hle : complementaryStageScale P j ≤
      complementaryStageScale P (j + 1) :=
    complementaryScale_monotone P.ratio P.ratio_pos (Nat.le_succ j)
  have hsum : complementaryStageScale P j +
      complementaryBlockGap P j = complementaryStageScale P (j + 1) :=
    Nat.add_sub_of_le hle
  have hprecision : complementaryStageScale P j + i <
      complementaryStageScale P (j + 1) := by omega
  have hposition :
      n * (complementaryStageScale P j + i) + c.val <
        n * complementaryStageScale P (j + 1) := by
    have hstep :
        n * (complementaryStageScale P j + i) + c.val <
          n * (complementaryStageScale P j + i) + n :=
      Nat.add_lt_add_left c.isLt _
    have hnext :
        n * (complementaryStageScale P j + i + 1) ≤
          n * complementaryStageScale P (j + 1) :=
      Nat.mul_le_mul_left n (Nat.succ_le_of_lt hprecision)
    rw [Nat.mul_add, Nat.mul_one] at hnext
    exact hstep.trans_le hnext
  change coherentInterleavedWord P.positive W
      (n * (complementaryStageScale P j + i) + c.val) = _
  rw [legalCoherentInterleavedWord_getD P.positive W
    (complementaryStageScale P (j + 1)) _ hposition, he]
  rw [List.getD_append_right _ _ _ _ (by
    rw [W.word_length, Nat.mul_add]
    omega)]
  congr 1
  rw [W.word_length, Nat.mul_add]
  omega

/-- Every legal complementary family is coordinatewise canonical.
No zeros are forced beyond the legal zero/random alternatives.
N. Lutz, Section 6, Lemmas 11 and 12. -/
theorem complementaryLegalWords_coordinateCanonical
    {n : ℕ} (P : ComplementaryBlockParameters n)
    (W : CoherentInterleavedWords n) (hW : ComplementaryLegalWords P W) :
    ∀ c : Fin n, HasCanonicalBinaryExpansion (coherentCoordinateWord P.positive W c) := by
  intro c N
  obtain ⟨J, hJ⟩ := complementaryLegalBlock_coordinate_zero_eventually P c
  obtain ⟨j₀, hj₀⟩ :=
    ((complementaryScale_tendsto P.ratio P.ratio_pos).eventually_ge_atTop N).exists
  let j := max J j₀
  have hjJ : J ≤ j := le_max_left J j₀
  have hj₀j : j₀ ≤ j := le_max_right J j₀
  have hscale : N ≤ complementaryStageScale P j :=
    hj₀.trans (complementaryScale_monotone P.ratio P.ratio_pos hj₀j)
  obtain ⟨v, hv, he⟩ := hW.2 j
  obtain ⟨i, hi, hzero⟩ := hJ j hjJ _ v hv
  refine ⟨complementaryStageScale P j + i, by omega, ?_⟩
  rw [legalCoordinateWord_stageBlock P W c j i v he hi]
  exact hzero

/-- A legal Kraft branch satisfies the sharp conditional precision
estimate, with neither a description-length nor a canonicality
hypothesis. N. Lutz, Section 6, Lemma 12. -/
theorem complementaryLegalWords_empty_le_conditionalPrecision
    {n : ℕ} (P : ComplementaryBlockParameters n) (W : CoherentInterleavedWords n)
    (hW : ComplementaryLegalWords P W)
    (hgood : ∀ r : ℕ, 1 ≤ r →
      complementaryPrecisionRandomBits P r (W.word r) ≤
        oracleComplexity (complementaryJoinedOracle P) (W.word r) +
          (complementaryPrecisionStage P r + 1) + complementaryKraftDeficit r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 1 ≤ r →
      (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ)
        (coherentInterleavedPoint P.positive W) (dyadicRadius r) : ℝ) ≤
      (conditionalPrecisionComplexityNat n n P.positive P.positive
        P.baseOracle (coherentInterleavedPoint P.positive W)
        (complementarySourcePoint P) r r : ℝ) +
        C * complementaryConditionalLog r + C := by
  exact complementaryKraftPoint_empty_le_conditionalPrecision P W
    (complementaryLegalWords_coordinateCanonical P W hW)
    (complementaryLegalWords_oraclePreservation P W hW hgood)

/-- There exists a legal coherent family with the sharp conditional
precision comparison at every positive precision.
N. Lutz, Section 6, Lemma 12, logarithmic information retention. -/
theorem exists_complementaryLegalWords_logarithmicRetention
    {n : ℕ} (P : ComplementaryBlockParameters n) :
    ∃ W : CoherentInterleavedWords n,
      ComplementaryLegalWords P W ∧
      (∀ c : Fin n, HasCanonicalBinaryExpansion (coherentCoordinateWord P.positive W c)) ∧
      (∀ r : ℕ, 1 ≤ r →
        complementaryPrecisionRandomBits P r (W.word r) ≤
          oracleComplexity (complementaryJoinedOracle P) (W.word r) +
            (complementaryPrecisionStage P r + 1) + complementaryKraftDeficit r) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 1 ≤ r →
        (precisionComplexityNat (euclideanPresentation n) (∅ : Set ℕ)
          (coherentInterleavedPoint P.positive W) (dyadicRadius r) : ℝ) ≤
        (conditionalPrecisionComplexityNat n n P.positive P.positive
          P.baseOracle (coherentInterleavedPoint P.positive W)
          (complementarySourcePoint P) r r : ℝ) +
          C * complementaryConditionalLog r + C := by
  obtain ⟨W, hinit, hsteps, hgood⟩ := exists_complementaryKraftCoherentWords P
  have hW : ComplementaryLegalWords P W := ⟨hinit, hsteps⟩
  exact ⟨W, hW, complementaryLegalWords_coordinateCanonical P W hW, hgood,
    complementaryLegalWords_empty_le_conditionalPrecision P W hW hgood⟩

end

end Kolmogorov.PointToSet
