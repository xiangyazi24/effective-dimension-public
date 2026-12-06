/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedRecoveryCharge
import EffectiveDimension.Oracle.LiteralLength
import Mathlib.Data.Nat.Size

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

private def stullRecoveryDataBuild (g : BitString × ℕ → ℕ) (ws : List BitString) :
    BitString :=
  let θ := ws.getD 0 []
  let r := decodeBits (ws.getD 1 [])
  let t := decodeBits (ws.getD 2 [])
  let jc := decodeBits (ws.getD 3 [])
  let jv := decodeBits (ws.getD 4 [])
  let m := decodeBits (ws.getD 5 [])
  let u := decodeBits (ws.getD 6 [])
  stullRecoveryDataCode ((r,t,g (θ,r)), (jc,jv), (m,u))

private theorem stullRecoveryDataBuild_computable (g : BitString × ℕ → ℕ)
    (hg : Computable g) : Computable (stullRecoveryDataBuild g) := by
  have hget (k : ℕ) : Computable (fun xs : List BitString => xs.getD k []) :=
    ((Primrec.list_getD ([] : BitString)).comp Primrec.id (Primrec.const k)).to_comp
  have hread (k : ℕ) : Computable (fun xs : List BitString => decodeBits (xs.getD k [])) :=
    decodeBits_computable.comp (hget k)
  have hc := hg.comp ((hget 0).pair (hread 1))
  have H : Computable (fun a : StullRecoveryData => stullRecoveryDataCode a) :=
    natBits_computable.comp Computable.encode
  exact H.comp (((hread 1).pair ((hread 2).pair hc)).pair
    (((hread 3).pair (hread 4)).pair ((hread 5).pair (hread 6))))

/-- Length charge of the recovery parameters. The variable cap is computed
from the parameter word and precision, so its literal representation is not
charged. The local index costs two bits per missing planar scale. -/
theorem stull_recoveryData_charge (B : Set ℕ) (g : BitString × ℕ → ℕ)
    (hg : Computable g) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (θ : BitString) (r t jc jv m u : ℕ),
        t ≤ r → m ≤ r → jc < 129^2 → jv < 16387 → u < 2^(2*m+16) →
        (oracleComplexity B (stullRecoveryDataCode
          ((r,t,g (θ,r)), (jc,jv), (m,u))) : ℝ) ≤
          (oracleComplexity B θ : ℝ) + 2*(m : ℝ) + 8*Real.logb 2 ((r : ℝ)+2) + C := by
  let F (ws : List BitString) : Part BitString := Part.some (stullRecoveryDataBuild g ws)
  have hF : PartrecIn {charOracle B} F :=
    (stullRecoveryDataBuild_computable g hg).computableIn.partrecIn
  obtain ⟨cT,hT⟩ := oracle_tuple_bounds_composition B 7 F hF
  obtain ⟨cN,hN⟩ := oracleNatComplexity_log_bound B
  obtain ⟨cS,hS⟩ := oracleComplexity_le_length_add_log B
  refine ⟨(cT : ℝ) + 5*|cN| + |cS| + 4*Real.logb 2 16642 + 24, ?_, ?_⟩
  · have hp : 0 ≤ Real.logb 2 16642 :=
      Real.logb_nonneg (by norm_num) (by norm_num)
    positivity
  intro θ r t jc jv m u ht hm hjc hjv hu
  let ws := [θ,natBits r,natBits t,natBits jc,natBits jv,natBits m,natBits u]
  let z := stullRecoveryDataCode ((r,t,g (θ,r)), (jc,jv), (m,u))
  have hz : z ∈ F ws := by
    change z ∈ Part.some (stullRecoveryDataBuild g ws)
    have eq : z = stullRecoveryDataBuild g ws := by
      simp only [z, ws, stullRecoveryDataBuild, List.getD_cons_succ, List.getD_cons_zero,
        natBits, decodeBits_natBits]
    exact eq.symm ▸ Part.mem_some _
  have hK := hT ws z rfl hz
  have hK' : oracleComplexity B z ≤
    oracleComplexity B θ + oracleComplexity B (natBits r) +
      oracleComplexity B (natBits t) + oracleComplexity B (natBits jc) +
      oracleComplexity B (natBits jv) + oracleComplexity B (natBits m) +
      oracleComplexity B (natBits u) + cT := by
    simpa only [ws, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc] using hK
  have hcast : (oracleComplexity B z : ℝ) ≤
    (oracleComplexity B θ : ℝ) + (oracleComplexity B (natBits r) : ℝ) +
      (oracleComplexity B (natBits t) : ℝ) + (oracleComplexity B (natBits jc) : ℝ) +
      (oracleComplexity B (natBits jv) : ℝ) + (oracleComplexity B (natBits m) : ℝ) +
      (oracleComplexity B (natBits u) : ℝ) + (cT : ℝ) := by exact_mod_cast hK'
  have hNlog (i : ℕ) (hi : i ≤ r) :
      (oracleComplexity B (natBits i) : ℝ) ≤
        2*Real.logb 2 ((r : ℝ)+2)+cN := by
    have hcast : (i : ℝ)+1 ≤ (r : ℝ)+2 := by
      exact_mod_cast (show i+1 ≤ r+2 by omega)
    have hlog := Real.logb_le_logb_of_le (by norm_num : 1 < (2 : ℝ))
      (by positivity : 0 < (i : ℝ)+1) hcast
    have h := hN i
    change (oracleComplexity B (natBits i) : ℝ) ≤ _ at h
    linarith
  have hJlog (i : ℕ) (hi : i < 16642) :
      (oracleComplexity B (natBits i) : ℝ) ≤ 2*Real.logb 2 16642+cN := by
    have hcast : (i : ℝ)+1 ≤ 16642 := by
      exact_mod_cast (show i+1 ≤ 16642 by omega)
    have hlog := Real.logb_le_logb_of_le (by norm_num : 1 < (2 : ℝ))
      (by positivity : 0 < (i : ℝ)+1) hcast
    have h := hN i
    change (oracleComplexity B (natBits i) : ℝ) ≤ _ at h
    linarith
  have huLen : (natBits u).length ≤ 2*m+16 := by
    change (Nat.bits u).length ≤ _
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hu
  have huLen' : ((natBits u).length : ℝ) ≤ 2*(m : ℝ)+16 := by exact_mod_cast huLen
  have huLog := Real.logb_le_logb_of_le (by norm_num : 1 < (2 : ℝ))
    (by positivity : 0 < ((natBits u).length : ℝ)+1)
    (show ((natBits u).length : ℝ)+1 ≤ 16*((r : ℝ)+2) by
      have hm' : (m : ℝ) ≤ r := by exact_mod_cast hm
      linarith)
  rw [Real.logb_mul (by norm_num : (16 : ℝ) ≠ 0) (by positivity : (r : ℝ)+2 ≠ 0),
    show Real.logb 2 16 = 4 by
      rw [show (16 : ℝ) = (2 : ℝ)^4 by norm_num, Real.logb_pow]
      simp] at huLog
  have huCharge := hS (natBits u)
  have hcN := le_abs_self cN
  have hcS := le_abs_self cS
  exact hcast.trans (by
    linarith [hNlog r le_rfl,hNlog t ht,hNlog m hm,
      hJlog jc (by omega),hJlog jv (by omega)])

end Kolmogorov.PointToSet
