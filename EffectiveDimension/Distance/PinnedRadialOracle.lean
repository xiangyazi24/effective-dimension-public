/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedRadialDecoder
import KolmogorovMathlib.Oracle.Joins
import EffectiveDimension.Euclidean.Presentation

/-! Derive the effective search from a graph-coded dyadic name oracle.
This interface is independent of which least-index presentation supplies the name. -/

namespace Kolmogorov.PointToSet

open scoped Computability
open EffectiveDimension.StullLemma12 (Plane rationalPoint)

def stullNameOracle (name : ℕ → ℕ) : Set ℕ :=
  {z | z.unpair.2 = name z.unpair.1}

theorem stullNameIndex_computableIn (name : ℕ → ℕ) :
    ComputableIn {charOracle (stullNameOracle name)} name := by
  classical
  let A := stullNameOracle name
  have hpair : Computable (fun p : ℕ × ℕ => Nat.pair p.1 p.2) :=
    (Primrec₂.natPair.comp Primrec.fst Primrec.snd).to_comp
  have hquery :
      PartrecIn {charOracle A} (fun p : ℕ × ℕ => charOracle A (Nat.pair p.1 p.2)) :=
    PartrecIn.comp (PartrecIn.oracle _ (Set.mem_singleton _)) hpair.computableIn
  have htest :
      ComputableIn₂ {charOracle A} (fun (_ : ℕ × ℕ) (v : ℕ) => decide (v = 1)) :=
    (PrimrecPred.decide
      (PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.const 1))).to₂.to_comp.computableIn₂
  let E : ℕ →. ℕ := fun r =>
    Nat.rfind (fun n => (charOracle A (Nat.pair r n)).map (fun v => decide (v = 1)))
  have hE : PartrecIn {charOracle A} E := PartrecIn.rfind (hquery.map htest).to₂
  have hmem (r : ℕ) : name r ∈ E r := by
    apply Nat.mem_rfind.mpr
    constructor
    · simp [A, stullNameOracle, charOracle, Nat.unpair_pair]
    · intro m hm
      have hne : name r ≠ m := Nat.ne_of_gt hm
      simp [A, stullNameOracle, charOracle, Nat.unpair_pair, hne.symm]
  exact PartrecIn.of_eq_tot hE hmem

def stullDecodeName (name : ℕ → ℕ) (r : ℕ) : StullRatPoint :=
  (@Encodable.decode StullRatPoint (@Primcodable.toEncodable _ _) (name r)).getD 0

theorem stullDecodeName_computableIn (name : ℕ → ℕ) :
    ComputableIn {charOracle (stullNameOracle name)} (stullDecodeName name) := by
  have hd : Computable (fun i : ℕ =>
      (@Encodable.decode StullRatPoint (@Primcodable.toEncodable _ _) i).getD 0) :=
    Computable.option_getD Computable.decode (Computable.const 0)
  exact hd.computableIn.comp (stullNameIndex_computableIn name)

private theorem stull_comp_upgrade {D E : Type*} [Primcodable D] [Primcodable E]
    (A B : Set ℕ) {f : D → E} (h : ComputableIn {charOracle A} f)
    (red : TuringReducible (charOracle A) (charOracle B)) :
    ComputableIn {charOracle B} f := by
  apply RecursiveIn.subst h
  intro g hg
  obtain rfl := Set.mem_singleton_iff.mp hg
  exact red

/-- Relative semidecision uses only the join of the source oracle and the
usual graph of the precision-indexed rational Cauchy name. -/
theorem stullAccept_isREIn_graphJoin (source : Set ℕ) (x : Plane) (name : ℕ → ℕ)
    (hclose : ∀ t, dist (rationalPoint (stullDecodeName name t)) x < (stullDyadic t : ℝ)) :
    IsREIn (oracleJoin source (stullNameOracle name))
      (fun ap : StullSearchInput × StullRatPoint => stullAccept x ap.1 ap.2) := by
  exact stullAccept_isREIn _ x (stullDecodeName name)
    (stull_comp_upgrade _ _ (stullDecodeName_computableIn name)
      (oracle_joins_right _ _)) hclose


end Kolmogorov.PointToSet

namespace Kolmogorov.PointToSet
open scoped Computability
open EffectiveDimension.StullLemma12 (Plane rationalPoint)

theorem stullNameOracle_pointOracle (x : Plane) :
    stullNameOracle (euclideanPointIndex x) = pointOracle x := rfl

theorem stullDecodeName_pointOracle_spec (x : Plane) (t : ℕ) :
    dist (rationalPoint (stullDecodeName (euclideanPointIndex x) t)) x <
      (stullDyadic t : ℝ) := by
  have h := euclideanPointIndex_spec x t
  have hc :
      rationalPoint (stullDecodeName (euclideanPointIndex x) t) =
        (euclideanPresentation 2).ι (euclideanPointIndex x t) := by
    apply WithLp.ofLp_injective
    funext i
    rfl
  rw [hc]
  simpa [stullDyadic, dyadicRadius, inv_pow] using h

/-- Instantiation to the project's least-index Euclidean point oracle. -/
theorem stullAccept_isREIn_pointOracleJoin (source : Set ℕ) (x : Plane) :
    IsREIn (oracleJoin source (pointOracle x))
      (fun ap : StullSearchInput × StullRatPoint => stullAccept x ap.1 ap.2) := by
  simpa only [stullNameOracle_pointOracle] using
    stullAccept_isREIn_graphJoin source x (euclideanPointIndex x)
      (stullDecodeName_pointOracle_spec x)

theorem stullDecodeName_pointOracleJoin_comp (source : Set ℕ) (x : Plane) :
    ComputableIn {charOracle (oracleJoin source (pointOracle x))}
      (stullDecodeName (euclideanPointIndex x)) := by
  have h := stullDecodeName_computableIn (euclideanPointIndex x)
  rw [stullNameOracle_pointOracle] at h
  apply RecursiveIn.subst h
  intro g hg
  obtain rfl := Set.mem_singleton_iff.mp hg
  exact oracle_joins_right source (pointOracle x)

/-- First hit with the canonical Euclidean name as its only point oracle.
The source machine, length cap and finite advice are unchanged. -/
theorem stull_radialShortOutput_pointOracleJoin (source : Set ℕ) (x : Plane)
    (U : List Bool × List Bool →. StullRatPoint)
    (hU : PartrecIn {charOracle source} U)
    (cap : StullSearchInput → ℕ) (advice : StullSearchInput → List Bool)
    (hc : Computable cap) (ha : Computable advice) :
    ∃ f : StullSearchInput →. StullRatPoint,
      PartrecIn {charOracle (oracleJoin source (pointOracle x))} f ∧
      (∀ a p, p ∈ f a → ∃ τ : List Bool, τ.length ≤ cap a ∧
        p ∈ U (τ, advice a) ∧ stullAccept x a p) ∧
      (∀ a, (f a).Dom ↔ ∃ (p : StullRatPoint) (τ : List Bool), τ.length ≤ cap a ∧
        p ∈ U (τ, advice a) ∧ stullAccept x a p) := by
  exact stull_radialShortOutput source _ (oracle_joins source (pointOracle x))
    x (stullDecodeName (euclideanPointIndex x))
    (stullDecodeName_pointOracleJoin_comp source x)
    (stullDecodeName_pointOracle_spec x) U hU cap advice hc ha

end Kolmogorov.PointToSet
