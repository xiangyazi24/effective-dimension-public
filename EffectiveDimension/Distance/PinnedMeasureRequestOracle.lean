/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.Oracle.KraftChaitin
import KolmogorovMathlib.Oracle.Joins

namespace Kolmogorov.PointToSet

open scoped Computability ENNReal

private def requestDecode (z : ℤ) : Option (BitString × ℕ) :=
  (Encodable.decode (α := Option (BitString × ℕ)) (Encodable.encode z)).getD none

private theorem requestDecode_computable : Computable requestDecode :=
  Computable.option_getD (Computable.decode.comp Computable.encode)
    (Computable.const none)

private theorem requestDecode_ofNat (r : Option (BitString × ℕ)) :
    requestDecode (Denumerable.ofNat ℤ (Encodable.encode r)) = r := by
  simp only [requestDecode, Denumerable.encode_ofNat, Encodable.encodek, Option.getD_some]

/-- Every fixed optional Kraft request stream can be encoded in an oracle
above any prescribed base. The decoder and its additive constant are fixed
before the request, and neither the request stream nor the oracle depends on
the pin. This permits non-effective choices of measure data and dyadic
roundings when the main theorem is allowed to choose its oracle. -/
theorem pinnedRequestOracle (A : Set ℕ) (req : ℕ → Option (BitString × ℕ))
    (hmass : oracleRequestMass req ≤ 1) :
    ∃ B : Set ℕ, charOracle A ≤ᵀ charOracle B ∧
      ∃ c : ℕ, ∀ (j : ℕ) (w : BitString) (l : ℕ),
        req j = some (w,l) → oracleComplexity B w ≤ l + c := by
  let v : ℕ → ℕ → ℤ := fun j _ => Denumerable.ofNat ℤ (Encodable.encode (req j))
  obtain ⟨B, hAB, _, htable⟩ := oracle_joins_tables A (fun _ => ∅) v
  have harg : Computable (fun j : ℕ => (j, (0 : ℕ))) :=
    Computable.id.pair (Computable.const (0 : ℕ))
  have ht : ComputableIn {charOracle B} (fun j : ℕ => v j 0) :=
    @ComputableIn.comp ℕ (ℕ × ℕ) ℤ _ _ _ {charOracle B}
      (fun p : ℕ × ℕ => v p.1 p.2) (fun j : ℕ => (j, (0 : ℕ))) htable
      harg.computableIn
  have hv : ComputableIn {charOracle B} (fun j : ℕ => requestDecode (v j 0)) := by
    exact @ComputableIn.comp ℕ ℤ (Option (BitString × ℕ)) _ _ _ {charOracle B}
      requestDecode (fun j : ℕ => v j 0) requestDecode_computable.computableIn ht
  have heq : (fun j : ℕ => requestDecode (v j 0)) = req := by
    funext j
    exact requestDecode_ofNat (req j)
  rw [heq] at hv
  exact ⟨B, hAB, oracle_kraftChaitin_bound B req hv hmass⟩

end Kolmogorov.PointToSet
