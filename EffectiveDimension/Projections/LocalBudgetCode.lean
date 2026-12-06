/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Oracle.BudgetedSearch
import EffectiveDimension.Oracle.LiteralLength

namespace Kolmogorov.PointToSet

open scoped Computability

/-- A budgeted first hit remains partial recursive when its supplied
finite condition, query and budget are decoded from the local inputs. -/
theorem localBudgetSearch_partrecIn
    (A : Set ℕ) (T : BitString → BitString → Bool)
    (hT : Computable (fun q : BitString × BitString => T q.1 q.2))
    (σ query : BitString × BitString → BitString)
    (budget : BitString × BitString → ℕ)
    (hσ : Computable σ) (hq : Computable query) (hb : Computable budget) :
    PartrecIn {charOracle A} (fun q : BitString × BitString =>
      budgetedSearchOutput A T hT (σ q) (query q) (budget q)) := by
  have hpair := pairCode_computable.comp (hσ.pair hq)
  have hparam := pairCode_computable.comp (hpair.pair (natBits_computable.comp hb))
  have hargs := hparam.pair (Computable.const (0 : ℕ))
  have hrec := enumRecord_partrecIn A (budgetedSearchRecord A T)
    (budgetedSearchRecord_uniformlyREIn A T hT)
  have hsearch := hrec.comp hargs.computableIn
  have hdecode : Computable
      (fun p : (BitString × BitString) × BitString => decodeSecond p.2) :=
    decodeSecond_computable.comp Computable.snd
  have hout := hsearch.map hdecode.computableIn.to₂
  exact hout

/-- A single conditional program can encode the small search metadata and
the variable-length output correction. The supplied rational condition
centres are read as inputs, not charged as program data. -/
theorem localBudgetSearch_postprocess_cost
    (A : Set ℕ) (T : BitString → BitString → Bool)
    (hT : Computable (fun q : BitString × BitString => T q.1 q.2))
    (σ query : BitString × BitString → BitString)
    (budget : BitString × BitString → ℕ)
    (hσ : Computable σ) (hq : Computable query) (hb : Computable budget)
    (post : (BitString × BitString) × BitString → BitString)
    (hpost : Computable post) :
    ∃ c : ℕ, ∀ (aux cond y : BitString),
      y ∈ budgetedSearchOutput A T hT (σ (aux,cond)) (query (aux,cond)) (budget (aux,cond)) →
      oraclePrefixComplexityNat A (post ((aux,cond),y)) cond ≤
        oraclePrefixComplexityNat A aux cond + c := by
  let P : BitString × BitString →. BitString := fun q =>
    budgetedSearchOutput A T hT (σ q) (query q) (budget q)
  have hp : PartrecIn {charOracle A} P :=
    localBudgetSearch_partrecIn A T hT σ query budget hσ hq hb
  let F : BitString × BitString →. BitString := fun q =>
    (P q).map (fun y => post (q,y))
  have hf : PartrecIn {charOracle A} F := hp.map hpost.computableIn.to₂
  obtain ⟨c,hc⟩ := oracle_partial_map_le A F hf
  refine ⟨c, ?_⟩
  intro aux cond y hy
  exact hc aux cond (post ((aux,cond),y)) (Part.mem_map _ hy)


end Kolmogorov.PointToSet
