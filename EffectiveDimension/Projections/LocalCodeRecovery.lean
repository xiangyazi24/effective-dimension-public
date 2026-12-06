/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.LocalVariableOffset
import EffectiveDimension.Projections.LocalBudgetCode
import EffectiveDimension.Projections.LocalPayload
import EffectiveDimension.Euclidean.ConditionalOutputMap

namespace Kolmogorov.PointToSet

open scoped Computability

noncomputable section

private abbrev Meta := (((ℕ × ℕ) × ℕ) × ℕ) × ℕ

private def readMeta (aux : BitString) : Meta :=
  let p := decodeFirst aux
  let q := decodeSecond p
  let t := decodeSecond q
  let u := decodeSecond t
  ((((decodeBits (decodeFirst p), decodeBits (decodeFirst q)),
    decodeBits (decodeFirst t)), decodeBits (decodeFirst u)), decodeBits (decodeSecond u))

private theorem readMeta_computable : Computable readMeta := by
  have hp := decodeFirst_computable
  have hq := decodeSecond_computable.comp hp
  have ht := decodeSecond_computable.comp hq
  have hu := decodeSecond_computable.comp ht
  have hf := decodeBits_computable.comp decodeFirst_computable
  have hg := decodeBits_computable.comp decodeSecond_computable
  exact (((((hf.comp hp).pair (hf.comp hq)).pair (hf.comp ht)).pair
    (hf.comp hu)).pair (hg.comp hu)).of_eq (fun _ => rfl)

private theorem readMeta_spec (r a s budget beta : ℕ) (raw : BitString) :
    readMeta (localPayload r a s budget beta raw) = ((((r,a),s),budget),beta) := by
  simp [readMeta,localPayload,decodeFirst_pairCode,decodeSecond_pairCode,
    natBits,decodeBits_natBits]

private def readSigma (u : BitString × BitString) := decodeSecond u.2

private def readBudget (u : BitString × BitString) := (readMeta u.1).1.2

private abbrev QueryType := (((BitString × BitString) × ℕ) × ℕ) × ℕ

private def queryData (u : BitString × BitString) : QueryType :=
  let J := decodeFirst u.2
  let m := readMeta u.1
  ((((decodeFirst J,decodeSecond J),m.1.1.1.2),m.1.1.1.1),m.2)

private theorem queryData_computable : Computable queryData := by
  have hcond : Computable (@Prod.snd BitString BitString) := Computable.snd
  have hjs := decodeFirst_computable.comp hcond
  have hj := decodeFirst_computable.comp hjs
  have hk := decodeSecond_computable.comp hjs
  have hm := readMeta_computable.comp (Computable.fst :
    Computable (@Prod.fst BitString BitString))
  have ho := Computable.fst.comp (Computable.fst.comp (Computable.fst.comp hm))
  have ha := Computable.snd.comp ho
  have hr := Computable.fst.comp ho
  have hb := Computable.snd.comp hm
  exact ((((hj.pair hk).pair ha).pair hr).pair hb).of_eq (fun _ => rfl)

private def localPost (K : ℕ) (p : (BitString × BitString) × BitString) :=
  let m := readMeta p.1.1
  localVariableOffsetCode K p.2 m.1.1.1.1 m.1.1.2
    (decodeBits (decodeSecond p.1.1))

private theorem localPost_computable (K : ℕ) : Computable (localPost K) := by
  let T := (BitString × BitString) × BitString
  have ho : Computable (fun u : T => u.1) := Computable.fst
  have hu := Computable.fst.comp ho
  have hm := readMeta_computable.comp hu
  have h₁ := Computable.fst.comp hm
  have h₂ := Computable.fst.comp h₁
  have h₃ := Computable.fst.comp h₂
  have hr := Computable.fst.comp h₃
  have hs := Computable.snd.comp h₂
  have hi := decodeBits_computable.comp (decodeSecond_computable.comp hu)
  have hy : Computable (fun u : T => u.2) := Computable.snd
  have hh := (localVariableOffsetCode_computable K).comp (((hy.pair hr).pair hs).pair hi)
  exact hh.of_eq (fun _ => rfl)

private def readCond (j k σ : BitString) := pairCode (pairCode j k) σ

private theorem localQueryData_spec (j k σ : BitString)
    (r a s budget beta : ℕ) (raw : BitString) :
    queryData (localPayload r a s budget beta raw,readCond j k σ) =
      ((((j,k),a),r),beta) := by
  simp only [queryData,readCond,decodeFirst_pairCode,
    decodeSecond_pairCode,readMeta_spec]

private theorem localPost_spec (K r a s budget beta index : ℕ) (cond y : BitString) :
    localPost K ((localPayload r a s budget beta (natBits index),cond),y) =
      localVariableOffsetCode K y r s index := by
  unfold localPost
  rw [readMeta_spec]
  change localVariableOffsetCode K y r s (decodeBits (decodeSecond
    (localPayload r a s budget beta (natBits index)))) = _
  simp only [localPayload,decodeSecond_pairCode,natBits,decodeBits_natBits]

/-- Conditional description cost of recovering the corrected centre from
the partial first hit and the raw offset word. -/
theorem localRecover_hit_cost (A : Set ℕ) (K : ℕ) (B : ℝ) (hB : 1 ≤ B)
    (T : BitString → BitString → Bool)
    (hT : Computable (fun p : BitString × BitString => T p.1 p.2))
    (query : BitString → BitString → ℕ → ℕ → ℕ → BitString)
    (hquery : Computable (fun u : QueryType => query u.1.1.1.1 u.1.1.1.2
      u.1.1.2 u.1.2 u.2)) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (j k σ y : BitString) (r a s budget beta index : ℕ),
        a ≤ r → s ≤ r →
        (budget : ℝ) ≤ B*((r : ℝ)+2) → (beta : ℝ) ≤ B*((r : ℝ)+2) →
        ((natBits index).length : ℝ) ≤ B*((r : ℝ)+2) →
        y ∈ budgetedSearchOutput A T hT σ (query j k a r beta) budget →
        (oraclePrefixComplexityNat A (localVariableOffsetCode K y r s index)
          (pairCode (pairCode j k) σ) : ℝ) ≤
          ((natBits index).length : ℝ) + D*Real.logb 2 ((r : ℝ)+2)+D := by
  let Q : BitString × BitString → BitString := fun w =>
    let u := queryData w
    query u.1.1.1.1 u.1.1.1.2 u.1.1.2 u.1.2 u.2
  have hQ : Computable Q := hquery.comp queryData_computable
  have hSig : Computable readSigma := decodeSecond_computable.comp Computable.snd
  have hBud : Computable readBudget :=
    Computable.snd.comp (Computable.fst.comp (readMeta_computable.comp Computable.fst))
  obtain ⟨c,h⟩ := localBudgetSearch_postprocess_cost A T hT
    readSigma Q readBudget hSig hQ hBud (localPost K) (localPost_computable K)
  obtain ⟨d,hd,hCost⟩ := localPayload_cost A B hB
  refine ⟨d+(c : ℝ),by positivity,?_⟩
  intro j k σ y r a s budget beta index ha hs hbu hbe hi hy
  let aux := localPayload r a s budget beta (natBits index)
  let cond := readCond j k σ
  have hQs : Q (aux,cond) = query j k a r beta := by
    simp only [Q,aux,cond,localQueryData_spec]
  have hSigS : readSigma (aux,cond) = σ := by
    simp only [readSigma,cond,readCond,decodeSecond_pairCode]
  have hBudS : readBudget (aux,cond) = budget := by
    simp only [readBudget,aux,readMeta_spec]
  have hmem : y ∈ budgetedSearchOutput A T hT (readSigma (aux,cond)) (Q (aux,cond))
      (readBudget (aux,cond)) := by
    rw [hSigS,hQs,hBudS]
    exact hy
  have hN := h aux cond y hmem
  have hNat : oraclePrefixComplexityNat A (localVariableOffsetCode K y r s index)
      cond ≤ oraclePrefixComplexityNat A aux cond+c := by
    simpa only [aux,localPost_spec] using hN
  have hR : (oraclePrefixComplexityNat A (localVariableOffsetCode K y r s index) cond : ℝ) ≤
    (oraclePrefixComplexityNat A aux cond : ℝ)+(c : ℝ) := by exact_mod_cast hNat
  have hc := hCost r a s budget beta (natBits index) cond ha hs hbu hbe hi
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ)+2) :=
    Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) c) hlog
  rw [add_mul]
  dsimp only [aux,cond,readCond] at hR hc
  linarith only [hR,hc,hn]

private def localDirect (K : ℕ) (u : BitString × BitString) :=
  localPost K (u,decodeSecond (decodeFirst u.2))

private theorem localDirect_computable (K : ℕ) : Computable (localDirect K) := by
  have hcond : Computable (@Prod.snd BitString BitString) := Computable.snd
  have hk := decodeSecond_computable.comp (decodeFirst_computable.comp hcond)
  exact (localPost_computable K).comp (Computable.id.pair hk)

private theorem localDirect_spec (K r a index : ℕ) (j k σ : BitString) :
    localDirect K (localPayload r a a 0 0 (natBits index),readCond j k σ) =
      localVariableOffsetCode K k r a index := by
  change localPost K ((localPayload r a a 0 0 (natBits index),readCond j k σ),
    decodeSecond (decodeFirst (readCond j k σ))) = _
  rw [localPost_spec]
  simp only [readCond,decodeFirst_pairCode,decodeSecond_pairCode]

/-- The thin strip of scales can reconstruct directly from its point
condition centre using a constant-size correction index. -/
theorem localRecover_direct_cost (A : Set ℕ) (K : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (j k σ : BitString) (r a index : ℕ),
        a ≤ r → ((natBits index).length : ℝ) ≤ B*((r : ℝ)+2) →
        (oraclePrefixComplexityNat A (localVariableOffsetCode K k r a index)
          (pairCode (pairCode j k) σ) : ℝ) ≤
          ((natBits index).length : ℝ) + D*Real.logb 2 ((r : ℝ)+2)+D := by
  obtain ⟨d,hd,hCost⟩ := localPayload_cost A B hB
  obtain ⟨c,hc⟩ := oracle_output_condition_map_le A
    (fun aux cond => localDirect K (aux,cond)) (localDirect_computable K)
  refine ⟨d+(c : ℝ),by positivity,?_⟩
  intro j k σ r a index ha hi
  let aux := localPayload r a a 0 0 (natBits index)
  let cond := readCond j k σ
  have h := hc aux cond
  have h' : oraclePrefixComplexityNat A (localVariableOffsetCode K k r a index)
      cond ≤ oraclePrefixComplexityNat A aux cond+c := by
    simpa only [aux,cond,localDirect_spec] using h
  have hR : (oraclePrefixComplexityNat A (localVariableOffsetCode K k r a index) cond : ℝ) ≤
    (oraclePrefixComplexityNat A aux cond : ℝ)+(c : ℝ) := by exact_mod_cast h'
  have hzero : (0 : ℝ) ≤ B*((r : ℝ)+2) :=
    mul_nonneg (by linarith) (by positivity)
  have hh := hCost r a a 0 0 (natBits index) cond ha ha
    (by simpa using hzero) (by simpa using hzero) hi
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ)+2) :=
    Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) c) hlog
  rw [add_mul]
  dsimp only [aux,cond,readCond] at hR hh
  linarith only [hR,hh,hn]


end
end Kolmogorov.PointToSet
