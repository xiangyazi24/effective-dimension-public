/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.UniformOracle.CapOracleBase

/-!
# Reference machine for Stull's finite-scale counterexamples

Stull, "The dimension spectrum conjecture for planar lines" (arXiv:2102.00134),
Proposition 16(2) and Lemma 20(2). Three short programs print fixed tagged rational
vectors. All other halting programs use the uniform optimal oracle machine with a
sixteen-bit simulation tag.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

/-- An index at which the Euclidean presentation realizes the given rational vector. -/
def stullReferenceIndex {d : ℕ} (q : Fin d → ℚ) : ℕ :=
  @Encodable.encode (Fin d → ℚ) (@Primcodable.toEncodable _ _) q

private theorem stullReferenceIndex_center {d : ℕ} (q : Fin d → ℚ) :
    (euclideanPresentation d).ι (stullReferenceIndex q) = rationalEuclideanPoint q := by
  apply PiLp.ext
  intro j
  simp [euclideanPresentation, stullReferenceIndex, rationalEuclideanPoint]

/-- A rational-vector index with a self-delimiting dimension tag. -/
def stullReferenceCode (d : ℕ) (i : ℕ) : BitString :=
  natCode d ++ natBits (euclideanCanonicalIndex d i)

private noncomputable def stullReferenceBranch (O : Set ℕ) (tag : ℕ) : Map := fun pr =>
  if tag = 0 ∧ pr.1 = [] then
    Part.some (stullReferenceCode 1 (stullReferenceIndex ![1/32]))
  else if tag = 1 ∧ pr.1 = [false] then
    Part.some (stullReferenceCode 2 (stullReferenceIndex ![16, 10]))
  else if tag = 1 ∧ pr.1 = [true] then
    Part.some (stullReferenceCode 2 (stullReferenceIndex ![1/128, 10 + 1/8]))
  else if tag = 15 then
    uniformOraclePrefix O pr
  else
    Part.none

/-- The machine uses programs `0`, `100` and `101` for the literal outputs and
prefixes each simulator program by fifteen ones and a zero. It passes the finite
condition and oracle to the simulator unchanged. -/
noncomputable def stullReferenceMachine (O : Set ℕ) : Map :=
  taggedUnion (stullReferenceBranch O)

private theorem stullReferenceBranch_partrec (O : Set ℕ) :
    PartrecIn₂ {charOracle O} (stullReferenceBranch O) := by
  have hTag (t : ℕ) : Primrec (fun pr : ℕ × (BitString × BitString) =>
      decide (pr.1 = t)) :=
    Primrec.eq.decide.comp Primrec.fst (Primrec.const t)
  have hTail (p : BitString) : Primrec (fun pr : ℕ × (BitString × BitString) =>
      decide (pr.2.1 = p)) :=
    Primrec.eq.decide.comp (Primrec.fst.comp Primrec.snd) (Primrec.const p)
  have hTest (t : ℕ) (p : BitString) : ComputableIn {charOracle O}
      (fun pr : ℕ × (BitString × BitString) => decide (pr.1 = t ∧ pr.2.1 = p)) := by
    simpa only [Bool.decide_and] using
      (Primrec.and.comp (hTag t) (hTail p)).to_comp.computableIn
  have hSim : PartrecIn {charOracle O} (uniformOraclePrefix O) :=
    (isDecompressorIn_iff_partrecIn _ _).mp (uniformOraclePrefix_optimal O).1
  refine (PartrecIn.cond (hTest 0 [])
      (ComputableIn.const (stullReferenceCode 1
        (stullReferenceIndex (![1/32] : Fin 1 → ℚ)))).partrecIn
      (PartrecIn.cond (hTest 1 [false])
        (ComputableIn.const (stullReferenceCode 2
          (stullReferenceIndex (![16, 10] : Fin 2 → ℚ)))).partrecIn
        (PartrecIn.cond (hTest 1 [true])
          (ComputableIn.const (stullReferenceCode 2
            (stullReferenceIndex (![1/128, 10 + 1/8] : Fin 2 → ℚ)))).partrecIn
          (PartrecIn.cond (hTag 15).to_comp.computableIn
            (hSim.comp ComputableIn.snd) PartrecIn.none)))).of_eq ?_
  intro pr
  dsimp only [stullReferenceBranch]
  simp only [cond_eq_ite, decide_eq_true_eq]
  rfl

private theorem stullReferenceBranch_isPrefixMachine (O : Set ℕ) (tag : ℕ) :
    IsPrefixMachine (stullReferenceBranch O tag) := by
  by_cases h15 : tag = 15
  · subst tag
    have hbranch : stullReferenceBranch O 15 = uniformOraclePrefix O := by
      funext pr
      simp [stullReferenceBranch]
    rw [hbranch]
    exact uniformOraclePrefix_isPrefixMachine O
  have hLen {p y : BitString} (hp : (stullReferenceBranch O tag (p, y)).Dom) :
      p.length = tag := by
    by_cases h0 : tag = 0 ∧ p = []
    · simp [h0.1, h0.2]
    by_cases hF : tag = 1 ∧ p = [false]
    · simp [hF.1, hF.2]
    by_cases hT : tag = 1 ∧ p = [true]
    · simp [hT.1, hT.2]
    simp [stullReferenceBranch, h0, hF, hT, h15] at hp
  intro y p hp q hq hpq
  exact hpq.eq_of_length ((hLen hp).trans (hLen hq).symm)

private theorem stullReferenceMachine_on_tag (O : Set ℕ) (tag : ℕ) (p y : BitString) :
    stullReferenceMachine O (natCode tag ++ p, y) = stullReferenceBranch O tag (p, y) := by
  have hlt : tag < (natCode tag ++ p).length := by
    simp only [List.length_append, length_natCode]
    omega
  simp only [stullReferenceMachine, taggedUnion, length_takeWhile_natCode_append,
    drop_natCode_append, hlt, ↓reduceIte]

/-- This simulator identity holds with the same program translation for every oracle. -/
theorem stullReferenceMachine_simulates (O : Set ℕ) (p y : BitString) :
    stullReferenceMachine O (natCode 15 ++ p, y) = uniformOraclePrefix O (p, y) := by
  rw [stullReferenceMachine_on_tag]
  simp [stullReferenceBranch]

/-- The overhead of the simulation is sixteen bits, uniformly in the oracle. -/
theorem stullReferenceMachine_KP_le (O : Set ℕ) (x y : BitString) :
    KP (stullReferenceMachine O) x y ≤ KP (uniformOraclePrefix O) x y + 16 := by
  by_cases htop : KP (uniformOraclePrefix O) x y = ⊤
  · simp [htop]
  obtain ⟨p, hp, hlen⟩ := exists_program_of_KP_ne_top htop
  have hproduce : produces (stullReferenceMachine O) (natCode 15 ++ p) y x := by
    change x ∈ stullReferenceMachine O (natCode 15 ++ p, y)
    rw [stullReferenceMachine_simulates]
    exact hp
  calc
    _ ≤ (programLength (natCode 15 ++ p) : ENat) := KP_le_programLength_of_produces hproduce
    _ = KP (uniformOraclePrefix O) x y + 16 := by
      rw [← hlen]
      simp [List.length_append, length_natCode, add_comm]

/-- The reference machine is an oracle-computable optimal conditional prefix machine. -/
theorem stullReferenceMachine_optimal (O : Set ℕ) :
    IsOptimalOraclePrefix O (stullReferenceMachine O) := by
  refine ⟨uIsDecompressorIn_of_partrecIn (uPartrecIn_taggedUnion
    (stullReferenceBranch_partrec O)),
    taggedUnion_isPrefixMachine (stullReferenceBranch_isPrefixMachine O), ?_⟩
  intro M hM hP
  obtain ⟨c, hc⟩ := (uniformOraclePrefix_optimal O).2.2 M hM hP
  refine ⟨c + 16, fun x y => ?_⟩
  calc
    _ ≤ KP (uniformOraclePrefix O) x y + 16 := stullReferenceMachine_KP_le O x y
    _ ≤ (KP M x y + (c : ENat)) + 16 := add_le_add (hc x y) le_rfl
    _ = _ := by simp [add_assoc]

/-- Every string has a finite description on the reference machine. -/
theorem stullReferenceMachine_KP_ne_top (O : Set ℕ) (x y : BitString) :
    KP (stullReferenceMachine O) x y ≠ ⊤ := by
  have h16 : (16 : ENat) ≠ ⊤ := by exact_mod_cast ENat.natCast_ne_top 16
  exact ne_top_of_le_ne_top
    (WithTop.add_ne_top.mpr ⟨KP_uniformOraclePrefix_ne_top O x y, h16⟩)
    (stullReferenceMachine_KP_le O x y)

private theorem stullReferenceMachine_produces_or_long {O : Set ℕ} {p y x : BitString}
    (hp : produces (stullReferenceMachine O) p y x) :
    x = stullReferenceCode 1 (stullReferenceIndex ![1/32]) ∨
    x = stullReferenceCode 2 (stullReferenceIndex ![16, 10]) ∨
    x = stullReferenceCode 2 (stullReferenceIndex ![1/128, 10 + 1/8]) ∨
    16 ≤ p.length := by
  have hpDom : (taggedUnion (stullReferenceBranch O) (p, y)).Dom :=
    Part.dom_iff_mem.mpr ⟨x, hp⟩
  obtain ⟨tag, q, rfl, _⟩ := taggedUnion_dom_decompose hpDom
  change x ∈ stullReferenceMachine O (natCode tag ++ q, y) at hp
  rw [stullReferenceMachine_on_tag] at hp
  by_cases h0 : tag = 0 ∧ q = []
  · exact Or.inl (by simpa [stullReferenceBranch, h0] using hp)
  by_cases hF : tag = 1 ∧ q = [false]
  · exact Or.inr (Or.inl (by simpa [stullReferenceBranch, h0, hF] using hp))
  by_cases hT : tag = 1 ∧ q = [true]
  · exact Or.inr (Or.inr (Or.inl (by simpa [stullReferenceBranch, h0, hF, hT] using hp)))
  by_cases h15 : tag = 15
  · refine Or.inr (Or.inr (Or.inr ?_))
    simp only [List.length_append, length_natCode, h15]
    omega
  · simp [stullReferenceBranch, h0, hF, hT, h15] at hp

private theorem stullReferenceMachine_KP_ge {O : Set ℕ} {x y : BitString}
    (h0 : x ≠ stullReferenceCode 1 (stullReferenceIndex ![1/32]))
    (hF : x ≠ stullReferenceCode 2 (stullReferenceIndex ![16, 10]))
    (hT : x ≠ stullReferenceCode 2 (stullReferenceIndex ![1/128, 10 + 1/8])) :
    16 ≤ KP (stullReferenceMachine O) x y := by
  obtain ⟨p, hp, hlen⟩ := exists_program_of_KP_ne_top (stullReferenceMachine_KP_ne_top O x y)
  rw [← hlen]
  have h := stullReferenceMachine_produces_or_long hp
  have hlen' : 16 ≤ p.length := ((h.resolve_left h0).resolve_left hF).resolve_left hT
  exact_mod_cast hlen'

/-- Precision complexity with the fixed reference machine and the tagged rational
output codes. The finite condition can be empty or a tagged rational code. -/
noncomputable def stullReferencePrecisionGiven (d : ℕ) (O : Set ℕ)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℕ) (y : BitString) : ENat :=
  ⨅ i : ℕ, ⨅ (_ : dist ((euclideanPresentation d).ι i) z < dyadicRadius r),
    KP (stullReferenceMachine O) (stullReferenceCode d i) y

private theorem stullReferencePrecisionGiven_ne_top (d : ℕ) (O : Set ℕ)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℕ) (y : BitString) :
    stullReferencePrecisionGiven d O z r y ≠ ⊤ := by
  let i := euclideanPointIndex z r
  refine ne_top_of_le_ne_top (stullReferenceMachine_KP_ne_top O (stullReferenceCode d i) y) ?_
  exact iInf₂_le i (euclideanPointIndex_spec z r)

/-- Unconditional precision complexity on the reference machine. -/
noncomputable def stullReferencePrecisionNat (d : ℕ) (O : Set ℕ)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℕ) : ℕ :=
  (stullReferencePrecisionGiven d O z r []).toNat

/-- Conditional precision complexity on the reference machine, maximizing the minimum
description length over all rational approximations of the condition. -/
noncomputable def stullReferenceConditionalPrecisionNat (m n : ℕ) (O : Set ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) (r s : ℕ) : ℕ :=
  (⨆ j : ℕ, ⨆ (_ : dist ((euclideanPresentation n).ι j) z < dyadicRadius s),
    stullReferencePrecisionGiven m O x r (stullReferenceCode n j)).toNat

private theorem stullReferencePrecisionGiven_le_of_produces {d : ℕ} {O : Set ℕ}
    {q : Fin d → ℚ} {z : EuclideanSpace ℝ (Fin d)} {r : ℕ} {p y : BitString}
    (hq : dist (rationalEuclideanPoint q) z < dyadicRadius r)
    (hp : produces (stullReferenceMachine O) p y
      (stullReferenceCode d (stullReferenceIndex q))) :
    stullReferencePrecisionGiven d O z r y ≤ (p.length : ENat) := by
  have hi : dist ((euclideanPresentation d).ι (stullReferenceIndex q)) z < dyadicRadius r := by
    rwa [stullReferenceIndex_center]
  exact iInf₂_le_of_le (stullReferenceIndex q) hi (KP_le_programLength_of_produces hp)

/-- The rational line parameters have a three-bit description at any precision
where the exceptional line output is an admissible approximant. -/
theorem stullReferencePrecisionNat_le_three_line (O : Set ℕ)
    (z : EuclideanSpace ℝ (Fin 2)) (r : ℕ)
    (h : dist (rationalEuclideanPoint ![16, 10]) z < dyadicRadius r) :
    stullReferencePrecisionNat 2 O z r ≤ 3 := by
  have hp : produces (stullReferenceMachine O) (natCode 1 ++ [false]) []
      (stullReferenceCode 2 (stullReferenceIndex ![16, 10])) := by
    change _ ∈ stullReferenceMachine O (natCode 1 ++ [false], [])
    rw [stullReferenceMachine_on_tag]
    simp [stullReferenceBranch]
  have hle := stullReferencePrecisionGiven_le_of_produces h hp
  change stullReferencePrecisionGiven 2 O z r [] ≤ (3 : ENat) at hle
  exact ENat.toNat_le_toNat hle (ENat.natCast_ne_top 3)

/-- The first shifted line point has a three-bit description whenever the
exceptional shifted output is an admissible approximant. -/
theorem stullReferencePrecisionNat_le_three_shift (O : Set ℕ)
    (z : EuclideanSpace ℝ (Fin 2)) (r : ℕ)
    (h : dist (rationalEuclideanPoint ![1/128, 10 + 1/8]) z < dyadicRadius r) :
    stullReferencePrecisionNat 2 O z r ≤ 3 := by
  have hp : produces (stullReferenceMachine O) (natCode 1 ++ [true]) []
      (stullReferenceCode 2 (stullReferenceIndex ![1/128, 10 + 1/8])) := by
    change _ ∈ stullReferenceMachine O (natCode 1 ++ [true], [])
    rw [stullReferenceMachine_on_tag]
    simp [stullReferenceBranch]
  have hle := stullReferencePrecisionGiven_le_of_produces h hp
  change stullReferencePrecisionGiven 2 O z r [] ≤ (3 : ENat) at hle
  exact ENat.toNat_le_toNat hle (ENat.natCast_ne_top 3)

/-- The scalar midpoint program ignores every oracle, so it bounds the
precision complexity at the first scale. -/
theorem stullReferencePrecisionNat_le_one_scalar (O : Set ℕ)
    (z : EuclideanSpace ℝ (Fin 1)) (r : ℕ)
    (h : dist (rationalEuclideanPoint ![1/32]) z < dyadicRadius r) :
    stullReferencePrecisionNat 1 O z r ≤ 1 := by
  have hp : produces (stullReferenceMachine O) (natCode 0 ++ []) []
      (stullReferenceCode 1 (stullReferenceIndex ![1/32])) := by
    change _ ∈ stullReferenceMachine O (natCode 0 ++ [], [])
    rw [stullReferenceMachine_on_tag]
    simp [stullReferenceBranch]
  have hle := stullReferencePrecisionGiven_le_of_produces h hp
  have hlen : ((natCode 0 ++ ([] : BitString)).length : ENat) = 1 := by
    simp [length_natCode]
  rw [hlen] at hle
  exact ENat.toNat_le_toNat hle (ENat.natCast_ne_top 1)

private theorem stullReferenceCode_eq_dimension {d e i j : ℕ}
    (h : stullReferenceCode d i = stullReferenceCode e j) : d = e := by
  simpa [stullReferenceCode] using congrArg (fun p : BitString => (p.takeWhile id).length) h

private theorem stullReferenceCode_eq_center {d i j : ℕ}
    (h : stullReferenceCode d i = stullReferenceCode d j) :
    (euclideanPresentation d).ι i = (euclideanPresentation d).ι j := by
  have hcanon : euclideanCanonicalIndex d i = euclideanCanonicalIndex d j := by
    have hdrop := congrArg (fun p : BitString => p.drop (d + 1)) h
    simp only [stullReferenceCode] at hdrop
    rw [List.drop_left' (length_natCode d), List.drop_left' (length_natCode d)] at hdrop
    exact natBits_injective hdrop
  rw [← euclideanCanonicalIndex_center d i, ← euclideanCanonicalIndex_center d j, hcanon]

/-- Outside the two exceptional rational-pair balls, every pair description
requires the simulation tag. The complexity is finite, so the same lower bound
holds for the natural value. -/
theorem stullReferencePrecisionNat_sixteen_le (O : Set ℕ)
    (z : EuclideanSpace ℝ (Fin 2)) (r : ℕ)
    (hF : dyadicRadius r ≤ dist (rationalEuclideanPoint ![16, 10]) z)
    (hT : dyadicRadius r ≤ dist (rationalEuclideanPoint ![1/128, 10 + 1/8]) z) :
    16 ≤ stullReferencePrecisionNat 2 O z r := by
  have h : 16 ≤ stullReferencePrecisionGiven 2 O z r [] := by
    refine le_iInf₂ fun i hi => stullReferenceMachine_KP_ge ?_ ?_ ?_
    · intro he
      have := stullReferenceCode_eq_dimension he
      omega
    · intro he
      have hcenter := stullReferenceCode_eq_center he
      rw [stullReferenceIndex_center] at hcenter
      rw [hcenter] at hi
      exact (not_lt_of_ge hF) hi
    · intro he
      have hcenter := stullReferenceCode_eq_center he
      rw [stullReferenceIndex_center] at hcenter
      rw [hcenter] at hi
      exact (not_lt_of_ge hT) hi
  exact ENat.toNat_le_toNat h (stullReferencePrecisionGiven_ne_top 2 O z r [])

/-- The scalar midpoint program ignores the finite condition and therefore
bounds the maximum over all rational condition approximations. -/
theorem stullReferenceConditionalPrecisionNat_le_one (O : Set ℕ)
    (x : EuclideanSpace ℝ (Fin 1)) (z : EuclideanSpace ℝ (Fin 2)) (r s : ℕ)
    (h : dist (rationalEuclideanPoint ![1/32]) x < dyadicRadius r) :
    stullReferenceConditionalPrecisionNat 1 2 O x z r s ≤ 1 := by
  have hle : (⨆ j : ℕ, ⨆ (_ : dist ((euclideanPresentation 2).ι j) z < dyadicRadius s),
      stullReferencePrecisionGiven 1 O x r (stullReferenceCode 2 j)) ≤ 1 := by
    refine iSup₂_le fun j _ => ?_
    have hp : produces (stullReferenceMachine O) (natCode 0 ++ []) (stullReferenceCode 2 j)
        (stullReferenceCode 1 (stullReferenceIndex ![1/32])) := by
      change _ ∈ stullReferenceMachine O (natCode 0 ++ [], stullReferenceCode 2 j)
      rw [stullReferenceMachine_on_tag]
      simp [stullReferenceBranch]
    simpa [List.length_append, length_natCode] using
      stullReferencePrecisionGiven_le_of_produces h hp
  exact ENat.toNat_le_toNat hle (ENat.natCast_ne_top 1)

/-- Bit-string complexities on the chosen reference machine and the library's
optimal machine differ by a fixed constant for each oracle. -/
theorem exists_stullReferenceKP_comparison (O : Set ℕ) :
    ∃ C : ℕ, ∀ x y : BitString,
      (KP (stullReferenceMachine O) x y).toNat ≤ oraclePrefixComplexityNat O x y + C ∧
      oraclePrefixComplexityNat O x y ≤ (KP (stullReferenceMachine O) x y).toNat + C := by
  obtain ⟨C, hC⟩ := exists_KP_le_add_of_optimal
    (stullReferenceMachine_optimal O) (exists_optimalOraclePrefix_spec O)
  refine ⟨C, fun x y => ?_⟩
  have h₁ := (hC x y).1
  have h₂ := (hC x y).2
  change KP (stullReferenceMachine O) x y ≤ oraclePrefixComplexity O x y + C at h₁
  change oraclePrefixComplexity O x y ≤ KP (stullReferenceMachine O) x y + C at h₂
  exact ⟨toNat_le_toNat_add_of_le_add h₁ h₂, toNat_le_toNat_add_of_le_add h₂ h₁⟩

/-- Tagging and removing a fixed tag change default bit-string costs by a
constant independent of the string. -/
private theorem exists_stullReferenceCode_comparison (d : ℕ) (O : Set ℕ) :
    ∃ C : ℕ, ∀ w : BitString,
      oraclePrefixComplexityNat O (natCode d ++ w) [] ≤ oraclePrefixComplexityNat O w [] + C ∧
      oraclePrefixComplexityNat O w [] ≤ oraclePrefixComplexityNat O (natCode d ++ w) [] + C := by
  have hAppend : Computable (fun w : BitString => natCode d ++ w) :=
    Primrec.list_append.to_comp.comp (Computable.const (natCode d)) Computable.id
  have hDrop : Computable (fun w : BitString => w.drop (d + 1)) :=
    (list_drop_primrec.comp Primrec.id (Primrec.const (d + 1))).to_comp
  obtain ⟨c₁, h₁⟩ := oracle_output_map_le O _ hAppend
  obtain ⟨c₂, h₂⟩ := oracle_output_map_le O _ hDrop
  refine ⟨max c₁ c₂, fun w => ⟨(h₁ w []).trans (Nat.add_le_add_left (le_max_left _ _) _), ?_⟩⟩
  have h := h₂ (natCode d ++ w) []
  rw [drop_natCode_append] at h
  exact h.trans (Nat.add_le_add_left (le_max_right _ _) _)

/-- Changing to the reference machine and tagged rational codes changes
unconditional precision complexity by a constant independent of point and scale. -/
theorem exists_stullReferencePrecisionNat_comparison (d : ℕ) (O : Set ℕ) :
    ∃ C : ℕ, ∀ (z : EuclideanSpace ℝ (Fin d)) (r : ℕ),
      stullReferencePrecisionNat d O z r ≤
        precisionComplexityNat (euclideanPresentation d) O z (dyadicRadius r) + C ∧
      precisionComplexityNat (euclideanPresentation d) O z (dyadicRadius r) ≤
        stullReferencePrecisionNat d O z r + C := by
  obtain ⟨cM, hM⟩ := exists_stullReferenceKP_comparison O
  obtain ⟨cT, hT⟩ := exists_stullReferenceCode_comparison d O
  obtain ⟨cD, hD⟩ := advisedPrecisionComplexityNat_le_precisionComplexityNat d O
  have hTerm (i : ℕ) :
      KP (stullReferenceMachine O) (stullReferenceCode d i) [] ≤
          (oraclePrefixComplexityNat O (natBits (euclideanCanonicalIndex d i)) [] : ENat) +
            ((cM + cT : ℕ) : ENat) ∧
      (oraclePrefixComplexityNat O (natBits (euclideanCanonicalIndex d i)) [] : ENat) ≤
          KP (stullReferenceMachine O) (stullReferenceCode d i) [] +
            ((cM + cT : ℕ) : ENat) := by
    have hm := hM (stullReferenceCode d i) []
    have ht := hT (natBits (euclideanCanonicalIndex d i))
    change oraclePrefixComplexityNat O (stullReferenceCode d i) [] ≤
      oraclePrefixComplexityNat O (natBits (euclideanCanonicalIndex d i)) [] + cT ∧
      oraclePrefixComplexityNat O (natBits (euclideanCanonicalIndex d i)) [] ≤
        oraclePrefixComplexityNat O (stullReferenceCode d i) [] + cT at ht
    rw [← ENat.natCast_toNat (stullReferenceMachine_KP_ne_top O (stullReferenceCode d i) [])]
    obtain ⟨hm₁, hm₂⟩ := hm
    obtain ⟨ht₁, ht₂⟩ := ht
    constructor
    · exact_mod_cast (show (KP (stullReferenceMachine O) (stullReferenceCode d i) []).toNat ≤
          oraclePrefixComplexityNat O (natBits (euclideanCanonicalIndex d i)) [] +
            (cM + cT) by omega)
    · exact_mod_cast (show oraclePrefixComplexityNat O (natBits (euclideanCanonicalIndex d i)) [] ≤
          (KP (stullReferenceMachine O) (stullReferenceCode d i) []).toNat +
            (cM + cT) by omega)
  refine ⟨cM + cT + cD, fun z r => ?_⟩
  have ha : stullReferencePrecisionGiven d O z r [] ≤
      advisedPrecisionComplexity d O z r [] + ((cM + cT : ℕ) : ENat) :=
    iInf₂_le_iInf₂_add fun i _ => (hTerm i).1
  have hb : advisedPrecisionComplexity d O z r [] ≤
      stullReferencePrecisionGiven d O z r [] + ((cM + cT : ℕ) : ENat) :=
    iInf₂_le_iInf₂_add fun i _ => (hTerm i).2
  have h₁ := toNat_le_toNat_add_of_le_add ha hb
  have h₂ := toNat_le_toNat_add_of_le_add hb ha
  have h₃ := hD [] z r
  have h₄ := precisionComplexityNat_le_advisedPrecisionComplexityNat_nil d O z r
  change stullReferencePrecisionNat d O z r ≤ advisedPrecisionComplexityNat d O z r [] +
    (cM + cT) at h₁
  change advisedPrecisionComplexityNat d O z r [] ≤ stullReferencePrecisionNat d O z r +
    (cM + cT) at h₂
  exact ⟨by omega, by omega⟩

end Kolmogorov.PointToSet
