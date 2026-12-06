/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.RadialComplexityWindow
import EffectiveDimension.Euclidean.ConditionalOutputMap
import EffectiveDimension.Projections.DyadicCellSemidecision
import EffectiveDimension.Projections.DyadicScaleConditioned
import EffectiveDimension.Projections.DyadicProfileCardinality

namespace Kolmogorov.PointToSet
open scoped Computability
noncomputable section

/-- The i-th of d sampled levels, obtained by taking steps of size
`(n+d-1)/d` and clipping at n. When d is positive this is the ceiling
mesh used in the finite-profile argument for Csörnyei–Stull,
Propositions 3.4 and 3.6 and Theorem 3.7, equation (14).
Repeated terminal samples are allowed. -/
def fwSample (n d i : ℕ) : ℕ :=
  min n ((i+1) * ((n+d-1)/d))

/-- The fine-word budget and the list of ancestor-conditioned budgets,
framed together with the finite complexity condition w and the original
enumeration advice w'. Csörnyei–Stull, Propositions 3.4 and 3.6,
finite sampled profiles for Theorem 3.7, (14). -/
def fwMeshAdvice (B : ℕ) (bs : List ℕ)
    (w w' : BitString) : BitString :=
  dyadicProfileAdvice (B :: bs) (pairCode w w')

/-- For a normalized fine cell `Q` at level `n` and a budget list with
`bs.length = d`, acceptance means that the fine-word complexity given `w`
is at most `B` and that all `d` sampled ancestor-conditioned complexities
are at most their respective budgets, each conditioned on the pair of `w`
and the corresponding ancestor word. Outside this intended domain the
definition is still the literal finite-word test: negative addresses are
clamped by `dyadicCellWord`, missing sample budgets default to zero via
`bs.getD i 0`, and surplus entries at indices at least `d` are ignored.
When `d = 0` there are no sample tests, only the fine-word budget test.
Csörnyei–Stull, Propositions 3.4 and 3.6, finite profile extraction for
Theorem 3.7, (14). -/
def fwMeshAccepted (A : Set ℕ) (n d B : ℕ) (bs : List ℕ)
    (w : BitString) (Q : DyadicCellCode) : Prop :=
  oraclePrefixComplexityNat A (dyadicCellWord n Q) w ≤ B ∧
  ∀ i < d,
    oraclePrefixComplexityNat A (dyadicCellWord n Q)
      (pairCode w (dyadicCellWord (fwSample n d i)
        (dyadicAncestorAddress (fwSample n d i) n Q))) ≤ bs.getD i 0

private theorem mesh_pair_computable {X : Type*} [Primcodable X]
    {f g : X → BitString} (hf : Computable f) (hg : Computable g) :
    Computable (fun x => pairCode (f x) (g x)) :=
  pairCode_computable.comp (hf.pair hg)

-- The list length is fixed in the enumerator. No variable-size universal
-- quantification over programs or search for a final cardinality is needed.
private def meshDrop : ℕ → BitString → BitString
  | 0, v => v
  | j+1, v => meshDrop j (decodeSecond v)

private theorem meshDrop_computable (j : ℕ) : Computable (meshDrop j) := by
  induction j with
  | zero => exact Computable.id
  | succ j ih => exact ih.comp decodeSecond_computable

private theorem meshDrop_fold_length (bs : List ℕ) (v : BitString) :
    meshDrop bs.length (bs.foldr (fun b u => pairCode (natBits b) u) v) = v := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, List.foldr_cons, meshDrop, decodeSecond_pairCode, ih]

private theorem mesh_budget_fold (i : ℕ) (bs : List ℕ) (v : BitString)
    (hi : i < bs.length) :
    decodeBits (decodeFirst (meshDrop i
      (bs.foldr (fun b u => pairCode (natBits b) u) v))) = bs.getD i 0 := by
  induction i generalizing bs with
  | zero =>
    cases bs with
    | nil => simp at hi
    | cons b bs =>
      rw [List.foldr_cons, meshDrop, decodeFirst_pairCode]
      exact decodeBits_natBits b
  | succ i ih =>
    cases bs with
    | nil => simp at hi
    | cons b bs =>
      rw [List.foldr_cons, meshDrop, decodeSecond_pairCode]
      exact ih bs (by simp only [List.length_cons] at hi; omega)

private def meshNumerals (key : BitString) : BitString :=
  decodeSecond (decodeFirst key)

private def meshPayload (d : ℕ) (key : BitString) : BitString :=
  meshDrop (d+1) (meshNumerals key)

private def meshCondition (d : ℕ) (key : BitString) : BitString :=
  decodeFirst (meshPayload d key)

private def meshBound (j : ℕ) (key : BitString) : ℕ :=
  decodeBits (decodeFirst (meshDrop j (meshNumerals key)))

private def meshScale (key : BitString) : ℕ :=
  decodeBits (decodeSecond key)

private def meshFamilyParam (d : ℕ) (key : BitString) : BitString :=
  pairCode (decodeSecond (meshPayload d key)) (decodeSecond key)

private def meshComplexityParam (d : ℕ) (key : BitString) : BitString :=
  pairCode (pairCode (natBits (meshBound 0 key)) (meshCondition d key))
    (decodeSecond key)

private theorem meshNumerals_computable : Computable meshNumerals :=
  decodeSecond_computable.comp decodeFirst_computable

private theorem meshPayload_computable (d : ℕ) : Computable (meshPayload d) :=
  (meshDrop_computable (d+1)).comp meshNumerals_computable

private theorem meshCondition_computable (d : ℕ) : Computable (meshCondition d) :=
  decodeFirst_computable.comp (meshPayload_computable d)

private theorem meshBound_computable (j : ℕ) : Computable (meshBound j) :=
  decodeBits_computable.comp (decodeFirst_computable.comp
    ((meshDrop_computable j).comp meshNumerals_computable))

private theorem meshScale_computable : Computable meshScale :=
  decodeBits_computable.comp decodeSecond_computable

private theorem meshFamilyParam_computable (d : ℕ) :
    Computable (meshFamilyParam d) :=
  mesh_pair_computable (decodeSecond_computable.comp (meshPayload_computable d))
    decodeSecond_computable

private theorem meshComplexityParam_computable (d : ℕ) :
    Computable (meshComplexityParam d) :=
  mesh_pair_computable
    (mesh_pair_computable (natBits_computable.comp (meshBound_computable 0))
      (meshCondition_computable d))
    decodeSecond_computable

private theorem meshSample_computable (d i : ℕ) :
    Computable (fun n : ℕ => fwSample n d i) := by
  have hn : Computable (fun n : ℕ => n) := Computable.id
  have hadd := Computable₂.comp Primrec.nat_add.to_comp hn (Computable.const d)
  have hsub := Computable₂.comp Primrec.nat_sub.to_comp hadd (Computable.const 1)
  have hdiv := Computable₂.comp Primrec.nat_div.to_comp hsub (Computable.const d)
  have hmul := Computable₂.comp Primrec.nat_mul.to_comp (Computable.const (i+1)) hdiv
  have hgap := Computable₂.comp Primrec.nat_sub.to_comp hn hmul
  exact (Computable₂.comp Primrec.nat_sub.to_comp hn hgap).of_eq
    (fun n => by unfold fwSample; omega)

private theorem meshNumerals_key (n B : ℕ) (bs : List ℕ) (w w' : BitString) :
    meshNumerals (pairCode (fwMeshAdvice B bs w w') (natBits n)) =
      (B :: bs).foldr (fun b u => pairCode (natBits b) u) (pairCode w w') := by
  simp only [meshNumerals, fwMeshAdvice, dyadicProfileAdvice,
    decodeFirst_pairCode, decodeSecond_pairCode]

private theorem meshPayload_key (d n B : ℕ) (bs : List ℕ) (w w' : BitString)
    (hbs : bs.length = d) :
    meshPayload d (pairCode (fwMeshAdvice B bs w w') (natBits n)) =
      pairCode w w' := by
  have hlen : (B :: bs).length = d+1 := by simp [hbs]
  unfold meshPayload
  rw [meshNumerals_key, ← hlen, meshDrop_fold_length]

private theorem meshCondition_key (d n B : ℕ) (bs : List ℕ) (w w' : BitString)
    (hbs : bs.length = d) :
    meshCondition d (pairCode (fwMeshAdvice B bs w w') (natBits n)) = w := by
  unfold meshCondition
  rw [meshPayload_key d n B bs w w' hbs, decodeFirst_pairCode]

private theorem meshBound_zero_key (n B : ℕ) (bs : List ℕ) (w w' : BitString) :
    meshBound 0 (pairCode (fwMeshAdvice B bs w w') (natBits n)) = B := by
  unfold meshBound
  rw [meshNumerals_key, List.foldr_cons, meshDrop, decodeFirst_pairCode]
  exact decodeBits_natBits B

private theorem meshBound_sample_key (n B i : ℕ) (bs : List ℕ) (w w' : BitString)
    (hi : i < bs.length) :
    meshBound (i+1) (pairCode (fwMeshAdvice B bs w w') (natBits n)) =
      bs.getD i 0 := by
  unfold meshBound
  rw [meshNumerals_key]
  exact mesh_budget_fold (i+1) (B :: bs) (pairCode w w')
    (by simp only [List.length_cons]; omega)

private theorem meshScale_key (n B : ℕ) (bs : List ℕ) (w w' : BitString) :
    meshScale (pairCode (fwMeshAdvice B bs w w') (natBits n)) = n := by
  unfold meshScale
  rw [decodeSecond_pairCode]
  exact decodeBits_natBits n

private theorem meshFamilyParam_key (d n B : ℕ) (bs : List ℕ) (w w' : BitString)
    (hbs : bs.length = d) :
    meshFamilyParam d (pairCode (fwMeshAdvice B bs w w') (natBits n)) =
      pairCode w' (natBits n) := by
  unfold meshFamilyParam
  rw [meshPayload_key d n B bs w w' hbs]
  simp only [decodeSecond_pairCode]

private theorem meshComplexityParam_key (d n B : ℕ)
    (bs : List ℕ) (w w' : BitString) (hbs : bs.length = d) :
    meshComplexityParam d (pairCode (fwMeshAdvice B bs w w') (natBits n)) =
      pairCode (pairCode (natBits B) w) (natBits n) := by
  unfold meshComplexityParam
  rw [meshBound_zero_key, meshCondition_key d n B bs w w' hbs,
    decodeSecond_pairCode]

private def meshSampleCondition (d i : ℕ) (q : BitString × BitString) :
    BitString :=
  pairCode (meshCondition d q.1)
    (dyadicCoarseWordDecoder
      (pairCode (natBits (fwSample (meshScale q.1) d i)) q.2))

private theorem meshSampleCondition_computable (d i : ℕ) :
    Computable (meshSampleCondition d i) := by
  have hk : Computable (@Prod.fst BitString BitString) := Computable.fst
  have hz : Computable (@Prod.snd BitString BitString) := Computable.snd
  have hn := (meshScale_computable.comp hk)
  have hm := (meshSample_computable d i).comp hn
  have hcoarse := dyadicCoarseWordDecoder_computable.comp
    (mesh_pair_computable (natBits_computable.comp hm) hz)
  exact mesh_pair_computable ((meshCondition_computable d).comp hk) hcoarse

private def meshSampleTest (A : Set ℕ) (d i : ℕ)
    (q : BitString × BitString) : Prop :=
  oraclePrefixComplexityNat A q.2 (meshSampleCondition d i q) ≤
    meshBound (i+1) q.1

private theorem mesh_sample_test_re (A : Set ℕ) (d i : ℕ) :
    IsREIn A (meshSampleTest A d i) :=
  complexity_bound_isREIn A _ _ _
    Computable.snd (meshSampleCondition_computable d i)
    ((meshBound_computable (i+1)).comp Computable.fst)

private theorem mesh_sample_test_cell (A : Set ℕ) (d n B i : ℕ)
    (bs : List ℕ) (w w' : BitString) (Q : DyadicCellCode)
    (hbs : bs.length = d) (hi : i < d) :
    meshSampleTest A d i
      (pairCode (fwMeshAdvice B bs w w') (natBits n), dyadicCellWord n Q) ↔
      oraclePrefixComplexityNat A (dyadicCellWord n Q)
        (pairCode w (dyadicCellWord (fwSample n d i)
          (dyadicAncestorAddress (fwSample n d i) n Q))) ≤ bs.getD i 0 := by
  have hi' : i < bs.length := by rw [hbs]; exact hi
  unfold meshSampleTest meshSampleCondition
  simp only [meshCondition_key d n B bs w w' hbs, meshScale_key,
    meshBound_sample_key n B i bs w w' hi', dyadicCoarseWordDecoder_cell]

private theorem mesh_finite_all_re {X : Type*} [Primcodable X]
    (A : Set ℕ) (F : ℕ → X → Prop)
    (hF : ∀ i, IsREIn A (F i)) (d : ℕ) :
    IsREIn A (fun x => ∀ i < d, F i x) := by
  induction d with
  | zero =>
    have hc : Computable (fun _ : X => (0 : ℕ)) := Computable.const 0
    refine ⟨fun _ => Part.some 0, hc.partrecIn, ?_⟩
    intro x
    simp
  | succ d ih =>
    obtain ⟨f, hf, hdom⟩ := ih.and (hF d)
    refine ⟨f, hf, fun x => ?_⟩
    rw [← hdom x]
    constructor
    · intro h
      exact ⟨fun i hi => h i (by omega), h d (by omega)⟩
    · rintro ⟨h, hd⟩ i hi
      by_cases he : i = d
      · subst i
        exact hd
      · exact h i (by omega)

open Classical

/-- A single oracle-enumerable relation enumerates exactly the cell words
of the filtered subfamily of an already normalized family `P`, given
canonical mesh advice with `bs.length = d` and the fine scale. The filter
retains precisely the cells satisfying the fine-word budget and all sampled
ancestor-conditioned budgets. The theorem does not assert normalization of
an arbitrary signed-address family (whose negative coordinates may be
clamped by `dyadicCellWord`), nor exact enumeration of this filtered family
on malformed keys. The finite family is a correctness specification, not
part of the advice. This is the enumeration step of Csörnyei–Stull,
Propositions 3.4 and 3.6, in the sampled fixed-window proof of Theorem 3.7,
(14). -/
theorem fw_mesh_enumeration
    (A : Set ℕ) (R : BitString → BitString → Prop)
    (hR : IsUniformlyEnumerableFamily A R) (d : ℕ) :
    ∃ S : BitString → BitString → Prop,
      IsUniformlyEnumerableFamily A S ∧
      ∀ (n B : ℕ) (bs : List ℕ) (w w' : BitString)
        (P : Finset DyadicCellCode),
        bs.length = d → IsNormalizedDyadicFamily n P →
        EnumeratesDyadicFamily R n w' P →
        EnumeratesDyadicFamily S n (fwMeshAdvice B bs w w')
          (P.filter (fwMeshAccepted A n d B bs w)) := by
  let S : BitString → BitString → Prop := fun key z =>
    R (meshFamilyParam d key) z ∧
      dyadicCellComplexityRelationPacked A (meshComplexityParam d key) z ∧
      ∀ i < d, meshSampleTest A d i (key, z)
  have hS : IsUniformlyEnumerableFamily A S := by
    have hargsR : Computable (fun q : BitString × BitString =>
        (meshFamilyParam d q.1, q.2)) :=
      ((meshFamilyParam_computable d).comp Computable.fst).pair Computable.snd
    have hargsK : Computable (fun q : BitString × BitString =>
        (meshComplexityParam d q.1, q.2)) :=
      ((meshComplexityParam_computable d).comp Computable.fst).pair Computable.snd
    have hr : IsREIn A (fun q : BitString × BitString => R q.1 q.2) := hR
    have hk : IsREIn A (fun q : BitString × BitString =>
        dyadicCellComplexityRelationPacked A q.1 q.2) :=
      dyadicCellComplexityRelation_uniformlyRE A
    have hsamples := mesh_finite_all_re A
      (fun i => meshSampleTest A d i) (mesh_sample_test_re A d) d
    change IsREIn A (fun q : BitString × BitString => S q.1 q.2)
    exact (hr.comp hargsR.computableIn).and
      ((hk.comp hargsK.computableIn).and hsamples)
  refine ⟨S, hS, ?_⟩
  intro n B bs w w' P hbs hnorm hEnum z
  have hF := enumeratesDyadicCellComplexityFiber A B n w
  constructor
  · intro hz
    obtain ⟨hRz, hKz, hs⟩ := hz
    rw [meshFamilyParam_key d n B bs w w' hbs] at hRz
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp ((hEnum z).mp hRz)
    rw [meshComplexityParam_key d n B bs w w' hbs] at hKz
    obtain ⟨T, hT, he⟩ := Finset.mem_image.mp ((hF (dyadicCellWord n Q)).mp hKz)
    have hT' := (mem_dyadicCellComplexityFiber A B n w T).mp hT
    have heq : T = Q :=
      ((dyadicCellWord_eq_iff n n T Q
        (fun i => (hT'.1 i).1) (fun i => (hnorm Q hQ i).1)).mp he).2
    subst T
    refine Finset.mem_image.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQ, ?_⟩, rfl⟩
    refine ⟨hT'.2, ?_⟩
    intro i hi
    exact (mesh_sample_test_cell A d n B i bs w w' Q hbs hi).mp (hs i hi)
  · intro hz
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hQP, htests⟩ := Finset.mem_filter.mp hQ
    have hmem : Q ∈ dyadicCellComplexityFiber A B n w :=
      (mem_dyadicCellComplexityFiber A B n w Q).mpr ⟨hnorm Q hQP, htests.1⟩
    change R (meshFamilyParam d (pairCode (fwMeshAdvice B bs w w') (natBits n)))
        (dyadicCellWord n Q) ∧
      dyadicCellComplexityRelationPacked A
        (meshComplexityParam d (pairCode (fwMeshAdvice B bs w w') (natBits n)))
        (dyadicCellWord n Q) ∧
      (∀ i < d, meshSampleTest A d i
        (pairCode (fwMeshAdvice B bs w w') (natBits n), dyadicCellWord n Q))
    refine ⟨?_, ?_, ?_⟩
    · rw [meshFamilyParam_key d n B bs w w' hbs]
      exact (hEnum _).mpr (Finset.mem_image.mpr ⟨Q, hQP, rfl⟩)
    · rw [meshComplexityParam_key d n B bs w w' hbs]
      exact (hF _).mpr (Finset.mem_image.mpr ⟨Q, hmem, rfl⟩)
    · intro i hi
      exact (mesh_sample_test_cell A d n B i bs w w' Q hbs hi).mpr
        (htests.2 i hi)

private theorem mesh_log_one_le (n : ℕ) : 1 ≤ windowLog n := by
  unfold windowLog
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
    (by linarith only [Nat.cast_nonneg (α := ℝ) n])

private theorem mesh_prepend_computable :
    Computable (fun p : (ℕ × BitString) × BitString =>
      pairCode (natBits p.1.1) p.1.2) := by
  have hb : Computable (fun p : (ℕ × BitString) × BitString => p.1.1) :=
    Computable.fst.comp Computable.fst
  have hu : Computable (fun p : (ℕ × BitString) × BitString => p.1.2) :=
    Computable.snd.comp Computable.fst
  exact mesh_pair_computable (natBits_computable.comp hb) hu

/-- For a fixed number of budgets, each bounded linearly in the fine
precision, the mesh advice costs only a logarithmic increment over
the conditional complexity of the original enumeration advice given w.
Neither w nor w' is charged by its literal length. Csörnyei–Stull,
Propositions 3.4 and 3.6, finite-profile advice for Theorem 3.7, (14). -/
theorem fw_mesh_advice_cost
    (A : Set ℕ) (d : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (n B : ℕ) (bs : List ℕ) (w w' : BitString),
      bs.length = d →
      (B : ℝ) ≤ L * ((n : ℝ)+2) →
      (∀ b ∈ bs, (b : ℝ) ≤ L * ((n : ℝ)+2)) →
      (oraclePrefixComplexityNat A (fwMeshAdvice B bs w w') w : ℝ) ≤
        (oraclePrefixComplexityNat A w' w : ℝ) + c * windowLog n := by
  have hp : Computable₂ (fun u v : BitString => pairCode v u) :=
    mesh_pair_computable
      (Computable.snd : Computable (@Prod.snd BitString BitString))
      (Computable.fst : Computable (@Prod.fst BitString BitString))
  obtain ⟨c₀, hpair⟩ := oracle_output_condition_map_le A
    (fun u v : BitString => pairCode v u) hp
  obtain ⟨C, hC, hprepend⟩ := oracle_output_parameter_condition_map_le A
    (fun b u (_ : BitString) => pairCode (natBits b) u) mesh_prepend_computable
  have hlogL : 0 ≤ Real.logb 2 (L+1) :=
    Real.logb_nonneg (by norm_num) (by linarith only [hL])
  let D : ℝ := 2 + 2 * Real.logb 2 (L+1) + C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let E : ℝ := (c₀ : ℝ) + 2 * Real.logb 2 (((d+1 : ℕ) : ℝ)+2) + C
  have hlogHeader : 0 ≤ Real.logb 2 (((d+1 : ℕ) : ℝ)+2) :=
    Real.logb_nonneg (by norm_num)
      (by linarith only [Nat.cast_nonneg (α := ℝ) (d+1)])
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨((d+1 : ℕ) : ℝ) * D + E, by positivity, ?_⟩
  intro n B bs w w' hbs hB hbudgets
  have hlogn := mesh_log_one_le n
  have hnum : ∀ b : ℕ, (b : ℝ) ≤ L * ((n : ℝ)+2) →
      2 * Real.logb 2 ((b : ℝ)+2) + C ≤ D * windowLog n := by
    intro b hb
    have hn : (2 : ℝ) ≤ (n : ℝ)+2 := by
      linarith only [Nat.cast_nonneg (α := ℝ) n]
    have hlog : Real.logb 2 ((b : ℝ)+2) ≤
        Real.logb 2 (L+1) + windowLog n := by
      calc
        _ ≤ Real.logb 2 ((L+1)*((n : ℝ)+2)) := by
          apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
          nlinarith only [hb, hn]
        _ = _ := by
          unfold windowLog
          exact Real.logb_mul (by positivity) (by positivity)
    have hmul := mul_nonneg
      (show 0 ≤ 2 * Real.logb 2 (L+1) + C by positivity)
      (sub_nonneg.mpr hlogn)
    dsimp only [D]
    nlinarith only [hlog, hmul]
  have hbase : (oraclePrefixComplexityNat A (pairCode w w') w : ℝ) ≤
      (oraclePrefixComplexityNat A w' w : ℝ) + (c₀ : ℝ) := by
    exact_mod_cast hpair w' w
  have hfold : ∀ us : List ℕ,
      (∀ b ∈ us, (b : ℝ) ≤ L * ((n : ℝ)+2)) →
      (oraclePrefixComplexityNat A
        (us.foldr (fun b u => pairCode (natBits b) u) (pairCode w w')) w : ℝ) ≤
        (oraclePrefixComplexityNat A w' w : ℝ) + (c₀ : ℝ) +
          (us.length : ℝ) * (D * windowLog n) := by
    intro us
    induction us with
    | nil =>
      intro _
      simpa only [List.foldr_nil, List.length_nil, Nat.cast_zero, zero_mul, add_zero]
        using hbase
    | cons b us ih =>
      intro hu
      have hb := hnum b (hu b (by simp))
      have ht := ih (fun a ha => hu a (List.mem_cons_of_mem b ha))
      have hstep := hprepend b
        (us.foldr (fun a u => pairCode (natBits a) u) (pairCode w w')) w
      simp only [List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [add_mul, one_mul]
      linarith only [hb, ht, hstep]
  have hall : ∀ b ∈ B :: bs, (b : ℝ) ≤ L * ((n : ℝ)+2) := by
    intro b hb
    rcases List.mem_cons.mp hb with he | he
    · subst b
      exact hB
    · exact hbudgets b he
  have hlen : (B :: bs).length = d+1 := by simp [hbs]
  have hbody := hfold (B :: bs) hall
  rw [hlen] at hbody
  have hheader := hprepend (d+1)
    ((B :: bs).foldr (fun b u => pairCode (natBits b) u) (pairCode w w')) w
  have hmain : (oraclePrefixComplexityNat A (fwMeshAdvice B bs w w') w : ℝ) ≤
      (oraclePrefixComplexityNat A w' w : ℝ) +
        ((d+1 : ℕ) : ℝ) * (D * windowLog n) + E := by
    unfold fwMeshAdvice dyadicProfileAdvice
    rw [hlen]
    dsimp only [E]
    linarith only [hbody, hheader]
  have hEabs : E ≤ E * windowLog n := by
    calc
      E = E * 1 := by ring
      _ ≤ E * windowLog n := mul_le_mul_of_nonneg_left hlogn hE
  have heq : (((d+1 : ℕ) : ℝ) * D + E) * windowLog n =
      ((d+1 : ℕ) : ℝ) * (D * windowLog n) + E * windowLog n := by ring
  rw [heq]
  linarith only [hmain, hEabs]

end
end Kolmogorov.PointToSet
