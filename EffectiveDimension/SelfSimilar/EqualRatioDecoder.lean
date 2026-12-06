/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.EqualRatioGeometry
import KolmogorovMathlib.PointToSet.ComputableMetric.Presentation
import KolmogorovMathlib.Foundation.UnboundedSearch
import KolmogorovMathlib.Entropy.Codes.Alphabet
import KolmogorovMathlib.Oracle.PrefixComplexity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative rational evaluation of equal-ratio affine systems

A constant rational ideal-point name has a uniformly computable
oracle-program index. Evaluation of a represented affine generator
on such a name is therefore a total relative computation.
The geometric stopping depth and nearby-word family are rational.

Lutz–Mayordomo, SIAM Journal on Computing 38 (2008),
Theorem 4.6.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology Computability ENNReal BigOperators

/-- An equal-ratio system is represented relative to one oracle
when its rational ideal metric and all generator maps are
represented relative to that oracle.
Lutz–Mayordomo (2008), Theorem 4.6, effective similarities. -/
def EqualRatioRepresentedIFSIn {n k : ℕ}
    (A : Set ℕ) (S : EqualRatioAffineIFS n k) : Prop :=
  ComputablePresentationIn (euclideanPresentation n) A ∧
    ∀ i : Fin k,
      IsRepresentedMapIn (euclideanPresentation n)
        (euclideanPresentation n) A (S.step i)

/-- A rational ideal-point index is the existing primitive
recursive rational-vector index of the Euclidean presentation.
Lutz–Mayordomo (2008), Theorem 4.6, rational hubs. -/
def equalRatioRationalIndex {n : ℕ}
    (q : Fin n → ℚ) : ℕ :=
  decodeBits (rationalEuclideanVectorCode n q)

/-- Rational ideal-point indices can be computed from the
finite rational coordinate vector.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem equalRatioRationalIndex_computable (n : ℕ) :
    Computable (equalRatioRationalIndex (n := n)) :=
  decodeBits_computable.comp (rationalEuclideanVectorCode_computable n)

/-- The presentation center of a rational-vector index is the
rational point itself.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem equalRatioRationalIndex_center {n : ℕ}
    (q : Fin n → ℚ) :
    (euclideanPresentation n).ι (equalRatioRationalIndex q) =
      rationalEuclideanPoint q :=
  euclideanPresentation_rationalVectorCode_center n q

/-- Constant oracle programs have indices computable uniformly
from the value they return. This supplies the program-index
parameterization of a rational Cauchy name.
Lutz–Mayordomo (2008), Theorem 4.6, effective rational data. -/
private theorem equalRatio_constant_oracle_indices
    (A : Set ℕ) :
    ∃ c : ℕ → ℕ, Computable c ∧
      ∀ i p, oracleEval A (c i) p = Part.some i := by
  classical
  let c : ℕ → ℕ := fun i =>
    Encodable.encode (Nat.Partrec.Code.const i)
  refine ⟨c, (Primrec.encode.comp
    Nat.Partrec.Code.primrec_const).to_comp, ?_⟩
  intro i p
  have hs : ∀ t w, oracleStage A t (c i) p = some w → w = i := by
    intro t w hw
    unfold oracleStage at hw
    obtain ⟨r, _, hr⟩ := List.exists_of_findSome?_eq_some hw
    have hm := Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr hr)
    simpa only [c, Denumerable.ofNat_encode,
      Nat.Partrec.Code.eval_const, Part.mem_some_iff] using hm
  obtain ⟨j, hj⟩ := Nat.Partrec.Code.evaln_complete.mp
    (show i ∈ Nat.Partrec.Code.eval (Nat.Partrec.Code.const i)
      (Encodable.encode (([] : List ℕ), p)) by simp)
  have hex : ∃ t, oracleStage A t (c i) p = some i := by
    let t := Nat.pair 0 j + 1
    cases ht : oracleStage A t (c i) p with
    | none =>
      unfold oracleStage at ht
      have hn := List.findSome?_eq_none_iff.mp ht
        (Nat.pair 0 j)
        (List.mem_range.mpr (Nat.lt_succ_self _))
      simp only [c, Denumerable.ofNat_encode,
        Nat.unpair_pair, List.range_zero, List.map_nil] at hn
      have hj' := Option.mem_def.mp hj
      rw [hj'] at hn
      contradiction
    | some w =>
      have hw := hs t w ht
      subst w
      exact ⟨t, ht⟩
  apply Part.eq_some_iff.mpr
  change i ∈ Nat.rfindOpt (fun t => oracleStage A t (c i) p)
  apply (Nat.rfindOpt_mono (fun {a m n} hmn ha =>
    Option.mem_def.mpr (oracleStage_persistent A (c i) p a m n
      hmn (Option.mem_def.mp ha)))).mpr
  obtain ⟨t, ht⟩ := hex
  exact ⟨t, Option.mem_def.mpr ht⟩

/-- A constant rational ideal-point name has a uniformly
computable oracle program index and is valid at every precision.
Lutz–Mayordomo (2008), Theorem 4.6, represented-map evaluation. -/
theorem equalRatio_rational_name_index
    (A : Set ℕ) (n : ℕ) :
    ∃ e : (Fin n → ℚ) → ℕ, Computable e ∧
      ∀ (q : Fin n → ℚ) (p : ℕ),
        equalRatioRationalIndex q ∈ oracleEval A (e q) p := by
  obtain ⟨c, hc, hconst⟩ := equalRatio_constant_oracle_indices A
  refine ⟨fun q => c (equalRatioRationalIndex q),
    hc.comp (equalRatioRationalIndex_computable n), ?_⟩
  intro q p
  rw [hconst]
  exact Part.mem_some _

/-- A represented generator has a total rational evaluator on
rational ideal points, uniformly in the point and precision.
The evaluation is obtained from valid constant-name indices, not
from assuming that a partial evaluator halts on every program.
Lutz–Mayordomo (2008), Theorem 4.6, relative rational evaluation. -/
theorem equalRatio_generator_rational_evaluator
    {n k : ℕ} (A : Set ℕ) (S : EqualRatioAffineIFS n k)
    (hS : EqualRatioRepresentedIFSIn A S)
    (i : Fin k) :
    ∃ F : (Fin n → ℚ) × ℕ → (Fin n → ℚ),
      ComputableIn {charOracle A} F ∧
      ∀ (q : Fin n → ℚ) (p : ℕ),
        dist (rationalEuclideanPoint (F (q, p)))
          (S.step i (rationalEuclideanPoint q)) <
            dyadicRadius p := by
  obtain ⟨E, hE, hEval⟩ :=
    eval_computable_names_uniform
      (euclideanPresentation n) (euclideanPresentation n)
      A hS.1 (S.step i) (hS.2 i)
  obtain ⟨idx, hidx, hidx_spec⟩ := equalRatio_rational_name_index A n
  let args : (Fin n → ℚ) × ℕ → ℕ × ℕ :=
    fun z => (idx z.1, z.2)
  have hargs : ComputableIn {charOracle A} args :=
    (hidx.computableIn.comp ComputableIn.fst).pair ComputableIn.snd
  let P : (Fin n → ℚ) × ℕ →. ℕ := fun z => E (args z)
  have hP : PartrecIn {charOracle A} P := hE.comp hargs
  have hdom (z : (Fin n → ℚ) × ℕ) : (P z).Dom := by
    let q := z.1
    let a : ℕ → ℕ := fun _ => equalRatioRationalIndex q
    have ha : IsCauchyName (euclideanPresentation n)
        (rationalEuclideanPoint q) a := by
      intro p
      rw [show (euclideanPresentation n).ι (a p) =
        rationalEuclideanPoint q from equalRatioRationalIndex_center q]
      rw [dist_self]
      exact dyadicRadius_pos p
    have he : ∀ p, a p ∈ oracleEval A (idx q) p :=
      fun p => hidx_spec q p
    obtain ⟨j, hj, _⟩ :=
      hEval (rationalEuclideanPoint q) a (idx q) ha he z.2
    exact Part.dom_iff_mem.mpr ⟨j, hj⟩
  let val : (Fin n → ℚ) × ℕ → ℕ :=
    fun z => (P z).get (hdom z)
  have hval : ComputableIn {charOracle A} val :=
    PartrecIn.of_eq_tot hP (fun z => Part.get_mem (hdom z))
  let decode : ℕ → (Fin n → ℚ) := fun j =>
    (@Encodable.decode (Fin n → ℚ)
      (@Primcodable.toEncodable _ _) j).getD 0
  have hdecode : Computable decode :=
    Computable.option_getD Computable.decode (Computable.const 0)
  let F : (Fin n → ℚ) × ℕ → (Fin n → ℚ) :=
    fun z => decode (val z)
  refine ⟨F, hdecode.computableIn.comp hval, ?_⟩
  intro q p
  let a : ℕ → ℕ := fun _ => equalRatioRationalIndex q
  have ha : IsCauchyName (euclideanPresentation n)
      (rationalEuclideanPoint q) a := by
    intro t
    rw [show (euclideanPresentation n).ι (a t) =
      rationalEuclideanPoint q from equalRatioRationalIndex_center q]
    simp only [dist_self]
    exact dyadicRadius_pos t
  have he : ∀ t, a t ∈ oracleEval A (idx q) t :=
    hidx_spec q
  obtain ⟨j, hj, hdist⟩ :=
    hEval (rationalEuclideanPoint q) a (idx q) ha he p
  have hjval : val (q, p) = j :=
    Part.mem_unique (Part.get_mem (hdom (q, p))) hj
  have hcenter :
      (euclideanPresentation n).ι j = rationalEuclideanPoint (decode j) :=
    euclideanPresentation_center_rationalVector n j
  change dist (rationalEuclideanPoint (decode (val (q, p))))
      (S.step i (rationalEuclideanPoint q)) < dyadicRadius p
  rw [hjval, ← hcenter]
  exact hdist


/-- Every address prefix is one of the enumerated equal-length
words. Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem equalRatio_prefix_mem_words {k : ℕ}
    (T : ℕ → Fin k) (m : ℕ) :
    kAryPrefix T m ∈ equalRatioWords k m := by
  apply Finset.mem_image.mpr
  refine ⟨(fun j : Fin m => T j.val), Finset.mem_univ _, ?_⟩
  change List.ofFn (fun j : Fin m => T j.val) =
    (List.range m).map T
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_map, List.length_range]
  · intro t ht₁ ht₂
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]

/-- The stopped address prefix belongs to the nearby-word set
around any rational center within the dyadic accuracy radius.
Lutz–Mayordomo (2008), Theorem 4.6, finite overlap. -/
theorem equalRatio_code_prefix_nearby
    {n k : ℕ} (S : EqualRatioAffineIFS n k)
    (W : EqualRatioOSC S) (g : EqualRatioOSCGeometry S W)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : EqualRatioHubAccurate S W g hub)
    (T : ℕ → Fin k) (r : ℕ) (q : Fin n → ℚ)
    (hq : dist (rationalEuclideanPoint q)
      (equalRatioCodePoint S T) < dyadicRadius r) :
    kAryPrefix T (equalRatioScale S g.D g.D_ge_one r) ∈
      equalRatioNearbyWords S g hub r q := by
  let m := equalRatioScale S g.D g.D_ge_one r
  let w := kAryPrefix T m
  let x := equalRatioCodePoint S T
  let base := S.wordStep w (rationalEuclideanPoint g.q₀)
  let R := dyadicRadius r
  let c : ℝ := S.ratio
  have hwlen : w.length = m := kAryPrefix_length T m
  have hR : 0 < R := dyadicRadius_pos r
  have hc : 0 < c := by
    change (0 : ℝ) < (S.ratio : ℝ)
    exact_mod_cast S.ratio_pos
  have hpow : 0 ≤ c ^ m := (pow_pos hc _).le
  have haD : (g.a : ℝ) ≤ (g.D : ℝ) := by
    exact_mod_cast g.a_le_D
  have hstop : 4 * (g.D : ℝ) * c ^ m ≤ R := by
    have hs := equalRatioScale_spec S g.D g.D_ge_one r
    have hsReal :
        ((4 * g.D * S.ratio ^ m : ℚ) : ℝ) ≤
          (((2 : ℚ)⁻¹ ^ r : ℚ) : ℝ) := by
      exact_mod_cast hs
    simpa only [m, c, R, dyadicRadius, Rat.cast_mul,
      Rat.cast_ofNat, Rat.cast_pow, Rat.cast_inv] using hsReal
  have hAnchor :
      dist x base ≤ (g.D : ℝ) * c ^ m := by
    simpa only [x, base, w, c, hwlen] using
      g.codePoint_anchor_distance T m
  have hHub :
      dist base (rationalEuclideanPoint (hub w)) <
        ((g.a : ℝ) / 2) * c ^ m := by
    simpa only [base, c, hwlen, dist_comm] using hhub w
  have hHubSmall :
      ((g.a : ℝ) / 2) * c ^ m ≤ R / 8 := by
    have hm := mul_le_mul_of_nonneg_right haD hpow
    linarith only [hm, hstop]
  have hAnchorSmall : (g.D : ℝ) * c ^ m ≤ R / 4 := by
    linarith only [hstop]
  have ht₁ := dist_triangle (rationalEuclideanPoint q) x base
  have ht₂ := dist_triangle
    (rationalEuclideanPoint q) base (rationalEuclideanPoint (hub w))
  have hdist :
      dist (rationalEuclideanPoint q)
        (rationalEuclideanPoint (hub w)) < 2 * R := by
    change dist (rationalEuclideanPoint q) x < R at hq
    linarith only [hq, hAnchor, hHub, hHubSmall,
      hAnchorSmall, ht₁, ht₂, hR]
  have hSq :
      dist (rationalEuclideanPoint q)
        (rationalEuclideanPoint (hub w)) ^ 2 ≤
        (2 * R) ^ 2 :=
    (sq_le_sq₀ dist_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR.le)).mpr hdist.le
  have hRat :
      equalRatioSquaredDistance q (hub w) ≤
        (2 * ((2 : ℚ)⁻¹ ^ r)) ^ 2 := by
    have hcast :
        (equalRatioSquaredDistance q (hub w) : ℝ) ≤
          (((2 * ((2 : ℚ)⁻¹ ^ r)) ^ 2 : ℚ) : ℝ) := by
      rw [equalRatioSquaredDistance_eq]
      convert hSq using 1
      simp [R, dyadicRadius]
    exact_mod_cast hcast
  change w ∈ equalRatioNearbyWords S g hub r q
  exact Finset.mem_filter.mpr
    ⟨equalRatio_prefix_mem_words T m, hRat⟩

/-- The canonical finite list corresponding to the rational nearby
word set. Lutz–Mayordomo (2008), Theorem 4.6. -/
noncomputable def equalRatioNearbyList
    {n k : ℕ} (S : EqualRatioAffineIFS n k)
    {W : EqualRatioOSC S} (g : EqualRatioOSCGeometry S W)
    (hub : List (Fin k) → Fin n → ℚ)
    (r : ℕ) (q : Fin n → ℚ) : List (List (Fin k)) :=
  (equalRatioNearbyWords S g hub r q).toList

/-- The rank decoder returns none for out-of-range indices.
Lutz–Mayordomo (2008), Theorem 4.6, finite list decoding. -/
noncomputable def equalRatioNearbyDecoder
    {n k : ℕ} (S : EqualRatioAffineIFS n k)
    {W : EqualRatioOSC S} (g : EqualRatioOSCGeometry S W)
    (hub : List (Fin k) → Fin n → ℚ)
    (r : ℕ) (q : Fin n → ℚ) (e : ℕ) :
    Option (List (Fin k)) :=
  (equalRatioNearbyList S g hub r q)[e]?

/-- A nearby word is decoded at some rank strictly below the
number of candidates. Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem equalRatioNearbyDecoder_complete
    {n k : ℕ} (S : EqualRatioAffineIFS n k)
    {W : EqualRatioOSC S} (g : EqualRatioOSCGeometry S W)
    (hub : List (Fin k) → Fin n → ℚ)
    (r : ℕ) (q : Fin n → ℚ)
    {w : List (Fin k)}
    (hw : w ∈ equalRatioNearbyWords S g hub r q) :
    ∃ e : ℕ, e < (equalRatioNearbyWords S g hub r q).card ∧
      equalRatioNearbyDecoder S g hub r q e = some w := by
  let L := equalRatioNearbyList S g hub r q
  have hL : w ∈ L := by
    simpa [L, equalRatioNearbyList] using hw
  let e := L.idxOf w
  have he : e < L.length := List.idxOf_lt_length_iff.mpr hL
  refine ⟨e, ?_, ?_⟩
  · simpa [e, L, equalRatioNearbyList] using he
  · exact List.getElem?_idxOf hL

/-- The geometric overlap constant bounds the decoding rank
before the address and precision are chosen.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem equalRatioCodePrefix_rank_uniform
    {n k : ℕ}
    (S : EqualRatioAffineIFS n k) (W : EqualRatioOSC S)
    (g : EqualRatioOSCGeometry S W) :
    ∃ Γ : ℕ, 0 < Γ ∧
      ∀ hub : List (Fin k) → Fin n → ℚ,
        EqualRatioHubAccurate S W g hub →
        ∀ (T : ℕ → Fin k) (r : ℕ) (q : Fin n → ℚ),
          dist (rationalEuclideanPoint q)
            (equalRatioCodePoint S T) < dyadicRadius r →
          ∃ e < Γ,
            equalRatioNearbyDecoder S g hub r q e =
              some (kAryPrefix T (equalRatioScale S g.D g.D_ge_one r)) := by
  obtain ⟨Γ, hΓ, hbound⟩ :=
    equalRatio_nearby_bound_uniform S W g
  refine ⟨Γ, hΓ, ?_⟩
  intro hub hhub T r q hq
  have hw := equalRatio_code_prefix_nearby S W g hub hhub T r q hq
  obtain ⟨e, he, hdecode⟩ :=
    equalRatioNearbyDecoder_complete S g hub r q hw
  exact ⟨e, he.trans (hbound hub hhub r q), hdecode⟩



/-- A finite family of relative total algorithms can be evaluated
uniformly in its finite index. This is the finite-choice principle
for rational generator computations.
Lutz–Mayordomo (2008), Theorem 4.6, finite effective IFS. -/
private theorem equalRatio_relative_list_ofFn
    {O : Set (ℕ →. ℕ)}
    {α β : Type*} [Primcodable α] [Primcodable β] :
    ∀ (k : ℕ) (f : Fin k → α → β),
      (∀ i, ComputableIn O (f i)) →
      ComputableIn O
        (fun a : α => List.ofFn (fun i : Fin k => f i a)) := by
  intro k
  induction k with
  | zero =>
      intro f hf
      simpa only [List.ofFn_zero] using
        ((Computable.const ([] : List β)).computableIn (O := O))
  | succ k ih =>
      intro f hf
      have hhead : ComputableIn O (f 0) := hf 0
      have htail :
          ComputableIn O
            (fun a : α => List.ofFn
              (fun i : Fin k => f i.succ a)) :=
        ih (fun i : Fin k => f i.succ) (fun i => hf i.succ)
      have hcons :
          ComputableIn O (fun a : α =>
            f 0 a :: List.ofFn (fun i : Fin k => f i.succ a)) :=
        Computable.list_cons.computableIn₂.comp hhead htail
      simpa only [List.ofFn_succ] using hcons

/-- A total relative algorithm with a finite family of branches
is a single relative algorithm in the branch index and input.
Lutz–Mayordomo (2008), Theorem 4.6, finite generator families. -/
private theorem equalRatio_relative_finite_choice
    {O : Set (ℕ →. ℕ)}
    {α β : Type*} [Primcodable α] [Primcodable β]
    [Inhabited β]
    (k : ℕ) (f : Fin k → α → β)
    (hf : ∀ i, ComputableIn O (f i)) :
    ComputableIn O (fun z : Fin k × α => f z.1 z.2) := by
  have hlist :
      ComputableIn O
        (fun z : Fin k × α =>
          List.ofFn (fun i : Fin k => f i z.2)) :=
    (equalRatio_relative_list_ofFn k f hf).comp ComputableIn.snd
  have hidx :
      ComputableIn O
        (fun z : Fin k × α => z.1.val) :=
    (Primrec.fin_val.to_comp.computableIn).comp ComputableIn.fst
  have hget :
      ComputableIn O
        (fun z : Fin k × α =>
          (List.ofFn (fun i : Fin k => f i z.2)).getD
            z.1.val default) :=
    (Primrec.list_getD (default : β)).to_comp.computableIn₂.comp
      hlist hidx
  refine hget.of_eq ?_
  intro ⟨i, a⟩
  have hbound :
      i.val < (List.ofFn (fun j : Fin k => f j a)).length := by
    simp
  rw [List.getD_eq_getElem
    (List.ofFn (fun j : Fin k => f j a)) (default : β) hbound]
  simp only [List.getElem_ofFn]

/-- For a finite represented family, one total oracle program
evaluates every generator at every rational input and precision.
The finite index is supplied as part of the input.
Lutz–Mayordomo (2008), Theorem 4.6, effective similarities. -/
theorem equalRatio_generator_family_evaluator
    {n k : ℕ} (A : Set ℕ) (S : EqualRatioAffineIFS n k)
    (hS : EqualRatioRepresentedIFSIn A S) :
    ∃ F : Fin k × ((Fin n → ℚ) × ℕ) → (Fin n → ℚ),
      ComputableIn {charOracle A} F ∧
      ∀ (i : Fin k) (q : Fin n → ℚ) (p : ℕ),
        dist (rationalEuclideanPoint (F (i, (q, p))))
          (S.step i (rationalEuclideanPoint q)) <
            dyadicRadius p := by
  classical
  have hChoose (i : Fin k) :
      ∃ F : (Fin n → ℚ) × ℕ → (Fin n → ℚ),
        ComputableIn {charOracle A} F ∧
        ∀ (q : Fin n → ℚ) (p : ℕ),
          dist (rationalEuclideanPoint (F (q, p)))
            (S.step i (rationalEuclideanPoint q)) <
              dyadicRadius p :=
    equalRatio_generator_rational_evaluator A S hS i
  let f : Fin k → ((Fin n → ℚ) × ℕ) → (Fin n → ℚ) :=
    fun i => Classical.choose (hChoose i)
  have hf : ∀ i, ComputableIn {charOracle A} (f i) :=
    fun i => (Classical.choose_spec (hChoose i)).1
  have huniform :
      ComputableIn {charOracle A}
        (fun z : Fin k × ((Fin n → ℚ) × ℕ) => f z.1 z.2) :=
    equalRatio_relative_finite_choice k f hf
  refine ⟨fun z => f z.1 z.2, huniform, ?_⟩
  intro i q p
  exact (Classical.choose_spec (hChoose i)).2 q p

/-- A finite word is evaluated from right to left at a rational
starting point, using one chosen dyadic precision for each step.
Lutz–Mayordomo (2008), Theorem 4.6, finite compositions. -/
def equalRatioApproximateWord {n k : ℕ}
    (F : Fin k × ((Fin n → ℚ) × ℕ) → (Fin n → ℚ))
    (q₀ : Fin n → ℚ) (w : List (Fin k)) (p : ℕ) :
    Fin n → ℚ :=
  w.foldr (fun i acc => F (i, (acc, p))) q₀

/-- Errors in a finite approximate word composition are bounded
by its length times the single-step dyadic error.
Lutz–Mayordomo (2008), Theorem 4.6, contraction estimate. -/
theorem equalRatioApproximateWord_distance
    {n k : ℕ} (S : EqualRatioAffineIFS n k)
    (F : Fin k × ((Fin n → ℚ) × ℕ) → (Fin n → ℚ))
    (hF : ∀ (i : Fin k) (q : Fin n → ℚ) (p : ℕ),
      dist (rationalEuclideanPoint (F (i, (q, p))))
        (S.step i (rationalEuclideanPoint q)) < dyadicRadius p)
    (q₀ : Fin n → ℚ) (w : List (Fin k)) (p : ℕ) :
    dist (rationalEuclideanPoint (equalRatioApproximateWord F q₀ w p))
      (S.wordStep w (rationalEuclideanPoint q₀)) ≤
      (w.length : ℝ) * dyadicRadius p := by
  induction w with
  | nil =>
      simp [equalRatioApproximateWord, S.wordStep_nil]
  | cons i w ih =>
      let q := equalRatioApproximateWord F q₀ w p
      let R := dyadicRadius p
      have hstep :
          dist (rationalEuclideanPoint (F (i, (q, p))))
            (S.step i (rationalEuclideanPoint q)) < R :=
        hF i q p
      have hcontract :
          dist (S.step i (rationalEuclideanPoint q))
            (S.step i (S.wordStep w (rationalEuclideanPoint q₀))) =
            (S.ratio : ℝ) *
              dist (rationalEuclideanPoint q)
                (S.wordStep w (rationalEuclideanPoint q₀)) :=
        S.step_dist i _ _
      have hratio_nonneg : 0 ≤ (S.ratio : ℝ) := by
        exact_mod_cast S.ratio_pos.le
      have hratio_le : (S.ratio : ℝ) ≤ 1 := by
        exact_mod_cast S.ratio_lt_one.le
      have hR : 0 ≤ R := (dyadicRadius_pos p).le
      have hih :
          dist (rationalEuclideanPoint q)
            (S.wordStep w (rationalEuclideanPoint q₀)) ≤
              (w.length : ℝ) * R := by
        simpa only [q, R] using ih
      have hsize : 0 ≤ (w.length : ℝ) * R :=
        mul_nonneg (Nat.cast_nonneg _) hR
      have hmul :=
        mul_le_mul_of_nonneg_left hih hratio_nonneg
      have hratio :=
        mul_le_mul_of_nonneg_right hratio_le hsize
      change
        dist (rationalEuclideanPoint (F (i, (q, p))))
          (S.step i (S.wordStep w (rationalEuclideanPoint q₀))) ≤
            ((i :: w).length : ℝ) * R
      calc
        dist (rationalEuclideanPoint (F (i, (q, p))))
            (S.step i (S.wordStep w (rationalEuclideanPoint q₀))) ≤
          dist (rationalEuclideanPoint (F (i, (q, p))))
            (S.step i (rationalEuclideanPoint q)) +
          dist (S.step i (rationalEuclideanPoint q))
            (S.step i (S.wordStep w (rationalEuclideanPoint q₀))) :=
          dist_triangle _ _ _
        _ ≤ R + (w.length : ℝ) * R := by
          rw [hcontract]
          linarith only [hstep, hmul, hratio]
        _ = ((i :: w).length : ℝ) * R := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring



/-- Finite word evaluation by a relative rational step function
is a single total oracle computation of both the word and its
precision parameter.
Lutz–Mayordomo (2008), Theorem 4.6, word-image evaluation. -/
theorem equalRatioApproximateWord_computable
    {n k : ℕ} (A : Set ℕ)
    (F : Fin k × ((Fin n → ℚ) × ℕ) → (Fin n → ℚ))
    (hF : ComputableIn {charOracle A} F)
    (q₀ : Fin n → ℚ) (i₀ : Fin k) :
    ComputableIn {charOracle A}
      (fun z : List (Fin k) × ℕ =>
        equalRatioApproximateWord F q₀ z.1 z.2) := by
  let α := Fin k
  let β := Fin n → ℚ
  let Z := List α × ℕ
  let Step := Z × (ℕ × β)
  let reverse : Step → List α := fun z => z.1.1.reverse
  let index : Step → ℕ := fun z => z.2.1
  let value : Step → β := fun z => z.2.2
  let prec : Step → ℕ := fun z => z.1.2
  have hreverse : Computable reverse := by
    have hf : Computable (fun z : Step => z.1) :=
      Computable.fst
    have hg : Computable (fun z : Step => z.1.1) :=
      Computable.fst.comp hf
    exact Computable.list_reverse.comp hg
  have hindex : Computable index := by
    have hf : Computable (fun z : Step => z.2) :=
      Computable.snd
    exact Computable.fst.comp hf
  have hvalue : Computable value := by
    have hf : Computable (fun z : Step => z.2) :=
      Computable.snd
    exact Computable.snd.comp hf
  have hprec : Computable prec := by
    have hf : Computable (fun z : Step => z.1) :=
      Computable.fst
    exact Computable.snd.comp hf
  have hletter :
      ComputableIn {charOracle A}
        (fun z : Step => (reverse z).getD (index z) i₀) :=
    (Primrec.list_getD i₀).to_comp.computableIn₂.comp
      hreverse.computableIn hindex.computableIn
  have hargs :
      ComputableIn {charOracle A}
        (fun z : Step =>
          ((reverse z).getD (index z) i₀, (value z, prec z))) :=
    hletter.pair (hvalue.computableIn.pair hprec.computableIn)
  have hstep :
      ComputableIn₂ {charOracle A}
        (fun z : Z => fun v : ℕ × β =>
          F (((z.1.reverse).getD v.1 i₀), (v.2, z.2))) :=
    (hF.comp hargs).to₂
  have hcount :
      ComputableIn {charOracle A}
        (fun z : Z => z.1.length) := by
    have hfirst : Computable (fun z : Z => z.1) :=
      Computable.fst
    exact (Computable.list_length.comp hfirst).computableIn
  let E : Z → β := fun z =>
    Nat.rec (motive := fun _ => β) q₀
      (fun j v => F ((z.1.reverse).getD j i₀, (v, z.2)))
      z.1.length
  have hE : ComputableIn {charOracle A} E := by
    exact ComputableIn.nat_rec hcount
      (ComputableIn.const q₀) hstep
  have hiterate (l : List α) (p t : ℕ) (ht : t ≤ l.length) :
      Nat.rec (motive := fun _ => β) q₀
        (fun j v => F (l.getD j i₀, (v, p))) t =
      (l.take t).foldl (fun v i => F (i, (v, p))) q₀ := by
    induction t with
    | zero => simp
    | succ t ih =>
        have hlt : t < l.length := by omega
        have hle : t ≤ l.length := hlt.le
        have hh := ih hle
        have hcat := List.take_concat_get' l t hlt
        change
          F (l.getD t i₀,
            (Nat.rec (motive := fun _ => β) q₀
              (fun j v => F (l.getD j i₀, (v, p))) t, p)) =
          (l.take (t + 1)).foldl
            (fun v i => F (i, (v, p))) q₀
        rw [← hcat, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [← hh, List.getD_eq_getElem l i₀ hlt]
  refine hE.of_eq ?_
  intro z
  have ht : z.1.length ≤ z.1.reverse.length := by simp
  have hh := hiterate z.1.reverse z.2 z.1.length ht
  have hlen : z.1.reverse.length = z.1.length :=
    List.length_reverse
  have htake : (z.1.reverse).take z.1.length = z.1.reverse := by
    rw [← hlen]
    exact List.take_length
  rw [htake, List.foldl_reverse] at hh
  simpa only [E, equalRatioApproximateWord] using hh



/-- A uniform error barrier for approximate word evaluation.
If one application has error below the available contraction
margin, every finite composition stays inside the same bound.
Lutz–Mayordomo (2008), Theorem 4.6, contraction estimates. -/
private theorem equalRatioApproximateWord_error_barrier
    {n k : ℕ} (S : EqualRatioAffineIFS n k)
    (F : Fin k × ((Fin n → ℚ) × ℕ) → (Fin n → ℚ))
    (hF : ∀ (i : Fin k) (q : Fin n → ℚ) (p : ℕ),
      dist (rationalEuclideanPoint (F (i, (q, p))))
        (S.step i (rationalEuclideanPoint q)) < dyadicRadius p)
    (q₀ : Fin n → ℚ) (p : ℕ) (B : ℝ)
    (hB : 0 < B)
    (hbudget : dyadicRadius p + (S.ratio : ℝ) * B < B)
    (w : List (Fin k)) :
    dist (rationalEuclideanPoint (equalRatioApproximateWord F q₀ w p))
      (S.wordStep w (rationalEuclideanPoint q₀)) < B := by
  induction w with
  | nil =>
      simpa only [equalRatioApproximateWord, List.foldr_nil,
        S.wordStep_nil, dist_self] using hB
  | cons i w ih =>
      let q := equalRatioApproximateWord F q₀ w p
      have hstep := hF i q p
      have hcontract := S.step_dist i
        (rationalEuclideanPoint q)
        (S.wordStep w (rationalEuclideanPoint q₀))
      have hc : 0 < (S.ratio : ℝ) := by
        exact_mod_cast S.ratio_pos
      have hmul :
          (S.ratio : ℝ) *
            dist (rationalEuclideanPoint q)
              (S.wordStep w (rationalEuclideanPoint q₀)) <
          (S.ratio : ℝ) * B :=
        mul_lt_mul_of_pos_left (by simpa only [q] using ih) hc
      change
        dist (rationalEuclideanPoint (F (i, (q, p))))
          (S.step i (S.wordStep w (rationalEuclideanPoint q₀))) < B
      calc
        dist (rationalEuclideanPoint (F (i, (q, p))))
            (S.step i (S.wordStep w (rationalEuclideanPoint q₀))) ≤
          dist (rationalEuclideanPoint (F (i, (q, p))))
            (S.step i (rationalEuclideanPoint q)) +
          dist (S.step i (rationalEuclideanPoint q))
            (S.step i (S.wordStep w (rationalEuclideanPoint q₀))) :=
          dist_triangle _ _ _
        _ < dyadicRadius p + (S.ratio : ℝ) * B := by
          rw [hcontract]
          linarith only [hstep, hmul]
        _ < B := hbudget

/-- A single linear precision schedule approximates every
word image within its contracted OSC interior-ball margin.
The schedule is selected before the word.
Lutz–Mayordomo (2008), Theorem 4.6, rational hub accuracy. -/
theorem equalRatio_uniform_hub_precision
    {n k : ℕ} (S : EqualRatioAffineIFS n k)
    {W : EqualRatioOSC S} (g : EqualRatioOSCGeometry S W) :
    ∃ b : ℕ, ∀ m : ℕ,
      dyadicRadius (b * (m + 1)) +
          (S.ratio : ℝ) *
            (((g.a : ℝ) / 2) * (S.ratio : ℝ) ^ m) <
        ((g.a : ℝ) / 2) * (S.ratio : ℝ) ^ m := by
  have hc : 0 < (S.ratio : ℝ) := by
    exact_mod_cast S.ratio_pos
  have hc1 : (S.ratio : ℝ) < 1 := by
    exact_mod_cast S.ratio_lt_one
  have ha : 0 < (g.a : ℝ) := by
    exact_mod_cast g.a_pos
  let a : ℝ := ((g.a : ℝ) / 2) * (1 - (S.ratio : ℝ))
  have ha0 : 0 < a := by
    dsimp only [a]
    positivity
  obtain ⟨b, hb⟩ :=
    exists_dyadicRadius_lt (lt_min ha0 hc)
  refine ⟨b, ?_⟩
  intro m
  have hs : 0 < dyadicRadius b := dyadicRadius_pos b
  have hbc : dyadicRadius b ≤ (S.ratio : ℝ) := (lt_of_lt_of_le hb (min_le_right _ _)).le
  have hba : dyadicRadius b < a := hb.trans_le (min_le_left _ _)
  have hpow : (dyadicRadius b) ^ m ≤ (S.ratio : ℝ) ^ m :=
    pow_le_pow_left₀ hs.le hbc m
  have hcpow : 0 < (S.ratio : ℝ) ^ m :=
    pow_pos hc m
  have hmult :
      dyadicRadius b * (dyadicRadius b) ^ m ≤
        dyadicRadius b * (S.ratio : ℝ) ^ m :=
    mul_le_mul_of_nonneg_left hpow hs.le
  have hstrict :
      dyadicRadius b * (S.ratio : ℝ) ^ m <
        a * (S.ratio : ℝ) ^ m :=
    mul_lt_mul_of_pos_right hba hcpow
  have hpowMul :
      dyadicRadius (b * (m + 1)) =
        dyadicRadius b * (dyadicRadius b) ^ m := by
    simp only [dyadicRadius, pow_mul, pow_succ]
    ring
  have hid :
      a * (S.ratio : ℝ) ^ m +
        (S.ratio : ℝ) *
          (((g.a : ℝ) / 2) * (S.ratio : ℝ) ^ m) =
      ((g.a : ℝ) / 2) * (S.ratio : ℝ) ^ m := by
    dsimp only [a]
    ring
  rw [hpowMul]
  linarith only [hmult, hstrict, hid]

/-- Every represented equal-ratio IFS has one total oracle-computable
rational hub satisfying the geometric accuracy premise, with
all machine constants selected before any address or precision.
Lutz–Mayordomo (2008), Theorem 4.6, relative hub construction. -/
theorem equalRatio_exists_computable_hub
    {n k : ℕ} (A : Set ℕ) (S : EqualRatioAffineIFS n k)
    (W : EqualRatioOSC S) (g : EqualRatioOSCGeometry S W)
    (hS : EqualRatioRepresentedIFSIn A S) :
    ∃ hub : List (Fin k) → Fin n → ℚ,
      ComputableIn {charOracle A} hub ∧
      EqualRatioHubAccurate S W g hub := by
  obtain ⟨F, hF, hAcc⟩ :=
    equalRatio_generator_family_evaluator A S hS
  obtain ⟨b, hBudget⟩ := equalRatio_uniform_hub_precision S g
  let i₀ : Fin k := ⟨0, by have h := S.card_ge_two; omega⟩
  have hEval :
      ComputableIn {charOracle A}
        (fun z : List (Fin k) × ℕ =>
          equalRatioApproximateWord F g.q₀ z.1 z.2) :=
    equalRatioApproximateWord_computable A F hF g.q₀ i₀
  have hPrec :
      Computable (fun w : List (Fin k) => b * (w.length + 1)) := by
    have hl : Computable (@List.length (Fin k)) :=
      Computable.list_length
    have hs : Computable (fun w : List (Fin k) => w.length + 1) :=
      Computable.succ.comp hl
    exact (Primrec.nat_mul.to_comp.comp
      (Computable.const b) hs)
  let hub : List (Fin k) → Fin n → ℚ :=
    fun w => equalRatioApproximateWord F g.q₀ w (b * (w.length + 1))
  have hComp : ComputableIn {charOracle A} hub :=
    hEval.comp
      ((Computable.id : Computable (fun w : List (Fin k) => w)).computableIn.pair
        hPrec.computableIn)
  refine ⟨hub, hComp, ?_⟩
  intro w
  let B : ℝ := ((g.a : ℝ) / 2) * (S.ratio : ℝ) ^ w.length
  have hB : 0 < B := by
    dsimp only [B]
    have hc : 0 < (S.ratio : ℝ) := by
      exact_mod_cast S.ratio_pos
    have ha : 0 < (g.a : ℝ) := by
      exact_mod_cast g.a_pos
    positivity
  have hbudget :
      dyadicRadius (b * (w.length + 1)) +
        (S.ratio : ℝ) * B < B := by
    simpa only [B] using hBudget w.length
  have hWord :=
    equalRatioApproximateWord_error_barrier
      S F hAcc g.q₀ (b * (w.length + 1))
      B hB hbudget w
  simpa only [hub, B] using hWord



/-- A canonical finite enumeration of all words of one prescribed
length, obtained by repeatedly prefixing a finite alphabet.
Lutz–Mayordomo (2008), Theorem 4.6, finite symbolic words. -/
def equalRatioFiniteWordsList (k m : ℕ) : List (List (Fin k)) :=
  Nat.rec ([[]] : List (List (Fin k)))
    (fun _ ws => (List.finRange k).flatMap
      (fun i => ws.map (List.cons i))) m

/-- The length-zero enumeration contains just the empty word.
Lutz–Mayordomo (2008), Theorem 4.6, finite symbolic words. -/
private theorem equalRatioFiniteWordsList_zero (k : ℕ) :
    equalRatioFiniteWordsList k 0 = [[]] := rfl

/-- Words of length m+1 are obtained by prefixing each word of
length m by a letter of the finite alphabet.
Lutz–Mayordomo (2008), Theorem 4.6, finite symbolic words. -/
private theorem equalRatioFiniteWordsList_succ (k m : ℕ) :
    equalRatioFiniteWordsList k (m + 1) =
      (List.finRange k).flatMap
        (fun i => (equalRatioFiniteWordsList k m).map (List.cons i)) := rfl

/-- Prefixing every word in a finite list by every letter is
computable without an oracle.
Lutz–Mayordomo (2008), Theorem 4.6, effective symbolic enumeration. -/
private theorem equalRatioFiniteWords_step_computable (k : ℕ) :
    Computable (fun ws : List (List (Fin k)) =>
      (List.finRange k).flatMap
        (fun i => ws.map (List.cons i))) := by
  have hfixed (letters : List (Fin k)) :
      Computable (fun ws : List (List (Fin k)) =>
        letters.flatMap (fun i => ws.map (List.cons i))) := by
    induction letters with
    | nil =>
        simpa using
          (Computable.const ([] : List (List (Fin k))))
    | cons i letters ih =>
        have hcons :
            Primrec₂ (fun (_ : List (List (Fin k)))
              (w : List (Fin k)) => i :: w) :=
          (Primrec.list_cons.comp
            (Primrec.const i) Primrec.snd).to₂
        have hmap :
            Computable (fun ws : List (List (Fin k)) =>
              ws.map (List.cons i)) :=
          (Primrec.list_map Primrec.id hcons).to_comp
        have happend :
            Computable (fun ws : List (List (Fin k)) =>
              ws.map (List.cons i) ++
                letters.flatMap (fun j => ws.map (List.cons j))) :=
          Computable₂.comp Computable.list_append hmap ih
        simpa only [List.flatMap_cons] using happend
  exact hfixed (List.finRange k)

/-- The complete finite-word enumeration is a computable
function of its requested length.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem equalRatioFiniteWordsList_computable (k : ℕ) :
    Computable (equalRatioFiniteWordsList k) := by
  let step : ℕ → ℕ × List (List (Fin k)) → List (List (Fin k)) :=
    fun _ z =>
      (List.finRange k).flatMap
        (fun i => z.2.map (List.cons i))
  have hstep : Computable₂ step := by
    have hwords : Computable
        (fun z : ℕ × (ℕ × List (List (Fin k))) => z.2.2) :=
      Computable.snd.comp Computable.snd
    have hcomp := (equalRatioFiniteWords_step_computable k).comp hwords
    exact hcomp.to₂
  have hrec : Computable
      (fun m : ℕ =>
        Nat.rec (motive := fun _ => List (List (Fin k)))
          ([[]] : List (List (Fin k)))
          (fun (_ : ℕ) (ws : List (List (Fin k))) =>
            (List.finRange k).flatMap
              (fun i => ws.map (List.cons i))) m) := by
    exact Computable.nat_rec (h := step)
      (Computable.id : Computable (fun m : ℕ => m))
      (Computable.const ([[]] : List (List (Fin k))))
      hstep
  exact hrec.of_eq (fun _ => rfl)


private theorem equalRatioRationalPower_computable :
    Computable (fun z : ℚ × ℕ => z.1 ^ z.2) := by
  let step : ℚ × ℕ → ℕ × ℚ → ℚ := fun z q => q.2 * z.1
  have hstep : Computable
      (fun z : (ℚ × ℕ) × (ℕ × ℚ) => step z.1 z.2) :=
    computable₂_ratMul.comp (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.fst)
  have hrec := Computable.nat_rec (h := step) Computable.snd
    (Computable.const 1) hstep.to₂
  exact hrec.of_eq fun z => by
    induction z.2 with
    | zero => simp
    | succ m ih => simp only [step, ih, pow_succ, mul_comm]

/-- The rational stopping depth is a total computable function
of the requested dyadic precision. The search terminates by
strict contraction and tests only rational inequalities.
Lutz–Mayordomo (2008), Theorem 4.6, stopping-scale algorithm. -/
theorem equalRatioScale_computable
    {n k : ℕ} (S : EqualRatioAffineIFS n k)
    (D : ℚ) (hD : 1 ≤ D) :
    Computable (equalRatioScale S D hD) := by
  let argsS : ℕ × ℕ → ℚ × ℕ := fun z => (S.ratio, z.2)
  have hargsS : Computable argsS :=
    (Computable.const S.ratio).pair Computable.snd
  let powS : ℕ × ℕ → ℚ := fun z => (argsS z).1 ^ (argsS z).2
  have hpowS' : Computable powS :=
    equalRatioRationalPower_computable.comp hargsS
  have hpowS : Computable
      (fun z : ℕ × ℕ => S.ratio ^ z.2) :=
    hpowS'.of_eq (fun _ => rfl)
  let halfArgs : ℕ × ℕ → ℚ × ℕ := fun z => (((2 : ℚ)⁻¹), z.1)
  have hhalfArgs : Computable halfArgs :=
    (Computable.const ((2 : ℚ)⁻¹)).pair Computable.fst
  let halfPower : ℕ × ℕ → ℚ := fun z => (halfArgs z).1 ^ (halfArgs z).2
  have hhalfPowerRaw : Computable halfPower :=
    equalRatioRationalPower_computable.comp hhalfArgs
  have hhalfPower : Computable
      (fun z : ℕ × ℕ => ((2 : ℚ)⁻¹) ^ z.1) :=
    hhalfPowerRaw.of_eq (fun _ => rfl)
  let left : ℕ × ℕ → ℚ :=
    fun z => 4 * D * S.ratio ^ z.2
  have hleft : Computable left :=
    (computable₂_ratMul.comp
      (Computable.const (4 * D)) hpowS).of_eq (fun _ => rfl)
  let argsTest : ℕ × ℕ → ℚ × ℚ :=
    fun z => (left z, ((2 : ℚ)⁻¹) ^ z.1)
  have hargsTest : Computable argsTest := hleft.pair hhalfPower
  let test : ℕ × ℕ → Bool :=
    fun z => decide ((argsTest z).1 ≤ (argsTest z).2)
  have htestRaw :=
    ComputableReals.primrec_ratLe.decide.to_comp.comp hleft hhalfPower
  have htest' : Computable test :=
    htestRaw.of_eq (fun _ => rfl)
  have htest : Computable
      (fun z : ℕ × ℕ =>
        decide (4 * D * S.ratio ^ z.2 ≤ ((2 : ℚ)⁻¹) ^ z.1)) :=
    htest'.of_eq (fun _ => rfl)
  have hex (r : ℕ) :
      ∃ m : ℕ, 4 * D * S.ratio ^ m ≤ ((2 : ℚ)⁻¹) ^ r :=
    ⟨equalRatioScale S D hD r,
      equalRatioScale_spec S D hD r⟩
  have hsearch := Computable.natFind
    (P := fun r m : ℕ =>
      4 * D * S.ratio ^ m ≤ ((2 : ℚ)⁻¹) ^ r)
    htest hex
  exact hsearch.of_eq (fun r => by
    unfold equalRatioScale
    rfl)

/-- A word occurs in the finite recursion precisely when it has
the prescribed length. This also identifies the enumeration
with the original finite geometric word family.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem equalRatioFiniteWordsList_mem
    (k m : ℕ) (w : List (Fin k)) :
    w ∈ equalRatioFiniteWordsList k m ↔ w.length = m := by
  induction m generalizing w with
  | zero =>
      cases w with
      | nil => simp [equalRatioFiniteWordsList]
      | cons i w => simp [equalRatioFiniteWordsList]
  | succ m ih =>
      cases w with
      | nil =>
          simp [equalRatioFiniteWordsList]
      | cons i w =>
          change (i :: w) ∈
              (List.finRange k).flatMap
                (fun j =>
                  (equalRatioFiniteWordsList k m).map (List.cons j)) ↔
                (i :: w).length = m + 1
          constructor
          · intro hmem
            obtain ⟨j, hj, hmap⟩ :=
              List.mem_flatMap.mp hmem
            obtain ⟨v, hv, hEq⟩ :=
              List.mem_map.mp hmap
            have hEq' : i :: w = j :: v := hEq.symm
            have htail : w = v :=
              (List.cons.inj hEq').2
            simpa only [List.length_cons, htail] using
              congrArg Nat.succ ((ih v).mp hv)
          · intro hlen
            have hw : w.length = m := by
              simpa only [List.length_cons, Nat.succ_inj] using hlen
            refine List.mem_flatMap.mpr ⟨i, by simp, ?_⟩
            exact List.mem_map.mpr
              ⟨w, (ih w).mpr hw, rfl⟩

/-- Membership in the finite word family is equivalent to
occurrence in the computable length enumeration.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem equalRatioFiniteWordsList_eq_words
    (k m : ℕ) (w : List (Fin k)) :
    w ∈ equalRatioFiniteWordsList k m ↔ w ∈ equalRatioWords k m := by
  rw [equalRatioFiniteWordsList_mem]
  constructor
  · intro hw
    rw [← hw]
    change w ∈ (Finset.univ : Finset (Fin w.length → Fin k)).image List.ofFn
    refine Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, ?_⟩
    simp
  · intro hw
    unfold equalRatioWords at hw
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hw
    simp



/-- A finite list obtained by filtering all stopped words by the
rational squared-distance test; duplicate elimination makes the
enumeration canonical as a finite family.
Lutz–Mayordomo (2008), Theorem 4.6, nearby address candidates. -/
noncomputable def equalRatioNearbyRationalList
    {n k : ℕ} (S : EqualRatioAffineIFS n k)
    {W : EqualRatioOSC S} (g : EqualRatioOSCGeometry S W)
    (hub : List (Fin k) → Fin n → ℚ)
    (r : ℕ) (q : Fin n → ℚ) : List (List (Fin k)) :=
  ((equalRatioFiniteWordsList k
      (equalRatioScale S g.D g.D_ge_one r)).filter
    (fun w =>
      decide (equalRatioSquaredDistance q (hub w) ≤
        (2 * ((2 : ℚ)⁻¹ ^ r)) ^ 2))).dedup

/-- The rational finite-list test accepts exactly the same
words as the Euclidean nearby-word finite set.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem equalRatioNearbyRationalList_mem
    {n k : ℕ} (S : EqualRatioAffineIFS n k)
    {W : EqualRatioOSC S} (g : EqualRatioOSCGeometry S W)
    (hub : List (Fin k) → Fin n → ℚ)
    (r : ℕ) (q : Fin n → ℚ) (w : List (Fin k)) :
    w ∈ equalRatioNearbyRationalList S g hub r q ↔
      w ∈ equalRatioNearbyWords S g hub r q := by
  simp only [equalRatioNearbyRationalList,
    List.mem_dedup, List.mem_filter, decide_eq_true_eq,
    equalRatioFiniteWordsList_eq_words,
    equalRatioNearbyWords, Finset.mem_filter]

/-- The rational list decoder is total on all indices; an index
outside the finite list returns none.
Lutz–Mayordomo (2008), Theorem 4.6, finite rank decoding. -/
noncomputable def equalRatioNearbyRationalDecoder
    {n k : ℕ} (S : EqualRatioAffineIFS n k)
    {W : EqualRatioOSC S} (g : EqualRatioOSCGeometry S W)
    (hub : List (Fin k) → Fin n → ℚ)
    (r : ℕ) (q : Fin n → ℚ) (e : ℕ) :
    Option (List (Fin k)) :=
  (equalRatioNearbyRationalList S g hub r q)[e]?

/-- A word passing the rational nearby test is recovered at
a finite decoder rank, without any unbounded search.
Lutz–Mayordomo (2008), Theorem 4.6. -/
theorem equalRatioNearbyRationalDecoder_complete
    {n k : ℕ} (S : EqualRatioAffineIFS n k)
    {W : EqualRatioOSC S} (g : EqualRatioOSCGeometry S W)
    (hub : List (Fin k) → Fin n → ℚ)
    (r : ℕ) (q : Fin n → ℚ)
    (w : List (Fin k))
    (hw : w ∈ equalRatioNearbyWords S g hub r q) :
    ∃ e : ℕ,
      e < (equalRatioNearbyRationalList S g hub r q).length ∧
        equalRatioNearbyRationalDecoder S g hub r q e = some w := by
  have hm : w ∈ equalRatioNearbyRationalList S g hub r q :=
    (equalRatioNearbyRationalList_mem S g hub r q w).mpr hw
  let L := equalRatioNearbyRationalList S g hub r q
  let e := L.idxOf w
  have he : e < L.length := List.idxOf_lt_length_iff.mpr hm
  refine ⟨e, he, ?_⟩
  exact List.getElem?_idxOf hm



/-- Deduplication makes the rational candidate list have exactly
as many entries as the geometric nearby-word finite set.
Lutz–Mayordomo (2008), Theorem 4.6, candidate multiplicity. -/
theorem equalRatioNearbyRationalList_card
    {n k : ℕ} (S : EqualRatioAffineIFS n k)
    {W : EqualRatioOSC S} (g : EqualRatioOSCGeometry S W)
    (hub : List (Fin k) → Fin n → ℚ)
    (r : ℕ) (q : Fin n → ℚ) :
    (equalRatioNearbyRationalList S g hub r q).length =
      (equalRatioNearbyWords S g hub r q).card := by
  let L := equalRatioNearbyRationalList S g hub r q
  have hnodup : L.Nodup := by
    dsimp only [L, equalRatioNearbyRationalList]
    exact List.nodup_dedup _
  have hset : L.toFinset = equalRatioNearbyWords S g hub r q := by
    ext w
    simpa only [L, List.mem_toFinset] using
      (equalRatioNearbyRationalList_mem S g hub r q w)
  calc
    L.length = L.toFinset.card :=
      (List.toFinset_card_of_nodup hnodup).symm
    _ = (equalRatioNearbyWords S g hub r q).card := by rw [hset]

/-- The same preselected OSC multiplicity bounds ranks in the
explicit rational finite list, not merely an unspecified
enumeration of a finite set.
Lutz–Mayordomo (2008), Theorem 4.6, coded-word recovery. -/
theorem equalRatioCodePrefix_rational_rank_uniform
    {n k : ℕ}
    (S : EqualRatioAffineIFS n k)
    (W : EqualRatioOSC S) (g : EqualRatioOSCGeometry S W) :
    ∃ Γ : ℕ, 0 < Γ ∧
      ∀ hub : List (Fin k) → Fin n → ℚ,
        EqualRatioHubAccurate S W g hub →
        ∀ (T : ℕ → Fin k) (r : ℕ) (q : Fin n → ℚ),
          dist (rationalEuclideanPoint q)
            (equalRatioCodePoint S T) < dyadicRadius r →
          ∃ e < Γ,
            equalRatioNearbyRationalDecoder S g hub r q e =
              some (kAryPrefix T
                (equalRatioScale S g.D g.D_ge_one r)) := by
  obtain ⟨Γ, hΓ, hbound⟩ :=
    equalRatio_nearby_bound_uniform S W g
  refine ⟨Γ, hΓ, ?_⟩
  intro hub hhub T r q hq
  have hw := equalRatio_code_prefix_nearby S W g hub hhub T r q hq
  obtain ⟨e, he, hDecode⟩ :=
    equalRatioNearbyRationalDecoder_complete S g hub r q
      (kAryPrefix T (equalRatioScale S g.D g.D_ge_one r)) hw
  have hlen := equalRatioNearbyRationalList_card S g hub r q
  rw [hlen] at he
  exact ⟨e, he.trans (hbound hub hhub r q), hDecode⟩


/-- The finite rational nearby-word decoder is realizable by one
relative partial prefix-string operation with three arguments:
a rational-center index, a precision and a bounded candidate rank.
Lutz–Mayordomo (2008), Theorem 4.6, effective word recovery. -/
def EqualRatioRankDecoderIn
    {n k : ℕ} (A : Set ℕ)
    (S : EqualRatioAffineIFS n k)
    {W : EqualRatioOSC S}
    (g : EqualRatioOSCGeometry S W)
    (hub : List (Fin k) → Fin n → ℚ) : Prop :=
  ∃ F : List BitString →. BitString,
    PartrecIn {charOracle A} F ∧
    ∀ (i r e : ℕ) (w : List (Fin k)),
      equalRatioNearbyRationalDecoder S g hub r
        ((@Encodable.decode (Fin n → ℚ)
          (@Primcodable.toEncodable _ _) i).getD 0) e = some w →
      wordBits (Fin k) w ∈
        F [natBits i, natBits r, natBits e]

/-- A relative three-input nearby-word decoder and the uniform
OSC overlap bound imply the sharp logarithmic lower information
estimate, with one constant chosen before the code and scale.
Lutz–Mayordomo (2008), Theorem 4.6, relative prefix inequality. -/
theorem equalRatio_prefix_complexity_le_of_rank_decoder
    {n k : ℕ}
    (A : Set ℕ) (S : EqualRatioAffineIFS n k)
    (W : EqualRatioOSC S) (g : EqualRatioOSCGeometry S W)
    (hub : List (Fin k) → Fin n → ℚ)
    (hhub : EqualRatioHubAccurate S W g hub)
    (hDecoder : EqualRatioRankDecoderIn A S g hub) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : ℕ → Fin k) (r : ℕ),
        (oracleComplexity A
          (wordBits (Fin k)
            (kAryPrefix T
              (equalRatioScale S g.D g.D_ge_one r))) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n)
          A (equalRatioCodePoint S T) (dyadicRadius r) : ℝ) +
        2 * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨Γ, hΓ, hRank⟩ :=
    equalRatioCodePrefix_rational_rank_uniform S W g
  obtain ⟨F, hF, hFspec⟩ := hDecoder
  obtain ⟨cTuple, hTuple⟩ :=
    oracle_tuple_bounds_composition A 3 F hF
  obtain ⟨cLog, hLog⟩ := oracleNatComplexity_log_bound A
  let cRank : ℕ :=
    (Finset.range Γ).sup (oracleNatComplexity A)
  have hRankCost (e : ℕ) (he : e < Γ) :
      oracleNatComplexity A e ≤ cRank := by
    exact Finset.le_sup (Finset.mem_range.mpr he)
  let C : ℝ := |cLog| + (cTuple : ℝ) + (cRank : ℝ) + 1
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro T r
  let x : EqualRatioSpace n := equalRatioCodePoint S T
  let w : List (Fin k) :=
    kAryPrefix T (equalRatioScale S g.D g.D_ge_one r)
  obtain ⟨i, hi, hPrec⟩ :=
    staticPointDimensions_attained
      (euclideanPresentation n) A x (dyadicRadius r)
      (dyadicRadius_pos r)
  let q : Fin n → ℚ :=
    (@Encodable.decode (Fin n → ℚ)
      (@Primcodable.toEncodable _ _) i).getD 0
  have hq : dist (rationalEuclideanPoint q) x <
      dyadicRadius r := by
    simpa only [q, euclideanPresentation_center_rationalVector] using hi
  obtain ⟨e, he, hDec⟩ :=
    hRank hub hhub T r q hq
  have hDecMem :
      wordBits (Fin k) w ∈
        F [natBits i, natBits r, natBits e] := by
    apply hFspec i r e w
    simpa only [w, q] using hDec
  have hKtuple :=
    hTuple [natBits i, natBits r, natBits e]
      (wordBits (Fin k) w) (by simp) hDecMem
  have hKtuple' :
      oracleComplexity A (wordBits (Fin k) w) ≤
        oracleNatComplexity A i +
          oracleNatComplexity A r +
          oracleNatComplexity A e + cTuple := by
    simpa only [List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, oracleNatComplexity,
      Nat.add_assoc] using hKtuple
  have hPrecNat :
      precisionComplexityNat (euclideanPresentation n) A
        x (dyadicRadius r) = oracleNatComplexity A i := by
    unfold precisionComplexityNat
    rw [hPrec]
    exact ENat.toNat_natCast _
  have hTupleReal :
      (oracleComplexity A (wordBits (Fin k) w) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation n) A
          x (dyadicRadius r) : ℝ) +
          (oracleNatComplexity A r : ℝ) +
          (oracleNatComplexity A e : ℝ) + (cTuple : ℝ) := by
    rw [hPrecNat]
    exact_mod_cast hKtuple'
  have hLogMono :
      Real.logb 2 ((r : ℝ) + 1) ≤
        Real.logb 2 ((r : ℝ) + 2) := by
    apply Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (by positivity)
    linarith only [(Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ))]
  have hLogR :
      (oracleNatComplexity A r : ℝ) ≤
        2 * Real.logb 2 ((r : ℝ) + 2) + cLog := by
    have hh := hLog r
    linarith only [hh, hLogMono]
  have hRankReal :
      (oracleNatComplexity A e : ℝ) ≤ (cRank : ℝ) := by
    exact_mod_cast hRankCost e he
  change
    (oracleComplexity A (wordBits (Fin k) w) : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation n) A
        x (dyadicRadius r) : ℝ) +
      2 * Real.logb 2 ((r : ℝ) + 2) + C
  dsimp only [C]
  linarith only [hTupleReal, hLogR, hRankReal,
    le_abs_self cLog]

/-- The existence of a single relative nearby-word decoding
machine yields one computable hub and a uniform sharp source
prefix information bound.
Lutz–Mayordomo (2008), Theorem 4.6, relative information. -/
theorem equalRatio_exists_hub_prefix_bound_of_decoder
    {n k : ℕ}
    (A : Set ℕ) (S : EqualRatioAffineIFS n k)
    (W : EqualRatioOSC S) (g : EqualRatioOSCGeometry S W)
    (hS : EqualRatioRepresentedIFSIn A S)
    (hDec : ∀ hub : List (Fin k) → Fin n → ℚ,
      ComputableIn {charOracle A} hub →
      EqualRatioHubAccurate S W g hub →
      EqualRatioRankDecoderIn A S g hub) :
    ∃ hub : List (Fin k) → Fin n → ℚ,
      ComputableIn {charOracle A} hub ∧
      EqualRatioHubAccurate S W g hub ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (T : ℕ → Fin k) (r : ℕ),
          (oracleComplexity A
            (wordBits (Fin k)
              (kAryPrefix T
                (equalRatioScale S g.D g.D_ge_one r))) : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation n)
            A (equalRatioCodePoint S T) (dyadicRadius r) : ℝ) +
          2 * Real.logb 2 ((r : ℝ) + 2) + C := by
  obtain ⟨hub, hComp, hAcc⟩ :=
    equalRatio_exists_computable_hub A S W g hS
  obtain ⟨C, hC, hBound⟩ :=
    equalRatio_prefix_complexity_le_of_rank_decoder
      A S W g hub hAcc (hDec hub hComp hAcc)
  exact ⟨hub, hComp, hAcc, C, hC, hBound⟩




end Kolmogorov.PointToSet
