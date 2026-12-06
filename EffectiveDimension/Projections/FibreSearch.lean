/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Oracle.BudgetedSearch
import EffectiveDimension.Euclidean.PointChainComparison
import EffectiveDimension.Line.LineEnumerationBound
import EffectiveDimension.Oracle.ShortestProgram

/-! # Finite-dimensional rational incidence search
The base-oracle enumerator uses the unchanged finite cap advice and a query
with rational normal, scalar and precision. Lutz–Stull, MFCS Lemma 8. -/

namespace Kolmogorov.PointToSet

open scoped Computability BigOperators RealInnerProductSpace

private theorem fibreRationalSum_computable {α : Type*} [Primcodable α]
    {d : ℕ} (f : α → Fin d → ℚ) (hf : ∀ j, Computable (fun a => f a j)) :
    Computable (fun a => ∑ j, f a j) := by
  induction d with
  | zero =>
    simpa only [Finset.univ_eq_empty, Finset.sum_empty] using
      (Computable.const (α := α) (0 : ℚ))
  | succ d ih =>
    have ht : Computable (fun a => ∑ j : Fin d, f a j.succ) :=
      ih (fun a j => f a j.succ) (fun j => hf j.succ)
    have h := computable₂_ratAdd.comp (hf 0) ht
    exact h.of_eq (fun a => by rw [Fin.sum_univ_succ])

/-- The finite query carries a rational direction and scalar at the
requested precision; the coarse centre is fixed for the search. -/
def fibreSearchQuery {d : ℕ} (v : Fin d → ℚ) (t : ℚ) (r : ℕ) : BitString :=
  pairCode (rationalEuclideanVectorCode d v)
    (pairCode (rationalEuclideanVectorCode 1 (fun _ => t)) (natBits r))

/-- The rational finite-dimensional test uses a strict coarse ball of
radius (1/4) and a scalar error at most (M 2^{-r}). -/
def fibreSearchTest (d : ℕ) (c : Fin d → ℚ) (M : ℚ) (query out : BitString) : Bool :=
  let v := rationalEuclideanVectorDecode d (decodeFirst query)
  let t := rationalEuclideanVectorDecode 1 (decodeFirst (decodeSecond query)) 0
  let p := rationalEuclideanVectorDecode d out
  let err := (∑ j, v j * p j) - t
  let ρ := M * ((2 : ℚ) ^ decodeBits (decodeSecond (decodeSecond query)))⁻¹
  !decide ((1/16 : ℚ) ≤ ∑ j, (p j - c j)^2) &&
    decide (-ρ ≤ err) && decide (err ≤ ρ)

/-- The rational incidence test is a computable Boolean in arbitrary
ambient dimension, not a real comparison disguised as a decision. -/
theorem fibreSearchTest_computable (d : ℕ) (c : Fin d → ℚ) (M : ℚ) :
    Computable (fun a : BitString × BitString => fibreSearchTest d c M a.1 a.2) := by
  let T := BitString × BitString
  have hfst : Computable (fun a : T => a.1) := Computable.fst
  have hsnd : Computable (fun a : T => a.2) := Computable.snd
  have hp := (rationalEuclideanVectorDecode_computable d).comp hsnd
  have hv := (rationalEuclideanVectorDecode_computable d).comp
    (decodeFirst_computable.comp hfst)
  have ht := (rationalEuclideanVectorDecode_computable 1).comp
    (decodeFirst_computable.comp (decodeSecond_computable.comp hfst))
  have hc (j : Fin d) := Computable.fin_app.comp hp (Computable.const j)
  have hvc (j : Fin d) := Computable.fin_app.comp hv (Computable.const j)
  have htc := Computable.fin_app.comp ht (Computable.const (0 : Fin 1))
  have hd (j : Fin d) := computable₂_ratSub.comp (hc j) (Computable.const (c j))
  have hsq : Computable (fun a : T => ∑ j,
      (rationalEuclideanVectorDecode d a.2 j - c j)^2) :=
    fibreRationalSum_computable _ (fun j =>
      (computable₂_ratMul.comp (hd j) (hd j)).of_eq (fun _ => by simp only [pow_two, id_eq]))
  have hm (j : Fin d) := computable₂_ratMul.comp (hvc j) (hc j)
  have hdot := fibreRationalSum_computable _ hm
  have herr := computable₂_ratSub.comp hdot htc
  have hexp := decodeBits_computable.comp
    (decodeSecond_computable.comp (decodeSecond_computable.comp hfst))
  have hρ := computable₂_ratMul.comp (Computable.const M)
    (computable_rational_dyadic_unit.comp hexp)
  have hneg := Kolmogorov.ComputableReals.computable_ratNeg.comp hρ
  have hle : Computable (fun ab : ℚ × ℚ => decide (ab.1 ≤ ab.2)) :=
    Kolmogorov.ComputableReals.primrec_ratLe.decide.to_comp
  have h₀ := Primrec.not.to_comp.comp (hle.comp ((Computable.const (1/16 : ℚ)).pair hsq))
  have h₁ := hle.comp (hneg.pair herr)
  have h₂ := hle.comp (herr.pair hρ)
  have hand : Computable₂ (fun a b : Bool => a && b) := Primrec.and.to_comp.to₂
  exact (hand.comp (hand.comp h₀ h₁) h₂).of_eq (fun _ => rfl)

/-- Native first-hit search, separately parameterized by finite advice
and the rational test query. The bound is on program length, not advice. -/
noncomputable def fibreSearchOutput (d : ℕ) (B : Set ℕ)
    (c : Fin d → ℚ) (M : ℚ) (σ query : BitString) (budget : ℕ) : Part BitString :=
  budgetedSearchOutput B (fibreSearchTest d c M) (fibreSearchTest_computable d c M)
    σ query budget

/-- Any qualifying finite word within the complexity budget makes the
actual relative first-hit search terminate. -/
theorem fibreSearchOutput_exists (d : ℕ) (B : Set ℕ)
    (c : Fin d → ℚ) (M : ℚ) (σ query : BitString) (budget : ℕ) (word : BitString)
    (hcost : oraclePrefixComplexityNat B word σ ≤ budget)
    (htest : fibreSearchTest d c M query word = true) :
    (fibreSearchOutput d B c M σ query budget).Dom := by
  apply budgetedSearchOutput_exists
  refine ⟨shortestConditionalProgram B σ word, word, ?_, ?_, htest⟩
  · exact (shortestConditionalProgram_length B σ word).trans_le hcost
  · exact shortestConditionalProgram_produces B σ word

/-- Every actual first hit satisfies the same rational test and
conditional complexity budget. -/
theorem fibreSearchOutput_sound (d : ℕ) (B : Set ℕ)
    (c : Fin d → ℚ) (M : ℚ) (σ query : BitString) (budget : ℕ) (word : BitString)
    (hw : word ∈ fibreSearchOutput d B c M σ query budget) :
    fibreSearchTest d c M query word = true ∧ oraclePrefixComplexityNat B word σ ≤ budget :=
  budgetedSearchOutput_sound B (fibreSearchTest d c M) (fibreSearchTest_computable d c M)
    σ query budget word hw

/-- The concrete finite query accepts exactly the rational candidates
in the strict real coarse ball with the prescribed real scalar error. -/
theorem fibreSearchTest_query_iff (d : ℕ) (c v : Fin d → ℚ) (M t : ℚ)
    (r : ℕ) (word : BitString) :
    fibreSearchTest d c M (fibreSearchQuery v t r) word = true ↔
    let p := rationalEuclideanPoint (rationalEuclideanVectorDecode d word)
    dist p (rationalEuclideanPoint c) < (1/4 : ℝ) ∧
      |inner ℝ (rationalEuclideanPoint v) p - (t : ℝ)| ≤ (M : ℝ) * dyadicRadius r := by
  let u := rationalEuclideanVectorDecode d word
  have hs : ((∑ j, (u j - c j)^2 : ℚ) : ℝ) =
      (dist (rationalEuclideanPoint u) (rationalEuclideanPoint c))^2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
    simp [rationalEuclideanPoint_apply, Real.dist_eq, sq_abs]
  have hi : ((∑ j, v j * u j : ℚ) : ℝ) =
      inner ℝ (rationalEuclideanPoint v) (rationalEuclideanPoint u) := by
    simp [PiLp.inner_apply, rationalEuclideanPoint_apply, mul_comm]
  have hr : (((2 : ℚ)^r)⁻¹ : ℝ) = dyadicRadius r := by
    simp [dyadicRadius, inv_pow]
  have hb : ((∑ j, (u j-c j)^2 : ℚ) < 1/16) ↔
      dist (rationalEuclideanPoint u) (rationalEuclideanPoint c) < (1/4 : ℝ) := by
    rw [← Rat.cast_lt (K := ℝ), hs]
    norm_num
    constructor <;> intro hh <;> nlinarith only [hh,
      dist_nonneg (x := rationalEuclideanPoint u) (y := rationalEuclideanPoint c)]
  have hlow : -(M * ((2 : ℚ)^r)⁻¹) ≤ (∑ j, v j * u j) - t ↔
      -((M : ℝ) * dyadicRadius r) ≤
        inner ℝ (rationalEuclideanPoint v) (rationalEuclideanPoint u) - (t : ℝ) := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast at hi hr ⊢
    rw [hi, hr]
  have hhigh : (∑ j, v j * u j) - t ≤ M * ((2 : ℚ)^r)⁻¹ ↔
      inner ℝ (rationalEuclideanPoint v) (rationalEuclideanPoint u) - (t : ℝ) ≤
        (M : ℝ) * dyadicRadius r := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast at hi hr ⊢
    rw [hi, hr]
  simp only [fibreSearchTest, fibreSearchQuery, decodeFirst_pairCode,
    decodeSecond_pairCode, rationalEuclideanVectorDecode_code, natBits,
    decodeBits_natBits, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    not_le, decide_eq_true_eq]
  rw [and_assoc, hb, hlow, hhigh, abs_le]

/-- The first hit has a base-oracle description from exactly the finite
query and budget, given the original advice. -/
theorem fibreSearchOutput_recoverable (d : ℕ) (B : Set ℕ)
    (c : Fin d → ℚ) (M : ℚ) :
    ∃ C : ℕ, ∀ σ query budget word,
      word ∈ fibreSearchOutput d B c M σ query budget →
      oraclePrefixComplexityNat B word σ ≤
        oraclePrefixComplexityNat B (pairCode query (natBits budget)) σ + C :=
  budgetedSearchOutput_recoverable B (fibreSearchTest d c M)
    (fibreSearchTest_computable d c M)

/-- A genuine fine rational approximation to the source passes the
actual incidence predicate when the normal and scalar are approximated
at the same precision. -/
theorem fibreSearchTest_source (d : ℕ) (c v p : Fin d → ℚ) (M t : ℚ)
    (r : ℕ) (e z : EuclideanSpace ℝ (Fin d))
    (he : ‖e‖ = 1)
    (hc : dist (rationalEuclideanPoint c) z < 1/8)
    (hp : dist (rationalEuclideanPoint p) z < dyadicRadius r)
    (hv : dist (rationalEuclideanPoint v) e ≤ dyadicRadius r)
    (ht : |inner ℝ e z - (t : ℝ)| < dyadicRadius r)
    (hr : dyadicRadius r ≤ 1/8)
    (hM : ‖rationalEuclideanPoint c‖ + 3 ≤ (M : ℝ)) :
    fibreSearchTest d c M (fibreSearchQuery v t r)
      (rationalEuclideanVectorCode d p) = true := by
  rw [fibreSearchTest_query_iff, rationalEuclideanVectorDecode_code]
  let c' := rationalEuclideanPoint c
  let p' := rationalEuclideanPoint p
  let v' := rationalEuclideanPoint v
  let R := dyadicRadius r
  have hc' : dist z c' < 1/8 := by simpa only [dist_comm] using hc
  have hcoarse : dist p' c' < 1/4 := by
    linarith only [dist_triangle p' z c', hp, hc', hr]
  have hpn : ‖p'‖ ≤ ‖c'‖ + 1 := by
    have h := norm_le_norm_add_norm_sub c' p'
    rw [← dist_eq_norm, dist_comm] at h
    linarith only [h, hcoarse]
  have hterm₁ : |inner ℝ (v' - e) p'| ≤ R * (‖c'‖ + 1) := by
    refine (abs_real_inner_le_norm (v' - e) p').trans ?_
    exact mul_le_mul (by simpa only [dist_eq_norm] using hv) hpn (norm_nonneg _)
      (dyadicRadius_pos r).le
  have hterm₂ : |inner ℝ e (p' - z)| ≤ R := by
    have h := abs_real_inner_le_norm e (p' - z)
    rw [he, one_mul, ← dist_eq_norm] at h
    exact h.trans hp.le
  have herr : inner ℝ v' p' - (t : ℝ) =
      inner ℝ (v' - e) p' + inner ℝ e (p' - z) + (inner ℝ e z - (t : ℝ)) := by
    rw [inner_sub_left, inner_sub_right]
    ring
  refine ⟨hcoarse, ?_⟩
  change |inner ℝ v' p' - (t : ℝ)| ≤ (M : ℝ) * R
  rw [herr]
  have htri₁ := abs_add_le (inner ℝ (v' - e) p' + inner ℝ e (p' - z))
    (inner ℝ e z - (t : ℝ))
  have htri₂ := abs_add_le (inner ℝ (v' - e) p') (inner ℝ e (p' - z))
  have hprod := mul_le_mul_of_nonneg_right hM (dyadicRadius_pos r).le
  change (‖c'‖ + 3) * R ≤ _ at hprod
  linarith only [htri₁, htri₂, hterm₁, hterm₂, ht, hprod]

/-- A first-hit centre corrects to an exact fibre competitor within an
explicit fine-radius factor. The enlargement pays for both scalar and
normal approximation. -/
theorem fibreSearchOutput_exact (d : ℕ) (B : Set ℕ) (c v : Fin d → ℚ)
    (M t : ℚ) (r : ℕ) (σ word : BitString) (budget : ℕ)
    (e z : EuclideanSpace ℝ (Fin d))
    (he : ‖e‖ = 1) (hv : dist (rationalEuclideanPoint v) e ≤ dyadicRadius r)
    (ht : |inner ℝ e z - (t : ℝ)| < dyadicRadius r)
    (hw : word ∈ fibreSearchOutput d B c M σ (fibreSearchQuery v t r) budget) :
    ∃ w : EuclideanSpace ℝ (Fin d), inner ℝ e w = inner ℝ e z ∧
      dist (rationalEuclideanPoint (rationalEuclideanVectorDecode d word)) w ≤
        ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2) * dyadicRadius r := by
  obtain ⟨hcoarse, htest⟩ := (fibreSearchTest_query_iff d c v M t r word).1
    (fibreSearchOutput_sound d B c M σ (fibreSearchQuery v t r) budget word hw).1
  let p := rationalEuclideanPoint (rationalEuclideanVectorDecode d word)
  let c' := rationalEuclideanPoint c
  let v' := rationalEuclideanPoint v
  let R := dyadicRadius r
  let a := inner ℝ e z - inner ℝ e p
  let w := p + a • e
  have hp : ‖p‖ ≤ ‖c'‖ + 1 := by
    have h := norm_le_norm_add_norm_sub c' p
    rw [← dist_eq_norm, dist_comm] at h
    linarith only [h, hcoarse]
  have hterm : |inner ℝ (v' - e) p| ≤ R * (‖c'‖ + 1) := by
    refine (abs_real_inner_le_norm (v' - e) p).trans ?_
    exact mul_le_mul (by simpa only [dist_eq_norm] using hv) hp (norm_nonneg _)
      (dyadicRadius_pos r).le
  have hsplit : a =
      (inner ℝ e z - (t : ℝ)) - (inner ℝ v' p - (t : ℝ)) + inner ℝ (v' - e) p := by
    dsimp [a]
    rw [inner_sub_left]
    ring
  have ham : |a| ≤ ((M : ℝ) + ‖c'‖ + 2) * R := by
    rw [hsplit]
    have h₁ := abs_add_le
      ((inner ℝ e z - (t : ℝ)) - (inner ℝ v' p - (t : ℝ))) (inner ℝ (v' - e) p)
    have h₂ := abs_sub_le (inner ℝ e z - (t : ℝ)) 0 (inner ℝ v' p - (t : ℝ))
    simp only [sub_zero, zero_sub, abs_neg] at h₂
    linarith only [h₁, h₂, ht, htest, hterm]
  have hself : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  refine ⟨w, ?_, ?_⟩
  · simp only [w, a, inner_add_right, real_inner_smul_right, hself, mul_one]
    ring
  · rw [dist_comm, dist_eq_norm]
    change ‖p + a • e - p‖ ≤ ((M : ℝ) + ‖c'‖ + 2) * R
    simpa only [add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs] using ham

/-- A first hit gives an exact fibre point with advised precision cost
at most the actual program-length budget plus logarithmic overhead.
This is the upper-cost half of the annular rank argument; it does not
assume any lower bound for competitors. -/
theorem fibreSearchOutput_exact_cost (d : ℕ) (hd : 0 < d) (B : Set ℕ)
    (c : Fin d → ℚ) (M : ℚ) (hM : 0 ≤ (M : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Fin d → ℚ) (t : ℚ) (r : ℕ)
      (σ word : BitString) (budget : ℕ) (e z : EuclideanSpace ℝ (Fin d)),
      ‖e‖ = 1 →
      dist (rationalEuclideanPoint v) e ≤ dyadicRadius r →
      |inner ℝ e z - (t : ℝ)| < dyadicRadius r →
      word ∈ fibreSearchOutput d B c M σ (fibreSearchQuery v t r) budget →
      ∃ w : EuclideanSpace ℝ (Fin d), inner ℝ e w = inner ℝ e z ∧
        dist (rationalEuclideanPoint (rationalEuclideanVectorDecode d word)) w ≤
          ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2) * dyadicRadius r ∧
        (advisedPrecisionComplexityNat d B w r σ : ℝ) ≤
          (budget : ℝ) + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  let D : ℝ := (M : ℝ) + ‖rationalEuclideanPoint c‖ + 2
  have _hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨k, hk⟩ := advisedPrecisionComplexityNat_le_nearby_rationalCode d hd B D
  let f : BitString → BitString :=
    fun s => rationalEuclideanVectorCode d (rationalEuclideanVectorDecode d s)
  have hf : Computable f :=
    (rationalEuclideanVectorCode_computable d).comp (rationalEuclideanVectorDecode_computable d)
  obtain ⟨a, ha⟩ := oracle_output_map_le B f hf
  let C := |k| + (a : ℝ)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro v t r σ word budget e z he hv ht hw
  obtain ⟨w, hew, hdw⟩ := fibreSearchOutput_exact d B c v M t r σ word budget e z he hv ht hw
  refine ⟨w, hew, hdw, ?_⟩
  have hcost := (fibreSearchOutput_sound d B c M σ (fibreSearchQuery v t r) budget word hw).2
  have hcan : (oraclePrefixComplexityNat B (f word) σ : ℝ) ≤ (budget : ℝ) + a := by
    exact_mod_cast (ha word σ).trans (Nat.add_le_add_right hcost a)
  have hnear := hk σ w (rationalEuclideanVectorDecode d word) r hdw
  change (advisedPrecisionComplexityNat d B w r σ : ℝ) ≤
    (oraclePrefixComplexityNat B (f word) σ : ℝ) + k * _ + k at hnear
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hcoef : k ≤ C := by dsimp [C]; linarith [le_abs_self k, Nat.cast_nonneg (α := ℝ) a]
  have hcst : k + (a : ℝ) ≤ C := by dsimp [C]; linarith [le_abs_self k]
  linarith only [hnear, hcan, hcst, mul_le_mul_of_nonneg_right hcoef hlog]

/-- Annular scale bound for the actual first hit. The source budget
upper slack `α` and competitor lower slack `β` add, rather than
cancel. The competitor hypothesis is the pointwise fibre input. -/
theorem fibreSearchOutput_annular_bound (d : ℕ) (hd : 0 < d) (B : Set ℕ)
    (c : Fin d → ℚ) (M : ℚ) (hM : 0 ≤ (M : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (v : Fin d → ℚ) (t : ℚ) (r : ℕ) (σ word : BitString) (budget : ℕ)
        (e z : EuclideanSpace ℝ (Fin d)) (η α β δ A D : ℝ),
      let L := Real.logb 2 ((r : ℝ) + 2)
      ‖e‖ = 1 →
      dist (rationalEuclideanPoint v) e ≤ dyadicRadius r →
      |inner ℝ e z - (t : ℝ)| < dyadicRadius r →
      dist (rationalEuclideanPoint c) z < 1/8 →
      ((M : ℝ) + ‖rationalEuclideanPoint c‖ + 2) * dyadicRadius r ≤ 1/2 →
      word ∈ fibreSearchOutput d B c M σ (fibreSearchQuery v t r) budget →
      (budget : ℝ) ≤ (η + α) * (r : ℝ) + A * L + A →
      (∀ (w : EuclideanSpace ℝ (Fin d)) (k : ℕ), 1 ≤ k → k ≤ r →
        inner ℝ e w = inner ℝ e z →
        dist w z < 1 → dyadicRadius k ≤ dist z w → dist z w < dyadicRadius (k - 1) →
        η * (r : ℝ) + δ * ((r - k : ℕ) : ℝ) - β * (r : ℝ) - (D * L + D) ≤
          (advisedPrecisionComplexityNat d B w r σ : ℝ)) →
      ∃ w : EuclideanSpace ℝ (Fin d), inner ℝ e w = inner ℝ e z ∧ dist w z < 1 ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ r →
          dyadicRadius k ≤ dist z w → dist z w < dyadicRadius (k - 1) →
          δ * ((r - k : ℕ) : ℝ) ≤ (α + β) * (r : ℝ) +
            (A + C + D) * L + (A + C + D) := by
  obtain ⟨C, hC, hcost⟩ := fibreSearchOutput_exact_cost d hd B c M hM
  refine ⟨C, hC, ?_⟩
  intro v t r σ word budget e z η α β δ A D
  dsimp only
  intro he hv ht hc hsmall hw hup hlo
  obtain ⟨w, hproj, hdist, hbudget⟩ := hcost v t r σ word budget e z he hv ht hw
  obtain ⟨hcoarse, _⟩ := (fibreSearchTest_query_iff d c v M t r word).1
    (fibreSearchOutput_sound d B c M σ (fibreSearchQuery v t r) budget word hw).1
  let p := rationalEuclideanPoint (rationalEuclideanVectorDecode d word)
  have hwp : dist w p ≤ 1/2 := by
    rw [dist_comm]
    exact hdist.trans hsmall
  have hunit : dist w z < 1 := by
    linarith only [dist_triangle w p z, dist_triangle p (rationalEuclideanPoint c) z,
      hwp, hcoarse, hc]
  refine ⟨w, hproj, hunit, ?_⟩
  intro k hk hkr hlow hhigh
  linarith only [hbudget, hup, hlo w k hk hkr hproj hunit hlow hhigh]

/-- The actual search terminates with the advised precision complexity
of the source as its length budget. This does not assume a qualifying
centre or an independently provided search output. -/
theorem fibreSearchOutput_source (d : ℕ) (B : Set ℕ)
    (c v : Fin d → ℚ) (M t : ℚ) (r : ℕ) (σ : BitString)
    (e z : EuclideanSpace ℝ (Fin d))
    (he : ‖e‖ = 1)
    (hc : dist (rationalEuclideanPoint c) z < 1/8)
    (hv : dist (rationalEuclideanPoint v) e ≤ dyadicRadius r)
    (ht : |inner ℝ e z - (t : ℝ)| < dyadicRadius r)
    (hr : dyadicRadius r ≤ 1/8)
    (hM : ‖rationalEuclideanPoint c‖ + 3 ≤ (M : ℝ)) :
    (fibreSearchOutput d B c M σ (fibreSearchQuery v t r)
      (advisedPrecisionComplexityNat d B z r σ)).Dom := by
  obtain ⟨i, hi, hmin⟩ := lineEnumeration_advised_center_attained d B z r σ
  let q : Fin d → ℚ :=
    (@Encodable.decode (Fin d → ℚ) (@Primcodable.toEncodable _ _) i).getD 0
  have hq : dist (rationalEuclideanPoint q) z < dyadicRadius r := by
    rw [← euclideanPresentation_center_rationalVector d i]
    exact hi
  have hcode : natBits (euclideanCanonicalIndex d i) = rationalEuclideanVectorCode d q := by
    simp [euclideanCanonicalIndex, rationalEuclideanVectorCode, q]
  apply fibreSearchOutput_exists d B c M σ (fibreSearchQuery v t r)
    _ (rationalEuclideanVectorCode d q)
  · rw [← hcode, hmin]
  · exact fibreSearchTest_source d c v q M t r e z he hc hq hv ht hr hM

end Kolmogorov.PointToSet
