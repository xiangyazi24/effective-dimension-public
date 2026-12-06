/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Oracle.BudgetedSearch
import EffectiveDimension.Line.LineEnumeration
import EffectiveDimension.Line.LineEnumerationBound
import EffectiveDimension.Projections.NormalRecovery
import KolmogorovMathlib.Oracle.Joins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative search for planar projection incidence

A rational test of approximate scalar projection incidence is
evaluated using a finite approximation to the unit normal. The
normal is computable from its point oracle, while a finite advice
string remains a condition to the original oracle prefix machine.

The resulting search enumerates descriptions of rational centres
from one fixed base machine, with its program budget independent
of the length of the advice condition.

Lutz–Stull (2018), Lemma 8; Lutz–Stull (2021), Lemma 3.1.
-/

namespace Kolmogorov.PointToSet

open scoped Topology ENNReal Computability RealInnerProductSpace

noncomputable section

private def projectionIncidenceSquaredDistance
    (u v : Fin 2 → ℚ) : ℚ :=
  (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2

private def projectionIncidenceInner
    (u v : Fin 2 → ℚ) : ℚ :=
  u 0 * v 0 + u 1 * v 1

private def projectionIncidenceRadius (input : BitString) : ℚ :=
  ((2 : ℚ) ^ decodeBits (decodeSecond (decodeSecond input)))⁻¹

private def projectionIncidenceError
    (input output : BitString) : ℚ :=
  let e := rationalEuclideanVectorDecode 2 (decodeFirst input)
  let t := rationalEuclideanVectorDecode 1
    (decodeFirst (decodeSecond input))
  let q := rationalEuclideanVectorDecode 2 output
  projectionIncidenceInner e q - t 0

/-- The rational incidence predicate requires the output centre
to lie within a fixed coarse enclosure and its scalar-product
error to be below a dyadic threshold. The enclosure makes the
normal-approximation error uniform over accepted centres.
Lutz–Stull (2018), Lemma 8, rational search. -/
def projectionIncidenceCoreTest
    (q₀ : Fin 2 → ℚ) (M : ℚ)
    (input output : BitString) : Bool :=
  let u := rationalEuclideanVectorDecode 2 output
  let E := projectionIncidenceError input output
  let ρ := M * projectionIncidenceRadius input
  decide (projectionIncidenceSquaredDistance u q₀ ≤ (1 / 16 : ℚ)) &&
    decide (-ρ ≤ E) && decide (E ≤ ρ)

/-- The incidence query can also carry descriptions of its coarse
enclosure, parameters, and precision without changing the rational
test. The finite advice condition is not a field of this query.
Lutz–Stull (2018), Lemma 8. -/
def projectionIncidenceTest
    (q₀ : Fin 2 → ℚ) (M : ℚ)
    (query output : BitString) : Bool :=
  projectionIncidenceCoreTest q₀ M (decodeFirst query) output

private def projectionIncidenceWord
    (e₀ : Fin 2 → ℚ) (t : ℚ) (r : ℕ) : BitString :=
  pairCode (rationalEuclideanVectorCode 2 e₀)
    (pairCode (rationalEuclideanVectorCode 1 (fun _ => t)) (natBits r))

/-- A scalar approximation, a rational normal approximation, a
precision and two rational complexity parameters form one query.
The coarse centre is supplied both as a fixed test parameter and
as a recorded observer parameter; the advice is not encoded.
Lutz–Stull (2018), Lemma 8. -/
def projectionIncidenceSearchWord
    (q₀ e₀ : Fin 2 → ℚ) (t η ε : ℚ)
    (r : ℕ) : BitString :=
  pairCode (projectionIncidenceWord e₀ t r)
    (pairCode (rationalEuclideanVectorCode 2 q₀)
      (pairCode (natBits (Encodable.encode η))
        (natBits (Encodable.encode ε))))

private theorem projectionIncidenceCoreTest_at
    (q₀ e₀ u : Fin 2 → ℚ) (M t : ℚ) (r : ℕ) :
    projectionIncidenceCoreTest q₀ M
      (projectionIncidenceWord e₀ t r)
      (rationalEuclideanVectorCode 2 u) = true ↔
      projectionIncidenceSquaredDistance u q₀ ≤ (1 / 16 : ℚ) ∧
      -(M * ((2 : ℚ) ^ r)⁻¹) ≤ projectionIncidenceInner e₀ u - t ∧
      projectionIncidenceInner e₀ u - t ≤ M * ((2 : ℚ) ^ r)⁻¹ := by
  simp only [projectionIncidenceCoreTest, projectionIncidenceWord,
    projectionIncidenceRadius, projectionIncidenceError,
    decodeFirst_pairCode, decodeSecond_pairCode,
    rationalEuclideanVectorDecode_code, natBits, decodeBits_natBits,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem projectionIncidenceCoreTest_computable
    (q₀ : Fin 2 → ℚ) (M : ℚ) :
    Computable (fun p : BitString × BitString =>
      projectionIncidenceCoreTest q₀ M p.1 p.2) := by
  let T := BitString × BitString
  have hfst : Computable (fun p : T => p.1) :=
    Computable.fst
  have hsnd : Computable (fun p : T => p.2) :=
    Computable.snd
  have hu := (rationalEuclideanVectorDecode_computable 2).comp hsnd
  have he := (rationalEuclideanVectorDecode_computable 2).comp
    (decodeFirst_computable.comp hfst)
  have ht := (rationalEuclideanVectorDecode_computable 1).comp
    (decodeFirst_computable.comp (decodeSecond_computable.comp hfst))
  have hu₀ := Computable.fin_app.comp hu (Computable.const (0 : Fin 2))
  have hu₁ := Computable.fin_app.comp hu (Computable.const (1 : Fin 2))
  have he₀ := Computable.fin_app.comp he (Computable.const (0 : Fin 2))
  have he₁ := Computable.fin_app.comp he (Computable.const (1 : Fin 2))
  have ht₀ := Computable.fin_app.comp ht (Computable.const (0 : Fin 1))
  have hd₀ := computable₂_ratSub.comp hu₀ (Computable.const (q₀ 0))
  have hd₁ := computable₂_ratSub.comp hu₁ (Computable.const (q₀ 1))
  have hs₀ := computable₂_ratMul.comp hd₀ hd₀
  have hs₁ := computable₂_ratMul.comp hd₁ hd₁
  have hsqRaw := computable₂_ratAdd.comp hs₀ hs₁
  have hsq : Computable (fun p : T =>
      projectionIncidenceSquaredDistance
        (rationalEuclideanVectorDecode 2 p.2) q₀) :=
    hsqRaw.of_eq (fun _ => by
      simp [projectionIncidenceSquaredDistance, pow_two])
  have hm₀ := computable₂_ratMul.comp he₀ hu₀
  have hm₁ := computable₂_ratMul.comp he₁ hu₁
  have hdot := computable₂_ratAdd.comp hm₀ hm₁
  have herrRaw := computable₂_ratSub.comp hdot ht₀
  have herr : Computable
      (fun p : T => projectionIncidenceError p.1 p.2) :=
    herrRaw.of_eq (fun _ => by
      simp [projectionIncidenceError, projectionIncidenceInner])
  have hexponent := decodeBits_computable.comp
    (decodeSecond_computable.comp
      (decodeSecond_computable.comp hfst))
  have hradiusRaw := computable_rational_dyadic_unit.comp hexponent
  have hradius : Computable
      (fun p : T => projectionIncidenceRadius p.1) :=
    hradiusRaw.of_eq (fun _ => rfl)
  have hρ := computable₂_ratMul.comp (Computable.const M) hradius
  have hneg := Kolmogorov.ComputableReals.computable_ratNeg.comp hρ
  have hle : Computable
      (fun ab : ℚ × ℚ => decide (ab.1 ≤ ab.2)) :=
    Kolmogorov.ComputableReals.primrec_ratLe.decide.to_comp
  have h₀ := hle.comp (hsq.pair (Computable.const (1 / 16 : ℚ)))
  have h₁ := hle.comp (hneg.pair herr)
  have h₂ := hle.comp (herr.pair hρ)
  have hand : Computable₂ (fun a b : Bool => a && b) :=
    Primrec.and.to_comp.to₂
  have hall := hand.comp (hand.comp h₀ h₁) h₂
  exact hall.of_eq (fun _ => by
    simp only [projectionIncidenceCoreTest])

/-- The rational incidence predicate has a total computable Boolean
decision procedure on its finite query and candidate code. In
particular, it is semidecidable relative to every observer.
Lutz–Stull (2018), Lemma 8, rational finite-data test. -/
theorem projectionIncidenceTest_computable
    (q₀ : Fin 2 → ℚ) (M : ℚ) :
    Computable (fun p : BitString × BitString =>
      projectionIncidenceTest q₀ M p.1 p.2) := by
  have hfirst : Computable
      (fun p : BitString × BitString => decodeFirst p.1) := by
    have h := decodeFirst_computable.comp
      (Computable.fst :
        Computable (fun p : BitString × BitString => p.1))
    exact h
  have hsnd : Computable
      (fun p : BitString × BitString => p.2) :=
    Computable.snd
  have h := (projectionIncidenceCoreTest_computable q₀ M).comp
    (hfirst.pair hsnd)
  exact h.of_eq (fun _ => rfl)

/-- The signed dyadic Cauchy name from a point oracle is used
as a rational approximation of the normal.
Lutz–Stull (2018), Lemma 8, relative direction information. -/
noncomputable def projectionDirectionApprox
    (e : PlanePoint) (r : ℕ) : Fin 2 → ℚ :=
  rationalEuclideanVectorDecode 2
    (natBits (euclideanCanonicalIndex 2 (euclideanPointIndex e r)))

/-- The observer's rational direction has strict dyadic error.
The approximation uses the canonical Euclidean presentation.
Lutz–Lutz (2018), Euclidean precision names. -/
theorem projectionDirectionApprox_dist
    (e : PlanePoint) (r : ℕ) :
    dist (rationalEuclideanPoint (projectionDirectionApprox e r)) e <
      dyadicRadius r := by
  have hdecode (i : ℕ) :
      rationalEuclideanVectorDecode 2
        (natBits (euclideanCanonicalIndex 2 i)) =
      ((@Encodable.decode (Fin 2 → ℚ)
          (@Primcodable.toEncodable _ _) i).getD 0) := by
    simp only [rationalEuclideanVectorDecode, natBits, decodeBits_natBits,
      euclideanCanonicalIndex, Encodable.encodek, Option.getD_some]
  have hcentre :
      rationalEuclideanPoint (projectionDirectionApprox e r) =
        (euclideanPresentation 2).ι (euclideanPointIndex e r) := by
    calc
      rationalEuclideanPoint (projectionDirectionApprox e r) =
          rationalEuclideanPoint
            ((@Encodable.decode (Fin 2 → ℚ)
              (@Primcodable.toEncodable _ _) (euclideanPointIndex e r)).getD 0) := by
        simpa only [projectionDirectionApprox] using
          congrArg rationalEuclideanPoint
            (hdecode (euclideanPointIndex e r))
      _ = (euclideanPresentation 2).ι (euclideanPointIndex e r) :=
        (euclideanPresentation_center_rationalVector 2
          (euclideanPointIndex e r)).symm
  rw [hcentre]
  exact euclideanPointIndex_spec e r

/-- The rational direction name is computable from the direction's
own point oracle, uniformly in precision.
Lutz–Lutz (2018), computability of Euclidean point names. -/
theorem projectionDirectionApprox_computableIn (e : PlanePoint) :
    ComputableIn {charOracle (pointOracle e)}
      (projectionDirectionApprox e) := by
  have hcode := (rationalEuclideanVectorDecode_computable 2).comp
    (natBits_computable.comp (euclideanCanonicalIndex_computable 2))
  have h := hcode.computableIn.comp (euclideanPointIndex_computableIn e)
  exact h.of_eq (fun _ => rfl)

/-- The combined oracle computes the fixed base machine and the
observer's direction name; it never treats the advice as an oracle.
Lutz–Stull (2018), Lemma 8, oracle convention. -/
def projectionObserverOracle
    (B A : Set ℕ) (e : PlanePoint) : Set ℕ :=
  oracleJoin (oracleJoin B A) (pointOracle e)

private theorem projectionObserver_base
    (B A : Set ℕ) (e : PlanePoint) :
    charOracle B ≤ᵀ charOracle (projectionObserverOracle B A e) :=
  (oracle_joins B A).trans
    (oracle_joins (oracleJoin B A) (pointOracle e))

private theorem projectionObserver_direction
    (B A : Set ℕ) (e : PlanePoint) :
    charOracle (pointOracle e) ≤ᵀ
      charOracle (projectionObserverOracle B A e) :=
  oracle_joins_right (oracleJoin B A) (pointOracle e)

/-- A query containing the direction's rational name and the
provided rational scalar approximation is computable from
the observer oracle. Its input carries the scalar code and
precision but not the finite advice condition.
Lutz–Stull (2018), Lemma 8. -/
noncomputable def projectionObserverQuery
    (e : PlanePoint) (input : BitString) : BitString :=
  pairCode
    (pairCode
      (rationalEuclideanVectorCode 2
        (projectionDirectionApprox e
          (decodeBits (decodeSecond input))))
      input) []

/-- Query formation is computable relative to the fixed observer.
The complexity of the direction approximation is not charged as
a literal part of a decoding program.
Lutz–Stull (2018), Lemma 8, observer computation. -/
theorem projectionObserverQuery_computableIn
    (B A : Set ℕ) (e : PlanePoint) :
    ComputableIn {charOracle (projectionObserverOracle B A e)}
      (projectionObserverQuery e) := by
  have hdir : ComputableIn
      {charOracle (projectionObserverOracle B A e)}
      (projectionDirectionApprox e) := by
    apply (projectionDirectionApprox_computableIn e).subst
    intro g hg
    have hg' : g = charOracle (pointOracle e) :=
      Set.mem_singleton_iff.mp hg
    subst g
    exact projectionObserver_direction B A e
  have hscale := decodeBits_computable.comp decodeSecond_computable
  have hname := hdir.comp hscale.computableIn
  have hcode := (rationalEuclideanVectorCode_computable 2).computableIn.comp hname
  have hpaired := pairCode_computable.computableIn.comp
    (hcode.pair (Computable.id.computableIn :
      ComputableIn {charOracle (projectionObserverOracle B A e)}
        (id : BitString → BitString)))
  have houter := pairCode_computable.computableIn.comp
    (hpaired.pair (Computable.const ([] : BitString)).computableIn)
  exact houter.of_eq (fun _ => rfl)

/-- The test of a candidate against the observer's rational
scalar code is relatively enumerable uniformly in the code
and candidate. This does not decide exact equality of real
projections: it semidecides the specified rational slack test.
Lutz–Stull (2018), Lemma 8, relative incidence. -/
theorem projectionIncidence_observer_semidecidable
    (B A : Set ℕ) (e : PlanePoint)
    (q₀ : Fin 2 → ℚ) (M : ℚ) :
    IsREIn (projectionObserverOracle B A e)
      (fun u : BitString × BitString =>
        projectionIncidenceTest q₀ M
          (projectionObserverQuery e u.1) u.2 = true) := by
  have hquery := projectionObserverQuery_computableIn B A e
  have hfirst : Computable
      (fun u : BitString × BitString => u.1) :=
    Computable.fst
  have hsecond : Computable
      (fun u : BitString × BitString => u.2) :=
    Computable.snd
  have hargs := (hquery.comp hfirst.computableIn).pair
    hsecond.computableIn
  have htest := (projectionIncidenceTest_computable q₀ M).computableIn.comp hargs
  have hdec : ComputableIn
      {charOracle (projectionObserverOracle B A e)}
      (fun u : BitString × BitString =>
        decide (projectionIncidenceTest q₀ M
          (projectionObserverQuery e u.1) u.2 = true)) :=
    htest.of_eq (fun u => by
      cases h : projectionIncidenceTest q₀ M
        (projectionObserverQuery e u.1) u.2 <;> simp)
  exact isREIn_of_computableIn_decide
    (projectionObserverOracle B A e) _ hdec

private theorem projectionIncidenceSquaredDistance_cast
    (u v : Fin 2 → ℚ) :
    (projectionIncidenceSquaredDistance u v : ℝ) =
      (dist (rationalEuclideanPoint u) (rationalEuclideanPoint v)) ^ 2 := by
  rw [EuclideanSpace.dist_eq]
  have hnon :
      0 ≤ ∑ j : Fin 2,
        (dist (rationalEuclideanPoint u j)
          (rationalEuclideanPoint v j)) ^ 2 := by
    positivity
  rw [Real.sq_sqrt hnon]
  simp [projectionIncidenceSquaredDistance, Fin.sum_univ_two,
    rationalEuclideanPoint_apply, Real.dist_eq, sq_abs]

private theorem projectionIncidenceInner_cast
    (u v : Fin 2 → ℚ) :
    (projectionIncidenceInner u v : ℝ) =
      projectionScalar (rationalEuclideanPoint u)
        (rationalEuclideanPoint v) := by
  simp [projectionIncidenceInner, projectionScalar, PiLp.inner_apply,
    Fin.sum_univ_two, rationalEuclideanPoint_apply]; ring

private theorem projectionIncidenceRadius_cast (r : ℕ) :
    (((2 : ℚ) ^ r)⁻¹ : ℝ) = dyadicRadius r := by
  simp [dyadicRadius, inv_pow]

private theorem projectionIncidenceSquare_bound
    (u q₀ : Fin 2 → ℚ)
    (h : projectionIncidenceSquaredDistance u q₀ ≤ (1 / 16 : ℚ)) :
    dist (rationalEuclideanPoint u)
      (rationalEuclideanPoint q₀) ≤ (1 / 4 : ℝ) := by
  have hc : (projectionIncidenceSquaredDistance u q₀ : ℝ) ≤ (1 / 16 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le.mpr h :
        (projectionIncidenceSquaredDistance u q₀ : ℝ) ≤
          ((1 / 16 : ℚ) : ℝ))
  rw [projectionIncidenceSquaredDistance_cast] at hc
  have hd : 0 ≤ dist (rationalEuclideanPoint u)
      (rationalEuclideanPoint q₀) := dist_nonneg
  nlinarith only [hc, hd]

private theorem projectionIncidenceInner_stability
    (e : PlanePoint) (u a : Fin 2 → ℚ) (r : ℕ)
    (happrox :
      dist (rationalEuclideanPoint a) e < dyadicRadius r) :
    |(projectionIncidenceInner a u : ℝ) -
        projectionScalar e (rationalEuclideanPoint u)| ≤
      dyadicRadius r * ‖rationalEuclideanPoint u‖ := by
  rw [projectionIncidenceInner_cast]
  change
    |inner ℝ (rationalEuclideanPoint a)
          (rationalEuclideanPoint u) -
      inner ℝ e (rationalEuclideanPoint u)| ≤
      dyadicRadius r * ‖rationalEuclideanPoint u‖
  rw [← inner_sub_left]
  calc
    |inner ℝ (rationalEuclideanPoint a - e)
        (rationalEuclideanPoint u)| ≤
        ‖rationalEuclideanPoint a - e‖ *
          ‖rationalEuclideanPoint u‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ dyadicRadius r * ‖rationalEuclideanPoint u‖ :=
      mul_le_mul_of_nonneg_right
        (by simpa only [dist_eq_norm] using happrox.le)
        (norm_nonneg _)

private theorem projectionIncidenceCoreTest_complete
    (q₀ a u : Fin 2 → ℚ) (M t : ℚ)
    (e z : PlanePoint) (r : ℕ)
    (he : ‖e‖ = 1) (hr : 4 ≤ r)
    (hcoarse :
      dist (rationalEuclideanPoint q₀) z < (1 / 16 : ℝ))
    (hM : ‖rationalEuclideanPoint q₀‖ + 5 ≤ (M : ℝ))
    (hdir :
      dist (rationalEuclideanPoint a) e < dyadicRadius r)
    (hscalar :
      |(t : ℝ) - projectionScalar e z| < dyadicRadius r)
    (hnear :
      dist (rationalEuclideanPoint u) z < dyadicRadius r) :
    projectionIncidenceCoreTest q₀ M
      (projectionIncidenceWord a t r)
      (rationalEuclideanVectorCode 2 u) = true := by
  have hrad : dyadicRadius r ≤ (1 / 16 : ℝ) := by
    calc
      dyadicRadius r ≤ dyadicRadius 4 := dyadicRadius_antitone hr
      _ = (1 / 16 : ℝ) := by norm_num [dyadicRadius]
  have hbox :
      dist (rationalEuclideanPoint u)
        (rationalEuclideanPoint q₀) ≤ (1 / 4 : ℝ) := by
    calc
      _ ≤ dist (rationalEuclideanPoint u) z +
            dist z (rationalEuclideanPoint q₀) := dist_triangle _ _ _
      _ ≤ dyadicRadius r + (1 / 16 : ℝ) := by
        have hcoarse' : dist z (rationalEuclideanPoint q₀) < (1 / 16 : ℝ) := by
          rwa [dist_comm]
        linarith only [hnear, hcoarse']
      _ ≤ (1 / 8 : ℝ) := by linarith only [hrad]
      _ ≤ (1 / 4 : ℝ) := by norm_num
  have hbox_sq :
      projectionIncidenceSquaredDistance u q₀ ≤ (1 / 16 : ℚ) := by
    have hnorm : 0 ≤ dist (rationalEuclideanPoint u)
        (rationalEuclideanPoint q₀) := dist_nonneg
    have hsq : (dist (rationalEuclideanPoint u)
        (rationalEuclideanPoint q₀)) ^ 2 ≤ (1 / 16 : ℝ) := by
      nlinarith only [hbox, hnorm]
    have hcast :
        (projectionIncidenceSquaredDistance u q₀ : ℝ) ≤ (1 / 16 : ℝ) := by
      rw [projectionIncidenceSquaredDistance_cast]
      exact hsq
    have h16 : ((1 / 16 : ℚ) : ℝ) = (1 / 16 : ℝ) := by norm_num
    rw [← h16] at hcast
    exact Rat.cast_le.mp hcast
  have hnorm :
      ‖rationalEuclideanPoint u‖ ≤
        ‖rationalEuclideanPoint q₀‖ + 1 / 4 := by
    calc
      ‖rationalEuclideanPoint u‖ =
          ‖(rationalEuclideanPoint u - rationalEuclideanPoint q₀) +
              rationalEuclideanPoint q₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖rationalEuclideanPoint u - rationalEuclideanPoint q₀‖ +
          ‖rationalEuclideanPoint q₀‖ := norm_add_le _ _
      _ ≤ ‖rationalEuclideanPoint q₀‖ + 1 / 4 := by
        have hdist :
            ‖rationalEuclideanPoint u - rationalEuclideanPoint q₀‖ ≤
              (1 / 4 : ℝ) := by
          simpa only [dist_eq_norm] using hbox
        linarith only [hdist]
  have hnormM : ‖rationalEuclideanPoint u‖ + 2 ≤ (M : ℝ) := by
    linarith only [hnorm, hM]
  have hdiff := projectionIncidenceInner_stability e u a r hdir
  have hproj := projectionScalar_dist_le e (rationalEuclideanPoint u) z he
  have hprojBound :
      |projectionScalar e (rationalEuclideanPoint u) - projectionScalar e z| ≤
        dyadicRadius r := by
    have h := hproj
    rw [← dist_eq_norm] at h
    exact h.trans hnear.le
  have hscalar' :
      |projectionScalar e z - (t : ℝ)| ≤ dyadicRadius r := by
    simpa only [abs_sub_comm] using hscalar.le
  have hmain :
      |(projectionIncidenceInner a u : ℝ) - (t : ℝ)| ≤
        (M : ℝ) * dyadicRadius r := by
    calc
      _ ≤ |(projectionIncidenceInner a u : ℝ) -
          projectionScalar e (rationalEuclideanPoint u)| +
        |projectionScalar e (rationalEuclideanPoint u) - (t : ℝ)| :=
        abs_sub_le _ _ _
      _ ≤ |(projectionIncidenceInner a u : ℝ) -
          projectionScalar e (rationalEuclideanPoint u)| +
        (|projectionScalar e (rationalEuclideanPoint u) -
            projectionScalar e z| +
          |projectionScalar e z - (t : ℝ)|) := by
        gcongr
        exact abs_sub_le _ _ _
      _ ≤ dyadicRadius r * ‖rationalEuclideanPoint u‖ +
          (dyadicRadius r + dyadicRadius r) := by
        linarith only [hdiff, hprojBound, hscalar']
      _ = dyadicRadius r * (‖rationalEuclideanPoint u‖ + 2) := by ring
      _ ≤ (M : ℝ) * dyadicRadius r := by
        simpa only [mul_comm] using
          mul_le_mul_of_nonneg_left hnormM (dyadicRadius_pos r).le
  have htol :
      |(projectionIncidenceInner a u - t : ℚ)| ≤
        M * ((2 : ℚ) ^ r)⁻¹ := by
    have hmain' :
        ((|projectionIncidenceInner a u - t| : ℚ) : ℝ) ≤
          ((M * ((2 : ℚ) ^ r)⁻¹ : ℚ) : ℝ) := by
      simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_inv,
        Rat.cast_pow, Rat.cast_ofNat, dyadicRadius, inv_pow,
        projectionIncidenceRadius_cast] using hmain
    exact Rat.cast_le.mp hmain'
  apply (projectionIncidenceCoreTest_at q₀ a u M t r).2
  exact ⟨hbox_sq, (abs_le.mp htol).1, (abs_le.mp htol).2⟩

/-- Every rational precision centre of the source point passes
the observer's test, independently of the finite advice.
The coarse centre and rational bound are fixed before precision.
Lutz–Stull (2018), Lemma 8, completeness of incidence search. -/
theorem projectionIncidence_centres_accepted
    (q₀ : Fin 2 → ℚ) (M t : ℚ)
    (e z : PlanePoint) (r : ℕ)
    (he : ‖e‖ = 1) (hr : 4 ≤ r)
    (hcoarse :
      dist (rationalEuclideanPoint q₀) z < (1 / 16 : ℝ))
    (hM : ‖rationalEuclideanPoint q₀‖ + 5 ≤ (M : ℝ))
    (hscalar :
      |(t : ℝ) - projectionScalar e z| < dyadicRadius r) :
    ∀ i : ℕ,
      dist ((euclideanPresentation 2).ι i) z < dyadicRadius r →
      projectionIncidenceTest q₀ M
        (projectionIncidenceSearchWord
          q₀ (projectionDirectionApprox e r) t 0 0 r)
        (natBits (euclideanCanonicalIndex 2 i)) = true := by
  intro i hi
  let q : Fin 2 → ℚ :=
    (@Encodable.decode (Fin 2 → ℚ)
      (@Primcodable.toEncodable _ _) i).getD 0
  have hq :
      dist (rationalEuclideanPoint q) z < dyadicRadius r := by
    rw [← euclideanPresentation_center_rationalVector 2 i]
    exact hi
  have hcode :
      natBits (euclideanCanonicalIndex 2 i) =
        rationalEuclideanVectorCode 2 q := by
    simp [euclideanCanonicalIndex, rationalEuclideanVectorCode, q]
  have htest :=
    projectionIncidenceCoreTest_complete
      q₀ (projectionDirectionApprox e r) q M t e z r
      he hr hcoarse hM
      (projectionDirectionApprox_dist e r) hscalar hq
  simpa only [projectionIncidenceTest,
    projectionIncidenceSearchWord,
    decodeFirst_pairCode, hcode] using htest

/-- Rational acceptance implies a nearby point on the exact
projection fibre. Both the direction and target scalar are
represented approximately; the displacement is at most a
fixed multiple of the dyadic radius.
Lutz–Stull (2018), Lemma 8; Lutz–Stull (2021),
Observation 3.2. -/
theorem projectionIncidence_exact_fibre
    (q₀ a : Fin 2 → ℚ) (M t : ℚ)
    (e z : PlanePoint) (r : ℕ)
    (he : ‖e‖ = 1)
    (hM : ‖rationalEuclideanPoint q₀‖ + 5 ≤ (M : ℝ))
    (hdir : dist (rationalEuclideanPoint a) e < dyadicRadius r)
    (hscalar : |(t : ℝ) - projectionScalar e z| < dyadicRadius r)
    (y : BitString)
    (htest :
      projectionIncidenceCoreTest q₀ M
        (projectionIncidenceWord a t r) y = true) :
    ∃ w : PlanePoint,
      projectionScalar e w = projectionScalar e z ∧
      ‖w - rationalEuclideanPoint
        (rationalEuclideanVectorDecode 2 y)‖ ≤
          (3 * (M : ℝ)) * dyadicRadius r := by
  let u := rationalEuclideanVectorDecode 2 y
  have hsameCode :
      projectionIncidenceCoreTest q₀ M
        (projectionIncidenceWord a t r)
        (rationalEuclideanVectorCode 2 u) =
      projectionIncidenceCoreTest q₀ M
        (projectionIncidenceWord a t r) y := by
    simp only [projectionIncidenceCoreTest, projectionIncidenceError,
      rationalEuclideanVectorDecode_code]; rfl
  have htestCode :
      projectionIncidenceCoreTest q₀ M
        (projectionIncidenceWord a t r)
        (rationalEuclideanVectorCode 2 u) = true := by
    rw [hsameCode]
    exact htest
  have htest' :
      projectionIncidenceSquaredDistance u q₀ ≤ (1 / 16 : ℚ) ∧
      -(M * ((2 : ℚ) ^ r)⁻¹) ≤
        projectionIncidenceInner a u - t ∧
      projectionIncidenceInner a u - t ≤
        M * ((2 : ℚ) ^ r)⁻¹ :=
    (projectionIncidenceCoreTest_at q₀ a u M t r).mp htestCode
  have hbox :=
    projectionIncidenceSquare_bound u q₀ htest'.1
  have hnorm :
      ‖rationalEuclideanPoint u‖ ≤
        ‖rationalEuclideanPoint q₀‖ + 1 / 4 := by
    calc
      ‖rationalEuclideanPoint u‖ =
          ‖(rationalEuclideanPoint u - rationalEuclideanPoint q₀) +
              rationalEuclideanPoint q₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖rationalEuclideanPoint u - rationalEuclideanPoint q₀‖ +
          ‖rationalEuclideanPoint q₀‖ := norm_add_le _ _
      _ ≤ ‖rationalEuclideanPoint q₀‖ + 1 / 4 := by
        have hdist :
            ‖rationalEuclideanPoint u - rationalEuclideanPoint q₀‖ ≤
              (1 / 4 : ℝ) := by
          simpa only [dist_eq_norm] using hbox
        linarith only [hdist]
  have hMpos : 0 ≤ (M : ℝ) := by linarith [norm_nonneg (rationalEuclideanPoint q₀)]
  have hnormM : ‖rationalEuclideanPoint u‖ + 1 ≤ (M : ℝ) := by
    linarith only [hnorm, hM]
  have hincidence :
      |(projectionIncidenceInner a u : ℝ) - (t : ℝ)| ≤
        (M : ℝ) * dyadicRadius r := by
    have ht : |projectionIncidenceInner a u - t| ≤
        M * ((2 : ℚ) ^ r)⁻¹ := abs_le.mpr ⟨htest'.2.1, htest'.2.2⟩
    have htReal :
        |((projectionIncidenceInner a u - t : ℚ) : ℝ)| ≤
          ((M * ((2 : ℚ) ^ r)⁻¹ : ℚ) : ℝ) := by
      simpa only [Rat.cast_abs] using
        (Rat.cast_le.mpr ht :
          ((|projectionIncidenceInner a u - t| : ℚ) : ℝ) ≤
            ((M * ((2 : ℚ) ^ r)⁻¹ : ℚ) : ℝ))
    simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_inv, Rat.cast_pow,
      Rat.cast_ofNat, dyadicRadius, inv_pow,
      projectionIncidenceRadius_cast] using htReal
  have hdirBound :=
    projectionIncidenceInner_stability e u a r hdir
  have hscalar' :
      |(t : ℝ) - projectionScalar e z| ≤ dyadicRadius r :=
    hscalar.le
  have hproj :
      |projectionScalar e (rationalEuclideanPoint u) -
          projectionScalar e z| ≤
        (3 * (M : ℝ)) * dyadicRadius r := by
    calc
      _ ≤ |projectionScalar e (rationalEuclideanPoint u) -
          (projectionIncidenceInner a u : ℝ)| +
        |(projectionIncidenceInner a u : ℝ) -
          projectionScalar e z| := abs_sub_le _ _ _
      _ ≤ |projectionScalar e (rationalEuclideanPoint u) -
          (projectionIncidenceInner a u : ℝ)| +
        (|(projectionIncidenceInner a u : ℝ) - (t : ℝ)| +
          |(t : ℝ) - projectionScalar e z|) := by
        gcongr
        exact abs_sub_le _ _ _
      _ ≤ dyadicRadius r * ‖rationalEuclideanPoint u‖ +
          ((M : ℝ) * dyadicRadius r + dyadicRadius r) := by
        have hsym : |projectionScalar e (rationalEuclideanPoint u) -
            (projectionIncidenceInner a u : ℝ)| ≤
              dyadicRadius r * ‖rationalEuclideanPoint u‖ := by
          simpa only [abs_sub_comm] using hdirBound
        linarith only [hsym, hincidence, hscalar']
      _ = dyadicRadius r * (‖rationalEuclideanPoint u‖ + (M : ℝ) + 1) := by
        ring
      _ ≤ (3 * (M : ℝ)) * dyadicRadius r := by
        have h := mul_le_mul_of_nonneg_left
          (by linarith only [hnormM, hMpos] :
            ‖rationalEuclideanPoint u‖ + (M : ℝ) + 1 ≤
              3 * (M : ℝ))
          (dyadicRadius_pos r).le
        nlinarith only [h]
  obtain ⟨hcorrect, herror⟩ :=
    planar_exact_fibre_adjustment e
      (rationalEuclideanPoint u) he (projectionScalar e z)
  refine ⟨rationalEuclideanPoint u +
      (projectionScalar e z -
        projectionScalar e (rationalEuclideanPoint u)) • e,
      hcorrect, ?_⟩
  calc
    ‖(rationalEuclideanPoint u +
        (projectionScalar e z -
          projectionScalar e (rationalEuclideanPoint u)) • e) -
        rationalEuclideanPoint u‖ =
      |projectionScalar e z -
        projectionScalar e (rationalEuclideanPoint u)| := herror
    _ = |projectionScalar e (rationalEuclideanPoint u) -
        projectionScalar e z| := abs_sub_comm _ _
    _ ≤ (3 * (M : ℝ)) * dyadicRadius r := hproj

/-- B-program/output records form a uniformly enumerable family
relative to the stronger observer oracle. The machine being
enumerated remains the one belonging to B.
Lutz–Stull (2018), Lemma 8, fixed-base search. -/
theorem projectionIncidenceRecord_uniformlyREIn
    (B A : Set ℕ) (e : PlanePoint)
    (q₀ : Fin 2 → ℚ) (M : ℚ) :
    UniformlyREIn (projectionObserverOracle B A e)
      (budgetedSearchRecord B (projectionIncidenceTest q₀ M)) :=
  (budgetedSearchRecord_uniformlyREIn B
    (projectionIncidenceTest q₀ M)
    (projectionIncidenceTest_computable q₀ M)).mono_oracle
      (projectionObserver_base B A e)

/-- The observer enumerates B-relative descriptions having the
same finite condition sigma and a fixed program-length budget,
selecting the first passing output of the rational incidence test.
No copy of sigma appears in the description program.
Lutz–Stull (2018), Lemma 8; Lutz–Stull (2020), Lemma 3.1. -/
noncomputable def projectionIncidenceFirstHit
    (B A : Set ℕ) (e : PlanePoint)
    (q₀ : Fin 2 → ℚ) (M : ℚ)
    (σ query : BitString) (budget : ℕ) : Part BitString :=
  (enumRecord (projectionObserverOracle B A e)
    (budgetedSearchRecord B (projectionIncidenceTest q₀ M))
    (projectionIncidenceRecord_uniformlyREIn B A e q₀ M)
    (pairCode (pairCode σ query) (natBits budget)) 0).map decodeSecond

/-- A B-relative conditional program within budget whose output
passes the rational test makes the observer's first-hit procedure
terminate. The finite advice is a condition throughout.
Lutz–Stull (2018), Lemma 8, enumeration step. -/
theorem projectionIncidenceFirstHit_exists
    (B A : Set ℕ) (e : PlanePoint)
    (q₀ : Fin 2 → ℚ) (M : ℚ)
    (σ query : BitString) (budget : ℕ)
    (hex : ∃ p y : BitString,
      p.length ≤ budget ∧
        produces (optimalOraclePrefix B) p σ y ∧
        projectionIncidenceTest q₀ M query y = true) :
    (projectionIncidenceFirstHit B A e q₀ M σ query budget).Dom := by
  obtain ⟨p, y, hlen, hproduce, htest⟩ := hex
  let O := projectionObserverOracle B A e
  let R := budgetedSearchRecord B (projectionIncidenceTest q₀ M)
  let hR := projectionIncidenceRecord_uniformlyREIn B A e q₀ M
  let k := pairCode (pairCode σ query) (natBits budget)
  have hrecord : R k (pairCode p y) := by
    simp [R, k, budgetedSearchRecord,
      decodeFirst_pairCode, decodeSecond_pairCode,
      natBits, decodeBits_natBits, hlen, hproduce, htest]
  obtain ⟨j, hj⟩ :=
    (enumRecord_range O R hR k (pairCode p y)).mp hrecord
  obtain ⟨record, hfirst⟩ :=
    enumRecord_initial_segment O R hR k (Nat.zero_le j)
      ⟨pairCode p y, hj⟩
  have hout :
      decodeSecond record ∈ projectionIncidenceFirstHit
        B A e q₀ M σ query budget := by
    change decodeSecond record ∈
      (enumRecord O R hR k 0).map decodeSecond
    exact Part.mem_map decodeSecond hfirst
  exact Part.dom_iff_mem.mpr ⟨decodeSecond record, hout⟩

/-- A first-hit output passes the observer's rational incidence
predicate and is produced by some B-program of length at most
the budget, with sigma as its unchanged condition.
Lutz–Stull (2018), Lemma 8, first-hit soundness. -/
theorem projectionIncidenceFirstHit_sound
    (B A : Set ℕ) (e : PlanePoint)
    (q₀ : Fin 2 → ℚ) (M : ℚ)
    (σ query : BitString) (budget : ℕ) (y : BitString)
    (hy : y ∈ projectionIncidenceFirstHit
      B A e q₀ M σ query budget) :
    projectionIncidenceTest q₀ M query y = true ∧
      oraclePrefixComplexityNat B y σ ≤ budget := by
  let O := projectionObserverOracle B A e
  let R := budgetedSearchRecord B (projectionIncidenceTest q₀ M)
  let hR := projectionIncidenceRecord_uniformlyREIn B A e q₀ M
  let k := pairCode (pairCode σ query) (natBits budget)
  change y ∈ (enumRecord O R hR k 0).map decodeSecond at hy
  obtain ⟨record, hrecord, hyEq⟩ := (Part.mem_map_iff _).mp hy
  have hp := enumRecord_sound O R hR k 0 record hrecord
  have hlen : (decodeFirst record).length ≤ budget := by
    simpa only [R, budgetedSearchRecord, k,
      decodeSecond_pairCode, natBits, decodeBits_natBits] using hp.2.1
  have hprod : produces (optimalOraclePrefix B) (decodeFirst record)
      σ (decodeSecond record) := by
    simpa only [R, budgetedSearchRecord, k,
      decodeFirst_pairCode, decodeSecond_pairCode] using hp.2.2.1
  have htest :
      projectionIncidenceTest q₀ M query (decodeSecond record) = true := by
    simpa only [R, budgetedSearchRecord, k,
      decodeFirst_pairCode, decodeSecond_pairCode] using hp.2.2.2
  have hcost :
      (oraclePrefixComplexityNat B (decodeSecond record) σ : ENat) ≤
        ((decodeFirst record).length : ENat) := by
    calc
      (oraclePrefixComplexityNat B (decodeSecond record) σ : ENat) =
          KP (optimalOraclePrefix B) (decodeSecond record) σ :=
        oraclePrefixComplexity_coe B _ _
      _ ≤ ((decodeFirst record).length : ENat) :=
        KP_le_programLength_of_produces hprod
  constructor
  · simpa only [hyEq] using htest
  · have hc : oraclePrefixComplexityNat B (decodeSecond record) σ ≤
        budget :=
        (ENat.natCast_le_natCast.mp hcost).trans hlen
    simpa only [hyEq] using hc

/-- An accepted minimum-cost rational centre makes the observer
search terminate at the exact advised cost. The shortest B-program
is run with sigma as a condition rather than concatenating sigma
to the program.
Lutz–Stull (2018), Lemma 8, accepted-centre search. -/
theorem projectionIncidenceFirstHit_of_centres
    (B A : Set ℕ) (e z : PlanePoint)
    (q₀ : Fin 2 → ℚ) (M t η ε : ℚ)
    (σ : BitString) (r : ℕ)
    (hr : 4 ≤ r) (he : ‖e‖ = 1)
    (hcoarse :
      dist (rationalEuclideanPoint q₀) z < (1 / 16 : ℝ))
    (hM : ‖rationalEuclideanPoint q₀‖ + 5 ≤ (M : ℝ))
    (hscalar : |(t : ℝ) - projectionScalar e z| < dyadicRadius r) :
    (projectionIncidenceFirstHit B A e q₀ M σ
      (projectionIncidenceSearchWord
        q₀ (projectionDirectionApprox e r) t η ε r)
      (advisedPrecisionComplexityNat 2 B z r σ)).Dom := by
  obtain ⟨i, hi, hmin⟩ :=
    lineEnumeration_advised_center_attained 2 B z r σ
  let y : BitString := natBits (euclideanCanonicalIndex 2 i)
  let budget := advisedPrecisionComplexityNat 2 B z r σ
  have hlen :
      (shortestConditionalProgram B σ y).length ≤ budget := by
    simpa only [shortestConditionalProgram_length, budget, y] using hmin.symm.le
  have haccepted :
      projectionIncidenceTest q₀ M
        (projectionIncidenceSearchWord
          q₀ (projectionDirectionApprox e r) t η ε r) y = true := by
    have hzero :=
      projectionIncidence_centres_accepted q₀ M t e z r
        he hr hcoarse hM hscalar i hi
    simpa only [y, projectionIncidenceSearchWord,
      projectionIncidenceTest, decodeFirst_pairCode] using hzero
  apply projectionIncidenceFirstHit_exists B A e q₀ M
  exact ⟨shortestConditionalProgram B σ y, y,
    hlen, shortestConditionalProgram_produces B σ y, haccepted⟩

end

end Kolmogorov.PointToSet
