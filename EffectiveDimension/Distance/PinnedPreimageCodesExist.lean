/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedCertificate
import EffectiveDimension.Distance.PinnedCertificateCompactCover
import EffectiveDimension.Distance.PinnedPreimageCodes
import EffectiveDimension.Distance.PinnedPointToSet
import EffectiveDimension.Euclidean.Presentation
import EffectiveDimension.Euclidean.RationalTranslation
import KolmogorovMathlib.Foundation.PrimrecExtras
import KolmogorovMathlib.Oracle.Joins
import Mathlib.Computability.Primrec.List

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Topology Computability

noncomputable section

private abbrev PinnedCertificateListInput :=
  (List (CompactRationalBall 1) × (Fin 2 → ℚ)) ×
    (ℕ × List PinnedBallCertificate)

private abbrev PinnedPreimageCodeInnerInput :=
  ((Fin 2 → ℚ) × List (CompactRationalBall 1)) ×
    (ℕ × List PinnedBallCertificate)

private abbrev PinnedPreimageCodePostInput :=
  ((Fin 2 → ℚ) × Option (List (CompactRationalBall 1))) ×
    Option (ℕ × List PinnedBallCertificate)

/-- The rational center at precision p named by the point oracle.
Stull, Proposition 7, using the Euclidean presentation of
Lutz–Lutz, Section 4. -/
private noncomputable def pinnedPreimageRationalCenter
    (x : PlanePoint) (p : ℕ) : Fin 2 → ℚ :=
  (@Encodable.decode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _)
    (euclideanPointIndex x p)).getD 0

/-- The point oracle computes every rational center in its Cauchy
name, and hence computes the rational center at any requested
precision. Stull, Proposition 7. -/
private theorem pinnedPreimageRationalCenter_computableIn
    (B : Set ℕ) (x : PlanePoint) :
    ComputableIn
      {charOracle (oracleJoin B (pointOracle x))}
      (pinnedPreimageRationalCenter x) := by
  have hright :
      charOracle (pointOracle x) ≤ᵀ
        charOracle (oracleJoin B (pointOracle x)) :=
    oracle_joins_right B (pointOracle x)
  have hindex :
      ComputableIn
        {charOracle (oracleJoin B (pointOracle x))}
        (euclideanPointIndex x) :=
    RecursiveIn.subst (euclideanPointIndex_computableIn x)
      (by
        simpa only [Set.mem_singleton_iff, forall_eq] using hright)
  have hdecode : Computable
      (fun i : ℕ =>
        (@Encodable.decode (Fin 2 → ℚ)
          (@Primcodable.toEncodable _ _) i).getD 0) :=
    Computable.option_getD Computable.decode (Computable.const 0)
  exact hdecode.computableIn.comp hindex

/-- The rational center supplied by the point oracle is within
the prescribed dyadic error of the pin. Stull, Proposition 7. -/
private theorem pinnedPreimageRationalCenter_close
    (x : PlanePoint) (p : ℕ) :
    dist (rationalTranslationVector
      (pinnedPreimageRationalCenter x p)) x ≤
        (pinnedDyadicRational p : ℝ) := by
  have hname :
      dist ((euclideanPresentation 2).ι (euclideanPointIndex x p)) x <
        dyadicRadius p :=
    euclideanPointIndex_spec x p
  have hcenter :
      rationalTranslationVector (pinnedPreimageRationalCenter x p) =
        (euclideanPresentation 2).ι (euclideanPointIndex x p) := by
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    funext i
    simp [pinnedPreimageRationalCenter, rationalTranslationVector,
      euclideanPresentation]
  apply le_of_lt
  calc
    dist (rationalTranslationVector
        (pinnedPreimageRationalCenter x p)) x =
        dist ((euclideanPresentation 2).ι (euclideanPointIndex x p)) x := by
          rw [hcenter]
    _ < dyadicRadius p := hname
    _ = (pinnedDyadicRational p : ℝ) := by
          simp [dyadicRadius, pinnedDyadicRational]

/-- A Boolean test for positivity of every radius in a target
cover list. This is exactly the validity condition for a decoded
cover code. Stull, Theorem 5. -/
private def pinnedPreimageTargetListValid
    (I : List (CompactRationalBall 1)) : Bool :=
  I.all (fun b => decide (0 < b.2))

/-- The target-list test accepts exactly the positive-radius lists.
Stull, Theorem 5. -/
private theorem pinnedPreimageTargetListValid_iff
    (I : List (CompactRationalBall 1)) :
    pinnedPreimageTargetListValid I = true ↔
      ∀ b ∈ I, (0 : ℚ) < b.2 := by
  simp [pinnedPreimageTargetListValid, List.all_eq_true]

/-- Positivity of all radii in a target list is computable.
Stull, Theorem 5. -/
private theorem pinnedPreimageTargetListValid_computable :
    Computable pinnedPreimageTargetListValid := by
  have hball : PrimrecPred
      (fun b : CompactRationalBall 1 => (0 : ℚ) < b.2) := by
    have hs : Primrec
        (fun b : CompactRationalBall 1 => b.2) :=
      Primrec.snd
    exact ComputableReals.primrec_ratLt.comp
      (Primrec.const (0 : ℚ)) hs
  have hlist : Primrec pinnedPreimageTargetListValid :=
    Primrec.list_all hball.decide
  exact hlist.to_comp

/-- The finite list of rational certificate tests is computable.
The fold is the Boolean conjunction in
pinnedCertificateCheckList. Stull, Proposition 7. -/
private theorem pinnedCertificateCheckList_computable :
    Computable
      (fun z : PinnedCertificateListInput =>
        pinnedCertificateCheckList
          z.1.1 z.1.2 z.2.1 z.2.2) := by
  have hsingleArg :
      Computable
        (fun z : PinnedCertificateListInput × PinnedBallCertificate =>
          ((z.1.1, (z.1.2.1, z.2)))) := by
    exact
      (Computable.fst.comp Computable.fst).pair
        ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair
          Computable.snd)
  have hsingle := pinnedCertificateCheck_primrec.comp hsingleArg
  have hlist :
      Computable (fun z : PinnedCertificateListInput => z.2.2) :=
    Computable.snd.comp Computable.snd
  have hstepArg :
      Computable
        (fun z : PinnedCertificateListInput ×
          (PinnedBallCertificate × Bool) =>
          (z.1, z.2.1)) := by
    exact Computable.fst.pair
      (Computable.fst.comp Computable.snd)
  have htest := hsingle.comp hstepArg
  have hacc : Computable
      (fun z : PinnedCertificateListInput ×
        (PinnedBallCertificate × Bool) => z.2.2) :=
    Computable.snd.comp Computable.snd
  have hand : Computable
      (fun z : Bool × Bool => z.1 && z.2) :=
    Primrec.and.to_comp
  have hstep := (hand.comp (htest.pair hacc)).to₂
  have hfold :=
    Computable.list_foldr hlist (Computable.const true) hstep
  exact hfold.of_eq fun z => by
    rcases z with ⟨⟨I, q⟩, ⟨p, certs⟩⟩
    induction certs with
    | nil =>
        rfl
    | cons cert certs ih =>
        simp [pinnedCertificateCheckList, List.all_cons, ih]

/-- A passing list of certificates has positive source-ball radii.
Stull, Proposition 7. -/
private theorem pinnedCertificateCheckList_sourceRadii_positive
    (I : List (CompactRationalBall 1))
    (q : Fin 2 → ℚ) (p : ℕ)
    (certs : List PinnedBallCertificate)
    (hcheck : pinnedCertificateCheckList I q p certs = true) :
    ∀ b ∈ certs.map (fun cert => cert.1.1),
      (0 : ℚ) < b.2 := by
  intro b hb
  rcases List.mem_map.mp hb with ⟨cert, hcert, rfl⟩
  have htest :
      pinnedCertificateCheck I q p cert = true :=
    (List.all_eq_true.mp hcheck) cert hcert
  cases hget : I[cert.2]? with
  | none =>
      simp [pinnedCertificateCheck, hget] at htest
  | some target =>
      have hconditions :=
        (pinnedCertificateCheck_eq_true_iff_of_get
          I q p cert target hget).mp htest
      exact hconditions.1

/-- Every source ball in a passing certificate list maps into
the union of the target intervals. The rational pin error is
absorbed by the two strict margin inequalities in the checker.
Stull, Proposition 7. -/
private theorem pinnedCertificateCheckList_sound
    (x : PlanePoint)
    (I : List (CompactRationalBall 1))
    (q : Fin 2 → ℚ) (p : ℕ)
    (certs : List PinnedBallCertificate)
    (hq : dist (rationalTranslationVector q) x ≤
      (pinnedDyadicRational p : ℝ))
    (hcheck : pinnedCertificateCheckList I q p certs = true) :
    pinnedUnion 2 (certs.map fun cert => cert.1.1) ⊆
      (fun y : PlanePoint => euclideanOne (dist x y)) ⁻¹'
        pinnedUnion 1 I := by
  intro y hy
  rcases hy with ⟨b, hb, hby⟩
  rcases List.mem_map.mp hb with ⟨cert, hcert, rfl⟩
  have htest :
      pinnedCertificateCheck I q p cert = true :=
    (List.all_eq_true.mp hcheck) cert hcert
  cases hget : I[cert.2]? with
  | none =>
      simp [pinnedCertificateCheck, hget] at htest
  | some target =>
      have htargetMem : target ∈ I := by
        obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
        rw [← hvalue]
        exact List.getElem_mem hi
      have hball :=
        pinnedCertificateCheck_sound I q p cert x target hget htest hq
      have htargetUnion :
          pinnedBall 1 target ⊆ pinnedUnion 1 I := by
        intro z hz
        exact ⟨target, htargetMem, hz⟩
      exact htargetUnion (hball hby)

/-- The fixed code used whenever a target cover or a certificate
payload is invalid. It represents the empty source union.
Stull, Proposition 7. -/
private def pinnedEmptyPreimageCoverCode : ℕ :=
  pinnedCoverEncode 2 []

/-- The postprocessing step for the preimage code. It accepts a
target list only when all target radii are positive, and accepts
a certificate payload only when every certificate passes.
Stull, Proposition 7. -/
private def pinnedPreimageCodePost
    (z : PinnedPreimageCodePostInput) : ℕ :=
  match z.1.2, z.2 with
  | some I, some (p, certs) =>
      if pinnedPreimageTargetListValid I &&
          pinnedCertificateCheckList I z.1.1 p certs then
        pinnedCoverEncode 2 (certs.map fun cert => cert.1.1)
      else
        pinnedEmptyPreimageCoverCode
  | _, _ => pinnedEmptyPreimageCoverCode

/-- The postprocessing step is computable from the rational pin
center, the decoded target list, and the decoded certificate
payload. Stull, Proposition 7. -/
private theorem pinnedPreimageCodePost_computable :
    Computable pinnedPreimageCodePost := by
  have hcheckArgs :
      Computable (fun z : PinnedPreimageCodeInnerInput =>
        ((z.1.2, z.1.1), z.2)) := by
    exact
      ((Computable.snd.comp Computable.fst).pair
        (Computable.fst.comp Computable.fst)).pair
        Computable.snd
  have hcheck := pinnedCertificateCheckList_computable.comp hcheckArgs
  have htargetValid : Computable
      (fun z : PinnedPreimageCodeInnerInput =>
        pinnedPreimageTargetListValid z.1.2) :=
    pinnedPreimageTargetListValid_computable.comp
      (Computable.snd.comp Computable.fst)
  have hgate : Computable
      (fun z : PinnedPreimageCodeInnerInput =>
        pinnedPreimageTargetListValid z.1.2 &&
          pinnedCertificateCheckList z.1.2 z.1.1 z.2.1 z.2.2) :=
    Primrec.and.to_comp.comp htargetValid hcheck
  have hlist : Computable
      (fun z : PinnedPreimageCodeInnerInput => z.2.2) :=
    Computable.snd.comp Computable.snd
  have hcertBall : Computable₂
      (fun (_ : PinnedPreimageCodeInnerInput)
        (cert : PinnedBallCertificate) => cert.1.1) :=
    (Computable.fst.comp (Computable.fst.comp Computable.snd)).to₂
  have hballs := Computable.list_map hlist hcertBall
  have hencode : Computable
      (fun z : PinnedPreimageCodeInnerInput =>
        pinnedCoverEncode 2
          ((z.2.2).map fun cert => cert.1.1)) := by
    exact (Computable.encode.comp hballs).of_eq fun _ => rfl
  have hinner := Computable.cond hgate hencode
    (Computable.const pinnedEmptyPreimageCoverCode)
  have hTargetArg : Computable
      (fun z :
        (((Fin 2 → ℚ) × Option (List (CompactRationalBall 1))) ×
          (ℕ × List PinnedBallCertificate)) ×
          List (CompactRationalBall 1) =>
        ((z.1.1.1, z.2), z.1.2)) := by
    exact
      ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        Computable.snd).pair
        (Computable.snd.comp Computable.fst)
  have hTargetSome := hinner.comp hTargetArg
  have hTargetCase := Computable.option_casesOn
    (Computable.snd.comp Computable.fst)
    (Computable.const pinnedEmptyPreimageCoverCode)
    hTargetSome.to₂
  have hDataArg : Computable
      (fun z : PinnedPreimageCodePostInput ×
        (ℕ × List PinnedBallCertificate) =>
        (z.1.1, z.2)) :=
    (Computable.fst.comp Computable.fst).pair Computable.snd
  have hDataSome := hTargetCase.comp hDataArg
  have hPost := Computable.option_casesOn
    Computable.snd
    (Computable.const pinnedEmptyPreimageCoverCode)
    hDataSome.to₂
  exact hPost.of_eq fun z => by
    cases hdata : z.2 with
    | none =>
        cases htarget : z.1.2 <;>
          simp [pinnedPreimageCodePost, hdata, htarget]
    | some data =>
        cases htarget : z.1.2 <;>
          simp [pinnedPreimageCodePost, hdata, htarget]

/-- The postprocessing step always returns a valid positive-radius
source-cover code. Failed checks return the valid empty code.
Stull, Proposition 7. -/
private theorem pinnedPreimageCodePost_valid
    (z : PinnedPreimageCodePostInput) :
    pinnedValidCoverCode 2 (pinnedPreimageCodePost z) := by
  cases hdata : z.2 with
  | none =>
      cases htarget : z.1.2 <;>
        simp [pinnedPreimageCodePost, pinnedEmptyPreimageCoverCode,
          hdata, htarget, pinnedValidCoverCode_encode_iff]
  | some data =>
      cases htarget : z.1.2 with
      | none =>
          simp [pinnedPreimageCodePost, pinnedEmptyPreimageCoverCode,
            hdata, htarget, pinnedValidCoverCode_encode_iff]
      | some I =>
          rcases data with ⟨p, certs⟩
          simp only [pinnedPreimageCodePost, hdata, htarget]
          cases hgate : (pinnedPreimageTargetListValid I &&
              pinnedCertificateCheckList I z.1.1 p certs) with
          | false =>
              have hgateFalse :
                  ¬ (pinnedPreimageTargetListValid I &&
                    pinnedCertificateCheckList I z.1.1 p certs) = true := by
                simp [hgate]
              rw [ite_eq_right (by decide)]
              exact (pinnedValidCoverCode_encode_iff 2 []).2 (by simp)
          | true =>
              rw [ite_eq_left rfl]
              apply (pinnedValidCoverCode_encode_iff 2 _).2
              have hcomponents :
                  pinnedPreimageTargetListValid I = true ∧
                    pinnedCertificateCheckList I z.1.1 p certs = true :=
                Bool.and_eq_true _ _ ▸ hgate
              exact pinnedCertificateCheckList_sourceRadii_positive
                I z.1.1 p certs hcomponents.2

/-- The oracle-computable code map for preimages of finite rational
cover unions. The second input encodes a precision and a finite
certificate list. The rational center is read from the pin's point
oracle. Stull, Proposition 7. -/
private noncomputable def pinnedPreimageCoverCode
    (x : PlanePoint) (z : ℕ × ℕ) : ℕ :=
  let data :=
    @Encodable.decode (ℕ × List PinnedBallCertificate)
      (@Primcodable.toEncodable _ _) z.2
  pinnedPreimageCodePost
    ((pinnedPreimageRationalCenter x ((data.getD (0, [])).1),
      pinnedCoverDecode 1 z.1), data)

/-- The code map is computable relative to the join of the base
oracle and the point oracle. Stull, Proposition 7. -/
private theorem pinnedPreimageCoverCode_computableIn
    (B : Set ℕ) (x : PlanePoint) :
    ComputableIn
      {charOracle (oracleJoin B (pointOracle x))}
      (pinnedPreimageCoverCode x) := by
  have hdata : Computable
      (fun z : ℕ × ℕ =>
        @Encodable.decode (ℕ × List PinnedBallCertificate)
          (@Primcodable.toEncodable _ _) z.2) := by
    exact Computable.decode.comp Computable.snd
  have hdefault : Computable
      (fun z : ℕ × ℕ =>
        (@Encodable.decode (ℕ × List PinnedBallCertificate)
          (@Primcodable.toEncodable _ _) z.2).getD (0, [])) :=
    Computable.option_getD hdata (Computable.const (0, []))
  have hprecision : Computable
      (fun z : ℕ × ℕ =>
        ((@Encodable.decode (ℕ × List PinnedBallCertificate)
          (@Primcodable.toEncodable _ _) z.2).getD (0, [])).1) :=
    Computable.fst.comp hdefault
  have hcenter := pinnedPreimageRationalCenter_computableIn B x
  have hq := hcenter.comp hprecision.computableIn
  have htarget : Computable
      (fun z : ℕ × ℕ => pinnedCoverDecode 1 z.1) := by
    simpa [pinnedCoverDecode] using
      (Computable.decode.comp (Computable.fst :
        Computable (fun z : ℕ × ℕ => z.1)))
  have hargs : ComputableIn
      {charOracle (oracleJoin B (pointOracle x))}
      (fun z : ℕ × ℕ =>
        ((pinnedPreimageRationalCenter x
            ((@Encodable.decode (ℕ × List PinnedBallCertificate)
              (@Primcodable.toEncodable _ _) z.2).getD (0, [])).1,
          pinnedCoverDecode 1 z.1),
          @Encodable.decode (ℕ × List PinnedBallCertificate)
            (@Primcodable.toEncodable _ _) z.2)) := by
    exact (hq.pair htarget.computableIn).pair hdata.computableIn
  have hpost := pinnedPreimageCodePost_computable.computableIn.comp hargs
  have hpostEq :
      (fun z : ℕ × ℕ =>
        pinnedPreimageCodePost
          ((pinnedPreimageRationalCenter x
              ((@Encodable.decode (ℕ × List PinnedBallCertificate)
                (@Primcodable.toEncodable _ _) z.2).getD (0, [])).1,
            pinnedCoverDecode 1 z.1),
            @Encodable.decode (ℕ × List PinnedBallCertificate)
              (@Primcodable.toEncodable _ _) z.2)) =
        pinnedPreimageCoverCode x := by
    funext z
    rfl
  exact hpost.of_eq (fun z => congrFun hpostEq z)

/-- A passing certificate list covers the compact preimage, and
the chosen precision center is supplied by the point oracle.
Stull, Proposition 7. -/
theorem pinnedPreimageCoverCodes_exists
    (B : Set ℕ) (x : PlanePoint) :
    Nonempty
      (pinnedPreimageCoverCodes (oracleJoin B (pointOracle x)) x) := by
  refine ⟨{
    code := pinnedPreimageCoverCode x
    computable := pinnedPreimageCoverCode_computableIn B x
    valid := ?_
    sound := ?_
    complete := ?_
  }⟩
  · intro k t hk
    simpa [pinnedPreimageCoverCode] using
      pinnedPreimageCodePost_valid
        ((pinnedPreimageRationalCenter x
            ((@Encodable.decode (ℕ × List PinnedBallCertificate)
              (@Primcodable.toEncodable _ _) t).getD (0, [])).1,
          pinnedCoverDecode 1 k),
          @Encodable.decode (ℕ × List PinnedBallCertificate)
            (@Primcodable.toEncodable _ _) t)
  · intro k t hk
    cases hI : pinnedCoverDecode 1 k with
    | none =>
        have hfalse : False := by
          simp [pinnedValidCoverCode, hI] at hk
        exact hfalse.elim
    | some I =>
        cases hdata :
            (@Encodable.decode (ℕ × List PinnedBallCertificate)
              (@Primcodable.toEncodable _ _) t) with
        | none =>
            have hcode : pinnedPreimageCoverCode x (k, t) =
                pinnedCoverEncode 2 [] := by
              simp [pinnedPreimageCoverCode, pinnedPreimageCodePost,
                pinnedEmptyPreimageCoverCode, hI, hdata]
            rw [hcode]
            simp [pinnedDecodedUnion, pinnedNormMap, hI, pinnedUnion]
        | some data =>
            rcases data with ⟨p, certs⟩
            let q := pinnedPreimageRationalCenter x p
            cases hgate : (pinnedPreimageTargetListValid I &&
                pinnedCertificateCheckList I q p certs) with
            | false =>
                have hcode :
                    pinnedPreimageCoverCode x (k, t) =
                      pinnedCoverEncode 2 [] := by
                  simp [pinnedPreimageCoverCode, pinnedPreimageCodePost,
                    pinnedEmptyPreimageCoverCode, hI, hdata, q, hgate]
                rw [hcode]
                simp [pinnedDecodedUnion, pinnedNormMap, hI, pinnedUnion]
            | true =>
                have hcomponents :
                    pinnedPreimageTargetListValid I = true ∧
                      pinnedCertificateCheckList I q p certs = true :=
                  Bool.and_eq_true _ _ ▸ hgate
                have hcheck := hcomponents.2
                have hq := pinnedPreimageRationalCenter_close x p
                have hs :=
                  pinnedCertificateCheckList_sound x I q p certs hq hcheck
                have hcode :
                    pinnedPreimageCoverCode x (k, t) =
                      pinnedCoverEncode 2
                        (certs.map fun cert => cert.1.1) := by
                  simp [pinnedPreimageCoverCode, pinnedPreimageCodePost,
                    hI, hdata, q, hgate]
                rw [hcode]
                have hs' :
                    pinnedUnion 2 (certs.map fun cert => cert.1.1) ⊆
                      pinnedNormMap x ⁻¹' pinnedUnion 1 I := hs
                simpa [pinnedDecodedUnion, hI] using hs'
  · intro k hk E hE hcover
    cases hI : pinnedCoverDecode 1 k with
    | none =>
        have hfalse : False := by
          simp [pinnedValidCoverCode, hI] at hk
        exact hfalse.elim
    | some I =>
        have hIpositive : ∀ b ∈ I, (0 : ℚ) < b.2 := by
          simpa [pinnedValidCoverCode, hI] using hk
        have hcoverI :
            E ⊆ pinnedNormMap x ⁻¹' pinnedUnion 1 I := by
          simpa only [pinnedDecodedUnion, hI] using hcover
        have hproperty :=
          pinnedCertificateCompactCoverProperty_of_compact
            x I hE hcoverI
        obtain ⟨p₀, hproperty⟩ := hproperty
        let p := p₀
        let q := pinnedPreimageRationalCenter x p
        have hq := pinnedPreimageRationalCenter_close x p
        obtain ⟨certs, hcheck, hcertCover⟩ :=
          hproperty p (by rfl) q hq
        let t : ℕ :=
          @Encodable.encode (ℕ × List PinnedBallCertificate)
            (@Primcodable.toEncodable _ _) (p, certs)
        have hdata :
            (@Encodable.decode (ℕ × List PinnedBallCertificate)
              (@Primcodable.toEncodable _ _) t) =
                some (p, certs) := by
          simp [t]
        have htarget : pinnedPreimageTargetListValid I = true :=
          (pinnedPreimageTargetListValid_iff I).2 hIpositive
        have hcode :
            pinnedPreimageCoverCode x (k, t) =
              pinnedCoverEncode 2 (certs.map fun cert => cert.1.1) := by
          simp [pinnedPreimageCoverCode, pinnedPreimageCodePost,
            t, hI, p, q,
            htarget, hcheck]
        refine ⟨t, ?_⟩
        rw [hcode]
        simpa [pinnedDecodedUnion] using hcertCover

/-- For every effectively compact planar set, the pinned distance
set satisfies the point-to-set formula in the join of the source
oracle and the pin's point oracle. This is Stull, Proposition 7,
together with Theorem 5, without an additional image-compactness
hypothesis. -/
theorem pinnedDistanceSet_pointToSet
    (B : Set ℕ) (x : PlanePoint) (E : Set PlanePoint)
    (hE : EffectivelyCompactIn 2 B E) :
    dimH (pinnedDistanceSet x E) =
      ⨆ y ∈ E,
        (staticPointDimensions (euclideanPresentation 1)
          (oracleJoin B (pointOracle x))
          (euclideanOne (dist x y))).1 := by
  rcases pinnedPreimageCoverCodes_exists B x with ⟨hpre⟩
  exact pinnedDistanceSet_pointToSet_of_effectiveImage B x E
    (hE.pinnedNormImage_of_preimageCodes x hpre)

end

end Kolmogorov.PointToSet
