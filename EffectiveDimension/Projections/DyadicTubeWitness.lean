/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.DyadicNatDNC
import EffectiveDimension.Geometry.DyadicIncidenceInteger
import EffectiveDimension.Projections.OracleFiniteWitness
import EffectiveDimension.Projections.DyadicGreedyAcceptance
import EffectiveDimension.Projections.DyadicCellSemidecision

/-! # Computable literal dyadic tube witnesses -/

namespace Kolmogorov.PointToSet

open scoped Computability
open Encodable ComputableReals

/-- Decode the natural coordinates from a normalized word. The checker
also re-encodes the complete word, so malformed encodings are not accepted. -/
def tubeWitnessCoordinates (w : BitString) : DNCAddress :=
  (decodeBits (decodeFirst (decodeSecond w)), decodeBits (decodeSecond (decodeSecond w)))

/-- Decoding the natural coordinates of a witness word is computable. -/
theorem computable_tubeWitnessCoordinates : Computable tubeWitnessCoordinates :=
  (decodeBits_computable.comp (decodeFirst_computable.comp decodeSecond_computable)).pair
    (decodeBits_computable.comp (decodeSecond_computable.comp decodeSecond_computable))

/-- Canonical normalized word at a specified scale, using both decoded coordinates. -/
def tubeWitnessCanonical (n : ℕ) (w : BitString) : Prop :=
  let xy := tubeWitnessCoordinates w
  w = pairCode (natBits n) (pairCode (natBits xy.1) (natBits xy.2)) ∧
    xy.1 < 2^n ∧ xy.2 < 2^n

instance (n : ℕ) (w : BitString) : Decidable (tubeWitnessCanonical n w) := by
  unfold tubeWitnessCanonical
  infer_instance

/-- A word is a canonical witness at scale `n` exactly when it is the cell word of an in-range dyadic cell. -/
theorem tubeWitnessCanonical_iff (n : ℕ) (w : BitString) :
    tubeWitnessCanonical n w ↔
      ∃ Q : DyadicCellCode, w = dyadicCellWord n Q ∧ ∀ i, 0 ≤ Q i ∧ Q i < (2:ℤ)^n := by
  have hbit (i : ℕ) : decodeBits (natBits i) = i := decodeBits_natBits i
  constructor
  · rintro ⟨he,hx,hy⟩
    let q := tubeWitnessCoordinates w
    refine ⟨![(q.1:ℤ),(q.2:ℤ)],?_,?_⟩
    · simpa [dyadicCellWord,q] using he
    · intro i
      fin_cases i
      · change 0 ≤ (q.1:ℤ) ∧ (q.1:ℤ) < (2:ℤ)^n
        exact ⟨by positivity,by exact_mod_cast hx⟩
      · change 0 ≤ (q.2:ℤ) ∧ (q.2:ℤ) < (2:ℤ)^n
        exact ⟨by positivity,by exact_mod_cast hy⟩
  · rintro ⟨Q,rfl,hQ⟩
    have hc (i : Fin 2) : (Q i).toNat < 2^n := by
      have hi := (hQ i).2
      rw [← Int.toNat_of_nonneg (hQ i).1] at hi
      exact_mod_cast hi
    simpa only [tubeWitnessCanonical,tubeWitnessCoordinates,dyadicCellWord,decodeFirst_pairCode,
      decodeSecond_pairCode,hbit] using
      (show dyadicCellWord n Q = dyadicCellWord n Q ∧ (Q 0).toNat < 2^n ∧ (Q 1).toNat < 2^n from
        ⟨rfl,hc 0,hc 1⟩)

/-- Canonicity of a witness word at a scale is computable. -/
theorem computable_tubeWitnessCanonical :
    Computable₂ (fun n w => decide (tubeWitnessCanonical n w)) := by
  let Z := ℕ × BitString
  have hn : Computable (@Prod.fst ℕ BitString) := Computable.fst
  have hw : Computable (@Prod.snd ℕ BitString) := Computable.snd
  have hxy := computable_tubeWitnessCoordinates.comp hw
  have hx := Computable.fst.comp hxy
  have hy := Computable.snd.comp hxy
  have haddress := pairCode_computable.comp ((natBits_computable.comp hx).pair
    (natBits_computable.comp hy))
  have hword := pairCode_computable.comp ((natBits_computable.comp hn).pair haddress)
  have heq : Computable (fun v : BitString × BitString => decide (v.1 = v.2)) :=
    Primrec.beq.to_comp
  have hpow : Primrec₂ (fun x y : ℕ => x^y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hl := hpow.to_comp.comp (Computable.const (2:ℕ)) hn
  have hlt : Computable (fun v : ℕ × ℕ => decide (v.1 < v.2)) := Primrec.nat_lt.decide.to_comp
  have hc := Primrec.and.to_comp.comp (heq.comp (hw.pair hword))
    (Primrec.and.to_comp.comp (hlt.comp (hx.pair hl)) (hlt.comp (hy.pair hl)))
  change Computable (fun v : Z => decide (tubeWitnessCanonical v.1 v.2))
  refine hc.of_eq ?_
  intro v
  rw [show decide (tubeWitnessCanonical v.1 v.2) =
    decide (v.2 = pairCode (natBits v.1) (pairCode (natBits (tubeWitnessCoordinates v.2).1)
      (natBits (tubeWitnessCoordinates v.2).2)) ∧ (tubeWitnessCoordinates v.2).1 < 2^v.1 ∧
      (tubeWitnessCoordinates v.2).2 < 2^v.1) from rfl]
  rw [Bool.decide_and, Bool.decide_and]
  rfl

/-- Data used by the finite checker: concentration parameters, required
cardinality and the candidate point's normalized address. -/
abbrev TubeWitnessParams := DNCParams × ℕ × DNCAddress

/-- Attach finite-checker data to a separately encoded oracle budget section. -/
def tubeWitnessKey (q : TubeWitnessParams) (budget : BitString) : BitString :=
  pairCode (natBits (encode q)) budget

/-- Decode the finite-checker header. If the parameter decoder returns
none, the zero default cannot admit a nonempty witness. The specification
for packed input uses the canonical key constructor; arbitrary keys may
decode to the same header. -/
def tubeWitnessParams (key : BitString) : TubeWitnessParams :=
  (decode (decodeBits (decodeFirst key))).getD default

/-- Decoding the parameters from a key built by the canonical key constructor recovers them. -/
theorem tubeWitnessParams_key (q : TubeWitnessParams) (budget : BitString) :
    tubeWitnessParams (tubeWitnessKey q budget) = q := by
  have hbit (x : ℕ) : decodeBits (natBits x) = x := decodeBits_natBits x
  simp only [tubeWitnessParams,tubeWitnessKey,decodeFirst_pairCode,hbit,encodek,Option.getD_some]

/-- Decoding the witness parameters from a key is computable. -/
theorem computable_tubeWitnessParams : Computable tubeWitnessParams := by
  have hd : Primrec (@decode TubeWitnessParams _) := Primrec.decode
  have hg : Primrec (fun x : Option TubeWitnessParams => x.getD default) :=
    Primrec.option_getD_default
  exact hg.to_comp.comp (hd.to_comp.comp (decodeBits_computable.comp decodeFirst_computable))

attribute [local irreducible] tubeWitnessParams tubeWitnessCanonical tubeWitnessCoordinates

/-- A word is a canonical tube cell at the header's scale meeting the header's point cell. -/
def tubeWitnessWord (q : TubeWitnessParams) (w : BitString) : Bool :=
  let xy := tubeWitnessCoordinates w
  decide (tubeWitnessCanonical q.1.1 w) &&
    dyadicGraphIntegerHitBool
      (q.1.1, ((q.2.2.1:ℤ),(q.2.2.2:ℤ)), ((xy.1:ℤ),(xy.2:ℤ)))

/-- The single-word tube test is computable. -/
theorem computable_tubeWitnessWord : Computable₂ tubeWitnessWord := by
  let Z := TubeWitnessParams × BitString
  have hq : Computable (@Prod.fst TubeWitnessParams BitString) := Computable.fst
  have hw : Computable (@Prod.snd TubeWitnessParams BitString) := Computable.snd
  have hn : Computable (fun z : Z => z.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp hq)
  have hp : Computable (fun z : Z => z.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp hq)
  have hx := computable_tubeWitnessCoordinates.comp hw
  have hi : Computable (fun x : ℕ => (x:ℤ)) := primrec_natCastInt.to_comp
  have hc {X : Type} [Primcodable X] {f : X → DNCAddress} (hf : Computable f) :
      Computable (fun z => (((f z).1:ℤ),((f z).2:ℤ))) :=
    (hi.comp (Computable.fst.comp hf)).pair (hi.comp (Computable.snd.comp hf))
  have hcan : Computable (fun z : Z => decide (tubeWitnessCanonical z.1.1.1 z.2)) :=
    computable_tubeWitnessCanonical.comp hn hw
  have hargs : Computable (fun z : Z => (z.1.1.1,
      ((z.1.2.2.1:ℤ),(z.1.2.2.2:ℤ)),
      (((tubeWitnessCoordinates z.2).1:ℤ),((tubeWitnessCoordinates z.2).2:ℤ)))) :=
    hn.pair ((hc hp).pair (hc hx))
  have hh := primrec_dyadicGraphIntegerHitBool.to_comp.comp hargs
  unfold tubeWitnessWord
  exact Primrec.and.to_comp.comp hcan hh

/-- The single-word test is canonicity together with literal incidence. -/
theorem tubeWitnessWord_iff (q : TubeWitnessParams) (w : BitString) :
    tubeWitnessWord q w = true ↔ tubeWitnessCanonical q.1.1 w ∧
      DyadicTubeMeetsPointCell q.1.1 ((q.2.2.1:ℤ),(q.2.2.2:ℤ))
        (((tubeWitnessCoordinates w).1:ℤ),((tubeWitnessCoordinates w).2:ℤ)) := by
  simp only [tubeWitnessWord, Bool.and_eq_true, decide_eq_true_eq,
    dyadicGraphIntegerHitBool_iff_tubeMeets]

private def tubeWitnessSingle (xs : List BitString) (w : BitString) : Bool :=
  decide (xs.count w = 1)

private theorem computable_tubeWitnessSingle : Computable₂ tubeWitnessSingle := by
  have he : Computable₂ (fun w v : BitString => decide (w = v)) := Primrec.beq.to_comp
  have hc := computable_list_countP _ he
  have hswap : Computable (fun z : List BitString × BitString => (z.2,z.1)) :=
    Computable.snd.pair Computable.fst
  have h1 : Computable (fun x : ℕ => decide (x = 1)) :=
    Primrec.eq.decide.to_comp.comp Computable.id (Computable.const 1)
  change Computable (fun z : List BitString × BitString => tubeWitnessSingle z.1 z.2)
  refine (h1.comp (hc.comp hswap)).of_eq ?_
  rintro ⟨xs,w⟩
  simp only [tubeWitnessSingle, List.count_eq_countP]
  have hpred : (fun v : BitString => decide (w = v)) = (fun v => v == w) := by
    funext v
    apply Bool.eq_iff_iff.mpr
    simpa only [eq_comm (a := true), beq_iff_eq, decide_eq_true_eq] using
      (eq_comm : w = v ↔ v = w)
  exact congrArg (fun f : BitString → Bool => decide (xs.countP f = 1)) hpred

private theorem computable_tubeWitnessMap :
    Computable (fun ws : List BitString => ws.map tubeWitnessCoordinates) := by
  let step (_ : Unit) (s : List DNCAddress) (w : BitString) := tubeWitnessCoordinates w :: s
  have hs : Computable (fun z : (Unit × List DNCAddress) × BitString =>
      step z.1.1 z.1.2 z.2) :=
    Primrec.list_cons.to_comp.comp (computable_tubeWitnessCoordinates.comp Computable.snd)
      (Computable.snd.comp Computable.fst)
  have hf := (computable_list_foldl_param step hs).comp
    (((Computable.const ()).pair Computable.id).pair (Computable.const []))
  refine (Primrec.list_reverse.to_comp.comp hf).of_eq ?_
  intro xs
  have h (s : List DNCAddress) :
      xs.foldl (step ()) s = (xs.map tubeWitnessCoordinates).reverse ++ s := by
    induction xs generalizing s with
    | nil => simp
    | cons w xs ih => simp [step,ih]
  simp [h]

/-- Exact cardinality, distinct canonical normalized words, literal incidence
with the given point cell, and the rational descendant-count comparison. -/
def dyadicTubeWitnessCheck (key : BitString) (xs : List BitString) : Bool :=
  let q := tubeWitnessParams key
  decide (xs.length = q.2.1) &&
    xs.all (tubeWitnessSingle xs) &&
    xs.all (tubeWitnessWord q) &&
    natDyadicListNonconcentratedBool (xs.map tubeWitnessCoordinates, q.1)

/-- The tube witness checker is computable. -/
theorem computable_dyadicTubeWitnessCheck : Computable₂ dyadicTubeWitnessCheck := by
  have hk : Computable (@Prod.fst BitString (List BitString)) := Computable.fst
  have hs : Computable (@Prod.snd BitString (List BitString)) := Computable.snd
  have hq := computable_tubeWitnessParams.comp hk
  have hlen : Computable (fun z : BitString × List BitString => z.2.length) :=
    Computable.list_length.comp hs
  have hM := Computable.fst.comp (Computable.snd.comp hq)
  have he : Computable (fun z : ℕ × ℕ => decide (z.1 = z.2)) := Primrec.beq.to_comp
  have hg := he.comp (hlen.pair hM)
  have hnd := (computable_list_all_param _ computable_tubeWitnessSingle).comp (hs.pair hs)
  have hall := (computable_list_all_param _ computable_tubeWitnessWord).comp (hq.pair hs)
  have hdn := natDyadicListNonconcentratedBool_primrec.to_comp.comp
    ((computable_tubeWitnessMap.comp hs).pair (Computable.fst.comp hq))
  have hand {f g : BitString × List BitString → Bool} (hf : Computable f) (hg : Computable g) :
      Computable (fun z => f z && g z) := Primrec.and.to_comp.comp hf hg
  unfold dyadicTubeWitnessCheck
  change Computable (fun z : BitString × List BitString =>
    decide (z.2.length = (tubeWitnessParams z.1).2.1) && _ && _ && _)
  exact hand (hand (hand hg hnd) hall) hdn

/-- The checker accepts a list exactly when it has the stated length, is duplicate-free, consists of canonical witnesses whose tubes meet the point cell, and is nonconcentrated. -/
theorem dyadicTubeWitnessCheck_iff (q : TubeWitnessParams) (budget : BitString) (xs : List BitString) :
    dyadicTubeWitnessCheck (tubeWitnessKey q budget) xs = true ↔
      xs.length = q.2.1 ∧ xs.Nodup ∧
      (∀ w ∈ xs, tubeWitnessCanonical q.1.1 w ∧
        DyadicTubeMeetsPointCell q.1.1 ((q.2.2.1:ℤ),(q.2.2.2:ℤ))
          (((tubeWitnessCoordinates w).1:ℤ),((tubeWitnessCoordinates w).2:ℤ))) ∧
      NatDyadicListNonconcentrated (xs.map tubeWitnessCoordinates, q.1) := by
  simp only [dyadicTubeWitnessCheck,tubeWitnessParams_key, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq,natDyadicListNonconcentratedBool_iff,tubeWitnessSingle,
    ← List.nodup_iff_count_eq_one,tubeWitnessWord,dyadicGraphIntegerHitBool_iff_tubeMeets,
    and_assoc]


/-- Distinct canonical words at one precision decode to distinct addresses. -/
theorem tubeWitnessCoordinates_nodup_map (n : ℕ) (xs : List BitString) (hnd : xs.Nodup)
    (hcan : ∀ w ∈ xs, tubeWitnessCanonical n w) : (xs.map tubeWitnessCoordinates).Nodup := by
  apply List.Nodup.map_on _ hnd
  intro u hu v hv h
  have hu' := hcan u hu
  have hv' := hcan v hv
  unfold tubeWitnessCanonical at hu' hv'
  rw [hu'.1,hv'.1,h]

/-- Successful checks certify the rational descendant condition on the actual
decoded finite set of tubes. -/
theorem dyadicTubeWitnessCheck_rat (n a b N D M : ℕ) (pt : DNCAddress)
    (budget : BitString) (xs : List BitString)
    (h : dyadicTubeWitnessCheck (tubeWitnessKey ((n,a,b,N,D),M,pt) budget) xs = true) :
    IsDyadicNonconcentratedRational
      (dyadicAddressFamily n ((xs.map tubeWitnessCoordinates).toFinset.map natDNCAddressCode))
      a b ((N:ℚ)/(D:ℚ)) := by
  obtain ⟨_,hnd,hcan,hDNC⟩ := (dyadicTubeWitnessCheck_iff _ _ _).mp h
  have hn := tubeWitnessCoordinates_nodup_map n xs hnd (fun w hw => (hcan w hw).1)
  have hD : 0 < D := hDNC.2.2.1
  exact (natDyadicListNonconcentratedBool_iff_rat _ n a b N D hn hD).mp
    ((natDyadicListNonconcentratedBool_iff _).mpr hDNC)

/-- The external oracle-enumerable relation supplies budget membership;
the checker's header only specifies the finite geometric test. -/
def dyadicTubeWitnessBudgetRelation (P : BitString → BitString → Prop)
    (key tube : BitString) : Prop :=
  P (decodeSecond key) tube

/-- The actual finite witness set is relative RE, for any uniform budget
section, with no assumption that the budget enumeration terminates. -/
theorem isREIn_dyadicTubeWitness
    (A : Set ℕ) (P : BitString → BitString → Prop) (hP : UniformlyREIn A P) :
    IsREIn A (fun key : BitString => ∃ xs : List BitString,
      dyadicTubeWitnessCheck key xs = true ∧
      ∀ tube ∈ xs, dyadicTubeWitnessBudgetRelation P key tube) := by
  have hU : UniformlyREIn A (dyadicTubeWitnessBudgetRelation P) := by
    let Z := BitString × BitString
    have hc : Computable (fun z : Z => (decodeSecond z.1,z.2)) :=
      (decodeSecond_computable.comp Computable.fst).pair Computable.snd
    change IsREIn A (fun z : Z => P (decodeSecond z.1) z.2)
    exact IsREIn.comp (F := fun z : Z => P z.1 z.2)
      (f := fun z : Z => (decodeSecond z.1,z.2)) hP hc.computableIn
  exact isREIn_exists_finite_witness A _ hU dyadicTubeWitnessCheck computable_dyadicTubeWitnessCheck

/-- On a canonical packed key the checker operates on exactly the original
budget section supplied by the caller. -/
theorem dyadicTubeWitnessBudgetRelation_key
    (P : BitString → BitString → Prop) (q : TubeWitnessParams) (budget w : BitString) :
    dyadicTubeWitnessBudgetRelation P (tubeWitnessKey q budget) w ↔ P budget w := by
  simp only [dyadicTubeWitnessBudgetRelation,tubeWitnessKey,decodeSecond_pairCode]

/-- Specialization to the normalized, conditional-complexity budget relation. -/
theorem isREIn_dyadicBudgetTubeWitness (A : Set ℕ) :
    IsREIn A (fun key : BitString => ∃ xs : List BitString,
      dyadicTubeWitnessCheck key xs = true ∧
      ∀ tube ∈ xs, dyadicCellComplexityRelationPacked A (decodeSecond key) tube) :=
  isREIn_dyadicTubeWitness A (dyadicCellComplexityRelationPacked A)
    (dyadicCellComplexityRelation_uniformlyRE A)

end Kolmogorov.PointToSet
