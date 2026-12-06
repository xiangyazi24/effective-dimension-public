/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicScaleConditioned
import Mathlib.Computability.Primrec.List

/-! # Primitive recursive natural-coordinate dyadic nonconcentration checker -/
namespace Kolmogorov.PointToSet
open Primrec

/-- Nonnegative integer addresses. Lists represent families when duplicate-free. -/
abbrev DNCAddress := ℕ × ℕ
/-- Fine precision, exponent numerator and denominator, bound numerator and denominator. -/
abbrev DNCParams := ℕ × ℕ × ℕ × ℕ × ℕ

/-- The ancestor of a natural dyadic address after coarsening by `gap` levels. -/
def natDyadicAncestor (gap : ℕ) (p : DNCAddress) : DNCAddress :=
  (p.1 / (2^gap), p.2 / (2^gap))

private theorem natPowPR : Primrec₂ (fun i j : ℕ => i^j) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

/-- Taking the natural dyadic ancestor is primitive recursive. -/
theorem natDyadicAncestor_primrec : Primrec₂ natDyadicAncestor := by
  have hp : Primrec (fun z : ℕ × DNCAddress => 2 ^ z.1) :=
    natPowPR.comp (Primrec.const 2) Primrec.fst
  exact Primrec₂.mk <| (nat_div.comp (Primrec.fst.comp Primrec.snd) hp).pair
    (nat_div.comp (Primrec.snd.comp Primrec.snd) hp)

/-- Count of entries with the same ancestor as the chosen fine address. -/
def natDNCRawCount (P : List DNCAddress) (gap : ℕ) (q : DNCAddress) : ℕ :=
  (P.filter fun p => natDyadicAncestor gap p = natDyadicAncestor gap q).length

/-- The raw ancestor count is primitive recursive in the family, the gap and the chosen address. -/
theorem natDNCRawCount_primrec :
    Primrec (fun z : List DNCAddress × ℕ × DNCAddress => natDNCRawCount z.1 z.2.1 z.2.2) := by
  have hr : PrimrecRel (fun (p : DNCAddress) (z : ℕ × DNCAddress) =>
      natDyadicAncestor z.1 p = natDyadicAncestor z.1 z.2) :=
    Primrec.eq.comp (natDyadicAncestor_primrec.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
      (natDyadicAncestor_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_length.comp hr.listFilter

/-- Clear the positive denominator of `C=N/D` in the rational
descendant-count comparison. Every variable of the inequality is data. -/
def natDNCComparison (b a m N D k t : ℕ) : Prop :=
  k^b * 2^(a*m) * D^b ≤ N^b * t^b

/-- The natural comparison is exact for the rational bound `N/D`. -/
theorem natDNCComparison_iff_rat (b a m N D k t : ℕ) (hD : 0 < D) :
    natDNCComparison b a m N D k t ↔
      (k : ℚ)^b * (2 : ℚ)^(a*m) ≤ ((N : ℚ) / (D : ℚ))^b * (t : ℚ)^b := by
  have h : (0 : ℚ) < (D : ℚ)^b := pow_pos (by exact_mod_cast hD) _
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ h]
  unfold natDNCComparison
  exact_mod_cast (Iff.rfl :
    (k^b * 2^(a*m) * D^b ≤ N^b * t^b) ↔ k^b * 2^(a*m) * D^b ≤ N^b * t^b)

private abbrev DNCComparisonInput := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The cleared-denominator comparison is a primitive recursive predicate of its seven data. -/
theorem natDNCComparison_primrec :
    PrimrecPred (fun z : DNCComparisonInput =>
      natDNCComparison z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1
        z.2.2.2.2.2.1 z.2.2.2.2.2.2) := by
  have hb : Primrec (fun z : DNCComparisonInput => z.1) := Primrec.fst
  have ha : Primrec (fun z : DNCComparisonInput => z.2.1) := Primrec.fst.comp Primrec.snd
  have hm : Primrec (fun z : DNCComparisonInput => z.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hN : Primrec (fun z : DNCComparisonInput => z.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hD : Primrec (fun z : DNCComparisonInput => z.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hk : Primrec (fun z : DNCComparisonInput => z.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.snd))))
  have ht : Primrec (fun z : DNCComparisonInput => z.2.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.snd))))
  exact nat_le.comp (nat_mul.comp (nat_mul.comp (natPowPR.comp hk hb)
      (natPowPR.comp (Primrec.const 2) (nat_mul.comp ha hm))) (natPowPR.comp hD hb))
    (nat_mul.comp (natPowPR.comp hN hb) (natPowPR.comp ht hb))


/-- The input of the nonconcentration check: a list of addresses together with the parameters. -/
abbrev DNCInput := List DNCAddress × DNCParams

/-- The cleared-denominator nonconcentration inequality for the ancestor of `q` at scale `m`. -/
def natDNCAt (q : DNCAddress) (m : ℕ) (z : DNCInput) : Prop :=
  natDNCComparison z.2.2.2.1 z.2.2.1 m z.2.2.2.2.1 z.2.2.2.2.2
    (natDNCRawCount z.1 (z.2.1 - m) q) z.1.length

private theorem natDNCAt_primrec :
    PrimrecPred (fun v : DNCAddress × ℕ × DNCInput => natDNCAt v.1 v.2.1 v.2.2) := by
  let V := DNCAddress × ℕ × DNCInput
  have hq : Primrec (fun v : V => v.1) := Primrec.fst
  have hm : Primrec (fun v : V => v.2.1) := Primrec.fst.comp Primrec.snd
  have hz : Primrec (fun v : V => v.2.2) := Primrec.snd.comp Primrec.snd
  have hP := Primrec.fst.comp hz
  have hp := Primrec.snd.comp hz
  have hv := Primrec.snd.comp hp
  have hv' := Primrec.snd.comp hv
  have hv'' := Primrec.snd.comp hv'
  have hb := Primrec.fst.comp hv'
  have ha := Primrec.fst.comp hv
  have hN := Primrec.fst.comp hv''
  have hD := Primrec.snd.comp hv''
  have hg := nat_sub.comp (Primrec.fst.comp hp) hm
  have hk := natDNCRawCount_primrec.comp (hP.pair (hg.pair hq))
  have ht := Primrec.list_length.comp hP
  exact natDNCComparison_primrec.comp
    (hb.pair (ha.pair (hm.pair (hN.pair (hD.pair (hk.pair ht))))))

/-- The list predicate checks each represented ancestor at each scale.
Empty families, zero exponent denominator, and zero bound denominator
are rejected. No division of rationals is needed by the implementation. -/
def NatDyadicListNonconcentrated (z : DNCInput) : Prop :=
  0 < z.1.length ∧ 0 < z.2.2.2.1 ∧ 0 < z.2.2.2.2.2 ∧
    ∀ m < z.2.1 + 1, ∀ q ∈ z.1, natDNCAt q m z

/-- The list nonconcentration predicate is primitive recursive. -/
theorem natDyadicListNonconcentrated_primrec : PrimrecPred NatDyadicListNonconcentrated := by
  have hrow : PrimrecRel (fun (q : DNCAddress) (w : ℕ × DNCInput) =>
      natDNCAt q w.1 w.2) := natDNCAt_primrec
  have hscale : PrimrecRel (fun (m : ℕ) (z : DNCInput) =>
      ∀ q ∈ z.1, natDNCAt q m z) :=
    hrow.forall_mem_list.comp (Primrec.fst.comp Primrec.snd) Primrec.id
  have hn : Primrec (fun z : DNCInput => z.2.1 + 1) :=
    nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)
  have hP : Primrec (fun z : DNCInput => z.1.length) :=
    Primrec.list_length.comp Primrec.fst
  have hv : Primrec (fun z : DNCInput => z.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hb := Primrec.fst.comp hv
  have hD := Primrec.snd.comp (Primrec.snd.comp hv)
  have hall : PrimrecPred (fun z : DNCInput => ∀ m < z.2.1+1, ∀ q ∈ z.1, natDNCAt q m z) :=
    (hscale.forall_mem_list.comp (Primrec.list_range.comp hn) Primrec.id).of_eq (by simp)
  exact (nat_lt.comp (Primrec.const 0) hP).and
    ((nat_lt.comp (Primrec.const 0) hb).and
      ((nat_lt.comp (Primrec.const 0) hD).and hall))

instance instDecidableNatDNCComparison (b a m N D k t : ℕ) :
    Decidable (natDNCComparison b a m N D k t) := by
  unfold natDNCComparison
  infer_instance

/-- The Boolean checker of list nonconcentration. -/
def natDyadicListNonconcentratedBool (z : DNCInput) : Bool :=
  (0 < z.1.length) && (0 < z.2.2.2.1) && (0 < z.2.2.2.2.2) &&
    (List.range (z.2.1 + 1)).all (fun m => z.1.all fun q =>
      decide (natDNCComparison z.2.2.2.1 z.2.2.1 m z.2.2.2.2.1 z.2.2.2.2.2
        (natDNCRawCount z.1 (z.2.1 - m) q) z.1.length))

/-- The Boolean checker returns true exactly when the list is nonconcentrated. -/
theorem natDyadicListNonconcentratedBool_iff (z : DNCInput) :
    natDyadicListNonconcentratedBool z = true ↔ NatDyadicListNonconcentrated z := by
  simp [natDyadicListNonconcentratedBool, NatDyadicListNonconcentrated,
    natDNCAt, Bool.and_assoc]

/-- The Boolean nonconcentration checker is primitive recursive. -/
theorem natDyadicListNonconcentratedBool_primrec : Primrec natDyadicListNonconcentratedBool := by
  classical
  apply natDyadicListNonconcentrated_primrec.decide.of_eq
  intro z
  apply Bool.eq_iff_iff.mpr
  simp [natDyadicListNonconcentratedBool_iff]


/-- Embedding of the nonnegative coordinate representation in the paper
address format. Negative-address input is deliberately not normalized here. -/
def natDNCAddressCode : DNCAddress ↪ DyadicCellCode where
  toFun p := ![(p.1 : ℤ), (p.2 : ℤ)]
  inj' := by
    intro p q h
    apply Prod.ext
    · have he := congrFun h 0
      change (p.1 : ℤ) = (q.1 : ℤ) at he
      exact_mod_cast he
    · have he := congrFun h 1
      change (p.2 : ℤ) = (q.2 : ℤ) at he
      exact_mod_cast he

/-- The dyadic ancestor address of a coded natural address is the code of the natural ancestor after the corresponding gap. -/
theorem dyadicAncestorAddress_natDNCAddressCode (m n : ℕ) (p : DNCAddress) :
    dyadicAncestorAddress m n (natDNCAddressCode p) =
      natDNCAddressCode (natDyadicAncestor (n-m) p) := by
  funext i
  fin_cases i
  · change (p.1 : ℤ) / (2 : ℤ)^(n-m) = (↑(p.1 / (2 : ℕ)^(n-m)) : ℤ)
    norm_cast
  · change (p.2 : ℤ) / (2 : ℤ)^(n-m) = (↑(p.2 / (2 : ℕ)^(n-m)) : ℤ)
    norm_cast

private theorem natDNCRawCount_eq_descendantCount (P : List DNCAddress) (hd : P.Nodup)
    (m n : ℕ) (q : DNCAddress) :
    natDNCRawCount P (n-m) q =
      dyadicDescendantCount (dyadicAddressFamily n (P.toFinset.map natDNCAddressCode)) m
        (natDNCAddressCode (natDyadicAncestor (n-m) q)) := by
  classical
  let S := P.filter fun p => natDyadicAncestor (n-m) p = natDyadicAncestor (n-m) q
  have hS : S.Nodup := hd.filter _
  have he : S.toFinset.map natDNCAddressCode =
      (P.toFinset.map natDNCAddressCode).filter (fun p => dyadicAncestorAddress m n p =
        natDNCAddressCode (natDyadicAncestor (n-m) q)) := by
    ext p
    simp only [Finset.mem_map, Finset.mem_filter, List.mem_toFinset, S, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨u, ⟨hu, he⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, by rw [dyadicAncestorAddress_natDNCAddressCode, he]⟩
    · rintro ⟨⟨u, hu, rfl⟩, he⟩
      rw [dyadicAncestorAddress_natDNCAddressCode] at he
      exact ⟨u, ⟨hu, natDNCAddressCode.injective he⟩, rfl⟩
  change S.length = _
  unfold dyadicDescendantCount dyadicCellInside dyadicAddressFamily
  have hc := congrArg Finset.card he
  simpa [List.toFinset_card_of_nodup hS] using hc

/-- On duplicate-free input and a positive bound denominator, the executable
list checker agrees with the existing finite family rational test. -/
theorem natDyadicListNonconcentratedBool_iff_rat
    (P : List DNCAddress) (n a b N D : ℕ) (hd : P.Nodup) (hD : 0 < D) :
    natDyadicListNonconcentratedBool (P,n,a,b,N,D) = true ↔
      IsDyadicNonconcentratedRational
        (dyadicAddressFamily n (P.toFinset.map natDNCAddressCode)) a b ((N : ℚ)/(D : ℚ)) := by
  classical
  let F := dyadicAddressFamily n (P.toFinset.map natDNCAddressCode)
  have hcard : F.cells.card = P.length := by
    simp [F, dyadicAddressFamily, List.toFinset_card_of_nodup hd]
  have hn : F.cells.Nonempty ↔ 0 < P.length := by rw [← Finset.card_pos, hcard]
  have hC : (0 : ℚ) ≤ (N : ℚ)/(D : ℚ) := by positivity
  rw [natDyadicListNonconcentratedBool_iff]
  change (0 < P.length ∧ 0 < b ∧ 0 < D ∧ ∀ m < n+1, ∀ q ∈ P,
    natDNCComparison b a m N D (natDNCRawCount P (n-m) q) P.length) ↔
      IsDyadicNonconcentratedRational F a b ((N : ℚ)/(D : ℚ))
  unfold IsDyadicNonconcentratedRational
  rw [hn]
  constructor
  · rintro ⟨hp,hb,_,h⟩
    refine ⟨hp,hb,hC,?_⟩
    intro m hm Q hQ
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hQ
    change p ∈ P.toFinset.map natDNCAddressCode at hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    change (dyadicDescendantCount F m (dyadicAncestorAddress m n (natDNCAddressCode q)) : ℚ)^b * _ ≤ _
    rw [dyadicAncestorAddress_natDNCAddressCode, ← natDNCRawCount_eq_descendantCount P hd m n q, hcard]
    exact (natDNCComparison_iff_rat b a m N D _ _ hD).mp
      (h m (Finset.mem_range.mp hm) q (List.mem_toFinset.mp hq))
  · rintro ⟨hp,hb,_,h⟩
    refine ⟨hp,hb,hD,?_⟩
    intro m hm q hq
    apply (natDNCComparison_iff_rat b a m N D _ _ hD).mpr
    rw [natDNCRawCount_eq_descendantCount P hd m n q, ← hcard]
    apply h m (Finset.mem_range.mpr hm)
    exact Finset.mem_image.mpr ⟨natDNCAddressCode q,
      Finset.mem_map.mpr ⟨q,List.mem_toFinset.mpr hq,rfl⟩,
      dyadicAncestorAddress_natDNCAddressCode m n q⟩

end Kolmogorov.PointToSet
