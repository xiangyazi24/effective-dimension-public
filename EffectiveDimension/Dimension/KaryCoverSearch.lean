/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.MeasureGaleBasic
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import KolmogorovMathlib.MonotoneComplexity.ComputableListTools
import Mathlib.Computability.Primrec.List

/-!
# Effective search for small cylinder covers over a finite alphabet

A `k`-ary port of the binary small-cover search used for computably closed
Cantor classes: a set whose complement is an effectively enumerated union of
cylinders, and which has cylinder covers of arbitrarily small rounded
`s`-cost, has such covers computably in the cost bound.
-/

namespace Kolmogorov.LutzMayordomo

open Kolmogorov

variable {k : ℕ}

/-! ## Rounded cost -/

/-- Rounded `s`-cost with `s = a/b`: `∑_{w ∈ L} (1/k)^{⌊|w| a / b⌋}`. -/
def karyRoundedCost (k a b : ℕ) (L : List (List (Fin k))) : ℚ :=
  (L.map (fun w => ((k : ℚ)⁻¹) ^ (w.length * a / b))).sum

theorem computable_ratPowConst (c : ℚ) : Computable (fun n : ℕ => c ^ n) := by
  have hstep : Computable₂ (fun (_ : ℕ) (p : ℕ × ℚ) => p.2 * c) := by
    have h := computable₂_ratMul.comp
      ((Computable.snd (α := ℕ) (β := ℚ)).comp (Computable.snd (α := ℕ) (β := ℕ × ℚ)))
      (Computable.const c)
    exact (h.of_eq fun _ => rfl).to₂
  refine (Computable.nat_rec Computable.id (Computable.const (1 : ℚ)) hstep).of_eq ?_
  intro n
  induction n with
  | zero => simp
  | succ n ih => simp only [id_eq] at ih ⊢; rw [ih, pow_succ]

theorem karyRoundedWeight_computable (k a b : ℕ) :
    Computable (fun w : List (Fin k) => ((k : ℚ)⁻¹) ^ (w.length * a / b)) := by
  have hmul := Primrec.nat_mul.comp (Primrec.list_length (α := Fin k)) (Primrec.const a)
  have hfloor := Primrec.nat_div.comp hmul (Primrec.const b)
  have h := (computable_ratPowConst ((k : ℚ)⁻¹)).comp hfloor.to_comp
  exact h.of_eq (fun _ => rfl)

private def karyRoundedStep (k a b : ℕ) (_ : List (List (Fin k)))
    (p : ℚ × List (Fin k)) : ℚ :=
  p.1 + ((k : ℚ)⁻¹) ^ (p.2.length * a / b)

private theorem karyRoundedStep_computable (k a b : ℕ) :
    Computable₂ (karyRoundedStep k a b) := by
  have hout := Computable.snd (α := List (List (Fin k))) (β := ℚ × List (Fin k))
  have hacc := (Computable.fst (α := ℚ) (β := List (Fin k))).comp hout
  have hword := (Computable.snd (α := ℚ) (β := List (Fin k))).comp hout
  have hweight := (karyRoundedWeight_computable k a b).comp hword
  have h := computable₂_ratAdd.comp hacc hweight
  exact (h.of_eq (fun _ => rfl)).to₂

theorem karyRoundedCost_computable (k a b : ℕ) : Computable (karyRoundedCost k a b) := by
  have h := computable_list_foldl
    (Computable.id : Computable (fun L : List (List (Fin k)) => L))
    (Computable.const (0 : ℚ)) (karyRoundedStep_computable k a b)
  have hfold : ∀ (L : List (List (Fin k))) (q : ℚ),
      L.foldl (fun z w => z + ((k : ℚ)⁻¹) ^ (w.length * a / b)) q =
      q + karyRoundedCost k a b L := by
    intro L
    induction L with
    | nil =>
        intro q
        simp only [List.foldl_nil, karyRoundedCost, List.map_nil, List.sum_nil, add_zero]
    | cons w L ih =>
        intro q
        rw [List.foldl_cons, ih]
        simp only [karyRoundedCost, List.map_cons, List.sum_cons]
        ring
  exact h.of_eq (fun L => by
    simpa only [karyRoundedStep, id_eq, zero_add] using hfold L 0)

/-! ## Topology of cylinders -/

private theorem cyl_eq_iInter (w : List (Fin k)) :
    (cyl w : Set (ℕ → Fin k)) =
      ⋂ i : Fin w.length, (fun S : ℕ → Fin k => S i) ⁻¹' {w[i]} := by
  ext S
  simp only [cyl, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
    Set.mem_singleton_iff]
  constructor
  · intro h i
    have hi : (i : ℕ) < (seqPrefix S w.length).length := by simp
    have := List.getElem_of_eq h hi
    simpa [seqPrefix] using this
  · intro h
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simpa [seqPrefix] using h ⟨i, h2⟩

theorem isOpen_cyl (w : List (Fin k)) : IsOpen (cyl w : Set (ℕ → Fin k)) := by
  rw [cyl_eq_iInter]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_discrete _).preimage (continuous_apply (i : ℕ))

private theorem isOpen_optCyl (o : Option (List (Fin k))) :
    IsOpen (o.elim ∅ cyl : Set (ℕ → Fin k)) := by
  cases o with
  | none => exact isOpen_empty
  | some w => exact isOpen_cyl w

/-- Finite subcover: a closed set covered by countably many cylinders is covered by finitely many of them. -/
theorem exists_finite_cyl_subcover {X : Set (ℕ → Fin k)} (hX : IsClosed X)
    (o : ℕ → Option (List (Fin k))) (hcov : X ⊆ ⋃ n, (o n).elim ∅ cyl) :
    ∃ N : ℕ, X ⊆ ⋃ n ∈ Finset.range N, (o n).elim ∅ cyl := by
  obtain ⟨J, hJ⟩ := hX.isCompact.elim_finite_subcover
    (fun n => (o n).elim ∅ cyl) (fun n => isOpen_optCyl (o n)) hcov
  refine ⟨J.sup id + 1, ?_⟩
  intro x hx
  obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp (hJ hx)
  exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)), hxn⟩

/-! ## Words of a fixed length -/

/-- All words of length `N` over `Fin k`. -/
def allWords (k : ℕ) : ℕ → List (List (Fin k))
  | 0 => [[]]
  | n + 1 => (List.finRange k).flatMap (fun a => (allWords k n).map (a :: ·))

theorem mem_allWords_iff (N : ℕ) (w : List (Fin k)) :
    w ∈ allWords k N ↔ w.length = N := by
  induction N generalizing w with
  | zero => simp [allWords]
  | succ n ih =>
      simp only [allWords, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
      constructor
      · rintro ⟨a, v, hv, rfl⟩
        simp [(ih v).mp hv]
      · intro hw
        cases w with
        | nil => simp at hw
        | cons a v =>
            exact ⟨a, v, (ih v).mpr (by simpa using hw), rfl⟩

def allWordsStep (k : ℕ) (_ : ℕ) (L : List (List (Fin k))) : List (List (Fin k)) :=
  (List.finRange k).flatMap (fun a => L.map (a :: ·))

theorem allWordsStep_primrec (k : ℕ) : Primrec₂ (allWordsStep k) := by
  have hcons : Primrec₂ (fun (q : (ℕ × List (List (Fin k))) × Fin k) (w : List (Fin k)) =>
      q.2 :: w) :=
    (Primrec.list_cons.comp ((Primrec.snd).comp Primrec.fst) Primrec.snd).to₂
  have hmap : Primrec₂ (fun (p : ℕ × List (List (Fin k))) (a : Fin k) =>
      p.2.map (a :: ·)) :=
    (Primrec.list_map ((Primrec.snd).comp Primrec.fst) hcons).to₂
  have h := Primrec.list_flatMap (Primrec.const (List.finRange k)) hmap
  exact (h.of_eq fun _ => rfl).to₂

theorem allWords_primrec (k : ℕ) : Primrec (allWords k) := by
  refine (Primrec.nat_rec₁ [[]] (allWordsStep_primrec k)).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [allWords, ← ih]; rfl

/-! ## Finite snapshots of an enumeration -/

private def karyEnumValues (f : ℕ → Option (List (Fin k))) : ℕ → List (List (Fin k))
  | 0 => []
  | s + 1 => karyEnumValues f s ++ (f s).toList

private theorem computable_karyEnumValues {α : Type*} [Primcodable α]
    {f : α → ℕ → Option (List (Fin k))} (hf : Computable₂ f) :
    Computable (fun p : α × ℕ => karyEnumValues (f p.1) p.2) := by
  have hstep : Computable₂ (fun (a : α × ℕ) (q : ℕ × List (List (Fin k))) =>
      q.2 ++ (f a.1 q.1).toList) := by
    have hfa : Computable (fun r : (α × ℕ) × (ℕ × List (List (Fin k))) => f r.1.1 r.2.1) :=
      hf.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
    have htail : Computable (fun r : (α × ℕ) × (ℕ × List (List (Fin k))) =>
        (f r.1.1 r.2.1).toList) :=
      Primrec.optionToList.to_comp.comp hfa
    exact (Computable.list_append.comp (Computable.snd.comp Computable.snd) htail).to₂
  refine (Computable.nat_rec Computable.snd (Computable.const []) hstep).of_eq ?_
  intro p
  induction p.2 with
  | zero => rfl
  | succ s ih => simp [karyEnumValues, ih]

private theorem mem_karyEnumValues_iff (f : ℕ → Option (List (Fin k))) (s : ℕ)
    (x : List (Fin k)) :
    x ∈ karyEnumValues f s ↔ ∃ i < s, f i = some x := by
  induction s with
  | zero => simp [karyEnumValues]
  | succ s ih =>
      rw [karyEnumValues, List.mem_append, ih]
      constructor
      · rintro (⟨i, hi, hfi⟩ | hx)
        · exact ⟨i, by omega, hfi⟩
        · cases hfs : f s with
          | none => rw [hfs] at hx; simp at hx
          | some y =>
              rw [hfs] at hx
              simp only [Option.toList_some, List.mem_singleton] at hx
              exact ⟨s, by omega, by rw [hfs, hx]⟩
      · rintro ⟨i, hi, hfi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inl ⟨i, hlt, hfi⟩
        · right
          rw [hfi]
          simp

/-! ## Level-coverage certificates -/

private def karyLevelCovered (L : List (List (Fin k))) (N : ℕ) : Prop :=
  ∀ w ∈ allWords k N, ∃ v ∈ L, v <+: w

private instance karyLevelCoveredDecidable (L : List (List (Fin k))) (N : ℕ) :
    Decidable (karyLevelCovered L N) := by
  unfold karyLevelCovered
  infer_instance

private theorem karyLevelCovered_primrec :
    PrimrecRel (karyLevelCovered (k := k)) := by
  have htake := (Primrec.list_take (α := Fin k)).comp
    ((Primrec.list_length (α := Fin k)).comp Primrec.fst) Primrec.snd
  have heq := (Primrec.eq (α := List (Fin k))).comp htake Primrec.fst
  have hp : PrimrecRel (fun v w : List (Fin k) => v <+: w) :=
    PrimrecPred.of_eq heq (fun p => by
      constructor
      · intro h; exact List.prefix_iff_eq_take.mpr h.symm
      · intro h; exact (List.prefix_iff_eq_take.mp h).symm)
  have hex := hp.exists_mem_list
  have hall := hex.swap.forall_mem_list
  have h := hall.comp ((allWords_primrec k).comp Primrec.snd) Primrec.fst
  exact PrimrecPred.of_eq h (fun _ => Iff.rfl)

private theorem exists_karyLevelCovered (L : List (List (Fin k)))
    (hL : (Set.univ : Set (ℕ → Fin k)) ⊆ ⋃ w ∈ L, cyl w) :
    ∃ N : ℕ, karyLevelCovered L N := by
  classical
  refine ⟨L.toFinset.sup List.length + 1, ?_⟩
  intro w hw
  have hwlen := (mem_allWords_iff _ w).mp hw
  cases w with
  | nil => simp at hwlen
  | cons a u =>
      let S : ℕ → Fin k := fun i => (a :: u).getD i a
      have hS : seqPrefix S (a :: u).length = a :: u := by
        apply List.ext_getElem (by simp)
        intro i h1 h2
        simp [seqPrefix, S, List.getElem?_eq_getElem h2]
      obtain ⟨v, hv, hvx⟩ := Set.mem_iUnion₂.mp (hL (Set.mem_univ S))
      refine ⟨v, hv, ?_⟩
      have hvlen : v.length ≤ (a :: u).length := by
        rw [hwlen]
        exact Nat.le_succ_of_le
          (Finset.le_sup (f := List.length) (List.mem_toFinset.mpr hv))
      have hpre := seqPrefix_prefix S hvlen
      have heq : seqPrefix S v.length = v := hvx
      rwa [heq, hS] at hpre

private theorem exists_karyCoverCertificate
    {X : Set (ℕ → Fin k)} {f : ℕ → Option (List (Fin k))}
    (hcompl : Xᶜ = ⋃ i, (f i).elim ∅ cyl)
    (L : List (List (Fin k))) (hL : X ⊆ ⋃ w ∈ L, cyl w) :
    ∃ t N : ℕ, karyLevelCovered (L ++ karyEnumValues f t) N := by
  classical
  let U : ℕ → Set (ℕ → Fin k) := fun i =>
    (⋃ w ∈ L, cyl w) ∪ (f i).elim ∅ cyl
  have hopen : ∀ i, IsOpen (U i) := by
    intro i
    apply IsOpen.union
    · exact isOpen_iUnion fun w => isOpen_iUnion fun _ => isOpen_cyl w
    · exact isOpen_optCyl (f i)
  have hcover : (Set.univ : Set (ℕ → Fin k)) ⊆ ⋃ i, U i := by
    intro x _
    by_cases hx : x ∈ X
    · exact Set.mem_iUnion.mpr ⟨0, Or.inl (hL hx)⟩
    · have hxc : x ∈ ⋃ i, (f i).elim ∅ cyl := by
        rw [← hcompl]
        exact hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxc
      exact Set.mem_iUnion.mpr ⟨i, Or.inr hi⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  have hwhole : (Set.univ : Set (ℕ → Fin k)) ⊆
      ⋃ w ∈ L ++ karyEnumValues f (T.sup id + 1), cyl w := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hT hx)
    rcases hxi with hleft | hright
    · obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp hleft
      exact Set.mem_iUnion₂.mpr ⟨w, List.mem_append.mpr (Or.inl hw), hxw⟩
    · cases hfi : f i with
      | none => simp [hfi] at hright
      | some w =>
          have hw : w ∈ karyEnumValues f (T.sup id + 1) :=
            (mem_karyEnumValues_iff f _ w).mpr
              ⟨i, lt_of_le_of_lt (Finset.le_sup (f := id) hi)
                (Nat.lt_succ_self _), hfi⟩
          exact Set.mem_iUnion₂.mpr
            ⟨w, List.mem_append.mpr (Or.inr hw), by simpa [hfi] using hright⟩
  obtain ⟨N, hN⟩ := exists_karyLevelCovered
    (L ++ karyEnumValues f (T.sup id + 1)) hwhole
  exact ⟨T.sup id + 1, N, hN⟩

private theorem karyLevelCovered_sound
    {X : Set (ℕ → Fin k)} {f : ℕ → Option (List (Fin k))}
    (hcompl : Xᶜ = ⋃ i, (f i).elim ∅ cyl)
    {L : List (List (Fin k))} {t N : ℕ}
    (hcert : karyLevelCovered (L ++ karyEnumValues f t) N) :
    X ⊆ ⋃ w ∈ L, cyl w := by
  intro x hx
  have hp : seqPrefix x N ∈ allWords k N :=
    (mem_allWords_iff N _).mpr (seqPrefix_length x N)
  obtain ⟨w, hw, hwp⟩ := hcert (seqPrefix x N) hp
  have hxw : x ∈ cyl w := (eq_seqPrefix_of_prefix hwp).symm
  rcases List.mem_append.mp hw with hleft | hright
  · exact Set.mem_iUnion₂.mpr ⟨w, hleft, hxw⟩
  · obtain ⟨i, _, hfi⟩ := (mem_karyEnumValues_iff f t w).mp hright
    have hxc : x ∈ Xᶜ := by
      rw [hcompl]
      exact Set.mem_iUnion.mpr ⟨i, by simpa [hfi] using hxw⟩
    exact (hxc hx).elim

/-! ## Certificate search -/

private abbrev KaryCoverCertificate (k : ℕ) : Type :=
  List (List (Fin k)) × (ℕ × ℕ)

private def karyCertificateOfCode (k : ℕ) (n : ℕ) : KaryCoverCertificate k :=
  (Encodable.decode n).getD ([], 0, 0)

private theorem karyCertificateOfCode_computable (k : ℕ) :
    Computable (karyCertificateOfCode k) := by
  have h := Computable.option_getD
    (Computable.decode (α := KaryCoverCertificate k)) (Computable.const ([], 0, 0))
  exact h.of_eq (fun _ => rfl)

private def karyCertificateCovers (f : ℕ → Option (List (Fin k)))
    (c : KaryCoverCertificate k) : Bool :=
  decide (karyLevelCovered (c.1 ++ karyEnumValues f c.2.1) c.2.2)

private theorem karyCertificateCovers_computable
    (f : ℕ → Option (List (Fin k))) (hf : Computable f) :
    Computable (karyCertificateCovers f) := by
  have hL := Computable.fst (α := List (List (Fin k))) (β := ℕ × ℕ)
  have hout := Computable.snd (α := List (List (Fin k))) (β := ℕ × ℕ)
  have ht := (Computable.fst (α := ℕ) (β := ℕ)).comp hout
  have hN := (Computable.snd (α := ℕ) (β := ℕ)).comp hout
  have hseq := hf.comp (Computable.snd (α := Unit) (β := ℕ))
  have hvalues := computable_karyEnumValues hseq.to₂
  have he := hvalues.comp ((Computable.const ()).pair ht)
  have happend := Computable.list_append.comp hL he
  have htest : Computable (fun p : List (List (Fin k)) × ℕ =>
      decide (karyLevelCovered p.1 p.2)) := karyLevelCovered_primrec.decide.to_comp
  have h := htest.comp (happend.pair hN)
  exact h.of_eq (fun _ => rfl)

private def karyCertificateBudget (k a b : ℕ) (p : ℚ × KaryCoverCertificate k) : Bool :=
  decide (karyRoundedCost k a b p.2.1 < p.1)

private theorem karyCertificateBudget_computable (k a b : ℕ) :
    Computable (karyCertificateBudget k a b) := by
  have heps := Computable.fst (α := ℚ) (β := KaryCoverCertificate k)
  have hc := Computable.snd (α := ℚ) (β := KaryCoverCertificate k)
  have hL := (Computable.fst (α := List (List (Fin k))) (β := ℕ × ℕ)).comp hc
  have hcost := (karyRoundedCost_computable k a b).comp hL
  have h := ComputableReals.primrec_ratLt.decide.to_comp.comp hcost heps
  exact h.of_eq (fun _ => rfl)

private def karyCertificateTest (f : ℕ → Option (List (Fin k))) (a b : ℕ)
    (p : ℚ × ℕ) : Bool :=
  decide (p.1 ≤ 0) ||
    (karyCertificateCovers f (karyCertificateOfCode k p.2) &&
      karyCertificateBudget k a b (p.1, karyCertificateOfCode k p.2))

private theorem karyCertificateTest_computable
    (f : ℕ → Option (List (Fin k))) (hf : Computable f) (a b : ℕ) :
    Computable (karyCertificateTest f a b) := by
  have heps := Computable.fst (α := ℚ) (β := ℕ)
  have hindex := Computable.snd (α := ℚ) (β := ℕ)
  have hc := (karyCertificateOfCode_computable k).comp hindex
  have hcover := (karyCertificateCovers_computable f hf).comp hc
  have hbudget := (karyCertificateBudget_computable k a b).comp (heps.pair hc)
  have hnonpos := ComputableReals.primrec_ratLe.decide.to_comp.comp
    heps (Computable.const (0 : ℚ))
  have hboth := Primrec.and.to_comp.comp hcover hbudget
  have h := Primrec.or.to_comp.comp hnonpos hboth
  exact h.of_eq (fun _ => rfl)

/-- Effective search for small covers of a set whose complement is an effectively enumerated union of cylinders. -/
theorem karySmallCovers_computable {X : Set (ℕ → Fin k)}
    (f : ℕ → Option (List (Fin k))) (hf : Computable f)
    (hcompl : Xᶜ = ⋃ i, (f i).elim ∅ cyl) (a b : ℕ)
    (hsmall : ∀ ε : ℚ, 0 < ε → ∃ L : List (List (Fin k)),
      X ⊆ ⋃ w ∈ L, cyl w ∧ karyRoundedCost k a b L < ε) :
    ∃ g : ℚ → List (List (Fin k)), Computable g ∧
      ∀ ε : ℚ, 0 < ε → X ⊆ ⋃ w ∈ g ε, cyl w ∧ karyRoundedCost k a b (g ε) < ε := by
  classical
  have hex : ∀ ε : ℚ, ∃ n : ℕ, karyCertificateTest f a b (ε, n) = true := by
    intro ε
    by_cases hε : 0 < ε
    · obtain ⟨L, hL, hcost⟩ := hsmall ε hε
      obtain ⟨t, N, hN⟩ := exists_karyCoverCertificate hcompl L hL
      refine ⟨Encodable.encode ((L, t, N) : KaryCoverCertificate k), ?_⟩
      simp [karyCertificateTest, karyCertificateOfCode,
        karyCertificateCovers, karyCertificateBudget, not_le.mpr hε, hN, hcost]
    · have hnonpos : ε ≤ 0 := le_of_not_gt hε
      exact ⟨0, by simp [karyCertificateTest, hnonpos]⟩
  have hdecide := (karyCertificateTest_computable f hf a b).of_eq
    (g := fun p : ℚ × ℕ => decide (karyCertificateTest f a b p = true))
    (fun p => by cases karyCertificateTest f a b p <;> simp)
  have hfind := Computable.find hdecide.computablePred hex
  have hc := (karyCertificateOfCode_computable k).comp hfind
  have hg := (Computable.fst (α := List (List (Fin k))) (β := ℕ × ℕ)).comp hc
  refine ⟨fun ε => (karyCertificateOfCode k (Nat.find (hex ε))).1,
    hg.of_eq (fun _ => rfl), ?_⟩
  intro ε hε
  beta_reduce
  obtain ⟨n0, hn0⟩ : ∃ n0, n0 = Nat.find (hex ε) := ⟨_, rfl⟩
  have hs : karyCertificateTest f a b (ε, n0) = true := by
    rw [hn0]
    exact Nat.find_spec (hex ε)
  rw [← hn0]
  simp only [karyCertificateTest, karyCertificateCovers,
    karyCertificateBudget, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hgood := hs.resolve_left (not_le.mpr hε)
  have hcert := hgood.1
  have hcovered := karyLevelCovered_sound (f := f) hcompl hcert
  exact ⟨hcovered, hgood.2⟩

end Kolmogorov.LutzMayordomo
