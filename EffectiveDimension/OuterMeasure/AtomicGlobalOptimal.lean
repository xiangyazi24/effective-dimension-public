/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.GlobalOptimal
import EffectiveDimension.OuterMeasure.RationalSemimeasureTransport
import EffectiveDimension.OuterMeasure.RationalAtomic
import EffectiveDimension.OuterMeasure.SetComplexity
import KolmogorovMathlib.Foundation.PrimrecExtras
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.NormNum

/-!
# Global optimality of rational atomic outer measures

Finite rational sets are evaluated by sums of their distinct singleton
weights. Computable increasing singleton stages consequently give
computable increasing finite-set stages. Universal semimeasure domination
then extends to arbitrary sets by countable subadditivity.

Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Theorem 3.7.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory
open Kolmogorov
open scoped ENNReal Computability

noncomputable section

private theorem rationalPoint_injective {n : ℕ} :
    Function.Injective (rationalEuclideanPoint (d := n)) := by
  intro q r h
  funext i
  have hi : (q i : ℝ) = (r i : ℝ) := by
    simpa only [rationalEuclideanPoint_apply] using
      congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) h
  exact_mod_cast hi

private theorem rationalAtomic_finiteSet {n : ℕ}
    (w : (Fin n → ℚ) → ℝ≥0∞) (A : Finset (Fin n → ℚ)) :
    rationalAtomicOuterMeasure w (rationalVectorSet A) =
      ∑ q ∈ A, w q := by
  classical
  have hmem (q : Fin n → ℚ) :
      rationalEuclideanPoint q ∈ rationalVectorSet A ↔ q ∈ A := by
    constructor
    · rintro ⟨r, hr, h⟩
      exact (rationalPoint_injective h) ▸ hr
    · intro hq
      exact ⟨q, hq, rfl⟩
  rw [rationalAtomicOuterMeasure_apply]
  simp_rw [hmem]
  rw [tsum_eq_sum (s := A) (by intro q hq; simp [hq])]
  simp

private theorem rationalVectorSet_singleton {n : ℕ} (q : Fin n → ℚ) :
    rationalVectorSet ([q].toFinset) =
      ({rationalEuclideanPoint q} : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  ext x
  simp [rationalVectorSet]

private theorem listDedup_computable {β : Type*}
    [Primcodable β] [DecidableEq β] :
    Computable (fun l : List β => l.dedup) := by
  have hf := (Computable.fst :
    Computable (Prod.fst : β × List β → β))
  have hs := (Computable.snd :
    Computable (Prod.snd : β × List β → List β))
  have htest := (Kolmogorov.listMemDecide_primrec (β := β)).to_comp.comp hf hs
  have hcons := (Primrec.list_cons (α := β)).to_comp.comp hf hs
  have hselect := Computable.cond htest hs hcons
  have hstep : Computable
      (fun p : β × List β =>
        if p.1 ∈ p.2 then p.2 else p.1 :: p.2) := by
    exact hselect.of_eq fun p => by
      simp only [cond_eq_ite, decide_eq_true_eq]
  have hstep' := hstep.comp (Computable.snd :
    Computable (Prod.snd :
      List β × (β × List β) → β × List β))
  have h := Computable.list_foldr
    (Computable.id : Computable (fun l : List β => l))
    (Computable.const ([] : List β)) hstep'.to₂
  exact h.of_eq fun l => by
    induction l with
    | nil => rfl
    | cons q t ih =>
        have ih' :
            List.foldr (fun b s => if b ∈ s then s else b :: s) [] t = t.dedup := by
          simpa only [id_eq] using ih
        simp only [List.foldr_cons, ih', id_eq]
        rw [List.dedup_cons']

private theorem listFoldl_sum {β : Type*}
    (f : β → ℕ) (l : List β) (v : ℕ) :
    l.foldl (fun z q => z + f q) v = v + (l.map f).sum := by
  induction l generalizing v with
  | nil => simp
  | cons q t ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega

private theorem listNodup_sum {β : Type*} [DecidableEq β]
    (f : β → ℕ) (l : List β) (hl : l.Nodup) :
    (l.map f).sum = ∑ q ∈ l.toFinset, f q := by
  induction l with
  | nil => simp
  | cons q t ih =>
      have hnot : q ∉ t := (List.nodup_cons.mp hl).1
      have htail : t.Nodup := (List.nodup_cons.mp hl).2
      have hnot' : q ∉ t.toFinset := by
        simpa only [List.mem_toFinset] using hnot
      calc
        ((q :: t).map f).sum = f q + (t.map f).sum := by simp
        _ = f q + ∑ a ∈ t.toFinset, f a := by rw [ih htail]
        _ = ∑ a ∈ (q :: t).toFinset, f a := by
          simp [List.toFinset_cons, hnot']

private theorem listDedup_sum {β : Type*} [DecidableEq β]
    (l : List β) (f : β → ℕ) :
    l.dedup.foldl (fun z q => z + f q) 0 =
      ∑ q ∈ l.toFinset, f q := by
  rw [listFoldl_sum, zero_add]
  rw [listNodup_sum f l.dedup (List.nodup_dedup l)]
  have heq : l.dedup.toFinset = l.toFinset := by
    ext q
    simp
  rw [heq]

private theorem dyadicValue_finset_sum {β : Type*}
    (A : Finset β) (f : β → ℕ) (s : ℕ) :
    dyadicValue (∑ q ∈ A, f q) s =
      ∑ q ∈ A, dyadicValue (f q) s := by
  classical
  induction A using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, dyadicValue_zero]
  | @insert q A hq ih =>
      simp only [Finset.sum_insert hq, dyadicValue_add, ih]

/-- Singleton-mass lower semicomputability lifts to lower semicomputability
of the rational atomic outer measure on finite rational sets. The
numerators are sums over the distinct rational vectors in the input list.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Theorem 3.7
and Observation 3.2. -/
theorem rationalAtomicOuterMeasure_lowerSemicomputable {n : ℕ}
    (w : (Fin n → ℚ) → ℝ≥0∞)
    (hw : IsLowerSemicomputableSingletonMass
      (rationalAtomicOuterMeasure w)) :
    LowerSemicomputableOuterMeasure (rationalAtomicOuterMeasure w) := by
  classical
  obtain ⟨b, hbelow, hmono, hsup, hcomp⟩ := hw
  let a : ℕ → List (Fin n → ℚ) → ℕ := fun s A =>
    A.dedup.foldl (fun z q => z + b s q) 0
  have hstage (A : List (Fin n → ℚ)) (s : ℕ) :
      dyadicValue (a s A) s =
        ∑ q ∈ A.toFinset, dyadicValue (b s q) s := by
    dsimp only [a]
    rw [listDedup_sum A (b s)]
    exact dyadicValue_finset_sum A.toFinset (b s) s
  have hcomp' : Computable
      (fun p : ℕ × List (Fin n → ℚ) => a p.1 p.2) := by
    have hlist := (listDedup_computable (β := Fin n → ℚ)).comp
      (Computable.snd :
        Computable (Prod.snd :
          (ℕ × List (Fin n → ℚ)) → List (Fin n → ℚ)))
    have hp := (Computable.fst :
      Computable (Prod.fst :
        (ℕ × List (Fin n → ℚ)) × (ℕ × (Fin n → ℚ)) →
          ℕ × List (Fin n → ℚ)))
    have hq := (Computable.snd :
      Computable (Prod.snd :
        (ℕ × List (Fin n → ℚ)) × (ℕ × (Fin n → ℚ)) →
          ℕ × (Fin n → ℚ)))
    have hnum := (Computable.fst :
      Computable (Prod.fst : ℕ × (Fin n → ℚ) → ℕ)).comp hq
    have hvec := (Computable.snd :
      Computable (Prod.snd :
        ℕ × (Fin n → ℚ) → (Fin n → ℚ))).comp hq
    have hstage' := (Computable.fst :
      Computable (Prod.fst : ℕ × List (Fin n → ℚ) → ℕ)).comp hp
    have hvalue := hcomp.comp (hstage'.pair hvec)
    have hstep := (Primrec.nat_add.to_comp.comp hnum hvalue).to₂
    have h := Computable.list_foldl hlist (Computable.const 0) hstep
    exact h.of_eq fun p => rfl
  have hmono' (q : Fin n → ℚ) :
      Monotone (fun s => dyadicValue (b s q) s) :=
    monotone_nat_of_le_succ (fun s => hmono q s)
  refine ⟨rationalAtomicOuterMeasure_compl_range_eq_zero w,
    a, ?_, ?_, ?_, hcomp'⟩
  · intro A s
    rw [hstage, rationalAtomic_finiteSet]
    exact Finset.sum_le_sum (fun q hq => by
      simpa only [rationalAtomicOuterMeasure_singleton] using hbelow q s)
  · intro A s
    rw [hstage A s, hstage A (s + 1)]
    exact Finset.sum_le_sum (fun q hq => hmono q s)
  · intro A
    calc
      (⨆ s, dyadicValue (a s A) s) =
          ⨆ s, ∑ q ∈ A.toFinset, dyadicValue (b s q) s := by
            simp only [hstage]
      _ = ∑ q ∈ A.toFinset, ⨆ s, dyadicValue (b s q) s := by
        exact (ENNReal.finsetSum_iSup_of_monotone
          (s := A.toFinset)
          (f := fun q s => dyadicValue (b s q) s) hmono').symm
      _ = ∑ q ∈ A.toFinset, w q := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [hsup q, rationalAtomicOuterMeasure_singleton]
      _ = rationalAtomicOuterMeasure w (rationalVectorSet A.toFinset) :=
        (rationalAtomic_finiteSet w A.toFinset).symm

private theorem lowerSemicomputableOuterMeasure_singletons {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hμ : LowerSemicomputableOuterMeasure μ) :
    IsLowerSemicomputableSingletonMass μ := by
  classical
  obtain ⟨hsupport, a, hbelow, hmono, hsup, hcomp⟩ := hμ
  let b : ℕ → (Fin n → ℚ) → ℕ := fun s q => a s [q]
  have hset (q : Fin n → ℚ) :
      rationalVectorSet ([q].toFinset) =
        ({rationalEuclideanPoint q} :
          Set (EuclideanSpace ℝ (Fin n))) :=
    rationalVectorSet_singleton q
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · intro q s
    simpa only [b, hset] using hbelow [q] s
  · intro q s
    simpa only [b] using hmono [q] s
  · intro q
    simpa only [b, hset] using hsup [q]
  · have hf := (Computable.fst :
      Computable (Prod.fst : ℕ × (Fin n → ℚ) → ℕ))
    have hq := (Computable.snd :
      Computable (Prod.snd : ℕ × (Fin n → ℚ) → (Fin n → ℚ)))
    have hlist := (Primrec.list_cons (α := Fin n → ℚ)).to_comp.comp
      hq (Computable.const ([] : List (Fin n → ℚ)))
    have h := hcomp.comp (hf.pair hlist)
    exact h.of_eq fun p => rfl

private theorem rationalSemimeasureAtomic_singletons {n : ℕ}
    {m : BitString → ℝ≥0∞} (hm : IsLowerSemicomputableSemimeasure m) :
    IsLowerSemicomputableSingletonMass
      (rationalAtomicOuterMeasure
        (fun q : Fin n → ℚ => m (rationalEuclideanVectorCode n q))) := by
  obtain ⟨a, hmono, hsup, hcomp⟩ := hm.2
  let b : ℕ → (Fin n → ℚ) → ℕ := fun s q =>
    a s (rationalEuclideanVectorCode n q) []
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · intro q s
    have hle := le_iSup
      (fun t => dyadicValue
        (a t (rationalEuclideanVectorCode n q) []) t) s
    rw [hsup (rationalEuclideanVectorCode n q) []] at hle
    simpa only [b, rationalAtomicOuterMeasure_singleton] using hle
  · intro q s
    simpa only [b] using hmono s (rationalEuclideanVectorCode n q) []
  · intro q
    simpa only [b, rationalAtomicOuterMeasure_singleton] using
      hsup (rationalEuclideanVectorCode n q) []
  · have hf := (Computable.fst :
      Computable (Prod.fst : ℕ × (Fin n → ℚ) → ℕ))
    have hq := (Computable.snd :
      Computable (Prod.snd : ℕ × (Fin n → ℚ) → (Fin n → ℚ)))
    have hcode := (rationalEuclideanVectorCode_computable n).comp hq
    have hargs := hf.pair
      (hcode.pair (Computable.const ([] : BitString)))
    have h := hcomp.comp hargs
    exact h.of_eq fun p => rfl

/-- The atomic lift of a universal lower-semicomputable semimeasure
dominates every lower-semicomputable outer measure with finite total
rational singleton mass. One strictly positive coefficient works for
every set, using countable subadditivity rather than additivity.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Theorem 3.7. -/
theorem rationalAtomicOuterMeasure_dominates {n : ℕ}
    {m : BitString → ℝ≥0∞} (hm : IsUniversalSemimeasure m)
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n)))
    (hμ : LowerSemicomputableOuterMeasure μ)
    (hfinite : (∑' q : Fin n → ℚ, μ {rationalEuclideanPoint q}) < ⊤) :
    ∃ C : ℝ≥0∞, 0 < C ∧
      ∀ E : Set (EuclideanSpace ℝ (Fin n)),
        C * μ E ≤ rationalAtomicOuterMeasure
          (fun q : Fin n → ℚ =>
            m (rationalEuclideanVectorCode n q)) E := by
  classical
  let T : ℝ≥0∞ := ∑' q : Fin n → ℚ, μ {rationalEuclideanPoint q}
  let B : ℝ≥0∞ := max 1 T
  have hBpos : 0 < B :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1)
      (le_max_left 1 T)
  have hBfin : B < ⊤ := max_lt (by norm_num) hfinite
  have hbound : (∑' q : Fin n → ℚ, μ {rationalEuclideanPoint q}) ≤ B :=
    le_max_right 1 T
  have hsingle := lowerSemicomputableOuterMeasure_singletons μ hμ
  obtain ⟨c, hcpos, hcfin, hdom⟩ :=
    canonicalRationalVectorMass_le_universalSemimeasure
      μ hsingle B hBpos hBfin hbound hm
  have hpoint (q : Fin n → ℚ) :
      (c / B) * μ {rationalEuclideanPoint q} ≤
        m (rationalEuclideanVectorCode n q) := by
    simpa only [canonicalRationalVectorMass_code] using
      hdom (rationalEuclideanVectorCode n q)
  have hstrong : StronglyFiniteOuterMeasure μ := ⟨hμ.1, hfinite⟩
  refine ⟨c / B, hcpos, ?_⟩
  intro E
  let I : Set (Fin n → ℚ) := {q | rationalEuclideanPoint q ∈ E}
  have hsum : μ E ≤ ∑' q : I, μ {rationalEuclideanPoint q.1} := by
    rw [tsum_subtype I (fun q => μ {rationalEuclideanPoint q})]
    exact stronglyFiniteOuterMeasure_le_tsum_singletons μ hstrong E
  calc
    (c / B) * μ E ≤
        (c / B) * (∑' q : I, μ {rationalEuclideanPoint q.1}) := by
          gcongr
    _ = ∑' q : I, (c / B) * μ {rationalEuclideanPoint q.1} :=
      ENNReal.tsum_mul_left.symm
    _ ≤ ∑' q : I, m (rationalEuclideanVectorCode n q.1) :=
      ENNReal.tsum_le_tsum (fun q => hpoint q.1)
    _ = rationalAtomicOuterMeasure
        (fun q : Fin n → ℚ => m (rationalEuclideanVectorCode n q)) E := by
          rw [rationalAtomicOuterMeasure_apply]
          rw [tsum_subtype I
            (fun q => m (rationalEuclideanVectorCode n q))]
          rfl

/-- The rational atomic lift of a universal lower-semicomputable
discrete semimeasure is strongly finite, lower semicomputable, and
globally optimal with a uniform positive domination constant.
Lutz–Lutz, *Algorithmically Optimal Outer Measures*, Theorem 3.7. -/
theorem rationalAtomicOuterMeasure_globallyOptimal {n : ℕ}
    {m : BitString → ℝ≥0∞} (hm : IsUniversalSemimeasure m) :
    IsGloballyOptimal
      (rationalAtomicOuterMeasure
        (fun q : Fin n → ℚ => m (rationalEuclideanVectorCode n q))) := by
  have hinj : Function.Injective (rationalEuclideanVectorCode n) := by
    intro q r h
    simpa only [rationalEuclideanVectorDecode_code] using
      congrArg (rationalEuclideanVectorDecode n) h
  have hsum :
      (∑' q : Fin n → ℚ, m (rationalEuclideanVectorCode n q)) ≤
        ∑' s : BitString, m s :=
    ENNReal.tsum_comp_le_tsum_of_injective hinj m
  have hfinite :
      (∑' q : Fin n → ℚ, m (rationalEuclideanVectorCode n q)) < ⊤ :=
    (hsum.trans hm.1.1).trans_lt (by norm_num)
  refine ⟨rationalAtomicOuterMeasure_stronglyFinite _ hfinite,
    rationalAtomicOuterMeasure_lowerSemicomputable _
      (rationalSemimeasureAtomic_singletons hm.1), ?_⟩
  intro μ hstrong hμ
  exact rationalAtomicOuterMeasure_dominates hm μ hμ hstrong.2

end

end Kolmogorov.PointToSet

