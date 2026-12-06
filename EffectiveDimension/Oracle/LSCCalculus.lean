/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakProjectionDecoder
import KolmogorovMathlib.Oracle.Universal.Enumeration
import KolmogorovMathlib.AlgorithmicRandomness.LowerSemicomputableFun
import KolmogorovMathlib.MonotoneComplexity.Omega.LscBasic
import KolmogorovMathlib.MonotoneComplexity.Omega.OmegaPrefixCore

/-!
# A calculus of lower-semicomputable real families

Relative to an oracle `A`, a family `f : β → ℝ` is lower semicomputable when
its strict rational lower cut is enumerable (`IsLowerSemicomputableIn`).  For
nonnegative families this is equivalent to having uniformly computable,
nondecreasing rational approximations from below with supremum `f`
(`IsLSCApproxIn`).  The approximation form is closed under products, piecewise
definitions, reindexing and countable sums; the cut form gives rational roots.
-/

namespace Kolmogorov.LSCCalculus

open Kolmogorov Kolmogorov.PointToSet
open scoped Computability Topology
open Filter

variable {β γ : Type*} [Primcodable β] [Primcodable γ]

/-- Approximations from below without monotonicity. -/
def IsLSCWeakIn (A : Set ℕ) (f : β → ℝ) : Prop :=
  ∃ D : β × ℕ → ℚ, ComputableIn {charOracle A} D ∧
    (∀ b t, (D (b, t) : ℝ) ≤ f b) ∧ ∀ b (q : ℚ), (q : ℝ) < f b → ∃ t, q < D (b, t)

/-- Nondecreasing approximations from below. -/
def IsLSCApproxIn (A : Set ℕ) (f : β → ℝ) : Prop :=
  ∃ D : β × ℕ → ℚ, ComputableIn {charOracle A} D ∧ (∀ b t, D (b, t) ≤ D (b, t + 1)) ∧
    (∀ b t, (D (b, t) : ℝ) ≤ f b) ∧ ∀ b (q : ℚ), (q : ℝ) < f b → ∃ t, q < D (b, t)

theorem IsLSCApproxIn.weak {A : Set ℕ} {f : β → ℝ} (h : IsLSCApproxIn A f) :
    IsLSCWeakIn A f := by
  obtain ⟨D, hD, -, hle, hsup⟩ := h
  exact ⟨D, hD, hle, hsup⟩

omit [Primcodable β] in
theorem approx_mono {D : β × ℕ → ℚ}
    (hmono : ∀ b t, D (b, t) ≤ D (b, t + 1)) {b : β} {t t' : ℕ} (h : t ≤ t') :
    D (b, t) ≤ D (b, t') := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hmono _ _)

/-- The running maximum of a computable rational family. -/
def runMax (D : β × ℕ → ℚ) : β × ℕ → ℚ := fun p =>
  @Nat.rec (fun _ => ℚ) (D (p.1, 0)) (fun y ih => max ih (D (p.1, y + 1))) p.2

omit [Primcodable β] in
theorem runMax_zero (D : β × ℕ → ℚ) (b : β) : runMax D (b, 0) = D (b, 0) := rfl

omit [Primcodable β] in
theorem runMax_succ (D : β × ℕ → ℚ) (b : β) (t : ℕ) :
    runMax D (b, t + 1) = max (runMax D (b, t)) (D (b, t + 1)) := rfl

theorem runMax_computableIn {A : Set ℕ} {D : β × ℕ → ℚ}
    (hD : ComputableIn {charOracle A} D) : ComputableIn {charOracle A} (runMax D) := by
  have hg : ComputableIn {charOracle A} (fun p : β × ℕ => D (p.1, 0)) :=
    hD.comp (ComputableIn.fst.pair (ComputableIn.const 0))
  have hh : ComputableIn₂ {charOracle A}
      (fun (p : β × ℕ) (yi : ℕ × ℚ) => max yi.2 (D (p.1, yi.1 + 1))) := by
    have h1 : ComputableIn {charOracle A} (fun z : (β × ℕ) × (ℕ × ℚ) => z.2.2) :=
      ComputableIn.snd.comp ComputableIn.snd
    have h2 : ComputableIn {charOracle A}
        (fun z : (β × ℕ) × (ℕ × ℚ) => D (z.1.1, z.2.1 + 1)) :=
      hD.comp ((ComputableIn.fst.comp ComputableIn.fst).pair
        ((Primrec.succ.to_comp.computableIn).comp (ComputableIn.fst.comp ComputableIn.snd)))
    exact computable₂_ratMax.computableIn₂.comp h1 h2
  have hrec := ComputableIn.nat_rec (f := fun p : β × ℕ => p.2)
    (g := fun p : β × ℕ => D (p.1, 0))
    (h := fun (p : β × ℕ) (yi : ℕ × ℚ) => max yi.2 (D (p.1, yi.1 + 1)))
    ComputableIn.snd hg hh
  unfold runMax
  exact hrec

omit [Primcodable β] in
theorem le_runMax (D : β × ℕ → ℚ) (b : β) {t t' : ℕ} (h : t ≤ t') :
    D (b, t) ≤ runMax D (b, t') := by
  induction h with
  | refl =>
    cases t with
    | zero => exact le_rfl
    | succ n => rw [runMax_succ]; exact le_max_right _ _
  | step _ ih => rw [runMax_succ]; exact ih.trans (le_max_left _ _)

omit [Primcodable β] in
theorem runMax_le {D : β × ℕ → ℚ} {f : β → ℝ} (h : ∀ b t, (D (b, t) : ℝ) ≤ f b)
    (b : β) (t : ℕ) : (runMax D (b, t) : ℝ) ≤ f b := by
  induction t with
  | zero => exact h b 0
  | succ n ih => rw [runMax_succ, Rat.cast_max]; exact max_le ih (h b _)

/-- Weak approximations can be made monotone. -/
theorem IsLSCWeakIn.approx {A : Set ℕ} {f : β → ℝ} (h : IsLSCWeakIn A f) :
    IsLSCApproxIn A f := by
  obtain ⟨D, hD, hle, hsup⟩ := h
  refine ⟨runMax D, runMax_computableIn hD, fun b t => ?_, runMax_le hle, fun b q hq => ?_⟩
  · rw [runMax_succ]; exact le_max_left _ _
  · obtain ⟨t, ht⟩ := hsup b q hq
    exact ⟨t, lt_of_lt_of_le ht (le_runMax D b le_rfl)⟩

/-- Approximations give an enumerable lower cut. -/
theorem IsLSCWeakIn.lsc {A : Set ℕ} {f : β → ℝ} (h : IsLSCWeakIn A f) :
    IsLowerSemicomputableIn A f := by
  obtain ⟨D, hD, hle, hsup⟩ := h
  change IsREIn A (fun w : β × ℚ => (w.2 : ℝ) < f w.1)
  have hdec : ComputableIn {charOracle A}
      (fun z : (β × ℚ) × ℕ => decide (z.1.2 < D (z.1.1, z.2))) :=
    computable₂_ratLt.computableIn₂.comp (ComputableIn.snd.comp ComputableIn.fst)
      (hD.comp ((ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd))
  have hre : IsREIn A (fun z : (β × ℚ) × ℕ => z.1.2 < D (z.1.1, z.2)) :=
    isREIn_of_computableIn_decide A _ hdec
  have hex := IsREIn.exists hre
  have heq : (fun w : β × ℚ => (w.2 : ℝ) < f w.1) =
      (fun w : β × ℚ => ∃ t, w.2 < D (w.1, t)) := by
    funext w
    apply propext
    constructor
    · intro hw; exact hsup w.1 w.2 hw
    · rintro ⟨t, ht⟩
      exact lt_of_lt_of_le (by exact_mod_cast ht) (hle w.1 t)
  rw [heq]
  exact hex

theorem IsLSCApproxIn.lsc {A : Set ℕ} {f : β → ℝ} (h : IsLSCApproxIn A f) :
    IsLowerSemicomputableIn A f := h.weak.lsc


/-! ### Rational arithmetic helpers -/

theorem computable_ratPow (n : ℕ) : Computable (fun x : ℚ => x ^ n) := by
  induction n with
  | zero => exact (Computable.const (1 : ℚ)).of_eq (fun x => (pow_zero x).symm)
  | succ n ih =>
    exact (computable₂_ratMul.comp ih Computable.id).of_eq (fun x => (pow_succ x n).symm)

theorem computable_dyadic : Computable (fun n : ℕ => ratOfDyadic 1 n) :=
  computable₂_ratOfDyadic.comp (Computable.const 1) Computable.id

theorem ratOfDyadic_one_cast (n : ℕ) : ((ratOfDyadic 1 n : ℚ) : ℝ) = (1 / 2 : ℝ) ^ n := by
  simp [ratOfDyadic]

theorem computableIn_cond {A : Set ℕ} {c : γ → Bool} {x y : γ → ℚ}
    (hc : ComputableIn {charOracle A} c) (hx : ComputableIn {charOracle A} x)
    (hy : ComputableIn {charOracle A} y) :
    ComputableIn {charOracle A} (fun z => cond (c z) (x z) (y z)) := by
  have hs : Computable (fun w : Bool × ℚ × ℚ => cond w.1 w.2.1 w.2.2) :=
    (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to_comp
  have h := hs.computableIn.comp (hc.pair (hx.pair hy))
  exact h.of_eq fun z => rfl

/-! ### Constants, reindexing, piecewise definitions -/

theorem isLSCApproxIn_const (A : Set ℕ) (c : ℚ) :
    IsLSCApproxIn (β := β) A (fun _ => (c : ℝ)) :=
  ⟨fun _ => c, ComputableIn.const c, fun _ _ => le_rfl, fun _ _ => le_rfl,
    fun _ q hq => ⟨0, by dsimp only at hq ⊢; exact_mod_cast hq⟩⟩

theorem IsLSCApproxIn.comp {A : Set ℕ} {f : β → ℝ} (hf : IsLSCApproxIn A f) {g : γ → β}
    (hg : ComputableIn {charOracle A} g) : IsLSCApproxIn A (fun c => f (g c)) := by
  obtain ⟨D, hD, hmono, hle, hsup⟩ := hf
  exact ⟨fun p => D (g p.1, p.2), hD.comp ((hg.comp ComputableIn.fst).pair ComputableIn.snd),
    fun c t => hmono (g c) t, fun c t => hle (g c) t, fun c q hq => hsup (g c) q hq⟩

theorem IsLSCApproxIn.ite {A : Set ℕ} {f g : β → ℝ} (hf : IsLSCApproxIn A f)
    (hg : IsLSCApproxIn A g) (P : β → Prop) [DecidablePred P]
    (hP : ComputableIn {charOracle A} (fun b => decide (P b))) :
    IsLSCApproxIn A (fun b => if P b then f b else g b) := by
  obtain ⟨D, hD, hmono, hle, hsup⟩ := hf
  obtain ⟨E, hE, hmonoE, hleE, hsupE⟩ := hg
  refine ⟨fun p => if P p.1 then D p else E p, ?_, fun b t => ?_, fun b t => ?_,
    fun b q hq => ?_⟩
  · exact (computableIn_cond (hP.comp ComputableIn.fst) hD hE).of_eq
      (fun p => by by_cases h : P p.1 <;> simp [h])
  · by_cases h : P b <;> simp [h, hmono, hmonoE]
  · by_cases h : P b <;> simp [h, hle, hleE]
  · by_cases h : P b
    · simp only [h, ite_true] at hq ⊢; exact hsup b q hq
    · simp only [h, ite_false] at hq ⊢; exact hsupE b q hq

/-! ### Products of nonnegative families -/

theorem IsLSCApproxIn.mul {A : Set ℕ} {f g : β → ℝ} (hf : IsLSCApproxIn A f)
    (hg : IsLSCApproxIn A g) (hf0 : ∀ b, 0 ≤ f b) (hg0 : ∀ b, 0 ≤ g b) :
    IsLSCWeakIn A (fun b => f b * g b) := by
  obtain ⟨D, hD, hmono, hle, hsup⟩ := hf
  obtain ⟨E, hE, hmonoE, hleE, hsupE⟩ := hg
  refine ⟨fun p => max (D p) 0 * max (E p) 0, ?_, fun b t => ?_, fun b q hq => ?_⟩
  · exact computable₂_ratMul.computableIn₂.comp
      (computable₂_ratMax.computableIn₂.comp hD (ComputableIn.const 0))
      (computable₂_ratMax.computableIn₂.comp hE (ComputableIn.const 0))
  · push_cast
    exact mul_le_mul (max_le (hle b t) (hf0 b)) (max_le (hleE b t) (hg0 b))
      (le_max_right _ _) (hf0 b)
  · by_cases hq0 : q < 0
    · refine ⟨0, ?_⟩
      have : (0 : ℚ) ≤ max (D (b, 0)) 0 * max (E (b, 0)) 0 :=
        mul_nonneg (le_max_right _ _) (le_max_right _ _)
      exact lt_of_lt_of_le hq0 this
    push Not at hq0
    have hq0' : (0 : ℝ) ≤ q := by exact_mod_cast hq0
    have hfg : 0 < f b * g b := lt_of_le_of_lt hq0' hq
    have hgpos : 0 < g b := by
      rcases (hg0 b).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at hfg; exact absurd hfg (lt_irrefl _)
    have h1 : (q : ℝ) / g b < f b := by rw [div_lt_iff₀ hgpos]; exact hq
    obtain ⟨p1, hp1a, hp1b⟩ := exists_rat_btwn h1
    have hp1pos : (0 : ℝ) < p1 := lt_of_le_of_lt (div_nonneg hq0' hgpos.le) hp1a
    have h2 : (q : ℝ) / p1 < g b := by
      rw [div_lt_iff₀ hp1pos]
      rw [div_lt_iff₀ hgpos] at hp1a
      linarith [mul_comm (p1 : ℝ) (g b)]
    obtain ⟨p2, hp2a, hp2b⟩ := exists_rat_btwn h2
    have hp2pos : (0 : ℝ) < p2 := lt_of_le_of_lt (div_nonneg hq0' hp1pos.le) hp2a
    obtain ⟨t1, ht1⟩ := hsup b p1 hp1b
    obtain ⟨t2, ht2⟩ := hsupE b p2 hp2b
    refine ⟨max t1 t2, ?_⟩
    have hD1 : p1 < max (D (b, max t1 t2)) 0 :=
      lt_of_lt_of_le ht1 ((approx_mono hmono (le_max_left t1 t2)).trans (le_max_left _ _))
    have hE1 : p2 < max (E (b, max t1 t2)) 0 :=
      lt_of_lt_of_le ht2 ((approx_mono hmonoE (le_max_right t1 t2)).trans (le_max_left _ _))
    have hqp : (q : ℝ) < p1 * p2 := by
      rw [div_lt_iff₀ hp1pos] at hp2a; linarith [mul_comm (p1 : ℝ) (p2 : ℝ)]
    have hlt : p1 * p2 < max (D (b, max t1 t2)) 0 * max (E (b, max t1 t2)) 0 :=
      mul_lt_mul'' hD1 hE1 (by exact_mod_cast hp1pos.le) (by exact_mod_cast hp2pos.le)
    have hqp' : q < p1 * p2 := by exact_mod_cast hqp
    exact hqp'.trans hlt


/-! ### Monotone approximations converge -/

omit [Primcodable β] in
theorem tendsto_of_approx {D : β × ℕ → ℚ} {f : β → ℝ}
    (hmono : ∀ b t, D (b, t) ≤ D (b, t + 1)) (hle : ∀ b t, (D (b, t) : ℝ) ≤ f b)
    (hsup : ∀ b (q : ℚ), (q : ℝ) < f b → ∃ t, q < D (b, t)) (b : β) :
    Tendsto (fun t => (D (b, t) : ℝ)) atTop (𝓝 (f b)) := by
  refine tendsto_atTop_isLUB (fun t t' h => by exact_mod_cast approx_mono hmono h) ⟨?_, ?_⟩
  · rintro _ ⟨t, rfl⟩; exact hle b t
  · intro M hM
    by_contra hlt
    push Not at hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    obtain ⟨t, ht⟩ := hsup b q hq2
    have := hM ⟨t, rfl⟩
    have ht' : (q : ℝ) < D (b, t) := by exact_mod_cast ht
    linarith

/-! ### From enumerable cuts to approximations -/

/-- A nonnegative family with an enumerable strict lower cut has rational
approximations from below. -/
theorem IsLowerSemicomputableIn.weak {A : Set ℕ} {f : β → ℝ} (hf0 : ∀ b, 0 ≤ f b)
    (h : IsLowerSemicomputableIn A f) : IsLSCWeakIn A f := by
  obtain ⟨e, he, henum⟩ := (relative_enumeration A _).mp h
  let sel : Option (β × ℚ) × β → ℚ := fun z =>
    Option.casesOn (motive := fun _ => ℚ) z.1 0
      (fun p => if Encodable.encode p.1 = Encodable.encode z.2 then max p.2 0 else 0)
  have hsel : Computable sel := by
    have hg : Primrec₂ (fun (z : Option (β × ℚ) × β) (p : β × ℚ) =>
        if Encodable.encode p.1 = Encodable.encode z.2 then max p.2 0 else 0) :=
      Primrec.ite
        (PrimrecRel.comp Primrec.eq (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.encode.comp (Primrec.snd.comp Primrec.fst)))
        (ComputableReals.primrec_ratMax.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.const 0))
        (Primrec.const 0)
    exact (Primrec.option_casesOn Primrec.fst (Primrec.const 0) hg).to_comp
  refine ⟨fun p => sel (e p.2, p.1), ?_, fun b t => ?_, fun b q hq => ?_⟩
  · have := hsel.computableIn.comp ((he.comp ComputableIn.snd).pair ComputableIn.fst)
    exact this.of_eq fun p => rfl
  · show ((sel (e t, b) : ℚ) : ℝ) ≤ f b
    rcases hte : e t with _ | p
    · simp [sel, hf0 b]
    · by_cases hp : Encodable.encode p.1 = Encodable.encode b
      · have hpb : p.1 = b := Encodable.encode_injective hp
        have hlt : (p.2 : ℝ) < f p.1 := (henum p).mpr ⟨t, hte⟩
        rw [hpb] at hlt
        simp only [sel, hp, ite_true, Rat.cast_max, Rat.cast_zero]
        exact max_le hlt.le (hf0 b)
      · simp [sel, hp, hf0 b]
  · obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn hq
    obtain ⟨t, ht⟩ := (henum (b, q')).mp hq2
    refine ⟨t, ?_⟩
    show q < sel (e t, b)
    simp only [sel, ht, ite_true]
    exact lt_of_lt_of_le (by exact_mod_cast hq1) (le_max_left _ _)

/-! ### Computable real families -/

/-- Uniform rational approximations with error at most `2^{-n}`. -/
def IsCompRealIn (A : Set ℕ) (x : β → ℝ) : Prop :=
  ∃ q : β × ℕ → ℚ, ComputableIn {charOracle A} q ∧
    ∀ b n, |(q (b, n) : ℝ) - x b| ≤ (1 / 2 : ℝ) ^ n

omit [Primcodable β] in
theorem exists_two_dyadic_lt {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, 2 * (1 / 2 : ℝ) ^ n < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by linarith : (0 : ℝ) < ε / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨n, by linarith⟩

theorem IsCompRealIn.weak {A : Set ℕ} {x : β → ℝ} (h : IsCompRealIn A x) :
    IsLSCWeakIn A x := by
  obtain ⟨q, hq, herr⟩ := h
  refine ⟨fun p => q p - ratOfDyadic 1 p.2, ?_, fun b n => ?_, fun b r hr => ?_⟩
  · exact ComputableReals.computable_ratSub.computableIn₂.comp hq
      (computable_dyadic.computableIn.comp ComputableIn.snd)
  · have := (abs_le.mp (herr b n)).2
    push_cast [ratOfDyadic_one_cast]
    linarith
  · obtain ⟨n, hn⟩ := exists_two_dyadic_lt (sub_pos.mpr hr)
    refine ⟨n, ?_⟩
    have := (abs_le.mp (herr b n)).1
    have h' : (r : ℝ) < ((q (b, n) - ratOfDyadic 1 n : ℚ) : ℝ) := by
      push_cast [ratOfDyadic_one_cast]; linarith
    exact_mod_cast h'

theorem IsCompRealIn.inv_weak {A : Set ℕ} {x : β → ℝ} (h : IsCompRealIn A x)
    (hpos : ∀ b, 0 < x b) : IsLSCWeakIn A (fun b => (x b)⁻¹) := by
  obtain ⟨q, hq, herr⟩ := h
  have hu : ∀ b n, x b ≤ ((q (b, n) + ratOfDyadic 1 n : ℚ) : ℝ) := by
    intro b n
    have := (abs_le.mp (herr b n)).1
    push_cast [ratOfDyadic_one_cast]; linarith
  refine ⟨fun p => (q p + ratOfDyadic 1 p.2)⁻¹, ?_, fun b n => ?_, fun b r hr => ?_⟩
  · exact Cholak.computable_ratInv.computableIn.comp
      (ComputableReals.computable_ratAdd.computableIn₂.comp hq
        (computable_dyadic.computableIn.comp ComputableIn.snd))
  · have h1 := hu b n
    rw [Rat.cast_inv]
    exact inv_anti₀ (hpos b) h1
  · by_cases hr0 : (r : ℝ) ≤ 0
    · refine ⟨0, ?_⟩
      have hp : (0 : ℝ) < ((q (b, 0) + ratOfDyadic 1 0 : ℚ) : ℝ) := (hpos b).trans_le (hu b 0)
      have : (r : ℝ) < (((q (b, 0) + ratOfDyadic 1 0)⁻¹ : ℚ) : ℝ) := by
        rw [Rat.cast_inv]; exact lt_of_le_of_lt hr0 (inv_pos.mpr hp)
      exact_mod_cast this
    push Not at hr0
    have hxr : x b < (r : ℝ)⁻¹ := by
      rw [lt_inv_comm₀ (hpos b) hr0]; exact hr
    obtain ⟨n, hn⟩ := exists_two_dyadic_lt (sub_pos.mpr hxr)
    refine ⟨n, ?_⟩
    have hp : (0 : ℝ) < ((q (b, n) + ratOfDyadic 1 n : ℚ) : ℝ) := (hpos b).trans_le (hu b n)
    have hup : ((q (b, n) + ratOfDyadic 1 n : ℚ) : ℝ) < (r : ℝ)⁻¹ := by
      have := (abs_le.mp (herr b n)).2
      push_cast [ratOfDyadic_one_cast] at hp ⊢; linarith
    have : (r : ℝ) < (((q (b, n) + ratOfDyadic 1 n)⁻¹ : ℚ) : ℝ) := by
      rw [Rat.cast_inv, lt_inv_comm₀ hr0 hp]; exact hup
    exact_mod_cast this

/-! ### Rational powers -/

/-- The strict lower cut of `y^{a/b}` in terms of approximations of `y`. -/
theorem rpow_cut_iff {y : ℝ} (hy : 0 ≤ y) {L : ℕ → ℝ} (hL : ∀ n, L n ≤ y)
    (hsup : ∀ r : ℚ, (r : ℝ) < y → ∃ n, (r : ℝ) < L n) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (q : ℝ) :
    q < y ^ ((a : ℝ) / b) ↔ ∃ n, min q (max q 0 ^ b - max (L n) 0 ^ a) < 0 := by
  have hYb : (y ^ ((a : ℝ) / b)) ^ b = y ^ a := by
    rw [← Real.rpow_mul_natCast hy, div_mul_cancel₀ _ (by exact_mod_cast hb.ne'),
      Real.rpow_natCast]
  have hY0 : 0 ≤ y ^ ((a : ℝ) / b) := Real.rpow_nonneg hy _
  constructor
  · intro hq
    by_cases hq0 : q < 0
    · exact ⟨0, min_lt_of_left_lt hq0⟩
    push Not at hq0
    have hqb : q ^ b < y ^ a := by
      rw [← hYb]; exact pow_lt_pow_left₀ hq hq0 hb.ne'
    set r : ℝ := (q ^ b) ^ ((1 : ℝ) / a) with hr
    have hr0 : 0 ≤ r := Real.rpow_nonneg (pow_nonneg hq0 _) _
    have hra : r ^ a = q ^ b := by
      rw [hr, ← Real.rpow_mul_natCast (pow_nonneg hq0 _),
        div_mul_cancel₀ _ (by exact_mod_cast ha.ne'), Real.rpow_one]
    have hry : r < y := by
      by_contra hc
      push Not at hc
      have := pow_le_pow_left₀ hy hc a
      linarith
    obtain ⟨q', hq'1, hq'2⟩ := exists_rat_btwn hry
    obtain ⟨n, hn⟩ := hsup q' hq'2
    refine ⟨n, min_lt_of_right_lt ?_⟩
    have hrL : r < L n := hq'1.trans hn
    have hL0 : 0 ≤ L n := hr0.trans hrL.le
    rw [max_eq_left hq0, max_eq_left hL0, sub_neg, ← hra]
    exact pow_lt_pow_left₀ hrL hr0 ha.ne'
  · rintro ⟨n, hn⟩
    by_cases hq0 : q < 0
    · exact hq0.trans_le hY0
    push Not at hq0
    rcases min_lt_iff.mp hn with h | h
    · exact absurd h (not_lt.mpr hq0)
    rw [max_eq_left hq0, sub_neg] at h
    have h2 : max (L n) 0 ^ a ≤ y ^ a :=
      pow_le_pow_left₀ (le_max_right _ _) (max_le (hL n) hy) a
    by_contra hc
    push Not at hc
    have := pow_le_pow_left₀ hY0 hc b
    rw [hYb] at this
    linarith

theorem IsLSCWeakIn.rpow_lsc {A : Set ℕ} {y : β → ℝ} (h : IsLSCWeakIn A y)
    (hy0 : ∀ i, 0 ≤ y i) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IsLowerSemicomputableIn A (fun i => y i ^ ((a : ℝ) / b)) := by
  obtain ⟨L, hL, hle, hsup⟩ := h
  change IsREIn A (fun w : β × ℚ => (w.2 : ℝ) < y w.1 ^ ((a : ℝ) / b))
  let T : (β × ℚ) × ℕ → Prop := fun z =>
    min z.1.2 (max z.1.2 0 ^ b - max (L (z.1.1, z.2)) 0 ^ a) < 0
  have hdec : ComputableIn {charOracle A} (fun z => decide (T z)) := by
    have hmq : ComputableIn {charOracle A} (fun z : (β × ℚ) × ℕ => max z.1.2 0 ^ b) :=
      (computable_ratPow b).computableIn.comp
        (computable₂_ratMax.computableIn₂.comp (ComputableIn.snd.comp ComputableIn.fst)
          (ComputableIn.const 0))
    have hmL : ComputableIn {charOracle A}
        (fun z : (β × ℚ) × ℕ => max (L (z.1.1, z.2)) 0 ^ a) :=
      (computable_ratPow a).computableIn.comp
        (computable₂_ratMax.computableIn₂.comp
          (hL.comp ((ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd))
          (ComputableIn.const 0))
    have hmin : ComputableIn {charOracle A} (fun z : (β × ℚ) × ℕ =>
        min z.1.2 (max z.1.2 0 ^ b - max (L (z.1.1, z.2)) 0 ^ a)) :=
      (ComputableReals.primrec_ratMin.to_comp.computableIn₂).comp
        (ComputableIn.snd.comp ComputableIn.fst)
        (ComputableReals.computable_ratSub.computableIn₂.comp hmq hmL)
    exact computable₂_ratLt.computableIn₂.comp hmin (ComputableIn.const 0)
  have hre : IsREIn A T := isREIn_of_computableIn_decide A T hdec
  have hex := IsREIn.exists hre
  have heq : (fun w : β × ℚ => (w.2 : ℝ) < y w.1 ^ ((a : ℝ) / b)) =
      (fun w : β × ℚ => ∃ n, T (w, n)) := by
    funext w
    apply propext
    rw [rpow_cut_iff (hy0 w.1) (L := fun n => (L (w.1, n) : ℝ)) (fun n => hle w.1 n)
      (fun r hr => by
        obtain ⟨n, hn⟩ := hsup w.1 r hr
        exact ⟨n, by exact_mod_cast hn⟩) ha hb]
    refine exists_congr fun n => ?_
    simp only [T]
    constructor
    · intro hn; exact_mod_cast hn
    · intro hn; exact_mod_cast hn
  rw [heq]
  exact hex

theorem IsLSCWeakIn.rpow {A : Set ℕ} {y : β → ℝ} (h : IsLSCWeakIn A y)
    (hy0 : ∀ i, 0 ≤ y i) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IsLSCApproxIn A (fun i => y i ^ ((a : ℝ) / b)) :=
  (IsLowerSemicomputableIn.weak (fun i => Real.rpow_nonneg (hy0 i) _)
    (h.rpow_lsc hy0 ha hb)).approx


/-! ### Countable sums of nonnegative families -/

section Tsum

variable [Inhabited β]

/-- The `k`-th term of the stage-`t` partial sum, indexed through `decode₂`. -/
def tsumTerm (D : (β × γ) × ℕ → ℚ) (z : (γ × ℕ) × ℕ) : ℚ :=
  cond (Encodable.decode₂ β z.2).isSome
    (max (D (((Encodable.decode₂ β z.2).getD default, z.1.1), z.1.2)) 0) 0

/-- The stage-`t` partial sum over codes below `t`. -/
def tsumStage (D : (β × γ) × ℕ → ℚ) (p : γ × ℕ) : ℚ :=
  @Nat.rec (fun _ => ℚ) 0 (fun k acc => acc + tsumTerm D (p, k)) p.2

theorem tsumTerm_computableIn {A : Set ℕ} {D : (β × γ) × ℕ → ℚ}
    (hD : ComputableIn {charOracle A} D) : ComputableIn {charOracle A} (tsumTerm D) := by
  have hdec : Computable (fun z : (γ × ℕ) × ℕ => Encodable.decode₂ β z.2) :=
    (Primrec.decode₂.comp Primrec.snd).to_comp
  have hsome : ComputableIn {charOracle A}
      (fun z : (γ × ℕ) × ℕ => (Encodable.decode₂ β z.2).isSome) :=
    ((Primrec.option_isSome.to_comp).comp hdec).computableIn
  have hget : ComputableIn {charOracle A}
      (fun z : (γ × ℕ) × ℕ => (Encodable.decode₂ β z.2).getD default) :=
    ((Primrec.option_getD.comp Primrec.id (Primrec.const default)).to_comp.comp hdec).computableIn
  have hval : ComputableIn {charOracle A} (fun z : (γ × ℕ) × ℕ =>
      max (D (((Encodable.decode₂ β z.2).getD default, z.1.1), z.1.2)) 0) :=
    computable₂_ratMax.computableIn₂.comp
      (hD.comp ((hget.pair (ComputableIn.fst.comp ComputableIn.fst)).pair
        (ComputableIn.snd.comp ComputableIn.fst)))
      (ComputableIn.const 0)
  exact computableIn_cond hsome hval (ComputableIn.const 0)

theorem tsumStage_computableIn {A : Set ℕ} {D : (β × γ) × ℕ → ℚ}
    (hD : ComputableIn {charOracle A} D) : ComputableIn {charOracle A} (tsumStage D) := by
  have hh : ComputableIn₂ {charOracle A}
      (fun (p : γ × ℕ) (ka : ℕ × ℚ) => ka.2 + tsumTerm D (p, ka.1)) :=
    ComputableReals.computable_ratAdd.computableIn₂.comp
      (ComputableIn.snd.comp ComputableIn.snd)
      ((tsumTerm_computableIn hD).comp
        (ComputableIn.fst.pair (ComputableIn.fst.comp ComputableIn.snd)))
  have hrec := ComputableIn.nat_rec (f := fun p : γ × ℕ => p.2)
    (g := fun _ : γ × ℕ => (0 : ℚ))
    (h := fun (p : γ × ℕ) (ka : ℕ × ℚ) => ka.2 + tsumTerm D (p, ka.1))
    ComputableIn.snd (ComputableIn.const 0) hh
  unfold tsumStage
  exact hrec

omit [Primcodable γ] in
theorem tsumStage_eq (D : (β × γ) × ℕ → ℚ) (c : γ) (t : ℕ) :
    tsumStage D (c, t) = ∑ k ∈ Finset.range t, tsumTerm D ((c, t), k) := by
  have key : ∀ m : ℕ, @Nat.rec (fun _ => ℚ) 0 (fun k acc => acc + tsumTerm D ((c, t), k)) m =
      ∑ k ∈ Finset.range m, tsumTerm D ((c, t), k) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Finset.sum_range_succ, ← ih]
  exact key t

omit [Primcodable γ] in
theorem tsumTerm_encode (D : (β × γ) × ℕ → ℚ) (c : γ) (t : ℕ) (b : β) :
    tsumTerm D ((c, t), Encodable.encode b) = max (D ((b, c), t)) 0 := by
  simp [tsumTerm]

omit [Primcodable γ] in
theorem tsumTerm_nonneg (D : (β × γ) × ℕ → ℚ) (z : (γ × ℕ) × ℕ) : 0 ≤ tsumTerm D z := by
  unfold tsumTerm
  cases (Encodable.decode₂ β z.2).isSome
  · exact le_rfl
  · exact le_max_right _ _

/-- Countable sums of nonnegative lower-semicomputable families. -/
theorem IsLSCApproxIn.tsum {A : Set ℕ} {f : β → γ → ℝ}
    (hf : IsLSCApproxIn A (fun p : β × γ => f p.1 p.2)) (hf0 : ∀ b c, 0 ≤ f b c)
    (hsum : ∀ c, Summable (fun b => f b c)) :
    IsLSCWeakIn A (fun c => ∑' b, f b c) := by
  obtain ⟨D, hD, hmono, hle, hsup⟩ := hf
  refine ⟨tsumStage D, tsumStage_computableIn hD, fun c t => ?_, fun c r hr => ?_⟩
  · -- the stage sum is below the series
    let F : ℕ → ℝ := fun k => (Encodable.decode₂ β k).elim 0 (fun b => f b c)
    have hFenc : ∀ b, F (Encodable.encode b) = f b c := by
      intro b; simp [F]
    have hFzero : ∀ k ∉ Set.range (Encodable.encode : β → ℕ), F k = 0 := by
      intro k hk
      rcases hdk : Encodable.decode₂ β k with _ | b
      · simp [F, hdk]
      · exact absurd ⟨b, Encodable.mem_decode₂.mp hdk⟩ hk
    have hFsum : Summable F := by
      have h := (Function.Injective.summable_iff (Encodable.encode_injective (α := β))
        hFzero).mp
      exact h ((hsum c).congr fun b => (hFenc b).symm)
    have hFeq : ∑' k, F k = ∑' b, f b c := by
      rw [← Function.Injective.tsum_eq (Encodable.encode_injective (α := β))
        (f := F) (fun k hk => by
          by_contra hn
          exact hk (hFzero k hn))]
      exact tsum_congr hFenc
    have hF0 : ∀ k, 0 ≤ F k := by
      intro k
      rcases hdk : Encodable.decode₂ β k with _ | b
      · simp [F, hdk]
      · simp [F, hdk, hf0 b c]
    have hterm : ∀ k, (tsumTerm D ((c, t), k) : ℝ) ≤ F k := by
      intro k
      rcases hdk : Encodable.decode₂ β k with _ | b
      · simp [tsumTerm, hdk, F]
      · simp only [tsumTerm, hdk, Option.isSome_some, Bool.cond_true, Option.getD_some,
          Rat.cast_max, Rat.cast_zero, F, Option.elim_some]
        exact max_le (hle (b, c) t) (hf0 b c)
    show ((tsumStage D (c, t) : ℚ) : ℝ) ≤ ∑' b, f b c
    rw [tsumStage_eq, Rat.cast_sum, ← hFeq]
    exact (Finset.sum_le_sum fun k _ => hterm k).trans (hFsum.sum_le_tsum _ fun k _ => hF0 k)
  · -- approximation from below
    obtain ⟨S, hS⟩ := ((hsum c).hasSum.eventually (lt_mem_nhds hr)).exists
    have htend : Tendsto (fun t => ∑ b ∈ S, ((max (D ((b, c), t)) 0 : ℚ) : ℝ)) atTop
        (𝓝 (∑ b ∈ S, f b c)) := by
      refine tendsto_finsetSum _ fun b _ => ?_
      have h1 := tendsto_of_approx hmono hle hsup (b, c)
      have h2 := h1.max (tendsto_const_nhds (x := (0 : ℝ)))
      rw [max_eq_left (hf0 b c)] at h2
      simpa [Rat.cast_max] using h2
    have hev1 := htend.eventually (lt_mem_nhds hS)
    have hev2 : ∀ᶠ t in atTop, ∀ b ∈ S, Encodable.encode b < t := by
      rw [Filter.eventually_all_finset]
      intro b _
      exact Filter.eventually_gt_atTop _
    obtain ⟨t, ht1, ht2⟩ := (hev1.and hev2).exists
    refine ⟨t, ?_⟩
    have hsub : S.image Encodable.encode ⊆ Finset.range t := by
      intro k hk
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (ht2 b hb)
    have hge : ∑ b ∈ S, max (D ((b, c), t)) 0 ≤ tsumStage D (c, t) := by
      rw [tsumStage_eq]
      calc ∑ b ∈ S, max (D ((b, c), t)) 0
          = ∑ k ∈ S.image Encodable.encode, tsumTerm D ((c, t), k) := by
            rw [Finset.sum_image (fun x _ y _ h => Encodable.encode_injective h)]
            exact Finset.sum_congr rfl fun b _ => (tsumTerm_encode D c t b).symm
        _ ≤ ∑ k ∈ Finset.range t, tsumTerm D ((c, t), k) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => tsumTerm_nonneg D _
    have : (r : ℝ) < ((∑ b ∈ S, max (D ((b, c), t)) 0 : ℚ) : ℝ) := by
      rw [Rat.cast_sum]; exact ht1
    exact lt_of_lt_of_le (by exact_mod_cast this) hge

end Tsum

end Kolmogorov.LSCCalculus
