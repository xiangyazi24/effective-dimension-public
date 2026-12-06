/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.SimilarityProbabilityComputable
import EffectiveDimension.Oracle.ComputableRationalPowerUniform
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Similarity probabilities at computable real exponents

Uniform real powers are obtained from rational powers at base two,
certified logarithm brackets, and bounded products of computable families.
Lutz–Mayordomo (2008), Section 3 and Theorem 4.6.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability

private theorem computableSearch {α β : Type*} [Primcodable α] [Primcodable β]
    (O : Set ℕ) (e : ℕ → β) (he : Computable e)
    (heonto : Function.Surjective e) (test : α × β → Bool)
    (ht : ComputableIn {charOracle O} test)
    (hex : ∀ a, ∃ b, test (a, b) = true) :
    ∃ f : α → β, ComputableIn {charOracle O} f ∧
      ∀ a, test (a, f a) = true := by
  let p : α → ℕ → Bool := fun a n => test (a, e n)
  have hf := (Computable.fst : Computable (Prod.fst : α × ℕ → α))
  have hs := he.comp (Computable.snd : Computable (Prod.snd : α × ℕ → ℕ))
  have harg := (hf.pair hs).computableIn (O := {charOracle O})
  have hp := ht.comp harg
  have hdom (a : α) : (Nat.rfind (fun n => Part.some (p a n))).Dom := by
    refine (Nat.rfind_dom (p := fun n => Part.some (p a n))).2 ?_
    obtain ⟨b, hb⟩ := hex a
    obtain ⟨n, rfl⟩ := heonto b
    exact ⟨n, by simpa only [Part.mem_some_iff] using hb.symm,
      fun {_} _ => trivial⟩
  have hsearch := PartrecIn.rfind hp.to₂.partrecIn₂
  have hk := hsearch.of_eq_tot (fun a => Part.get_mem (hdom a))
  have heO := he.computableIn (O := {charOracle O})
  have hout := heO.comp hk
  refine ⟨fun a => e ((Nat.rfind (fun n => Part.some (p a n))).get (hdom a)), ?_, ?_⟩
  · exact hout.of_eq fun a => rfl
  · intro a
    exact (Part.mem_some_iff.mp (Nat.rfind_spec (Part.get_mem (hdom a)))).symm

private theorem rationalDyadic_computable :
    Computable (fun n : ℕ => (2 : ℚ)⁻¹ ^ n) := by
  have hs := (Computable.snd :
    Computable (Prod.snd : ℕ × (ℕ × ℚ) → ℕ × ℚ))
  have hv := (Computable.snd :
    Computable (Prod.snd : ℕ × ℚ → ℚ)).comp hs
  have hstep := computable₂_ratMul.comp hv (Computable.const ((2 : ℚ)⁻¹))
  have h := Computable.nat_rec Computable.id (Computable.const (1 : ℚ)) hstep.to₂
  exact h.of_eq fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ]
        exact congrArg (fun a : ℚ => a * (2 : ℚ)⁻¹) ih

private theorem logarithmFamily {α : Type*} [Primcodable α]
    (O : Set ℕ) (c : α → ℝ) (hc : IsComputableRealFamilyIn O c)
    (hpos : ∀ i, 0 < c i)
    (hf : IsComputableRealFamilyIn O (fun q : ℚ => (2 : ℝ) ^ (q : ℝ))) :
    IsComputableRealFamilyIn O (fun i => Real.logb 2 (c i)) := by
  obtain ⟨u, hu, hue⟩ := hc
  obtain ⟨v, hv, hve⟩ := hf
  let ε : ℕ → ℚ := fun p => (2 : ℚ)⁻¹ ^ p
  have hεcast (p : ℕ) : (ε p : ℝ) = (2 : ℝ)⁻¹ ^ p := by simp [ε]
  let test : (α × ℕ) × (ℚ × ℕ) → Bool := fun z =>
    decide (v (z.2.1 - ε z.1.2, z.2.2) + 2 * ε z.2.2 < u (z.1.1, z.2.2)) &&
    decide (u (z.1.1, z.2.2) + 2 * ε z.2.2 < v (z.2.1 + ε z.1.2, z.2.2))
  have htest_spec (z : (α × ℕ) × (ℚ × ℕ)) :
      test z = true ↔
        v (z.2.1 - ε z.1.2, z.2.2) + 2 * ε z.2.2 < u (z.1.1, z.2.2) ∧
        u (z.1.1, z.2.2) + 2 * ε z.2.2 < v (z.2.1 + ε z.1.2, z.2.2) := by
    simp [test]
  have htest : ComputableIn {charOracle O} test := by
    have hx := (Computable.fst :
      Computable (Prod.fst : (α × ℕ) × (ℚ × ℕ) → α × ℕ))
    have hy := (Computable.snd :
      Computable (Prod.snd : (α × ℕ) × (ℚ × ℕ) → ℚ × ℕ))
    have hi := (Computable.fst : Computable (Prod.fst : α × ℕ → α)).comp hx
    have hp := (Computable.snd : Computable (Prod.snd : α × ℕ → ℕ)).comp hx
    have ht := (Computable.fst : Computable (Prod.fst : ℚ × ℕ → ℚ)).comp hy
    have hs := (Computable.snd : Computable (Prod.snd : ℚ × ℕ → ℕ)).comp hy
    have he := rationalDyadic_computable.comp hp
    have hb := rationalDyadic_computable.comp hs
    have hlarg := ((computable₂_ratSub.comp ht he).pair hs).computableIn
      (O := {charOracle O})
    have hl := hv.comp hlarg
    have hrarg := ((computable₂_ratAdd.comp ht he).pair hs).computableIn
      (O := {charOracle O})
    have hr := hv.comp hrarg
    have hmarg := (hi.pair hs).computableIn (O := {charOracle O})
    have hm := hu.comp hmarg
    have hmargin := (computable₂_ratMul.comp
      (Computable.const (2 : ℚ)) hb).computableIn (O := {charOracle O})
    have hlt : Computable₂ (fun a b : ℚ => decide (a < b)) :=
      ComputableReals.primrec_ratLt.decide.to_comp
    have hleft := hlt.computableIn₂.comp
      (computable₂_ratAdd.computableIn₂.comp hl hmargin) hm
    have hright := hlt.computableIn₂.comp
      (computable₂_ratAdd.computableIn₂.comp hm hmargin) hr
    have hand := (Primrec.dom_finite (fun z : Bool × Bool => z.1 && z.2)).to_comp
    have h := (hand.computableIn (O := {charOracle O})).comp
      (hleft.pair hright)
    exact h.of_eq fun z => by simp only [test, ε]
  have hex : ∀ z : α × ℕ, ∃ w : ℚ × ℕ, test (z, w) = true := by
    intro z
    have he : 0 < (ε z.2 : ℝ) := by rw [hεcast]; positivity
    obtain ⟨t, ht₁, ht₂⟩ := exists_rat_btwn
      (show Real.logb 2 (c z.1) - (ε z.2 : ℝ) / 2 <
        Real.logb 2 (c z.1) + (ε z.2 : ℝ) / 2 by linarith only [he])
    have htlo : ((t - ε z.2 : ℚ) : ℝ) < Real.logb 2 (c z.1) := by
      rw [Rat.cast_sub]
      linarith only [ht₂, he]
    have hthi : Real.logb 2 (c z.1) < ((t + ε z.2 : ℚ) : ℝ) := by
      rw [Rat.cast_add]
      linarith only [ht₁, he]
    have hlo := (Real.lt_logb_iff_rpow_lt
      (by norm_num : (1 : ℝ) < 2) (hpos z.1)).mp htlo
    have hhi := (Real.logb_lt_iff_lt_rpow
      (by norm_num : (1 : ℝ) < 2) (hpos z.1)).mp hthi
    have hg : 0 < min
        ((c z.1 - (2 : ℝ) ^ ((t - ε z.2 : ℚ) : ℝ)) / 4)
        (((2 : ℝ) ^ ((t + ε z.2 : ℚ) : ℝ) - c z.1) / 4) :=
      lt_min (by linarith only [hlo]) (by linarith only [hhi])
    obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one hg
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    have hs₁ : 4 * (ε s : ℝ) < c z.1 -
        (2 : ℝ) ^ ((t - ε z.2 : ℚ) : ℝ) := by
      have h := (lt_min_iff.mp hs).1
      rw [hεcast s]
      linarith only [h]
    have hs₂ : 4 * (ε s : ℝ) <
        (2 : ℝ) ^ ((t + ε z.2 : ℚ) : ℝ) - c z.1 := by
      have h := (lt_min_iff.mp hs).2
      rw [hεcast s]
      linarith only [h]
    have hu' := hue z.1 s
    have hl' := hve (t - ε z.2) s
    have hr' := hve (t + ε z.2) s
    rw [← hεcast s] at hu' hl' hr'
    obtain ⟨hu₁, hu₂⟩ := abs_lt.mp hu'
    obtain ⟨hl₁, hl₂⟩ := abs_lt.mp hl'
    obtain ⟨hr₁, hr₂⟩ := abs_lt.mp hr'
    refine ⟨(t, s), ?_⟩
    apply (htest_spec (z, (t, s))).2
    constructor
    · have h : (v (t - ε z.2, s) : ℝ) + 2 * (ε s : ℝ) <
          (u (z.1, s) : ℝ) := by linarith only [hs₁, hl₂, hu₁]
      exact_mod_cast h
    · have h : (u (z.1, s) : ℝ) + 2 * (ε s : ℝ) <
          (v (t + ε z.2, s) : ℝ) := by linarith only [hs₂, hr₁, hu₂]
      exact_mod_cast h
  let e : ℕ → ℚ × ℕ := Denumerable.ofNat (ℚ × ℕ)
  have he : Computable e := Computable.ofNat (ℚ × ℕ)
  have heonto : Function.Surjective e := by
    intro b
    let : Encodable (ℚ × ℕ) :=
      (inferInstance : Denumerable (ℚ × ℕ)).toEncodable
    refine ⟨Encodable.encode b, ?_⟩
    exact Denumerable.ofNat_encode b
  obtain ⟨f, hfcomp, hfs⟩ := computableSearch O
    e he heonto test htest hex
  have hout := (Computable.fst : Computable (Prod.fst : ℚ × ℕ → ℚ)).computableIn.comp hfcomp
  refine ⟨fun z => (f z).1, ?_, ?_⟩
  · exact hout.of_eq fun z => rfl
  · intro i p
    have hh :
        v ((f (i, p)).1 - ε p, (f (i, p)).2) + 2 * ε (f (i, p)).2 <
          u (i, (f (i, p)).2) ∧
        u (i, (f (i, p)).2) + 2 * ε (f (i, p)).2 <
          v ((f (i, p)).1 + ε p, (f (i, p)).2) := by
      exact (htest_spec ((i, p), f (i, p))).1 (hfs (i, p))
    have hu' := hue i (f (i, p)).2
    have hl' := hve ((f (i, p)).1 - ε p) (f (i, p)).2
    have hr' := hve ((f (i, p)).1 + ε p) (f (i, p)).2
    rw [← hεcast (f (i, p)).2] at hu' hl' hr'
    obtain ⟨hu₁, hu₂⟩ := abs_lt.mp hu'
    obtain ⟨hl₁, hl₂⟩ := abs_lt.mp hl'
    obtain ⟨hr₁, hr₂⟩ := abs_lt.mp hr'
    have hlo : (2 : ℝ) ^ (((f (i, p)).1 - ε p : ℚ) : ℝ) < c i := by
      have h : (v ((f (i, p)).1 - ε p, (f (i, p)).2) : ℝ) +
          2 * (ε (f (i, p)).2 : ℝ) < (u (i, (f (i, p)).2) : ℝ) := by
        exact_mod_cast hh.1
      linarith only [h, hl₁, hu₂]
    have hhi : c i < (2 : ℝ) ^ (((f (i, p)).1 + ε p : ℚ) : ℝ) := by
      have h : (u (i, (f (i, p)).2) : ℝ) + 2 * (ε (f (i, p)).2 : ℝ) <
          (v ((f (i, p)).1 + ε p, (f (i, p)).2) : ℝ) := by
        exact_mod_cast hh.2
      linarith only [h, hr₂, hu₁]
    have hloglo := (Real.lt_logb_iff_rpow_lt
      (by norm_num : (1 : ℝ) < 2) (hpos i)).mpr hlo
    have hloghi := (Real.logb_lt_iff_lt_rpow
      (by norm_num : (1 : ℝ) < 2) (hpos i)).mpr hhi
    simp only [Rat.cast_sub, Rat.cast_add, hεcast] at hloglo hloghi
    apply abs_lt.mpr
    constructor <;> linarith only [hloglo, hloghi]

private theorem boundedProductFamily {α : Type*} [Primcodable α]
    (O : Set ℕ) (x y : α → ℝ)
    (hx : IsComputableRealFamilyIn O x) (hy : IsComputableRealFamilyIn O y)
    (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hxb : ∀ i, |x i| ≤ B) (hyb : ∀ i, |y i| ≤ C) :
    IsComputableRealFamilyIn O (fun i => x i * y i) := by
  obtain ⟨u, hu, hue⟩ := hx
  obtain ⟨v, hv, hve⟩ := hy
  have hpositive : 0 < B + C + 1 := by linarith only [hB, hC]
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (by positivity : 0 < 1 / (B + C + 1))
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hN' : (B + C + 1) * (2 : ℝ)⁻¹ ^ N < 1 := by
    nlinarith only [(lt_div_iff₀ hpositive).mp hN]
  have hi := (Computable.fst : Computable (Prod.fst : α × ℕ → α))
  have hp := (Primrec.nat_add.comp
    (Primrec.snd : Primrec (Prod.snd : α × ℕ → ℕ)) (Primrec.const N)).to_comp
  have ha := (hi.pair hp).computableIn (O := {charOracle O})
  have h := computable₂_ratMul.computableIn₂.comp (hu.comp ha) (hv.comp ha)
  refine ⟨fun z => u (z.1, z.2 + N) * v (z.1, z.2 + N), ?_, ?_⟩
  · exact h.of_eq fun z => rfl
  · intro i p
    rw [Rat.cast_mul]
    have he : (2 : ℝ)⁻¹ ^ (p + N) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hub : |(u (i, p + N) : ℝ)| ≤ B + 1 := by
      have ht := abs_add_le ((u (i, p + N) : ℝ) - x i) (x i)
      rw [sub_add_cancel] at ht
      linarith only [ht, hue i (p + N), he, hxb i]
    calc
      |(u (i, p + N) : ℝ) * (v (i, p + N) : ℝ) - x i * y i| =
          |(u (i, p + N) : ℝ) * ((v (i, p + N) : ℝ) - y i) +
            ((u (i, p + N) : ℝ) - x i) * y i| := by congr 1; ring
      _ ≤ |(u (i, p + N) : ℝ)| * |(v (i, p + N) : ℝ) - y i| +
          |(u (i, p + N) : ℝ) - x i| * |y i| := by
        simpa only [abs_mul] using abs_add_le
          ((u (i, p + N) : ℝ) * ((v (i, p + N) : ℝ) - y i))
          (((u (i, p + N) : ℝ) - x i) * y i)
      _ ≤ (B + 1) * (2 : ℝ)⁻¹ ^ (p + N) +
          (2 : ℝ)⁻¹ ^ (p + N) * C :=
        add_le_add
          (mul_le_mul hub (hve i (p + N)).le (abs_nonneg _) (by positivity))
          (mul_le_mul (hue i (p + N)).le (hyb i)
            (abs_nonneg _) (by positivity))
      _ = (2 : ℝ)⁻¹ ^ p * ((B + C + 1) * (2 : ℝ)⁻¹ ^ N) := by
        rw [pow_add]; ring
      _ < (2 : ℝ)⁻¹ ^ p * 1 :=
        mul_lt_mul_of_pos_left hN' (by positivity)
      _ = (2 : ℝ)⁻¹ ^ p := mul_one _

private theorem exponential_sub_le {u v : ℝ} (huv : u ≤ v) (hv : v ≤ 0) :
    Real.exp v - Real.exp u ≤ v - u := by
  have ht := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (u - v)) (Real.exp_pos v).le
  have he : Real.exp v * Real.exp (u - v) = Real.exp u := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at ht
  have hvone : Real.exp v ≤ 1 := by
    simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr hv)
  have hm := mul_le_mul_of_nonneg_right hvone (sub_nonneg.mpr huv)
  nlinarith only [ht, hm]

private theorem exponential_abs_sub_le {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0) :
    |Real.exp u - Real.exp v| ≤ |u - v| := by
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr huv)),
      abs_of_nonpos (sub_nonpos.mpr huv)]
    simpa only [neg_sub] using exponential_sub_le huv hv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact exponential_sub_le hvu hu

private theorem two_rpow_abs_sub_le {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |(2 : ℝ) ^ x - (2 : ℝ) ^ y| ≤ |x - y| := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogle : |Real.log 2| ≤ 1 := by
    rw [abs_of_nonneg hlog]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  calc
    |(2 : ℝ) ^ x - (2 : ℝ) ^ y| =
        |Real.exp (Real.log 2 * x) - Real.exp (Real.log 2 * y)| := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ |Real.log 2 * x - Real.log 2 * y| :=
      exponential_abs_sub_le
        (mul_nonpos_of_nonneg_of_nonpos hlog hx)
        (mul_nonpos_of_nonneg_of_nonpos hlog hy)
    _ = |Real.log 2| * |x - y| := by rw [← mul_sub, abs_mul]
    _ ≤ |x - y| := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hlogle (abs_nonneg (x - y))

private theorem min_zero_error {x y : ℝ} (hy : y ≤ 0) :
    |min x 0 - y| ≤ |x - y| := by
  by_cases hx : x ≤ 0
  · simpa only [min_eq_left hx] using (le_rfl : |x - y| ≤ |x - y|)
  · have hx0 : 0 ≤ x := (lt_of_not_ge hx).le
    rw [min_eq_right hx0, zero_sub, abs_neg, abs_of_nonpos hy,
      abs_of_nonneg (sub_nonneg.mpr (hy.trans hx0))]
    linarith only [hx0]

private theorem nonpositivePart_computable :
    Computable (fun q : ℚ => min q 0) := by
  have hle : Computable₂ (fun a b : ℚ => decide (a ≤ b)) :=
    ComputableReals.primrec_ratLe.decide.to_comp
  have ht := hle.comp Computable.id (Computable.const (0 : ℚ))
  have h := Computable.cond ht Computable.id (Computable.const (0 : ℚ))
  exact h.of_eq fun q => by
    by_cases hq : q ≤ (0 : ℚ)
    · simp [hq]
    · have hq0 : (0 : ℚ) ≤ q := le_of_lt (lt_of_not_ge hq)
      simp [hq, min_eq_right hq0]

private theorem nonpositivePowerFamily {α : Type*} [Primcodable α]
    (O : Set ℕ) (x : α → ℝ) (hx : IsComputableRealFamilyIn O x)
    (hx0 : ∀ i, x i ≤ 0)
    (htwo : IsComputableRealFamilyIn O (fun q : ℚ => (2 : ℝ) ^ (q : ℝ))) :
    IsComputableRealFamilyIn O (fun i => (2 : ℝ) ^ x i) := by
  obtain ⟨u, hu, hue⟩ := hx
  obtain ⟨v, hv, hve⟩ := htwo
  have hi := (Computable.fst : Computable (Prod.fst : α × ℕ → α))
  have hp := Computable.succ.comp
    (Computable.snd : Computable (Prod.snd : α × ℕ → ℕ))
  have harg := (hi.pair hp).computableIn (O := {charOracle O})
  have ha := hu.comp harg
  have hmin := nonpositivePart_computable.computableIn (O := {charOracle O})
  have hc := hmin.comp ha
  have hpO := hp.computableIn (O := {charOracle O})
  have h := hv.comp (hc.pair hpO)
  refine ⟨fun z => v (min (u (z.1, z.2 + 1)) 0, z.2 + 1), ?_, ?_⟩
  · exact h.of_eq fun z => rfl
  · intro i p
    have hclip : |((min (u (i, p + 1)) 0 : ℚ) : ℝ) - x i| <
        (2 : ℝ)⁻¹ ^ (p + 1) := by
      have h := min_zero_error (x := (u (i, p + 1) : ℝ)) (hx0 i)
      simpa only [Rat.cast_min, Rat.cast_zero] using h.trans_lt (hue i (p + 1))
    have hnonpos : ((min (u (i, p + 1)) 0 : ℚ) : ℝ) ≤ 0 := by
      exact_mod_cast min_le_right (u (i, p + 1)) (0 : ℚ)
    have hpow := (two_rpow_abs_sub_le hnonpos (hx0 i)).trans_lt hclip
    calc
      |(v (min (u (i, p + 1)) 0, p + 1) : ℝ) - (2 : ℝ) ^ x i| ≤
          |(v (min (u (i, p + 1)) 0, p + 1) : ℝ) -
            (2 : ℝ) ^ ((min (u (i, p + 1)) 0 : ℚ) : ℝ)| +
          |(2 : ℝ) ^ ((min (u (i, p + 1)) 0 : ℚ) : ℝ) -
            (2 : ℝ) ^ x i| := abs_sub_le _ _ _
      _ < (2 : ℝ)⁻¹ ^ (p + 1) + (2 : ℝ)⁻¹ ^ (p + 1) :=
        add_lt_add (hve _ _) hpow
      _ = (2 : ℝ)⁻¹ ^ p := by norm_num [pow_succ]; ring

/-- Uniformly computable bases in a fixed interval bounded away from zero,
and uniformly computable nonnegative bounded exponents, give computable powers.
Lutz–Mayordomo (2008), Section 3 and Theorem 4.6. -/
theorem computableRealFamilyIn_rpow_of_computable_exponent
    (O : Set ℕ) {α : Type*} [Primcodable α]
    (c d : α → ℝ) (hc : IsComputableRealFamilyIn O c)
    (hd : IsComputableRealFamilyIn O d)
    {δ D : ℝ} (hδ : 0 < δ) (hcδ : ∀ i, δ ≤ c i)
    (hc1 : ∀ i, c i ≤ 1) (hdlo : ∀ i, 0 ≤ d i) (hdhi : ∀ i, d i ≤ D) :
    IsComputableRealFamilyIn O (fun i => c i ^ d i) := by
  have htwo : IsComputableRealIn O (2 : ℝ) := by
    have h := (Computable.const (α := Unit × ℕ) (2 : ℚ)).computableIn
      (O := {charOracle O})
    refine ⟨fun _ => 2, ?_, ?_⟩
    · exact h.of_eq fun z => rfl
    · intro i p
      simp
  have hpow := computableRealFamilyIn_rpow_rat O htwo (by norm_num)
  have hcpos (i) : 0 < c i := hδ.trans_le (hcδ i)
  have hlog := logarithmFamily O c hc hcpos hpow
  have hlo (i) : Real.logb 2 δ ≤ Real.logb 2 (c i) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hδ (hcδ i)
  have hhi (i) : Real.logb 2 (c i) ≤ 0 :=
    Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) (hcpos i).le (hc1 i)
  have hbound (i) : |Real.logb 2 (c i)| ≤ |Real.logb 2 δ| := by
    rw [abs_of_nonpos (hhi i)]
    exact (neg_le_neg (hlo i)).trans (neg_le_abs _)
  have hdabs (i) : |d i| ≤ |D| := by
    rw [abs_of_nonneg (hdlo i)]
    exact (hdhi i).trans (le_abs_self D)
  have hm := boundedProductFamily O d (fun i => Real.logb 2 (c i)) hd hlog
    |D| |Real.logb 2 δ| (abs_nonneg _) (abs_nonneg _) hdabs hbound
  have hp := nonpositivePowerFamily O (fun i => d i * Real.logb 2 (c i)) hm
    (fun i => mul_nonpos_of_nonneg_of_nonpos (hdlo i) (hhi i)) hpow
  have heq : (fun i => (2 : ℝ) ^ (d i * Real.logb 2 (c i))) =
      (fun i => c i ^ d i) := by
    funext i
    rw [mul_comm (d i), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (2 : ℝ) ≠ 1) (hcpos i)]
  rw [heq] at hp
  exact hp

/-- Computable contraction ratios and a positive computable exponent give
an oracle-computable similarity-probability family.
Lutz–Mayordomo (2008), Section 3 and Theorem 4.6. -/
theorem similarityProbability_computableIn
    (O : Set ℕ) {k : ℕ} (S : VariableRatioSystem k) (d : ℝ)
    (hc : IsComputableRealFamilyIn O S.ratio)
    (hd : IsComputableRealIn O d) (hdpos : 0 < d) :
    IsComputableRealFamilyIn O (similarityProbability S d) := by
  have hdf : IsComputableRealFamilyIn O (fun _ : Fin k => d) := by
    obtain ⟨q, hq, herror⟩ := hd
    refine ⟨fun z : Fin k × ℕ => q ((), z.2), ?_, ?_⟩
    · have hs := (Computable.snd : Computable (Prod.snd : Fin k × ℕ → ℕ))
      have harg := (Computable.const ()).pair hs
      have hargO := harg.computableIn (O := {charOracle O})
      have h := hq.comp hargO
      exact h.of_eq fun z => rfl
    · intro i p
      exact herror () p
  have h := computableRealFamilyIn_rpow_of_computable_exponent
    O S.ratio (fun _ : Fin k => d) hc hdf (δ := S.minRatio) (D := d)
    S.minRatio_pos S.minRatio_le_ratio (fun i => (S.ratio_lt_one i).le)
    (fun _ => hdpos.le) (fun _ => le_rfl)
  change IsComputableRealFamilyIn O (fun i => S.ratio i ^ d)
  exact h

/-- Represented similarities with a positive computable exponent have a
computable similarity-probability family. This supplies the hypothesis hπc
in the point-dimension identities once the similarity dimension is computable.
Lutz–Mayordomo (2008), Section 3 and Theorem 4.6. -/
theorem variableRatio_similarityProbability_computableIn
    {n k : ℕ} (hn : 0 < n) (O : Set ℕ) (S : VariableRatioIFS n k)
    (hS : VariableRatioRepresentedIFSIn O S)
    (d : ℝ) (hd : IsComputableRealIn O d) (hdpos : 0 < d) :
    IsComputableRealFamilyIn O (similarityProbability S.ratios d) := by
  exact similarityProbability_computableIn O S.ratios d
    (variableRatio_ratios_computableIn hn O S hS) hd hdpos

end Kolmogorov.PointToSet
