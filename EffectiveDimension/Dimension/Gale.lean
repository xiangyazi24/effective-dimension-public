/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import KolmogorovMathlib.MonotoneComplexity.APrioriAtoms.Mixture
import KolmogorovMathlib.AlgorithmicProbability.UniversalSemimeasure
import KolmogorovMathlib.AlgorithmicProbability.Coding
import KolmogorovMathlib.Prefix.Optimal
import KolmogorovMathlib.AlgorithmicRandomness.LevelStrings
import KolmogorovMathlib.MonotoneComplexity.LevinSchnorr.MaximalSumTest
import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Constructive gales on Cantor space

Binary `s`-gales and `s`-supergales with finite root capital, success and strong
success, the constructive dimensions `cdim` and `cDim` defined through lower
semicomputable gales, and the lower and upper complexity rates of a sequence.

The prefix-machine gale `prefixGale U s` built from the a priori mixture of a
prefix decompressor `U` is an exact gale (`prefixGale_isGale`); it dominates the
exponential weight of the prefix complexity (`prefixGale_complexity_lower`), and for
rational `s ≥ 0` it is lower semicomputable (`prefixGale_constructive`,
`prefixGale_exact_constructive`). Along the way: lower semicomputability of products
and of the rational powers `2^(s n)`. For supergales the module proves the level-sum
bound, the Kraft inequality over prefix-free sets, and the bounds on the discounted
mass of the whole tree. The identification of `cdim` and `cDim` with the complexity
rates is not part of this module.

References: Lutz (2003), Sections 3 and 6; Athreya–Hitchcock–Lutz–Mayordomo (2007),
Sections 4 and 6.
-/

open scoped ENNReal

namespace Kolmogorov.Gale

/-- Nonnegative capital with a possible infinite value, excluded at the
root of a gale. See Lutz (2003), Section 3. -/
abbrev Capital := ℝ≥0∞

/-- The length-dependent factor (2^s)^n for an s-gale.
See Lutz (2003), Section 3. -/
noncomputable def scale (s : ℝ) (n : ℕ) : Capital :=
  (ENNReal.ofReal ((2 : ℝ) ^ s)) ^ n

/-- The scale at the empty word is one.
See Lutz (2003), Section 3. -/
@[simp] theorem scale_zero (s : ℝ) : scale s 0 = 1 := by
  simp [scale]

/-- Appending a bit multiplies the gale scale by 2^s.
See Lutz (2003), Section 3. -/
theorem scale_succ (s : ℝ) (n : ℕ) :
    scale s (n + 1) = scale s 1 * scale s n := by
  unfold scale
  rw [pow_one, pow_succ']

/-- An s-supergale has finite initial capital and satisfies the
supermartingale betting inequality.
See Lutz (2003), Section 3, and AHLM (2007), Section 4. -/
def IsSupergale (s : ℝ) (d : BitString → Capital) : Prop :=
  0 ≤ s ∧ d [] < ⊤ ∧
    ∀ w, d (w ++ [false]) + d (w ++ [true]) ≤
      scale s 1 * d w

/-- An s-gale satisfies exact capital splitting in addition to the
supergale conditions.
See Lutz (2003), Observation 3.4, and AHLM (2007),
Observation 4.2. -/
def IsGale (s : ℝ) (d : BitString → Capital) : Prop :=
  IsSupergale s d ∧
    ∀ w, d (w ++ [false]) + d (w ++ [true]) =
      scale s 1 * d w

/-- Exact gales are supergales.
See Lutz (2003), Observation 3.4. -/
theorem IsGale.isSupergale {s : ℝ} {d : BitString → Capital}
    (hd : IsGale s d) : IsSupergale s d :=
  hd.1

/-- Success means arbitrarily large capital arbitrarily far along a path.
See Lutz (2003), Section 3. -/
def Succeeds (d : BitString → Capital) (S : CantorSeq) : Prop :=
  ∀ B N : ℕ, ∃ n : ℕ, N ≤ n ∧
    (B : Capital) ≤ d (cantorPrefix S n)

/-- Strong success means that every capital threshold is exceeded
throughout a sufficiently long tail.
See AHLM (2007), Section 4. -/
def StronglySucceeds (d : BitString → Capital) (S : CantorSeq) : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (B : Capital) ≤ d (cantorPrefix S n)

/-- Strong success implies ordinary success.
See AHLM (2007), Section 4. -/
theorem StronglySucceeds.succeeds
    {d : BitString → Capital} {S : CantorSeq}
    (hd : StronglySucceeds d S) : Succeeds d S := by
  intro B N
  obtain ⟨M, hM⟩ := hd B
  refine ⟨max N M, le_max_left N M, ?_⟩
  exact hM _ (le_max_right N M)

/-- Constructive capital is uniformly lower semicomputable on
finite Boolean strings.
See Lutz (2003), Section 3. -/
def Constructive (d : BitString → Capital) : Prop :=
  IsLSC (fun w (_ : BitString) => d w)

/-- Constructive dimension is the infimum of supergale exponents
succeeding on a sequence.
See Lutz (2003), Section 3 and Corollary 6.3. -/
noncomputable def cdim (S : CantorSeq) : Capital :=
  ⨅ s : ℝ, ⨅ (_ : 0 ≤ s),
    ⨅ (_ : ∃ d : BitString → Capital,
      IsSupergale s d ∧ Constructive d ∧ Succeeds d S),
      ENNReal.ofReal s

/-- Constructive strong dimension is the infimum of supergale
exponents strongly succeeding on a sequence.
See AHLM (2007), Section 4 and Corollary 6.2. -/
noncomputable def cDim (S : CantorSeq) : Capital :=
  ⨅ s : ℝ, ⨅ (_ : 0 ≤ s),
    ⨅ (_ : ∃ d : BitString → Capital,
      IsSupergale s d ∧ Constructive d ∧ StronglySucceeds d S),
      ENNReal.ofReal s

/-- Prefix-free complexity for a fixed prefix machine, using the
empty conditional context.
See Lutz (2003), Corollary 6.3. -/
noncomputable def wordComplexity (U : Map) (w : BitString) : ℕ :=
  (KP U w []).toNat

/-- The lower asymptotic rate of prefix-free descriptions in ENNReal.
See Mayordomo's characterization, Lutz (2003),
Corollary 6.3. -/
noncomputable def lowerComplexityRate
    (U : Map) (S : CantorSeq) : Capital :=
  Filter.liminf
    (fun n : ℕ =>
      (wordComplexity U (cantorPrefix S n) : Capital) /
        (n : Capital))
    Filter.atTop

/-- The upper asymptotic rate of prefix-free descriptions in ENNReal.
See AHLM (2007), Corollary 6.2. -/
noncomputable def upperComplexityRate
    (U : Map) (S : CantorSeq) : Capital :=
  Filter.limsup
    (fun n : ℕ =>
      (wordComplexity U (cantorPrefix S n) : Capital) /
        (n : Capital))
    Filter.atTop

/-- A Boolean word followed by an infinite zero tail.
See the cylinder constructions in Lutz (2003), Section 3. -/
def zeroExtension (w : BitString) : CantorSeq :=
  prependCantor w (fun _ => false)

/-- The zero extension is uniformly computable from its word and position.
See the constructive gambling strategies of Lutz (2003),
Section 3. -/
theorem zeroExtension_computable :
    Computable₂ (fun (w : BitString) (i : ℕ) =>
      zeroExtension w i) := by
  have heq :
      (fun p : BitString × ℕ => zeroExtension p.1 p.2) =
      (fun p : BitString × ℕ => p.1.getD p.2 false) := by
    funext p
    dsimp [zeroExtension, prependCantor]
    split_ifs
    · symm
      apply List.getD_eq_getElem
    · symm
      apply List.getD_eq_default
      omega
  change Computable
    (fun p : BitString × ℕ => zeroExtension p.1 p.2)
  rw [heq]
  exact (Primrec.list_getD false).to_comp

/-- A Dirac branch mass splits exactly between the two children.
See the exact-gale condition in Lutz (2003), Section 3,
and AHLM (2007), Observation 4.2. -/
theorem branchMeasure_children_eq (α : CantorSeq)
    (w : BitString) :
    branchMeasure α (w ++ [false]) +
      branchMeasure α (w ++ [true]) =
    branchMeasure α w := by
  by_cases hw : cantorPrefix α w.length = w
  · cases hb : α w.length <;>
      simp [branchMeasure, cantorPrefix_succ, hw, hb]
  · have hchild : ∀ b : Bool,
        cantorPrefix α (w ++ [b]).length ≠ w ++ [b] := by
      intro b hb
      apply hw
      have hprefix : IsCantorPrefix (w ++ [b]) α :=
        (isCantorPrefix_iff_cantorPrefix_eq (w ++ [b]) α).mpr hb
      have hparent : IsCantorPrefix w α := by
        intro i hi
        have hi' : i < (w ++ [b]).length := by
          simp
          omega
        calc
          α i = (w ++ [b])[i] := hprefix i hi'
          _ = w[i] := List.getElem_append_left hi
      exact (isCantorPrefix_iff_cantorPrefix_eq w α).mp hparent
    have h0 := hchild false
    have h1 := hchild true
    simp at h0 h1
    simp [branchMeasure, hw, h0, h1]

/-- A nonnegative mixture of Dirac branch masses satisfies exact
child splitting.
See the gale equality in Lutz (2003), Section 3,
and AHLM (2007), Observation 4.2. -/
theorem branchMixture_children_eq
    {ι : Type} (m : ι → Capital) (α : ι → CantorSeq)
    (w : BitString) :
    branchMixture m α (w ++ [false]) +
      branchMixture m α (w ++ [true]) =
    branchMixture m α w := by
  calc
    branchMixture m α (w ++ [false]) +
        branchMixture m α (w ++ [true]) =
        ∑' i : ι,
          (m i * branchMeasure (α i) (w ++ [false]) +
            m i * branchMeasure (α i) (w ++ [true])) := by
          simp only [branchMixture]
          exact (ENNReal.tsum_add).symm
    _ = branchMixture m α w := by
      unfold branchMixture
      apply tsum_congr
      intro i
      rw [← mul_add, branchMeasure_children_eq]

/-- Reading a lower-semicomputable word weight through the
self-delimiting index decoding preserves lower semicomputability.
See the effective-mixture argument underlying Lutz (2003),
Corollary 6.3. -/
theorem indexWeight_isLSC (m : BitString → Capital)
    (hm : IsLSC (fun w (_ : BitString) => m w)) :
    IsLSC (fun w (_ : BitString) => indexWeight m w) := by
  change IsLSC (fun w (_ : BitString) =>
    (decodeIndex BitString w).elim 0 m)
  exact isLSC_option_elim hm (computable_decodeIndex BitString)

/-- The mass of all prefix-machine outputs whose zero extensions
pass through a given word.
See the a priori distribution used for the constructive
characterization in Lutz (2003), Corollary 6.3. -/
noncomputable def leafLift (U : Map) (w : BitString) : Capital :=
  branchMixture (fun v : BitString => aprioriMeasure U v [])
    zeroExtension w

/-- The prefix-machine branch mixture splits its mass exactly.
See the gale condition in Lutz (2003), Section 3. -/
theorem leafLift_children_eq (U : Map) (w : BitString) :
    leafLift U (w ++ [false]) +
      leafLift U (w ++ [true]) =
    leafLift U w := by
  exact branchMixture_children_eq
    (fun v : BitString => aprioriMeasure U v [])
    zeroExtension w

/-- The root of a prefix-machine branch mixture has mass at most one.
See the prefix-code Kraft inequality used by Lutz (2003),
Corollary 6.3. -/
theorem leafLift_root_le_one (U : Map)
    (hU : IsPrefixDecompressor U) :
    leafLift U [] ≤ 1 := by
  rw [leafLift, branchMixture_root]
  exact (aprioriMeasure_empty_isLowerSemicomputableSemimeasure U hU).1

/-- The mixture of prefix-machine output weights is uniformly
lower semicomputable on finite words.
See the constructive characterization in Lutz (2003),
Corollary 6.3. -/
theorem leafLift_isLSC (U : Map)
    (hU : IsPrefixDecompressor U) :
    IsLSC (fun w (_ : BitString) => leafLift U w) := by
  have hm : IsLSC
      (fun w (_ : BitString) => aprioriMeasure U w []) :=
    (aprioriMeasure_empty_isLowerSemicomputableSemimeasure U hU).2
  change IsLSC (fun w (_ : BitString) =>
    branchMixture (fun v : BitString => aprioriMeasure U v [])
      zeroExtension w)
  exact branchMixture_isLSC
    (fun v : BitString => aprioriMeasure U v [])
    zeroExtension (indexWeight_isLSC _ hm)
    zeroExtension_computable

/-- Every shortest prefix-free description contributes its Kraft
weight to the branch mixture.
See Lutz (2003), Corollary 6.3,
and the coding bound used by AHLM (2007), Corollary 6.2. -/
theorem prefixComplexityWeight_le_leafLift
    (U : Map) (w : BitString) :
    prefixComplexityWeight U w ≤ leafLift U w := by
  calc
    prefixComplexityWeight U w ≤ aprioriMeasure U w [] :=
      complexityWeight_KP_le_aprioriMeasure U w []
    _ ≤ leafLift U w := by
      change aprioriMeasure U w [] ≤
        branchMixture (fun v : BitString => aprioriMeasure U v [])
          zeroExtension w
      have hw : cantorPrefix (zeroExtension w) w.length = w :=
        cantorPrefix_prepend w (fun _ => false)
      exact le_branchMixture
        (fun v : BitString => aprioriMeasure U v [])
        zeroExtension w hw

/-- Multiplying the prefix-machine branch mass by (2^s)^|w|
gives the canonical exact s-gale capital.
See Lutz (2003), Section 3 and Corollary 6.3. -/
noncomputable def prefixGale (U : Map) (s : ℚ)
    (w : BitString) : Capital :=
  scale (s : ℝ) w.length * leafLift U w

/-- The prefix-machine capital obeys exact s-gale splitting.
See Lutz (2003), Section 3, and AHLM (2007),
Observation 4.2. -/
theorem prefixGale_children_eq
    (U : Map) (s : ℚ) (w : BitString) :
    prefixGale U s (w ++ [false]) +
      prefixGale U s (w ++ [true]) =
    scale (s : ℝ) 1 * prefixGale U s w := by
  change
      scale (s : ℝ) (w ++ [false]).length *
          leafLift U (w ++ [false]) +
        scale (s : ℝ) (w ++ [true]).length *
          leafLift U (w ++ [true]) =
      scale (s : ℝ) 1 *
        (scale (s : ℝ) w.length * leafLift U w)
  simp only [List.length_append, List.length_singleton]
  calc
    scale (s : ℝ) (w.length + 1) *
        leafLift U (w ++ [false]) +
      scale (s : ℝ) (w.length + 1) *
        leafLift U (w ++ [true]) =
      (scale (s : ℝ) 1 * scale (s : ℝ) w.length) *
        leafLift U (w ++ [false]) +
      (scale (s : ℝ) 1 * scale (s : ℝ) w.length) *
        leafLift U (w ++ [true]) := by
      simp only [scale_succ (s : ℝ) w.length]
    _ = scale (s : ℝ) 1 *
        (scale (s : ℝ) w.length *
          (leafLift U (w ++ [false]) +
            leafLift U (w ++ [true]))) := by
      simp [mul_add, mul_assoc]
    _ = scale (s : ℝ) 1 *
        (scale (s : ℝ) w.length * leafLift U w) := by
      rw [leafLift_children_eq]

/-- For a prefix decompressor and nonnegative exponent, the
scaled branch mixture is a finite-root exact gale.
See Lutz (2003), Section 3,
and AHLM (2007), Observation 4.2. -/
theorem prefixGale_isGale
    (U : Map) (hU : IsPrefixDecompressor U)
    (s : ℚ) (hs : 0 ≤ s) :
    IsGale (s : ℝ) (prefixGale U s) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact_mod_cast hs
  · have hroot : prefixGale U s [] = leafLift U [] := by
      simp [prefixGale, scale]
    rw [hroot]
    exact lt_of_le_of_lt (leafLift_root_le_one U hU)
      (by norm_num)
  · intro w
    exact le_of_eq (prefixGale_children_eq U s w)
  · intro w
    exact prefixGale_children_eq U s w

/-- The exact prefix-machine gale dominates the exponential
weight of a shortest prefix-free description.
See Lutz (2003), Corollary 6.3,
and AHLM (2007), Corollary 6.2. -/
theorem prefixGale_complexity_lower
    (U : Map) (s : ℚ) (w : BitString) :
    scale (s : ℝ) w.length * prefixComplexityWeight U w ≤
      prefixGale U s w := by
  unfold prefixGale
  exact mul_le_mul' le_rfl
    (prefixComplexityWeight_le_leafLift U w)

end Kolmogorov.Gale

namespace Kolmogorov

open scoped ENNReal

/-- Pointwise multiplication preserves uniform lower semicomputability
of conditional nonnegative families, including infinite values.
This is the product closure used in constructive s-gales;
see Lutz (2003), Section 3. -/
theorem IsLSC.mul {f g : BitString → BitString → ℝ≥0∞}
    (hf : IsLSC f) (hg : IsLSC g) :
    IsLSC (fun out ctx => f out ctx * g out ctx) := by
  obtain ⟨qf, hqf_mono, hqf_sup, hqf_comp⟩ := hf
  obtain ⟨qg, hqg_mono, hqg_sup, hqg_comp⟩ := hg
  have dmul : ∀ (m n s p : ℕ),
      dyadicValue m s * dyadicValue n p =
        dyadicValue (m * n) (s + p) := by
    intro m n s p
    rw [dyadicValue_eq_mul_inv_pow, dyadicValue_eq_mul_inv_pow,
      dyadicValue_eq_mul_inv_pow, pow_add]
    push_cast
    ring
  have hF : ∀ out ctx,
      Monotone (fun m => dyadicValue (qf m out ctx) m) := fun out ctx =>
    monotone_nat_of_le_succ (fun m => hqf_mono m out ctx)
  have hG : ∀ out ctx,
      Monotone (fun m => dyadicValue (qg m out ctx) m) := fun out ctx =>
    monotone_nat_of_le_succ (fun m => hqg_mono m out ctx)
  have hval : ∀ out ctx T,
      dyadicValue
          (qf (T / 2) out ctx * qg (T / 2) out ctx *
            2 ^ (T - 2 * (T / 2))) T =
        dyadicValue (qf (T / 2) out ctx) (T / 2) *
          dyadicValue (qg (T / 2) out ctx) (T / 2) := by
    intro out ctx T
    set m := T / 2 with hm
    set δ := T - 2 * m with hδ
    have hTmδ : 2 * m + δ = T := by omega
    rw [mul_comm (qf m out ctx * qg m out ctx) (2 ^ δ),
      ← hTmδ, dyadicValue_two_pow_mul_add, two_mul m, dmul]
  refine ⟨fun S out ctx =>
    qf (S / 2) out ctx * qg (S / 2) out ctx *
      2 ^ (S - 2 * (S / 2)), ?_, ?_, ?_⟩
  · intro S out ctx
    rw [hval out ctx S, hval out ctx (S + 1)]
    exact mul_le_mul'
      (hF out ctx (Nat.div_le_div_right (Nat.le_succ S)))
      (hG out ctx (Nat.div_le_div_right (Nat.le_succ S)))
  · intro out ctx
    change
      (⨆ S, dyadicValue
        (qf (S / 2) out ctx * qg (S / 2) out ctx *
          2 ^ (S - 2 * (S / 2))) S) = f out ctx * g out ctx
    simp only [hval out ctx]
    rw [← hqf_sup out ctx, ← hqg_sup out ctx]
    apply le_antisymm
    · exact iSup_le fun S => mul_le_mul'
        (le_iSup (fun m => dyadicValue (qf m out ctx) m) (S / 2))
        (le_iSup (fun m => dyadicValue (qg m out ctx) m) (S / 2))
    · rw [ENNReal.iSup_mul]
      refine iSup_le fun m => ?_
      rw [ENNReal.mul_iSup]
      refine iSup_le fun n => ?_
      refine le_trans ?_ (le_iSup
        (fun S =>
          dyadicValue (qf (S / 2) out ctx) (S / 2) *
            dyadicValue (qg (S / 2) out ctx) (S / 2))
        (2 * max m n))
      rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
      exact mul_le_mul' (hF out ctx (le_max_left m n))
        (hG out ctx (le_max_right m n))
  · have cmul : Computable (fun q : ℕ × ℕ => q.1 * q.2) :=
      Primrec.to_comp (Primrec.nat_mul.comp Primrec.fst Primrec.snd)
    have csub : Computable (fun q : ℕ × ℕ => q.1 - q.2) :=
      Primrec.to_comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd)
    have cdiv2 : Computable (fun n : ℕ => n / 2) :=
      Primrec.to_comp
        (Primrec.nat_div.comp Primrec.id (Primrec.const 2))
    have cpow : Computable (fun n : ℕ => 2 ^ n) :=
      Primrec.to_comp primrec_two_pow_aux
    have hdiv : Computable
        (fun p : ℕ × BitString × BitString => p.1 / 2) :=
      cdiv2.comp Computable.fst
    have hhalf : Computable
        (fun p : ℕ × BitString × BitString =>
          (p.1 / 2, p.2.1, p.2.2)) :=
      hdiv.pair Computable.snd
    have hqf' : Computable
        (fun p : ℕ × BitString × BitString =>
          qf (p.1 / 2) p.2.1 p.2.2) :=
      (hqf_comp.comp hhalf).of_eq fun _ => rfl
    have hqg' : Computable
        (fun p : ℕ × BitString × BitString =>
          qg (p.1 / 2) p.2.1 p.2.2) :=
      (hqg_comp.comp hhalf).of_eq fun _ => rfl
    have hsub : Computable
        (fun p : ℕ × BitString × BitString =>
          p.1 - 2 * (p.1 / 2)) :=
      csub.comp (Computable.fst.pair
        (cmul.comp ((Computable.const 2).pair hdiv)))
    have hδpow : Computable
        (fun p : ℕ × BitString × BitString =>
          2 ^ (p.1 - 2 * (p.1 / 2))) :=
      cpow.comp hsub
    exact cmul.comp ((cmul.comp (hqf'.pair hqg')).pair hδpow)

end Kolmogorov

namespace Kolmogorov.Gale

open Kolmogorov
open scoped ENNReal

private theorem computable_nthRoot_positive (d : ℕ) (hd : d ≠ 0) :
    Computable (fun x : ℕ => Nat.nthRoot d x) := by
  have hpow : Primrec (fun p : ℕ × ℕ => p.2 ^ d) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp
      Primrec.snd (Primrec.const d)
  have htest : PrimrecRel (fun x k : ℕ => k ^ d ≤ x) :=
    PrimrecRel.comp Primrec.nat_le hpow Primrec.fst
  have hsearch : Computable
      (fun x : ℕ => Nat.findGreatest (fun k => k ^ d ≤ x) x) :=
    (Primrec.nat_findGreatest Primrec.id htest).to_comp
  refine hsearch.of_eq (fun x => ?_)
  have hrootPow : (Nat.nthRoot d x) ^ d ≤ x :=
    Nat.pow_nthRoot_le (Or.inl hd)
  have hrootLe : Nat.nthRoot d x ≤ x :=
    (Nat.le_self_pow hd _).trans hrootPow
  apply le_antisymm
  · have hzero : (0 : ℕ) ^ d ≤ x := by simp [hd]
    have hbound :
        (Nat.findGreatest (fun k => k ^ d ≤ x) x) ^ d ≤ x :=
      Nat.findGreatest_spec (P := fun k : ℕ => k ^ d ≤ x)
        (Nat.zero_le x) hzero
    exact (Nat.le_nthRoot_iff hd).mpr hbound
  · exact Nat.le_findGreatest hrootLe hrootPow

/-- The stage numerator for a rational power of two is the integer
part of the corresponding scaled root. See Lutz (2003), Section 3. -/
private def rootDyadicNumerator (a d n k : ℕ) : ℕ :=
  Nat.nthRoot d (2 ^ (a * n + d * k))

private theorem rootDyadicNumerator_step
    (a d n k : ℕ) (hd : d ≠ 0) :
    2 * rootDyadicNumerator a d n k ≤
      rootDyadicNumerator a d n (k + 1) := by
  change
    2 * Nat.nthRoot d (2 ^ (a * n + d * k)) ≤
      Nat.nthRoot d (2 ^ (a * n + d * (k + 1)))
  apply (Nat.le_nthRoot_iff hd).mpr
  calc
    (2 * Nat.nthRoot d (2 ^ (a * n + d * k))) ^ d =
        2 ^ d * (Nat.nthRoot d (2 ^ (a * n + d * k))) ^ d := by
      rw [mul_pow]
    _ ≤ 2 ^ d * 2 ^ (a * n + d * k) :=
      Nat.mul_le_mul_left _
        (Nat.pow_nthRoot_le (Or.inl hd))
    _ = 2 ^ (a * n + d * (k + 1)) := by
      rw [← pow_add]
      congr 1
      ring

private theorem rootDyadicNumerator_computable
    (a d : ℕ) (hd : d ≠ 0) :
    Computable (fun p : ℕ × BitString × BitString =>
      rootDyadicNumerator a d p.2.1.length p.1) := by
  have hlength : Primrec
      (fun p : ℕ × BitString × BitString => p.2.1.length) :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)
  have hindex : Primrec
      (fun p : ℕ × BitString × BitString =>
        a * p.2.1.length + d * p.1) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const a) hlength)
      (Primrec.nat_mul.comp (Primrec.const d) Primrec.fst)
  have hpow : Computable
      (fun p : ℕ × BitString × BitString =>
        2 ^ (a * p.2.1.length + d * p.1)) :=
    primrec_two_pow_aux.to_comp.comp hindex.to_comp
  exact (computable_nthRoot_positive d hd).comp hpow

private theorem rootDyadicNumerator_iSup
    (a d n : ℕ) (hd : d ≠ 0) :
    (⨆ k : ℕ, dyadicValue (rootDyadicNumerator a d n k) k) =
      (2 : ℝ≥0∞) ^ (((a * n : ℕ) : ℝ) / (d : ℝ)) := by
  let x : ℝ≥0∞ :=
    (2 : ℝ≥0∞) ^ (((a * n : ℕ) : ℝ) / (d : ℝ))
  have hdReal : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hxpow : x ^ d = (2 : ℝ≥0∞) ^ (a * n) := by
    dsimp [x]
    rw [← ENNReal.rpow_mul_natCast]
    rw [div_mul_cancel₀ _ hdReal, ENNReal.rpow_natCast]
  have hscaled (k : ℕ) :
      (x * (2 : ℝ≥0∞) ^ k) ^ d =
        (((2 : ℕ) ^ (a * n + d * k) : ℕ) : ℝ≥0∞) := by
    calc
      (x * (2 : ℝ≥0∞) ^ k) ^ d =
          x ^ d * ((2 : ℝ≥0∞) ^ k) ^ d := by rw [mul_pow]
      _ = (2 : ℝ≥0∞) ^ (a * n) *
            (2 : ℝ≥0∞) ^ (k * d) := by simp only [hxpow, pow_mul]
      _ = (2 : ℝ≥0∞) ^ (a * n + d * k) := by
        rw [← pow_add]
        congr 1
        ring
      _ = (((2 : ℕ) ^ (a * n + d * k) : ℕ) : ℝ≥0∞) := by
        norm_cast
  have hbelow (k : ℕ) :
      dyadicValue (rootDyadicNumerator a d n k) k ≤ x := by
    have hp :
        (rootDyadicNumerator a d n k) ^ d ≤
          2 ^ (a * n + d * k) :=
      Nat.pow_nthRoot_le (Or.inl hd)
    have hb :
        (rootDyadicNumerator a d n k : ℝ≥0∞) ≤
          x * (2 : ℝ≥0∞) ^ k := by
      apply (ENNReal.pow_le_pow_left_iff hd).mp
      rw [hscaled]
      exact_mod_cast hp
    simpa only [dyadicValue] using ENNReal.div_le_of_le_mul hb
  have habove (k : ℕ) :
      x ≤ dyadicValue (rootDyadicNumerator a d n k) k +
          dyadicValue 1 k := by
    have hp :
        2 ^ (a * n + d * k) <
          (rootDyadicNumerator a d n k + 1) ^ d :=
      Nat.lt_pow_nthRoot_add_one hd _
    have hb :
        x * (2 : ℝ≥0∞) ^ k <
          ((rootDyadicNumerator a d n k + 1 : ℕ) : ℝ≥0∞) := by
      apply (ENNReal.pow_lt_pow_left_iff hd).mp
      rw [hscaled]
      exact_mod_cast hp
    have hdiv :
        x < dyadicValue (rootDyadicNumerator a d n k + 1) k := by
      change x <
        ((rootDyadicNumerator a d n k + 1 : ℕ) : ℝ≥0∞) /
          (2 : ℝ≥0∞) ^ k
      exact (ENNReal.lt_div_iff_mul_lt (by simp) (by simp)).mpr hb
    rw [dyadicValue_add] at hdiv
    exact hdiv.le
  have hlimit :
      (⨆ k : ℕ, dyadicValue (rootDyadicNumerator a d n k) k) = x := by
    apply le_antisymm
    · exact iSup_le hbelow
    · apply ENNReal.le_of_forall_pos_le_add
      intro ε hε _
      have hε' : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) :=
        ENNReal.coe_pos.mpr hε
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_two_pow_lt hε'.ne'
      calc
        x ≤ dyadicValue (rootDyadicNumerator a d n k) k +
            dyadicValue 1 k := habove k
        _ ≤ (⨆ j : ℕ, dyadicValue (rootDyadicNumerator a d n j) j) +
              dyadicValue 1 k := by
          gcongr
          exact le_iSup
            (fun j : ℕ => dyadicValue (rootDyadicNumerator a d n j) j) k
        _ ≤ (⨆ j : ℕ, dyadicValue (rootDyadicNumerator a d n j) j) +
              (ε : ℝ≥0∞) := by
          gcongr
          simpa only [dyadicValue_one_eq_inv_two_pow'] using hk.le
  simpa only [x] using hlimit

private theorem nonnegativeRat_cast_num_div_den
    (s : ℚ) (hs : 0 ≤ s) :
    (s : ℝ) =
      ((s.num.toNat : ℕ) : ℝ) / (s.den : ℝ) := by
  have hn : (0 : ℤ) ≤ s.num := Rat.num_nonneg.mpr hs
  have heq : ((s.num.toNat : ℕ) : ℤ) = s.num :=
    Int.toNat_of_nonneg hn
  calc
    (s : ℝ) = (s.num : ℝ) / (s.den : ℝ) := Rat.cast_def s
    _ = ((s.num.toNat : ℕ) : ℝ) / (s.den : ℝ) := by
      rw [← heq]
      push_cast
      rfl

/-- For every nonnegative rational exponent, the length factor
(2^s)^|w| has a computable increasing sequence of dyadic lower
approximations. See Lutz (2003), Section 3. -/
theorem isLSC_two_rpow_mul_length
    (s : ℚ) (hs : 0 ≤ s) :
    IsLSC (fun (w : BitString) (_ : BitString) =>
      ((2 : ℝ≥0∞) ^ (s : ℝ)) ^ w.length) := by
  let a : ℕ := s.num.toNat
  let d : ℕ := s.den
  have hd : d ≠ 0 := s.den_nz
  refine ⟨fun k w _ => rootDyadicNumerator a d w.length k,
    ?_, ?_, ?_⟩
  · intro k w ctx
    rw [← dyadicValue_two_mul_succ]
    exact dyadicValue_mono_num
      (rootDyadicNumerator_step a d w.length k hd) (k + 1)
  · intro w ctx
    rw [rootDyadicNumerator_iSup a d w.length hd]
    change (2 : ℝ≥0∞) ^ (((a * w.length : ℕ) : ℝ) / (d : ℝ)) =
      ((2 : ℝ≥0∞) ^ (s : ℝ)) ^ w.length
    rw [← ENNReal.rpow_mul_natCast (2 : ℝ≥0∞) (s : ℝ) w.length]
    congr 1
    rw [nonnegativeRat_cast_num_div_den s hs]
    dsimp [a, d]
    push_cast
    ring
  · exact rootDyadicNumerator_computable a d hd

/-- The canonical exact prefix-free gale has a lower-semicomputable
capital function for every nonnegative rational exponent.
See Lutz (2003), Section 3 and Corollary 6.3. -/
theorem prefixGale_constructive
    (U : Map) (hU : IsPrefixDecompressor U)
    (s : ℚ) (hs : 0 ≤ s) :
    Constructive (prefixGale U s) := by
  have hsReal : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hfactor :
      ENNReal.ofReal ((2 : ℝ) ^ (s : ℝ)) =
        (2 : ℝ≥0∞) ^ (s : ℝ) := by
    simpa using
      (ENNReal.ofReal_rpow_of_nonneg
        (x := (2 : ℝ)) (p := (s : ℝ))
        (by norm_num) hsReal).symm
  have hproduct :
      IsLSC (fun w (_ : BitString) =>
        (((2 : ℝ≥0∞) ^ (s : ℝ)) ^ w.length) * leafLift U w) :=
    IsLSC.mul
      (isLSC_two_rpow_mul_length s hs)
      (leafLift_isLSC U hU)
  simpa only [Constructive, prefixGale, scale, hfactor] using hproduct

/-- The canonical prefix-free gale satisfies both exact splitting
and constructive lower semicomputability. See Lutz (2003),
Section 3 and Corollary 6.3. -/
theorem prefixGale_exact_constructive
    (U : Map) (hU : IsPrefixDecompressor U)
    (s : ℚ) (hs : 0 ≤ s) :
    IsGale (s : ℝ) (prefixGale U s) ∧
      Constructive (prefixGale U s) :=
  ⟨prefixGale_isGale U hU s hs,
    prefixGale_constructive U hU s hs⟩

end Kolmogorov.Gale

namespace Kolmogorov.Gale

open Kolmogorov
open scoped ENNReal BigOperators

/-- The gale scale is the real power of two at the product of
the exponent and word length. See Lutz (2003), Section 3. -/
theorem scale_eq_two_rpow (s : ℝ) (n : ℕ) :
    scale s n = (2 : Capital) ^ (s * (n : ℝ)) := by
  unfold scale
  rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp only [ENNReal.ofReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]

/-- Capital summed over all words of a common length is bounded by
the root capital multiplied by the gale scale.
See Lutz (2003), Lemma 3.3, and AHLM (2007), Lemma 4.1. -/
theorem IsSupergale.sum_level_le
    {s : ℝ} {d : BitString → Capital}
    (hd : IsSupergale s d) (n : ℕ) :
    ∑ w ∈ levelFinset n, d w ≤ scale s n * d [] := by
  have hlevels :
      ∀ k : ℕ, ((levelList k).map d).sum ≤ scale s k * d [] := by
    intro k
    induction k with
    | zero =>
        simp [levelList, scale]
    | succ k ih =>
        have hsplit :
            ((levelList (k + 1)).map d).sum =
              ((levelList k).map (fun w =>
                d (w ++ [false]) + d (w ++ [true]))).sum := by
          simp [levelList, List.sum_map_add, Function.comp_def]
        have hchild :
            ((levelList k).map (fun w =>
              d (w ++ [false]) + d (w ++ [true]))).sum ≤
              ((levelList k).map (fun w => scale s 1 * d w)).sum := by
          exact List.sum_le_sum (fun w _ => hd.2.2 w)
        have hfactor :
            ((levelList k).map (fun w => scale s 1 * d w)).sum =
              scale s 1 * ((levelList k).map d).sum := by
          exact List.sum_map_mul_left (levelList k) d (scale s 1)
        calc
          ((levelList (k + 1)).map d).sum =
              ((levelList k).map (fun w =>
                d (w ++ [false]) + d (w ++ [true]))).sum := hsplit
          _ ≤ ((levelList k).map
                (fun w => scale s 1 * d w)).sum := hchild
          _ = scale s 1 * ((levelList k).map d).sum := hfactor
          _ ≤ scale s 1 * (scale s k * d []) :=
            mul_le_mul' le_rfl ih
          _ = scale s (k + 1) * d [] := by
            rw [scale_succ s k]
            ac_rfl
  rw [sum_levelFinset_eq_sum_levelList]
  exact hlevels n

/-- Discounting the capital by the gale exponent gives a
nonnegative mass on finite Boolean words.
See Lutz (2003), Lemma 3.3, and AHLM (2007), Lemma 4.1. -/
noncomputable def treeMass
    (s : ℝ) (d : BitString → Capital) (w : BitString) : Capital :=
  (scale s 1)⁻¹ ^ w.length * d w

/-- The discounted mass of an s-supergale satisfies the
continuous tree semimeasure child inequality without assuming
unit mass at the root.
See Lutz (2003), Lemma 3.3. -/
theorem IsSupergale.treeMass_children_le
    {s : ℝ} {d : BitString → Capital}
    (hd : IsSupergale s d) (w : BitString) :
    treeMass s d (w ++ [false]) +
      treeMass s d (w ++ [true]) ≤ treeMass s d w := by
  let q : Capital := scale s 1
  have hqpos : 0 < q := by
    have hreal : 0 < (2 : ℝ) ^ s :=
      Real.rpow_pos_of_pos (by norm_num) s
    simpa [q, scale] using (ENNReal.ofReal_pos.mpr hreal)
  have hqzero : q ≠ 0 := ne_of_gt hqpos
  have hqtop : q ≠ ⊤ := by
    simp [q, scale]
  change
    q⁻¹ ^ (w ++ [false]).length * d (w ++ [false]) +
      q⁻¹ ^ (w ++ [true]).length * d (w ++ [true]) ≤
    q⁻¹ ^ w.length * d w
  simp only [List.length_append, List.length_singleton]
  calc
    q⁻¹ ^ (w.length + 1) * d (w ++ [false]) +
        q⁻¹ ^ (w.length + 1) * d (w ++ [true]) =
        q⁻¹ ^ (w.length + 1) *
          (d (w ++ [false]) + d (w ++ [true])) := by
          rw [mul_add]
    _ ≤ q⁻¹ ^ (w.length + 1) * (q * d w) :=
      mul_le_mul' le_rfl (hd.2.2 w)
    _ = q⁻¹ ^ w.length * d w := by
      rw [pow_succ]
      calc
        (q⁻¹ ^ w.length * q⁻¹) * (q * d w) =
            q⁻¹ ^ w.length * ((q⁻¹ * q) * d w) := by ac_rfl
        _ = q⁻¹ ^ w.length * d w := by
          rw [ENNReal.inv_mul_cancel hqzero hqtop, one_mul]

private theorem sum_antichain_le_of_children
    {a : BitString → Capital}
    (hchild : ∀ w,
      a (w ++ [false]) + a (w ++ [true]) ≤ a w) :
    ∀ (n : ℕ) (x : BitString) (S : Finset BitString),
      (∀ y ∈ S, x <+: y) →
      (∀ y ∈ S, y.length ≤ x.length + n) →
      (∀ y ∈ S, ∀ z ∈ S, y <+: z → y = z) →
      ∑ y ∈ S, a y ≤ a x := by
  intro n
  induction n with
  | zero =>
      intro x S hpref hlen _
      have hsub : S ⊆ {x} := by
        intro y hy
        have hpre := hpref y hy
        have hl := hlen y hy
        have heq : y = x :=
          (hpre.eq_of_length (by
            have := hpre.length_le
            omega)).symm
        simp [heq]
      calc
        ∑ y ∈ S, a y ≤ ∑ y ∈ ({x} : Finset BitString), a y :=
          Finset.sum_le_sum_of_subset hsub
        _ = a x := Finset.sum_singleton _ _
  | succ n ih =>
      intro x S hpref hlen hanti
      by_cases hxS : x ∈ S
      · have hS : S = {x} := by
          ext y
          simp only [Finset.mem_singleton]
          exact ⟨fun hy =>
            (hanti x hxS y hy (hpref y hy)).symm,
            fun hy => hy ▸ hxS⟩
        simp [hS]
      · have hchildPrefix :
            ∀ y ∈ S, ∀ b : Bool,
              ¬ (x ++ [!b]) <+: y → (x ++ [b]) <+: y := by
          intro y hy b hb
          obtain ⟨c, hc⟩ :=
            exists_child_prefix_of_prefix_of_ne (hpref y hy)
              (fun h => hxS (h ▸ hy))
          cases b <;> cases c <;> simp_all
        have hbound :
            ∀ b : Bool,
              ∑ y ∈ S.filter (fun y => (x ++ [b]) <+: y), a y ≤
                a (x ++ [b]) := by
          intro b
          refine ih (x ++ [b]) _ ?_ ?_ ?_
          · intro y hy
            exact (Finset.mem_filter.mp hy).2
          · intro y hy
            have h := hlen y (Finset.mem_filter.mp hy).1
            simp only [List.length_append, List.length_singleton]
            omega
          · intro y hy z hz hyz
            exact hanti y (Finset.mem_filter.mp hy).1
              z (Finset.mem_filter.mp hz).1 hyz
        have hsplit :
            ∑ y ∈ S, a y =
              ∑ y ∈ S.filter (fun y => (x ++ [false]) <+: y), a y +
              ∑ y ∈ S.filter (fun y => ¬ (x ++ [false]) <+: y), a y :=
          (Finset.sum_filter_add_sum_filter_not S _ a).symm
        have hnot :
            S.filter (fun y => ¬ (x ++ [false]) <+: y) ⊆
              S.filter (fun y => (x ++ [true]) <+: y) := by
          intro y hy
          obtain ⟨hyS, hy'⟩ := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr
            ⟨hyS, hchildPrefix y hyS true (by simpa using hy')⟩
        calc
          ∑ y ∈ S, a y =
              ∑ y ∈ S.filter (fun y => (x ++ [false]) <+: y), a y +
              ∑ y ∈ S.filter (fun y => ¬ (x ++ [false]) <+: y), a y :=
                hsplit
          _ ≤ ∑ y ∈ S.filter (fun y => (x ++ [false]) <+: y), a y +
              ∑ y ∈ S.filter (fun y => (x ++ [true]) <+: y), a y :=
                add_le_add le_rfl (Finset.sum_le_sum_of_subset hnot)
          _ ≤ a (x ++ [false]) + a (x ++ [true]) :=
            add_le_add (hbound false) (hbound true)
          _ ≤ a x := hchild x

/-- Generalized Kraft inequality for a finite prefix-free
family of wagers of an s-supergale.
See Lutz (2003), Lemma 3.3,
and AHLM (2007), Lemma 4.1. -/
theorem IsSupergale.antichain_kraft
    {s : ℝ} {d : BitString → Capital}
    (hd : IsSupergale s d) (S : Finset BitString)
    (hanti : ∀ y ∈ S, ∀ z ∈ S, y <+: z → y = z) :
    ∑ w ∈ S, treeMass s d w ≤ d [] := by
  have hbound :=
    sum_antichain_le_of_children
      (hd.treeMass_children_le)
      (S.sup List.length) [] S
      (fun w _ => List.nil_prefix)
      (fun w hw => by
        simpa using Finset.le_sup (f := List.length) hw)
      hanti
  simpa [treeMass] using hbound

/-- Discounted string capital at a possibly larger exponent.
See Lutz (2003), Lemma 3.3, and AHLM (2007),
Lemma 4.1. -/
noncomputable def discountedMass
    (t : ℝ) (d : BitString → Capital)
    (w : BitString) : Capital :=
  (2 : Capital) ^ (-t * (w.length : ℝ)) * d w

/-- With strict exponent slack, the total discounted
mass is bounded by a geometric series.
See Lutz (2003), Lemma 3.3,
and AHLM (2007), Lemma 4.1. -/
theorem IsSupergale.tsum_discountedMass_le
    {r t : ℝ} {d : BitString → Capital}
    (hd : IsSupergale r d) (_hrt : r < t) :
    (∑' w : BitString, discountedMass t d w) ≤
      (1 - (2 : Capital) ^ (r - t))⁻¹ * d [] := by
  let q : Capital := (2 : Capital) ^ (r - t)
  have hratio (n : ℕ) :
      (2 : Capital) ^ (-t * (n : ℝ)) * scale r n = q ^ n := by
    rw [scale_eq_two_rpow]
    change (2 : Capital) ^ (-t * (n : ℝ)) *
      (2 : Capital) ^ (r * (n : ℝ)) =
      ((2 : Capital) ^ (r - t)) ^ n
    calc
      (2 : Capital) ^ (-t * (n : ℝ)) *
          (2 : Capital) ^ (r * (n : ℝ)) =
          (2 : Capital) ^ (-t * (n : ℝ) + r * (n : ℝ)) := by
            rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
      _ = ((2 : Capital) ^ (r - t)) ^ n := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 1
        ring
  have hlevel (n : ℕ) :
      ∑ w ∈ levelFinset n, discountedMass t d w ≤
        q ^ n * d [] := by
    calc
      ∑ w ∈ levelFinset n, discountedMass t d w =
          ∑ w ∈ levelFinset n,
            (2 : Capital) ^ (-t * (n : ℝ)) * d w := by
              apply Finset.sum_congr rfl
              intro w hw
              simp only [discountedMass]
              rw [mem_levelFinset.mp hw]
      _ = (2 : Capital) ^ (-t * (n : ℝ)) *
          (∑ w ∈ levelFinset n, d w) := by
            rw [Finset.mul_sum]
      _ ≤ (2 : Capital) ^ (-t * (n : ℝ)) *
          (scale r n * d []) :=
            mul_le_mul' le_rfl (hd.sum_level_le n)
      _ = q ^ n * d [] := by
            rw [← mul_assoc, hratio]
  have hsum :
      (∑' w : BitString, discountedMass t d w) ≤
        (∑' n : ℕ, q ^ n) * d [] := by
    calc
      (∑' w : BitString, discountedMass t d w) =
          ∑' n : ℕ, ∑ w ∈ levelFinset n, discountedMass t d w :=
            tsum_eq_tsum_sum_levelFinset _
      _ ≤ ∑' n : ℕ, q ^ n * d [] :=
            ENNReal.tsum_le_tsum hlevel
      _ = (∑' n : ℕ, q ^ n) * d [] :=
            ENNReal.tsum_mul_right
  simpa only [q, ENNReal.tsum_geometric] using hsum

/-- Discounted string capital has finite total mass
when the discount exponent is strictly larger than the
supergale exponent.
See Lutz (2003), Lemma 3.3,
and AHLM (2007), Lemma 4.1. -/
theorem IsSupergale.tsum_discountedMass_lt_top
    {r t : ℝ} {d : BitString → Capital}
    (hd : IsSupergale r d) (hrt : r < t) :
    (∑' w : BitString, discountedMass t d w) < ⊤ := by
  let q : Capital := (2 : Capital) ^ (r - t)
  have hq : q < 1 :=
    ENNReal.rpow_lt_one_of_one_lt_of_neg
      (by norm_num) (sub_neg.mpr hrt)
  have hgeom : (∑' n : ℕ, q ^ n) < ⊤ :=
    tsum_geometric_lt_top.mpr hq
  have hbound := hd.tsum_discountedMass_le hrt
  have hvalue : (1 - q)⁻¹ = ∑' n : ℕ, q ^ n := by
    rw [ENNReal.tsum_geometric]
  rw [← hvalue] at hgeom
  exact lt_of_le_of_lt hbound
    (ENNReal.mul_lt_top hgeom hd.2.1)

end Kolmogorov.Gale

namespace Kolmogorov.Gale

open Kolmogorov
open scoped ENNReal BigOperators

private theorem isLSC_comp_word
    {f : BitString → BitString → Capital} (hf : IsLSC f)
    {σ : BitString → BitString} (hσ : Computable σ) :
    IsLSC (fun w ctx => f (σ w) ctx) := by
  obtain ⟨approx, hmono, hsup, hcomp⟩ := hf
  refine ⟨fun k w ctx => approx k (σ w) ctx, ?_, ?_, ?_⟩
  · exact fun k w ctx => hmono k (σ w) ctx
  · exact fun w ctx => hsup (σ w) ctx
  · exact hcomp.comp (Computable.fst.pair
      ((hσ.comp (Computable.fst.comp Computable.snd)).pair
        (Computable.snd.comp Computable.snd)))

private theorem isLSC_div_word_two_pow
    {f : BitString → BitString → Capital} (hf : IsLSC f)
    (k : BitString → ℕ) (hk : Computable k) :
    IsLSC (fun w ctx => f w ctx / (2 : Capital) ^ (k w)) := by
  obtain ⟨approx, hmono, hsup, hcomp⟩ := hf
  refine ⟨fun S w ctx =>
    if S < k w then 0 else approx (S - k w) w ctx, ?_, ?_, ?_⟩
  · intro S w ctx
    change
      dyadicValue
        (if S < k w then 0 else approx (S - k w) w ctx) S ≤
      dyadicValue
        (if S + 1 < k w then 0 else
          approx (S + 1 - k w) w ctx) (S + 1)
    split_ifs with h1 h2
    · simp [dyadicValue]
    · simp [dyadicValue]
    · exact False.elim (by omega)
    · convert
        mul_le_mul_right (hmono (S - k w) w ctx)
          ((2 : Capital)⁻¹ ^ (k w)) using 1
      · have hS : S = S - k w + k w := by omega
        have hpow : (2 : Capital) ^ S =
            (2 : Capital) ^ (S - k w + k w) :=
          congrArg (fun z : ℕ => (2 : Capital) ^ z) hS
        have hinv : ((2 : Capital) ^ (k w))⁻¹ =
            (2 : Capital)⁻¹ ^ (k w) := by
          rw [← ENNReal.inv_pow]
        unfold dyadicValue
        rw [hpow, pow_add, div_eq_mul_inv, ENNReal.mul_inv]
        · rw [← mul_assoc,
            mul_comm _ ((2 : Capital) ^ (k w))⁻¹,
            hinv, ← div_eq_mul_inv]
        · exact Or.inl (by norm_num)
        · exact Or.inl (ENNReal.pow_ne_top (by norm_num))
      · have hS : S + 1 - k w = S - k w + 1 := by omega
        have hS' : S + 1 = S + 1 - k w + k w := by omega
        have hpow : (2 : Capital) ^ (S + 1) =
            (2 : Capital) ^ (S + 1 - k w + k w) :=
          congrArg (fun z : ℕ => (2 : Capital) ^ z) hS'
        have hinv : ((2 : Capital) ^ (k w))⁻¹ =
            (2 : Capital)⁻¹ ^ (k w) := by
          rw [← ENNReal.inv_pow]
        unfold dyadicValue
        rw [hpow, pow_add, div_eq_mul_inv, ENNReal.mul_inv]
        · rw [hS, ← mul_assoc,
            mul_comm _ ((2 : Capital) ^ (k w))⁻¹,
            hinv, ← div_eq_mul_inv]
        · exact Or.inl (by norm_num)
        · exact Or.inl (ENNReal.pow_ne_top (by norm_num))
  · intro w ctx
    change
      (⨆ S, dyadicValue
        (if S < k w then 0 else approx (S - k w) w ctx) S) =
      f w ctx / (2 : Capital) ^ (k w)
    rw [iSup_dyadicValue_shift approx (k w) w ctx, hsup w ctx]
  · have hkw : Computable
        (fun p : ℕ × BitString × BitString => k p.2.1) :=
      hk.comp (Computable.fst.comp Computable.snd)
    have hsub : Computable
        (fun p : ℕ × BitString × BitString => p.1 - k p.2.1) :=
      Primrec.nat_sub.to_comp.comp Computable.fst hkw
    have hargs : Computable
        (fun p : ℕ × BitString × BitString =>
          (p.1 - k p.2.1, p.2.1, p.2.2)) :=
      hsub.pair Computable.snd
    have hbranch : Computable
        (fun p : ℕ × BitString × BitString =>
          approx (p.1 - k p.2.1) p.2.1 p.2.2) :=
      hcomp.comp hargs
    have hltb : Computable₂ (fun a b : ℕ => decide (a < b)) :=
      Primrec₂.to_comp (PrimrecPred.decide Primrec.nat_lt)
    have htest : Computable
        (fun p : ℕ × BitString × BitString =>
          decide (p.1 < k p.2.1)) :=
      hltb.comp Computable.fst hkw
    refine (Computable.cond htest (Computable.const 0) hbranch).of_eq
      (fun p => ?_)
    by_cases h : p.1 < k p.2.1 <;> simp [h]

private def fractionWord (a d : ℕ) (w : BitString) : BitString :=
  List.replicate (d - (a * w.length % d)) false

private def exponentShift (a d : ℕ) (w : BitString) : ℕ :=
  (a * w.length) / d + 1

private theorem fractionWord_computable (a d : ℕ) :
    Computable (fractionWord a d) := by
  have hproduct : Primrec (fun w : BitString => a * w.length) :=
    Primrec.nat_mul.comp (Primrec.const a) Primrec.list_length
  have hmod : Primrec (fun w : BitString =>
      a * w.length % d) :=
    Primrec.nat_mod.comp hproduct (Primrec.const d)
  have hlen : Primrec (fun w : BitString =>
      d - (a * w.length % d)) :=
    Primrec.nat_sub.comp (Primrec.const d) hmod
  exact (Primrec.list_replicate.comp hlen
    (Primrec.const false)).to_comp

private theorem exponentShift_computable (a d : ℕ) :
    Computable (exponentShift a d) := by
  have hproduct : Primrec (fun w : BitString => a * w.length) :=
    Primrec.nat_mul.comp (Primrec.const a) Primrec.list_length
  exact (Primrec.nat_add.comp
    (Primrec.nat_div.comp hproduct (Primrec.const d))
    (Primrec.const 1)).to_comp

private theorem nonnegativeRat_fraction
    (t : ℚ) (ht : 0 ≤ t) :
    (t : ℝ) =
      ((t.num.toNat : ℕ) : ℝ) / (t.den : ℝ) := by
  have hn : (0 : ℤ) ≤ t.num := Rat.num_nonneg.mpr ht
  have hnum : ((t.num.toNat : ℕ) : ℤ) = t.num :=
    Int.toNat_of_nonneg hn
  calc
    (t : ℝ) = (t.num : ℝ) / (t.den : ℝ) := Rat.cast_def t
    _ = ((t.num.toNat : ℕ) : ℝ) / (t.den : ℝ) := by
      rw [← hnum]
      push_cast
      rfl

private theorem rationalLengthDiscount_eq
    (t : ℚ) (ht : 0 ≤ t) (w : BitString) :
    ((2 : Capital) ^
        (((((1 : ℚ) / (t.den : ℚ)) : ℚ) : ℝ))) ^
        (fractionWord t.num.toNat t.den w).length /
      (2 : Capital) ^
        (exponentShift t.num.toNat t.den w) =
      (2 : Capital) ^ (-(t : ℝ) * (w.length : ℝ)) := by
  let a : ℕ := t.num.toNat
  let d : ℕ := t.den
  let n : ℕ := w.length
  let z : ℕ := a * n
  let q : ℕ := z / d
  let rem : ℕ := z % d
  have hdpos : 0 < d := t.den_pos
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hrem : rem ≤ d := (Nat.mod_lt z hdpos).le
  have hdecomp : rem + d * q = a * n := by
    simpa [rem, q, z] using (Nat.mod_add_div z d)
  have hdecompReal :
      (rem : ℝ) + (d : ℝ) * (q : ℝ) =
        (a : ℝ) * (n : ℝ) := by
    exact_mod_cast hdecomp
  have hbase :
      (((((1 : ℚ) / (d : ℚ)) : ℚ) : ℝ)) =
        1 / (d : ℝ) := by
    push_cast
    ring
  have htReal : (t : ℝ) = (a : ℝ) / (d : ℝ) := by
    simpa [a, d] using nonnegativeRat_fraction t ht
  have hlen : (fractionWord t.num.toNat t.den w).length = d - rem := by
    simp only [fractionWord, List.length_replicate]; rfl
  have hshift : exponentShift t.num.toNat t.den w = q + 1 := rfl
  rw [hlen, hshift]
  change
    ((2 : Capital) ^ (((((1 : ℚ) / (d : ℚ)) : ℚ) : ℝ))) ^
        (d - rem) / (2 : Capital) ^ (q + 1) =
      (2 : Capital) ^ (-(t : ℝ) * (n : ℝ))
  calc
    ((2 : Capital) ^ (((((1 : ℚ) / (d : ℚ)) : ℚ) : ℝ))) ^
        (d - rem) / (2 : Capital) ^ (q + 1) =
      (2 : Capital) ^
          (((((1 : ℚ) / (d : ℚ)) : ℚ) : ℝ) *
            ((d - rem : ℕ) : ℝ)) /
        (2 : Capital) ^ (((q + 1 : ℕ) : ℝ)) := by
          rw [ENNReal.rpow_mul_natCast, ENNReal.rpow_natCast]
    _ = (2 : Capital) ^
        ((((((1 : ℚ) / (d : ℚ)) : ℚ) : ℝ) *
            ((d - rem : ℕ) : ℝ)) -
          ((q + 1 : ℕ) : ℝ)) := by
          rw [ENNReal.rpow_sub _ _ (by norm_num) (by norm_num)]
    _ = (2 : Capital) ^ (-(t : ℝ) * (n : ℝ)) := by
          congr 1
          rw [hbase, htReal, Nat.cast_sub hrem]
          push_cast
          field_simp [hdne]
          nlinarith [hdecompReal]

/-- A nonnegative rational length discount is a uniformly
lower-semicomputable function on finite words.
See Lutz (2003), Section 3, and Hitchcock (2003), Theorem 4.1. -/
theorem isLSC_rationalLengthDiscount
    (t : ℚ) (ht : 0 ≤ t) :
    IsLSC (fun (w : BitString) (_ : BitString) =>
      (2 : Capital) ^ (-(t : ℝ) * (w.length : ℝ))) := by
  let a : ℕ := t.num.toNat
  let d : ℕ := t.den
  have hbase : IsLSC
      (fun (w : BitString) (_ : BitString) =>
        ((2 : Capital) ^
          (((((1 : ℚ) / (d : ℚ)) : ℚ) : ℝ))) ^ w.length) := by
    exact isLSC_two_rpow_mul_length
      ((1 : ℚ) / (d : ℚ)) (by positivity)
  have hword : IsLSC
      (fun (w : BitString) (_ : BitString) =>
        ((2 : Capital) ^
          (((((1 : ℚ) / (d : ℚ)) : ℚ) : ℝ))) ^
            (fractionWord a d w).length) :=
    isLSC_comp_word hbase (fractionWord_computable a d)
  have hshifted : IsLSC
      (fun (w : BitString) (_ : BitString) =>
        ((2 : Capital) ^
          (((((1 : ℚ) / (d : ℚ)) : ℚ) : ℝ))) ^
            (fractionWord a d w).length /
          (2 : Capital) ^ (exponentShift a d w)) :=
    isLSC_div_word_two_pow hword
      (exponentShift a d) (exponentShift_computable a d)
  obtain ⟨approx, hmono, hsup, hcomp⟩ := hshifted
  refine ⟨approx, hmono, ?_, hcomp⟩
  intro w ctx
  exact (hsup w ctx).trans (by
    simpa [a, d] using rationalLengthDiscount_eq t ht w)

/-- Discounting a constructive tree capital by a rational
length exponent preserves lower semicomputability.
See Hitchcock (2003), Theorem 4.1, and Lutz (2003), Section 3. -/
theorem IsSupergale.discountedMass_isLSC
    {d : BitString → Capital} (hc : Constructive d)
    (t : ℚ) (ht : 0 ≤ t) :
    IsLSC (fun w (_ : BitString) =>
      discountedMass (t : ℝ) d w) := by
  change IsLSC (fun w (_ : BitString) => d w) at hc
  change IsLSC (fun w (_ : BitString) =>
    (2 : Capital) ^ (-(t : ℝ) * (w.length : ℝ)) * d w)
  exact IsLSC.mul (isLSC_rationalLengthDiscount t ht) hc

/-- Under strict exponent slack, a rationally discounted
constructive supergale becomes a lower-semicomputable
discrete subprobability after an integral power-of-two
normalization. See Hitchcock (2003), Theorem 4.1,
and Lutz (2003), Section 3. -/
theorem IsSupergale.discountedMass_discreteSemimeasure
    {r : ℝ} {d : BitString → Capital}
    (hd : IsSupergale r d) (hc : Constructive d)
    (t : ℚ) (ht : 0 ≤ t) (hrt : r < (t : ℝ)) :
    ∃ b : ℕ,
      IsLowerSemicomputableSemimeasure
        (fun w : BitString =>
          discountedMass (t : ℝ) d w / (2 : Capital) ^ b) := by
  have hfinite :
      (∑' w : BitString, discountedMass (t : ℝ) d w) < ⊤ :=
    hd.tsum_discountedMass_lt_top hrt
  obtain ⟨b, hb⟩ := ENNReal.exists_nat_gt hfinite.ne
  have hbound :
      (∑' w : BitString, discountedMass (t : ℝ) d w) ≤
        (2 : Capital) ^ b := by
    calc
      (∑' w : BitString, discountedMass (t : ℝ) d w) ≤
          (b : Capital) := hb.le
      _ ≤ (((2 ^ b : ℕ) : Capital)) := by
        exact_mod_cast (Nat.lt_two_pow_self : b < 2 ^ b).le
      _ = (2 : Capital) ^ b := by norm_cast
  have hmass : IsSemimeasure (fun w : BitString =>
      discountedMass (t : ℝ) d w / (2 : Capital) ^ b) := by
    change (∑' w : BitString,
      discountedMass (t : ℝ) d w / (2 : Capital) ^ b) ≤ 1
    calc
      (∑' w : BitString,
        discountedMass (t : ℝ) d w / (2 : Capital) ^ b) =
        (∑' w : BitString, discountedMass (t : ℝ) d w) /
          (2 : Capital) ^ b := by
            simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
      _ ≤ (2 : Capital) ^ b / (2 : Capital) ^ b :=
        ENNReal.div_le_div_right hbound _
      _ = 1 := ENNReal.div_self (by norm_num) (by finiteness)
  have hlsc : IsLSC (fun w (_ : BitString) =>
      discountedMass (t : ℝ) d w / (2 : Capital) ^ b) :=
    (IsSupergale.discountedMass_isLSC hc t ht).div_two_pow b
  exact ⟨b, hmass, hlsc⟩

/-- Every strictly discounted constructive supergale is
uniformly coded by the prefix complexity weight of an
optimal prefix decompressor, up to a constant independent
of the finite word. See the coding direction in
Lutz (2003), Corollary 6.3, and Hitchcock (2003),
Theorem 4.1. -/
theorem IsSupergale.discountedMass_coding
    {r : ℝ} {d : BitString → Capital}
    (hd : IsSupergale r d) (hc : Constructive d)
    (t : ℚ) (ht : 0 ≤ t) (hrt : r < (t : ℝ))
    (U : Map) (hU : IsOptimalPrefixConditional U) :
    ∃ c : ℕ, ∀ w : BitString,
      (2 : Capital)⁻¹ ^ c * discountedMass (t : ℝ) d w ≤
        prefixComplexityWeight U w := by
  obtain ⟨b, hb⟩ :=
    hd.discountedMass_discreteSemimeasure hc t ht hrt
  obtain ⟨c, hcode⟩ :=
    lowerSemicomputableSemimeasure_le_prefixComplexityWeight
      hb hU
  refine ⟨c + b, fun w => ?_⟩
  calc
    (2 : Capital)⁻¹ ^ (c + b) *
        discountedMass (t : ℝ) d w =
      (2 : Capital)⁻¹ ^ c *
        (discountedMass (t : ℝ) d w / (2 : Capital) ^ b) := by
          simp only [pow_add, ← ENNReal.inv_pow, div_eq_mul_inv]
          exact (mul_assoc _ _ _).trans (congrArg _ (mul_comm _ _))
    _ ≤ prefixComplexityWeight U w := hcode w

private theorem eventually_one_le_discountGain
    (c : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1 : Capital) ≤ (2 : Capital)⁻¹ ^ c *
        (2 : Capital) ^ (δ * (n : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((c : ℝ) / δ)
  refine ⟨N, fun n hn => ?_⟩
  have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlarge : (c : ℝ) ≤ δ * (n : ℝ) := by
    have hdiv : (c : ℝ) / δ ≤ (n : ℝ) := (hN.trans_le hcast).le
    have hmul := (div_le_iff₀ hδ).mp hdiv
    nlinarith
  have hpow :
      (2 : Capital) ^ c ≤
        (2 : Capital) ^ (δ * (n : ℝ)) := by
    simpa only [ENNReal.rpow_natCast] using
      ENNReal.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : Capital) ≤ 2) hlarge
  calc
    (1 : Capital) =
        (2 : Capital)⁻¹ ^ c * (2 : Capital) ^ c := by
          rw [← mul_pow,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
            one_pow]
    _ ≤ (2 : Capital)⁻¹ ^ c *
          (2 : Capital) ^ (δ * (n : ℝ)) :=
      mul_le_mul' le_rfl hpow

/-- A constructive supergale is eventually dominated along
every branch by a constructive exact gale at any strictly
larger rational exponent. Consequently both ordinary and
strong success are preserved.
See Hitchcock (2003), Theorems 4.1–4.2,
and AHLM (2007), Observation 4.2. -/
theorem IsSupergale.exactGale_strictSlack
    {r : ℝ} {d : BitString → Capital}
    (hd : IsSupergale r d) (hc : Constructive d)
    (s : ℚ) (hrs : r < (s : ℝ))
    (U : Map) (hU : IsOptimalPrefixConditional U) :
    ∃ g : BitString → Capital,
      IsGale (s : ℝ) g ∧ Constructive g ∧
      (∀ S : CantorSeq, Succeeds d S → Succeeds g S) ∧
      (∀ S : CantorSeq,
        StronglySucceeds d S → StronglySucceeds g S) := by
  obtain ⟨t, hrt, hts⟩ := exists_rat_btwn hrs
  have ht : (0 : ℚ) ≤ t := by
    exact_mod_cast (hd.1.trans hrt.le)
  have hs : (0 : ℚ) ≤ s := by
    exact_mod_cast (hd.1.trans hrs.le)
  obtain ⟨c, hcode⟩ :=
    hd.discountedMass_coding hc t ht hrt U hU
  have hδ : (0 : ℝ) < (s : ℝ) - (t : ℝ) :=
    sub_pos.mpr hts
  have hscale (n : ℕ) :
      (2 : Capital) ^
        (((s : ℝ) - (t : ℝ)) * (n : ℝ)) =
        (2 : Capital) ^ ((s : ℝ) * (n : ℝ)) *
          (2 : Capital) ^ (-(t : ℝ) * (n : ℝ)) := by
    rw [← ENNReal.rpow_add _ _
      (by norm_num : (2 : Capital) ≠ 0)
      (by norm_num : (2 : Capital) ≠ ⊤)]
    congr 1
    ring
  have hpointwise (w : BitString) :
      (2 : Capital)⁻¹ ^ c *
        (2 : Capital) ^
          (((s : ℝ) - (t : ℝ)) * (w.length : ℝ)) * d w ≤
        prefixGale U s w := by
    calc
      (2 : Capital)⁻¹ ^ c *
          (2 : Capital) ^
            (((s : ℝ) - (t : ℝ)) * (w.length : ℝ)) * d w =
          scale (s : ℝ) w.length *
            ((2 : Capital)⁻¹ ^ c * discountedMass (t : ℝ) d w) := by
              rw [scale_eq_two_rpow, discountedMass, hscale w.length]
              ac_rfl
      _ ≤ scale (s : ℝ) w.length * prefixComplexityWeight U w :=
        mul_le_mul' le_rfl (hcode w)
      _ ≤ prefixGale U s w :=
        prefixGale_complexity_lower U s w
  obtain ⟨N, hgain⟩ :=
    eventually_one_le_discountGain c hδ
  have hdom (w : BitString) (hw : N ≤ w.length) :
      d w ≤ prefixGale U s w := by
    calc
      d w = 1 * d w := (one_mul _).symm
      _ ≤ ((2 : Capital)⁻¹ ^ c *
          (2 : Capital) ^
            (((s : ℝ) - (t : ℝ)) * (w.length : ℝ))) * d w :=
        mul_le_mul' (hgain w.length hw) le_rfl
      _ ≤ prefixGale U s w := hpointwise w
  have hexact := prefixGale_exact_constructive
    U hU.isPrefixDecompressor s hs
  refine ⟨prefixGale U s, hexact.1, hexact.2, ?_, ?_⟩
  · intro S hsuccess B M
    obtain ⟨n, hn, hB⟩ := hsuccess B (max M N)
    refine ⟨n, (le_max_left M N).trans hn, ?_⟩
    exact hB.trans (hdom (cantorPrefix S n) (by
      simpa only [cantorPrefix_length] using
        (le_max_right M N).trans hn))
  · intro S hstrong B
    obtain ⟨M, hM⟩ := hstrong B
    refine ⟨max M N, ?_⟩
    intro n hn
    exact (hM n ((le_max_left M N).trans hn)).trans
      (hdom (cantorPrefix S n) (by
        simpa only [cantorPrefix_length] using
          (le_max_right M N).trans hn))

end Kolmogorov.Gale
