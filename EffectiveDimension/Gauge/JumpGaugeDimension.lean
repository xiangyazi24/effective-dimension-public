/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Gauge.JumpGauge
import KolmogorovMathlib.Prefix.Properties.Part01
import KolmogorovMathlib.Prefix.Combinators

/-!
# Plain precision complexity and jump point dimensions

Plain oracle programs come from a tagged universal enumeration of
relative partial computations. A unary length header converts a plain
program to a prefix program with at most twice the length plus a constant.
These affine bounds identify the vanishing weighted cost tests and give
the jump characterizations in terms of plain precision complexity.

Reference: Lutz–Lutz–Mayordomo, Extending the Reach of the
Point-to-Set Principle, Section 3, Corollary 3.5 and Theorem 3.7.
-/

namespace Kolmogorov.PointToSet

open Filter
open scoped Computability Topology ENNReal NNReal

noncomputable section

private def plainOracleComponent (A : Set ℕ) (e : ℕ) : Map :=
  fun pr => (oracleEval A e (Encodable.encode pr)).map
    (fun n => (Encodable.decode n : Option BitString).getD [])

private theorem plainOracleComponent_partrec (A : Set ℕ) :
    PartrecIn₂ {charOracle A} (plainOracleComponent A) := by
  have hleft : Computable
      (fun z : ℕ × (BitString × BitString) => z.1) :=
    Computable.fst
  have hright : Computable
      (fun z : ℕ × (BitString × BitString) => z.2) :=
    Computable.snd
  have hcode := Computable.encode.comp hright
  have hargs := hleft.pair hcode
  have hrun := (oracleStage_evaluator A).comp hargs.computableIn
  have hd : Computable
      (fun n : ℕ => (Encodable.decode n : Option BitString)) :=
    Computable.decode
  have hget := Computable.option_getD hd (Computable.const ([] : BitString))
  have hout : Computable
      (fun z : (ℕ × (BitString × BitString)) × ℕ => z.2) :=
    Computable.snd
  have hpost := hget.comp hout
  have h := hrun.map hpost.computableIn.to₂
  exact h.of_eq fun _ => rfl

private theorem plainTaggedUnion_partrec
    {O : Set (ℕ →. ℕ)} {M : ℕ → Map}
    (hM : PartrecIn₂ O M) :
    PartrecIn O (taggedUnion M) := by
  have hidx : Primrec
      (fun pr : BitString × BitString => (pr.1.takeWhile id).length) :=
    (Primrec.list_findIdx Primrec.fst
      (Primrec.not.comp Primrec.snd).to₂).of_eq
        (fun pr => (takeWhile_id_length_eq_findIdx pr.1).symm)
  have hdrop : Primrec
      (fun pr : BitString × BitString =>
        pr.1.drop ((pr.1.takeWhile id).length + 1)) :=
    list_drop_primrec.comp Primrec.fst (Primrec.succ.comp hidx)
  have hguard := primrec_decide_nat_lt.to_comp.comp
    (hidx.to_comp.pair (Primrec.list_length.comp Primrec.fst).to_comp)
  have hargs := hidx.to_comp.pair (hdrop.to_comp.pair Computable.snd)
  have hrun := PartrecIn.comp hM hargs.computableIn
  have h := PartrecIn.cond hguard.computableIn hrun PartrecIn.none
  exact h.of_eq fun pr => by
    simp only [taggedUnion, Bool.cond_decide]

private theorem plainOracleComponent_enumerates
    (A : Set ℕ) (D : Map)
    (hD : IsDecompressorIn (charOracle A) D) :
    ∃ e : ℕ, plainOracleComponent A e = D := by
  have hrec : PartrecIn {charOracle A} (mapToNatFun D) := hD
  obtain ⟨e, he⟩ := oracleStage_universal A (mapToNatFun D) hrec
  have heval : ∀ n : ℕ, oracleEval A e n = mapToNatFun D n := by
    intro n
    apply Part.ext
    intro v
    change v ∈ Nat.rfindOpt (fun t => oracleStage A t e n) ↔
      v ∈ mapToNatFun D n
    have hmono : ∀ {a t u : ℕ}, t ≤ u →
        a ∈ oracleStage A t e n → a ∈ oracleStage A u e n := by
      intro a t u htu ha
      exact Option.mem_def.mpr
        (oracleStage_persistent A e n a t u htu (Option.mem_def.mp ha))
    have hs :
        v ∈ Nat.rfindOpt (fun t => oracleStage A t e n) ↔
          ∃ t, oracleStage A t e n = some v := by
      simpa only [Option.mem_def] using (Nat.rfindOpt_mono hmono (a := v))
    exact hs.trans (he n v).symm
  refine ⟨e, ?_⟩
  funext pr
  have hencoded :
      mapToNatFun D (Encodable.encode pr) = (D pr).map Encodable.encode := by
    simp only [mapToNatFun, Encodable.encodek, Part.ofOption, Part.bind_some]
  change (oracleEval A e (Encodable.encode pr)).map
    (fun n => (Encodable.decode n : Option BitString).getD []) = D pr
  rw [heval, hencoded, Part.map_map]
  exact Part.map_id' (fun b => by simp) (D pr)

/-- A universal plain oracle machine, without a prefix restriction on
its program domain. Lutz–Lutz–Mayordomo, Section 3. -/
def oraclePlainMachine (A : Set ℕ) : Map :=
  taggedUnion (plainOracleComponent A)

/-- The universal plain machine is partial computable in its oracle.
Lutz–Lutz–Mayordomo, Section 3. -/
theorem oraclePlainMachine_partrec (A : Set ℕ) :
    IsDecompressorIn (charOracle A) (oraclePlainMachine A) := by
  rw [isDecompressorIn_iff_partrecIn]
  exact plainTaggedUnion_partrec (plainOracleComponent_partrec A)

/-- The plain oracle machine simulates every relative partial
decompressor with one additive constant. Lutz–Lutz–Mayordomo, Section 3. -/
theorem oraclePlainMachine_optimal (A : Set ℕ)
    (D : Map) (hD : IsDecompressorIn (charOracle A) D) :
    ∃ c : ℕ, ∀ x y,
      condK (oraclePlainMachine A) x y ≤ condK D x y + (c : ENat) := by
  obtain ⟨e, he⟩ := plainOracleComponent_enumerates A D hD
  refine ⟨e + 1, ?_⟩
  intro x y
  by_cases htop : KP D x y = ⊤
  · change KP (oraclePlainMachine A) x y ≤ KP D x y + _
    simp [htop]
  · obtain ⟨p, hp, hlen⟩ := exists_program_of_KP_ne_top htop
    have hp' : produces (plainOracleComponent A e) p y x := by
      rw [he]
      exact hp
    change KP (taggedUnion (plainOracleComponent A)) x y ≤ KP D x y + _
    calc
      _ ≤ ((e + 1 + p.length : ℕ) : ENat) :=
        taggedUnion_KP_le_of_produces hp'
      _ = KP D x y + ((e + 1 : ℕ) : ENat) := by
        rw [ENat.natCast_add, hlen]
        exact add_comm _ _

private theorem oraclePlainMachine_finite (A : Set ℕ) (x y : BitString) :
    KP (oraclePlainMachine A) x y ≠ ⊤ := by
  obtain ⟨c, hc⟩ := oraclePlainMachine_optimal A (optimalOraclePrefix A)
    (exists_optimalOraclePrefix_spec A).1
  have hbound : KP (oraclePlainMachine A) x y ≤
      (oraclePrefixComplexityNat A x y : ENat) + (c : ENat) := by
    rw [oraclePrefixComplexity_coe]
    exact hc x y
  exact ne_top_of_le_natCast_add hbound

/-- Plain complexity of a finite string for the chosen universal
oracle machine. Lutz–Lutz–Mayordomo, Section 3. -/
def oraclePlainComplexity (A : Set ℕ) (x : BitString) : ℕ :=
  (condK (oraclePlainMachine A) x []).toNat

/-- The natural value represents the finite plain complexity exactly.
Lutz–Lutz–Mayordomo, Section 3. -/
theorem oraclePlainComplexity_coe (A : Set ℕ) (x : BitString) :
    (oraclePlainComplexity A x : ENat) =
      condK (oraclePlainMachine A) x [] :=
  ENat.natCast_toNat (oraclePlainMachine_finite A x [])

/-- A prefix description is also a plain description, with one
uniform additive constant. Lutz–Lutz–Mayordomo, Theorem 3.7. -/
theorem oraclePlainComplexity_le_prefix (A : Set ℕ) :
    ∃ c : ℕ, ∀ x : BitString,
      oraclePlainComplexity A x ≤ oracleComplexity A x + c := by
  obtain ⟨c, hc⟩ := oraclePlainMachine_optimal A (optimalOraclePrefix A)
    (exists_optimalOraclePrefix_spec A).1
  refine ⟨c, ?_⟩
  intro x
  apply ENat.natCast_le_natCast.mp
  rw [ENat.natCast_add, oraclePlainComplexity_coe]
  change condK (oraclePlainMachine A) x [] ≤
    (oraclePrefixComplexityNat A x [] : ENat) + (c : ENat)
  rw [oraclePrefixComplexity_coe]
  exact hc x []

private theorem plainLengthHeader_prefix_length {p q : BitString}
    (hpre : p <+: q)
    (hbound : (p.takeWhile id).length < p.length) :
    (p.takeWhile id).length = (q.takeWhile id).length := by
  induction p generalizing q with
  | nil => simp at hbound
  | cons a p ih =>
    rcases hpre with ⟨t, rfl⟩
    cases a with
    | false => rfl
    | true =>
      have hp : (p.takeWhile id).length < p.length := by
        change (p.takeWhile id).length + 1 < p.length + 1 at hbound
        omega
      exact congrArg (fun n : ℕ => n + 1)
        (ih (List.prefix_append p t) hp)

private theorem plainLengthHeader_prefix :
    IsPrefixMachine simpleLenDecompressor := by
  intro y p hp q hq hpre
  have hp' : simpleLenDecompressorOpt p ≠ none := by
    intro h
    change (Part.ofOption (simpleLenDecompressorOpt p)).Dom at hp
    rw [h] at hp
    exact hp
  have hq' : simpleLenDecompressorOpt q ≠ none := by
    intro h
    change (Part.ofOption (simpleLenDecompressorOpt q)).Dom at hq
    rw [h] at hq
    exact hq
  unfold simpleLenDecompressorOpt at hp' hq'
  cases hleft :
      (p.length == (p.takeWhile id).length + (p.takeWhile id).length + 1)
    <;> rw [hleft] at hp'
  · exact absurd rfl hp'
  cases hright :
      (q.length == (q.takeWhile id).length + (q.takeWhile id).length + 1)
    <;> rw [hright] at hq'
  · exact absurd rfl hq'
  have hpLen := beq_iff_eq.mp hleft
  have hqLen := beq_iff_eq.mp hright
  have htag := plainLengthHeader_prefix_length hpre (by omega)
  have hlen : p.length = q.length := by omega
  rcases hpre with ⟨t, rfl⟩
  have ht : t = [] := by
    have hzero : t.length = 0 := by
      simp only [List.length_append] at hlen
      omega
    exact List.length_eq_zero_iff.mp hzero
  simp [ht]

private def plainPrefixMachine (U : Map) : Map :=
  fun pr => (simpleLenDecompressor pr).bind (fun p => U (p, pr.2))

private theorem plainPrefixMachine_partrec
    (A : Set ℕ) (U : Map) (hU : IsDecompressorIn (charOracle A) U) :
    IsDecompressorIn (charOracle A) (plainPrefixMachine U) := by
  rw [isDecompressorIn_iff_partrecIn] at hU ⊢
  have hs : PartrecIn {charOracle A} simpleLenDecompressor :=
    simpleLenDecompressor_computable.partrecIn
  have hfst : Computable
      (fun z : (BitString × BitString) × BitString => z.1) :=
    Computable.fst
  have hsnd : Computable
      (fun z : (BitString × BitString) × BitString => z.2) :=
    Computable.snd
  have hy := Computable.snd.comp hfst
  have hargs := hsnd.pair hy
  have hrun := hU.comp hargs.computableIn
  have h := hs.bind hrun.to₂
  exact h.of_eq fun _ => rfl

private theorem plainPrefixMachine_prefix (U : Map) :
    IsPrefixMachine (plainPrefixMachine U) := by
  intro y p hp q hq hpre
  have hdom (z : BitString) (hz : (plainPrefixMachine U (z, y)).Dom) :
      (simpleLenDecompressor (z, y)).Dom := by
    obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp hz
    obtain ⟨v, hv, _⟩ := Part.mem_bind_iff.mp hw
    exact Part.dom_iff_mem.mpr ⟨v, hv⟩
  exact plainLengthHeader_prefix y (hdom p hp) (hdom q hq) hpre

private theorem plainPrefixMachine_produces
    (U : Map) (p x y : BitString) (hp : produces U p y x) :
    produces (plainPrefixMachine U) (natCode p.length ++ p) y x := by
  apply Part.mem_bind_iff.mpr
  refine ⟨p, ?_, hp⟩
  simp [simpleLenDecompressor, simpleLenDecompressorOpt,
    length_takeWhile_natCode_append,
    length_natCode, Nat.add_assoc, Nat.add_comm]

/-- A unary length header converts every plain description into a
prefix description with a uniform affine length bound.
Lutz–Lutz–Mayordomo, Theorem 3.7. -/
theorem oraclePrefixComplexity_le_twice_plain (A : Set ℕ) :
    ∃ c : ℕ, ∀ x : BitString,
      oracleComplexity A x ≤ 2 * oraclePlainComplexity A x + c := by
  obtain ⟨c, hc⟩ := (exists_optimalOraclePrefix_spec A).2.2
    (plainPrefixMachine (oraclePlainMachine A))
    (plainPrefixMachine_partrec A _ (oraclePlainMachine_partrec A))
    (plainPrefixMachine_prefix _)
  refine ⟨c + 1, ?_⟩
  intro x
  obtain ⟨p, hp, hlen⟩ :=
    exists_program_of_KP_ne_top (oraclePlainMachine_finite A x [])
  have hlength : p.length = oraclePlainComplexity A x := by
    apply ENat.natCast_inj.mp
    exact hlen.trans (oraclePlainComplexity_coe A x).symm
  have hprod := plainPrefixMachine_produces (oraclePlainMachine A) p x [] hp
  have hbound : KP (optimalOraclePrefix A) x [] ≤
      ((2 * oraclePlainComplexity A x + (c + 1) : ℕ) : ENat) := by
    calc
      _ ≤ KP (plainPrefixMachine (oraclePlainMachine A)) x [] + (c : ENat) :=
        hc x []
      _ ≤ ((natCode p.length ++ p).length : ENat) + (c : ENat) :=
        add_le_add (KP_le_programLength_of_produces hprod) le_rfl
      _ = _ := by
        rw [← ENat.natCast_add]
        congr 1
        simp only [List.length_append, length_natCode, hlength]
        omega
  have hcoe : (oracleComplexity A x : ENat) =
      KP (optimalOraclePrefix A) x [] :=
    oraclePrefixComplexity_coe A x []
  exact ENat.natCast_le_natCast.mp (hcoe.trans_le hbound)

/-- The plain description length of an ideal-point index.
Lutz–Lutz–Mayordomo, Section 3. -/
def oraclePlainNatComplexity (A : Set ℕ) (i : ℕ) : ℕ :=
  oraclePlainComplexity A (natBits i)

/-- Plain precision complexity minimizes plain program length over
all ideal points in the approximation ball. Lutz–Lutz–Mayordomo,
Section 3 and Theorem 3.7. -/
def plainPrecisionComplexityNat {X : Type*} [MetricSpace X]
    (P : Presentation X) (A : Set ℕ) (x : X) (δ : ℝ) : ℕ :=
  sInf {m : ℕ | ∃ i : ℕ, dist (P.ι i) x < δ ∧
    oraclePlainNatComplexity A i = m}

/-- At a positive radius a shortest plain description is attained.
Lutz–Lutz–Mayordomo, Section 3. -/
theorem plainPrecisionComplexityNat_attained
    {X : Type*} [MetricSpace X]
    (P : Presentation X) (A : Set ℕ) (x : X) (δ : ℝ) (hδ : 0 < δ) :
    ∃ i : ℕ, dist (P.ι i) x < δ ∧
      plainPrecisionComplexityNat P A x δ = oraclePlainNatComplexity A i := by
  obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp P.dense x δ hδ
  obtain ⟨j, hj, hmin⟩ :=
    Nat.sInf_mem (s := {m : ℕ | ∃ j : ℕ, dist (P.ι j) x < δ ∧
      oraclePlainNatComplexity A j = m})
      ⟨oraclePlainNatComplexity A i, i, by rwa [dist_comm], rfl⟩
  exact ⟨j, hj, hmin.symm⟩

/-- Any ideal point in the approximation ball bounds plain precision
complexity. Lutz–Lutz–Mayordomo, Section 3. -/
theorem plainPrecisionComplexityNat_le_center
    {X : Type*} [MetricSpace X]
    (P : Presentation X) (A : Set ℕ) (x : X) (δ : ℝ) (i : ℕ)
    (hi : dist (P.ι i) x < δ) :
    plainPrecisionComplexityNat P A x δ ≤ oraclePlainNatComplexity A i :=
  Nat.sInf_le ⟨i, hi, rfl⟩

/-- Plain precision complexity is bounded by prefix precision
complexity plus one constant independent of the radius and point.
Lutz–Lutz–Mayordomo, Theorem 3.7. -/
theorem plainPrecisionComplexityNat_le_prefix (A : Set ℕ) :
    ∃ c : ℕ, ∀ {X : Type*} [MetricSpace X] (P : Presentation X)
      (x : X) (δ : ℝ), 0 < δ →
      plainPrecisionComplexityNat P A x δ ≤
        precisionComplexityNat P A x δ + c := by
  obtain ⟨c, hc⟩ := oraclePlainComplexity_le_prefix A
  refine ⟨c, ?_⟩
  intro X _ P x δ hδ
  obtain ⟨i, hi, hmin⟩ := staticPointDimensions_attained P A x δ hδ
  have hnat : precisionComplexityNat P A x δ = oracleNatComplexity A i := by
    simp only [precisionComplexityNat, hmin, ENat.toNat_natCast]
  rw [hnat]
  exact (plainPrecisionComplexityNat_le_center P A x δ i hi).trans (hc (natBits i))

/-- Prefix precision complexity is at most twice plain precision
complexity plus one constant independent of the radius and point.
Lutz–Lutz–Mayordomo, Theorem 3.7. -/
theorem precisionComplexityNat_le_twice_plain (A : Set ℕ) :
    ∃ c : ℕ, ∀ {X : Type*} [MetricSpace X] (P : Presentation X)
      (x : X) (δ : ℝ), 0 < δ →
      precisionComplexityNat P A x δ ≤
        2 * plainPrecisionComplexityNat P A x δ + c := by
  obtain ⟨c, hc⟩ := oraclePrefixComplexity_le_twice_plain A
  refine ⟨c, ?_⟩
  intro X _ P x δ hδ
  obtain ⟨i, hi, hmin⟩ := plainPrecisionComplexityNat_attained P A x δ hδ
  rw [hmin]
  exact (gaugedPrecisionComplexity_le_center P A x δ i hi).trans (hc (natBits i))

private theorem costProduct_affine_bound
    {ι : Type*} {l : Filter ι} (k q : ι → ℕ)
    (w : ι → ℝ≥0∞) (a b : ℕ)
    (h : ∀ᶠ i in l, k i ≤ a * q i + b) :
    (fun i => (k i : ℝ≥0∞) * w i) ≤ᶠ[l]
      (fun i => (a : ℝ≥0∞) * ((q i : ℝ≥0∞) * w i) +
        (b : ℝ≥0∞) * w i) := by
  filter_upwards [h] with i hi
  have hc : (k i : ℝ≥0∞) ≤
      (a : ℝ≥0∞) * (q i : ℝ≥0∞) + (b : ℝ≥0∞) := by
    exact_mod_cast hi
  calc
    (k i : ℝ≥0∞) * w i ≤
        ((a : ℝ≥0∞) * (q i : ℝ≥0∞) + (b : ℝ≥0∞)) * w i :=
      mul_le_mul' hc le_rfl
    _ = _ := by rw [add_mul, mul_assoc]

private theorem costProduct_liminf_zero_of_affine
    {ι : Type*} {l : Filter ι} [NeBot l]
    (k q : ι → ℕ) (w : ι → ℝ≥0∞) (a b : ℕ)
    (h : ∀ᶠ i in l, k i ≤ a * q i + b)
    (hw : Tendsto w l (𝓝 0))
    (hq : liminf (fun i => (q i : ℝ≥0∞) * w i) l = 0) :
    liminf (fun i => (k i : ℝ≥0∞) * w i) l = 0 := by
  have hb : Tendsto (fun i => (b : ℝ≥0∞) * w i) l (𝓝 0) := by
    simpa only [mul_zero] using
      (ENNReal.Tendsto.const_mul hw
        (Or.inr (by simp : (b : ℝ≥0∞) ≠ ⊤)))
  have ha : liminf
      (fun i => (a : ℝ≥0∞) * ((q i : ℝ≥0∞) * w i)) l = 0 := by
    apply le_antisymm _ bot_le
    have hm := ENNReal.liminf_mul_le
      (u := fun _ : ι => (a : ℝ≥0∞))
      (v := fun i => (q i : ℝ≥0∞) * w i) (f := l)
      (Or.inr (by rw [hq]; exact ENNReal.zero_ne_top))
      (Or.inl (by simp))
    have hmul :
        (fun _ : ι => (a : ℝ≥0∞)) *
            (fun i => (q i : ℝ≥0∞) * w i) =
          (fun i => (a : ℝ≥0∞) * ((q i : ℝ≥0∞) * w i)) := by
      funext i
      rfl
    rw [hmul] at hm
    have hm' := hm
    simp only [limsup_const, hq, mul_zero] at hm'
    exact hm'
  have hs : liminf
      (fun i => (a : ℝ≥0∞) * ((q i : ℝ≥0∞) * w i) +
        (b : ℝ≥0∞) * w i) l = 0 := by
    exact (ENNReal.liminf_add_of_right_tendsto_zero hb
      (fun i => (a : ℝ≥0∞) * ((q i : ℝ≥0∞) * w i))).trans ha
  exact le_antisymm
    ((liminf_le_liminf (costProduct_affine_bound k q w a b h)).trans_eq hs)
    bot_le

private theorem costProduct_limsup_zero_of_affine
    {ι : Type*} {l : Filter ι} [NeBot l]
    (k q : ι → ℕ) (w : ι → ℝ≥0∞) (a b : ℕ)
    (h : ∀ᶠ i in l, k i ≤ a * q i + b)
    (hw : Tendsto w l (𝓝 0))
    (hq : limsup (fun i => (q i : ℝ≥0∞) * w i) l = 0) :
    limsup (fun i => (k i : ℝ≥0∞) * w i) l = 0 := by
  have hb : Tendsto (fun i => (b : ℝ≥0∞) * w i) l (𝓝 0) := by
    simpa only [mul_zero] using
      (ENNReal.Tendsto.const_mul hw
        (Or.inr (by simp : (b : ℝ≥0∞) ≠ ⊤)))
  have ha : limsup
      (fun i => (a : ℝ≥0∞) * ((q i : ℝ≥0∞) * w i)) l = 0 := by
    apply le_antisymm _ bot_le
    have hm := ENNReal.limsup_mul_le'
      (u := fun _ : ι => (a : ℝ≥0∞))
      (v := fun i => (q i : ℝ≥0∞) * w i) (f := l)
      (Or.inr (by rw [hq]; exact ENNReal.zero_ne_top))
      (Or.inl (by simp))
    have hmul :
        (fun _ : ι => (a : ℝ≥0∞)) *
            (fun i => (q i : ℝ≥0∞) * w i) =
          (fun i => (a : ℝ≥0∞) * ((q i : ℝ≥0∞) * w i)) := by
      funext i
      rfl
    rw [hmul] at hm
    have hm' := hm
    simp only [limsup_const, hq, mul_zero] at hm'
    exact hm'
  have hs : limsup
      (fun i => (a : ℝ≥0∞) * ((q i : ℝ≥0∞) * w i) +
        (b : ℝ≥0∞) * w i) l = 0 := by
    exact (ENNReal.limsup_add_of_right_tendsto_zero hb
      (fun i => (a : ℝ≥0∞) * ((q i : ℝ≥0∞) * w i))).trans ha
  exact le_antisymm
    ((limsup_le_limsup (costProduct_affine_bound k q w a b h)).trans_eq hs)
    bot_le

/-- Plain and prefix precision costs have the same zero lower weighted
limit at each gauge parameter. Lutz–Lutz–Mayordomo, Theorem 3.7. -/
theorem gaugeCostProduct_plain_liminf_zero_iff
    {X : Type*} [MetricSpace X] (P : Presentation X)
    (φ : GaugeFamily) (A : Set ℕ) (x : X) (s : PositiveGaugeIndex) :
    liminf (gaugeCostProduct φ (plainPrecisionComplexityNat P A x) s)
      (𝓝[>] (0 : ℝ)) = 0 ↔
    liminf (gaugeCostProduct φ (precisionComplexityNat P A x) s)
      (𝓝[>] (0 : ℝ)) = 0 := by
  have hw := (φ.gaugeAt s).weight_tendsto_zero_ofReal
  constructor
  · intro h
    obtain ⟨c, hc⟩ := precisionComplexityNat_le_twice_plain A
    have hb : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        precisionComplexityNat P A x δ ≤
          2 * plainPrecisionComplexityNat P A x δ + c := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact hc P x δ hδ
    exact costProduct_liminf_zero_of_affine
      (precisionComplexityNat P A x) (plainPrecisionComplexityNat P A x)
      (fun δ => (φ.gaugeAt s).weight (ENNReal.ofReal δ)) 2 c hb hw h
  · intro h
    obtain ⟨c, hc⟩ := plainPrecisionComplexityNat_le_prefix A
    have hb : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        plainPrecisionComplexityNat P A x δ ≤
          1 * precisionComplexityNat P A x δ + c := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      simpa only [one_mul] using hc P x δ hδ
    exact costProduct_liminf_zero_of_affine
      (plainPrecisionComplexityNat P A x) (precisionComplexityNat P A x)
      (fun δ => (φ.gaugeAt s).weight (ENNReal.ofReal δ)) 1 c hb hw h

/-- Plain and prefix precision costs have the same zero upper weighted
limit at each gauge parameter. Lutz–Lutz–Mayordomo, Theorem 3.7. -/
theorem gaugeCostProduct_plain_limsup_zero_iff
    {X : Type*} [MetricSpace X] (P : Presentation X)
    (φ : GaugeFamily) (A : Set ℕ) (x : X) (s : PositiveGaugeIndex) :
    limsup (gaugeCostProduct φ (plainPrecisionComplexityNat P A x) s)
      (𝓝[>] (0 : ℝ)) = 0 ↔
    limsup (gaugeCostProduct φ (precisionComplexityNat P A x) s)
      (𝓝[>] (0 : ℝ)) = 0 := by
  have hw := (φ.gaugeAt s).weight_tendsto_zero_ofReal
  constructor
  · intro h
    obtain ⟨c, hc⟩ := precisionComplexityNat_le_twice_plain A
    have hb : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        precisionComplexityNat P A x δ ≤
          2 * plainPrecisionComplexityNat P A x δ + c := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact hc P x δ hδ
    exact costProduct_limsup_zero_of_affine
      (precisionComplexityNat P A x) (plainPrecisionComplexityNat P A x)
      (fun δ => (φ.gaugeAt s).weight (ENNReal.ofReal δ)) 2 c hb hw h
  · intro h
    obtain ⟨c, hc⟩ := plainPrecisionComplexityNat_le_prefix A
    have hb : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        plainPrecisionComplexityNat P A x δ ≤
          1 * precisionComplexityNat P A x δ + c := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      simpa only [one_mul] using hc P x δ hδ
    exact costProduct_limsup_zero_of_affine
      (plainPrecisionComplexityNat P A x) (precisionComplexityNat P A x)
      (fun δ => (φ.gaugeAt s).weight (ENNReal.ofReal δ)) 1 c hb hw h

/-- The native lower jump dimension is the infimum of parameters
with zero lower limit of plain precision complexity times the
original gauge. Lutz–Lutz–Mayordomo, Theorem 3.7. -/
theorem gaugedPointDimension_jump_characterization
    {X : Type*} [MetricSpace X] (P : Presentation X)
    (φ : GaugeFamily) (A : Set ℕ) (x : X) :
    gaugedPointDimension P (jumpGauge φ) A x =
      ⨅ s : PositiveGaugeIndex,
        ⨅ (_ : liminf
          (gaugeCostProduct φ (plainPrecisionComplexityNat P A x) s)
          (𝓝[>] (0 : ℝ)) = 0), ENNReal.ofReal s.1 := by
  calc
    gaugedPointDimension P (jumpGauge φ) A x =
        ⨅ s : PositiveGaugeIndex,
          ⨅ (_ : liminf
            (gaugeCostProduct φ (precisionComplexityNat P A x) s)
            (𝓝[>] (0 : ℝ)) = 0), ENNReal.ofReal s.1 := by
      have hmass (s : PositiveGaugeIndex) :
          gaugedPointMass P (jumpGauge φ) A x s =
            gaugeCostMass (jumpGauge φ)
              (precisionComplexityNat P A x) s := by
        funext δ
        rfl
      simpa only [gaugedPointDimension, GaugedPointZero, hmass] using
        gaugeCostMass_jump_liminf_characterization φ
          (precisionComplexityNat P A x)
    _ = _ := by
      apply iInf_congr
      intro s
      simp only [← gaugeCostProduct_plain_liminf_zero_iff P φ A x s]

/-- The native upper jump dimension is the infimum of parameters
with zero upper limit of plain precision complexity times the
original gauge. Lutz–Lutz–Mayordomo, Theorem 3.7. -/
theorem gaugedStrongPointDimension_jump_characterization
    {X : Type*} [MetricSpace X] (P : Presentation X)
    (φ : GaugeFamily) (A : Set ℕ) (x : X) :
    gaugedStrongPointDimension P (jumpGauge φ) A x =
      ⨅ s : PositiveGaugeIndex,
        ⨅ (_ : limsup
          (gaugeCostProduct φ (plainPrecisionComplexityNat P A x) s)
          (𝓝[>] (0 : ℝ)) = 0), ENNReal.ofReal s.1 := by
  calc
    gaugedStrongPointDimension P (jumpGauge φ) A x =
        ⨅ s : PositiveGaugeIndex,
          ⨅ (_ : limsup
            (gaugeCostProduct φ (precisionComplexityNat P A x) s)
            (𝓝[>] (0 : ℝ)) = 0), ENNReal.ofReal s.1 := by
      have hmass (s : PositiveGaugeIndex) :
          gaugedPointMass P (jumpGauge φ) A x s =
            gaugeCostMass (jumpGauge φ)
              (precisionComplexityNat P A x) s := by
        funext δ
        rfl
      simpa only [gaugedStrongPointDimension, hmass] using
        gaugeCostMass_jump_limsup_characterization φ
          (precisionComplexityNat P A x)
    _ = _ := by
      apply iInf_congr
      intro s
      simp only [← gaugeCostProduct_plain_limsup_zero_iff P φ A x s]

/-- The lower gauged point dimension formed with plain programs.
Lutz–Lutz–Mayordomo, Section 3. -/
def plainGaugedPointDimension
    {X : Type*} [MetricSpace X] (P : Presentation X)
    (φ : GaugeFamily) (A : Set ℕ) (x : X) : ℝ≥0∞ :=
  ⨅ s : PositiveGaugeIndex,
    ⨅ (_ : liminf
      (gaugeCostMass φ (plainPrecisionComplexityNat P A x) s)
      (𝓝[>] (0 : ℝ)) = 0), ENNReal.ofReal s.1

/-- The upper gauged point dimension formed with plain programs.
Lutz–Lutz–Mayordomo, Section 3. -/
def plainGaugedStrongPointDimension
    {X : Type*} [MetricSpace X] (P : Presentation X)
    (φ : GaugeFamily) (A : Set ℕ) (x : X) : ℝ≥0∞ :=
  ⨅ s : PositiveGaugeIndex,
    ⨅ (_ : limsup
      (gaugeCostMass φ (plainPrecisionComplexityNat P A x) s)
      (𝓝[>] (0 : ℝ)) = 0), ENNReal.ofReal s.1

/-- The jump decreases lower gauged point dimension formed with
plain programs. Lutz–Lutz–Mayordomo, Corollary 3.5. -/
theorem plainGaugedPointDimension_jump_le
    {X : Type*} [MetricSpace X] (P : Presentation X)
    (φ : GaugeFamily) (A : Set ℕ) (x : X) :
    plainGaugedPointDimension P (jumpGauge φ) A x ≤
      plainGaugedPointDimension P φ A x :=
  gaugeCostMass_jump_liminf_dimension_le φ (plainPrecisionComplexityNat P A x)

/-- The jump decreases upper gauged point dimension formed with
plain programs. Lutz–Lutz–Mayordomo, Corollary 3.5. -/
theorem plainGaugedStrongPointDimension_jump_le
    {X : Type*} [MetricSpace X] (P : Presentation X)
    (φ : GaugeFamily) (A : Set ℕ) (x : X) :
    plainGaugedStrongPointDimension P (jumpGauge φ) A x ≤
      plainGaugedStrongPointDimension P φ A x :=
  gaugeCostMass_jump_limsup_dimension_le φ (plainPrecisionComplexityNat P A x)

/-- The lower plain jump dimension is characterized by plain
precision complexity times the original gauge.
Lutz–Lutz–Mayordomo, Theorem 3.7. -/
theorem plainGaugedPointDimension_jump_characterization
    {X : Type*} [MetricSpace X] (P : Presentation X)
    (φ : GaugeFamily) (A : Set ℕ) (x : X) :
    plainGaugedPointDimension P (jumpGauge φ) A x =
      ⨅ s : PositiveGaugeIndex,
        ⨅ (_ : liminf
          (gaugeCostProduct φ (plainPrecisionComplexityNat P A x) s)
          (𝓝[>] (0 : ℝ)) = 0), ENNReal.ofReal s.1 :=
  gaugeCostMass_jump_liminf_characterization φ
    (plainPrecisionComplexityNat P A x)

/-- The upper plain jump dimension is characterized by plain
precision complexity times the original gauge.
Lutz–Lutz–Mayordomo, Theorem 3.7. -/
theorem plainGaugedStrongPointDimension_jump_characterization
    {X : Type*} [MetricSpace X] (P : Presentation X)
    (φ : GaugeFamily) (A : Set ℕ) (x : X) :
    plainGaugedStrongPointDimension P (jumpGauge φ) A x =
      ⨅ s : PositiveGaugeIndex,
        ⨅ (_ : limsup
          (gaugeCostProduct φ (plainPrecisionComplexityNat P A x) s)
          (𝓝[>] (0 : ℝ)) = 0), ENNReal.ofReal s.1 :=
  gaugeCostMass_jump_limsup_characterization φ
    (plainPrecisionComplexityNat P A x)

/-- Plain and prefix conventions give the same lower jump dimension.
Lutz–Lutz–Mayordomo, Theorem 3.7. -/
theorem plainGaugedPointDimension_jump_eq
    {X : Type*} [MetricSpace X] (P : Presentation X)
    (φ : GaugeFamily) (A : Set ℕ) (x : X) :
    plainGaugedPointDimension P (jumpGauge φ) A x =
      gaugedPointDimension P (jumpGauge φ) A x :=
  (plainGaugedPointDimension_jump_characterization P φ A x).trans
    (gaugedPointDimension_jump_characterization P φ A x).symm

/-- Plain and prefix conventions give the same upper jump dimension.
Lutz–Lutz–Mayordomo, Theorem 3.7. -/
theorem plainGaugedStrongPointDimension_jump_eq
    {X : Type*} [MetricSpace X] (P : Presentation X)
    (φ : GaugeFamily) (A : Set ℕ) (x : X) :
    plainGaugedStrongPointDimension P (jumpGauge φ) A x =
      gaugedStrongPointDimension P (jumpGauge φ) A x :=
  (plainGaugedStrongPointDimension_jump_characterization P φ A x).trans
    (gaugedStrongPointDimension_jump_characterization P φ A x).symm

end
end Kolmogorov.PointToSet
