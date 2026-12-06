/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionShort
import EffectiveDimension.Distance.PinnedIntervals
import KolmogorovMathlib.Prefix.EntropyFunctions

/-!
# Fiedler–Stull (arXiv:2408.00889v2), Lemma 19

The red slope in §3.2 is printed as one, while green uses slope σ.
A unit-slope cell can then have none of the three required colors.
-/

namespace Kolmogorov.PointToSet

open Set EffectiveDimension.Distance.ProfilePartitionInteger
open scoped Computability ENNReal

/-- On a unit-slope cell of the interpolated profile, no positive piece has
one of the colors required by Lemma 19 as printed when `0 < σ < 1`. -/
theorem fiedlerStull2408_lemma19_unitSlope_obstruction
    (F : ℕ → ℝ) (n : ℕ) (hStep : F (n + 1) = F n + 1)
    {σ t a b : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
    (ha : (n : ℝ) ≤ a) (hab : a < b) (hb : b ≤ (n : ℝ) + 1) :
    let f := rinterpolate F
    ¬ (Red f a b ∨ Green (fun s => f s / σ) t a b ∨ Blue f a b) := by
  let f := rinterpolate F
  have hLin (s : ℝ) (hs₁ : (n : ℝ) ≤ s) (hs₂ : s ≤ (n : ℝ) + 1) :
      f s = F n + (s - n) := by
    change rinterpolate F s = _
    rw [rinterpolate_cell F (n : ℤ) (by exact_mod_cast (show s ∈ Icc (n : ℝ) ((n : ℝ) + 1) from ⟨hs₁, hs₂⟩))]
    rw [← Int.natCast_succ, Int.toNat_natCast, Int.toNat_natCast, Int.cast_natCast, hStep]
    ring
  have h₁ := hLin a ha (hab.le.trans hb)
  have h₂ := hLin b (ha.trans hab.le) hb
  change ¬ (Red f a b ∨ Green (fun s => f s / σ) t a b ∨ Blue f a b)
  rintro (hR | hG | hB)
  · have h := hR (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)
      (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩) hab
    change f a - a < f b - b at h
    linarith only [h, h₁, h₂]
  · have h : f b / σ - b = f a / σ - a := hG.2.2
    have hd (s : ℝ) : σ * (f s / σ) = f s := by field_simp
    have hh := congrArg (fun u : ℝ => σ * u) h
    simp only [mul_sub, hd] at hh
    nlinarith only [hh, h₁, h₂, mul_pos (sub_pos.mpr hσ1) (sub_pos.mpr hab)]
  · have h := hB (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩)
    change f a = f b at h
    linarith only [h, h₁, h₂, hab]


private def oneWordMachine (out : BitString) : Map :=
  fun input => if input.1 = [] then Part.some out else Part.none

private theorem oneWordMachine_produces {out p y x : BitString} :
    produces (oneWordMachine out) p y x ↔ p = [] ∧ x = out := by
  change x ∈ (if p = [] then Part.some out else Part.none) ↔ p = [] ∧ x = out
  by_cases hp : p = [] <;> simp [hp]

private theorem oneWordMachine_prefix (out : BitString) : IsPrefixMachine (oneWordMachine out) := by
  intro y p hp q hq _
  obtain ⟨u, hu⟩ := Part.dom_iff_mem.mp hp
  obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hq
  exact (oneWordMachine_produces.mp hu).1.trans (oneWordMachine_produces.mp hv).1.symm

private theorem oneWordMachine_partrec (out : BitString) : Partrec (oneWordMachine out) := by
  have h : Computable (fun p : BitString × BitString => decide (p.1 = [])) :=
    (PrimrecPred.decide (Primrec.eq.comp Primrec.fst (Primrec.const []))).to_comp
  refine (Partrec.cond h (Computable.const out).partrec Partrec.none).of_eq (fun p => ?_)
  by_cases hp : p.1 = [] <;> simp [oneWordMachine, hp]

private def unitSlopeCoarseCentre : Fin 2 → ℚ := ![3 / 8, 0]

private def nonhaltingPrefixMachine : Map := fun _ => Part.none

private def unitSlopePrefixFamily (U : Map) (i : ℕ) : Map :=
  if i = 1 then oneWordMachine (rationalEuclideanVectorCode 2 unitSlopeCoarseCentre)
  else if i = 2 then oneWordMachine (rationalEuclideanVectorCode 2 0)
  else if i = 3 then U else nonhaltingPrefixMachine

private theorem unitSlopePrefixFamily_partrec (U : Map) (hU : isDecompressor U) :
    Partrec (fun t : ℕ × BitString × BitString => unitSlopePrefixFamily U t.1 t.2) := by
  have hEq (i : ℕ) : Computable (fun t : ℕ × BitString × BitString => decide (t.1 = i)) :=
    (PrimrecPred.decide (Primrec.eq.comp Primrec.fst (Primrec.const i))).to_comp
  have hC := (oneWordMachine_partrec (rationalEuclideanVectorCode 2 unitSlopeCoarseCentre)).comp
    (Computable.snd : Computable (fun t : ℕ × BitString × BitString => t.2))
  have hF := (oneWordMachine_partrec (rationalEuclideanVectorCode 2 0)).comp
    (Computable.snd : Computable (fun t : ℕ × BitString × BitString => t.2))
  have hP := Partrec.cond (hEq 1) hC
    (Partrec.cond (hEq 2) hF (Partrec.cond (hEq 3) (hU.comp Computable.snd) Partrec.none))
  refine hP.of_eq (fun t => ?_)
  by_cases h₁ : t.1 = 1
  · simp [unitSlopePrefixFamily, h₁]
  by_cases h₂ : t.1 = 2
  · simp [unitSlopePrefixFamily, h₂]
  by_cases h₃ : t.1 = 3
  · simp [unitSlopePrefixFamily, h₃]
  · simp [unitSlopePrefixFamily, h₁, h₂, h₃, nonhaltingPrefixMachine]

private theorem unitSlopePrefixMachine_optimal (U : Map) (hU : IsOptimalPrefixConditional U) :
    IsOptimalPrefixConditional (taggedUnion (unitSlopePrefixFamily U)) := by
  refine ⟨⟨taggedUnion_isDecompressor_of_uniform (unitSlopePrefixFamily_partrec U hU.isDecompressor),
    taggedUnion_isPrefixMachine ?_⟩, ?_⟩
  · intro i
    by_cases h₁ : i = 1
    · simpa only [unitSlopePrefixFamily, ite_eq_left h₁] using
        oneWordMachine_prefix (rationalEuclideanVectorCode 2 unitSlopeCoarseCentre)
    by_cases h₂ : i = 2
    · simpa only [unitSlopePrefixFamily, ite_eq_right h₁, ite_eq_left h₂] using
        oneWordMachine_prefix (rationalEuclideanVectorCode 2 0)
    by_cases h₃ : i = 3
    · subst i
      exact hU.isPrefixMachine
    rw [unitSlopePrefixFamily, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃]
    exact isPrefixMachine_const_none
  · intro M hM
    obtain ⟨c, hc⟩ := hU.invariance hM
    refine ⟨c + 4, fun x y => ?_⟩
    have h : KP (taggedUnion (unitSlopePrefixFamily U)) x y ≤ KP U x y + 4 := by
      rw [KP_taggedUnion_eq_iInf]
      exact (iInf_le _ 3).trans (by norm_num [unitSlopePrefixFamily])
    have h' := add_le_add (hc x y) (le_rfl (a := (4 : ENat)))
    exact (h.trans h').trans_eq (by push_cast; rw [add_assoc])

/-- Euclidean precision complexity with an explicitly supplied reference
machine, formed by minimizing prefix complexity over rational centers. -/
noncomputable def machineEuclideanPrecisionComplexity (U : Map) (x : PlanePoint) (r : ℕ) : ENat :=
  ⨅ q : Fin 2 → ℚ, ⨅ (_ : dist (rationalEuclideanPoint q) x < dyadicRadius r),
    KP U (rationalEuclideanVectorCode 2 q) []

private theorem unitSlopeCoarseCentre_distance :
    dist (rationalEuclideanPoint unitSlopeCoarseCentre) (0 : PlanePoint) = 3 / 8 := by
  rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : rationalEuclideanPoint unitSlopeCoarseCentre 0 = (3 / 8 : ℝ) := by
    norm_num [unitSlopeCoarseCentre, rationalEuclideanPoint_apply]
  have h1 : rationalEuclideanPoint unitSlopeCoarseCentre 1 = 0 := by
    norm_num [unitSlopeCoarseCentre, rationalEuclideanPoint_apply]
  rw [h0, h1]
  have h : |(3 / 8 : ℝ)| ^ 2 + |(0 : ℝ)| ^ 2 = (3 / 8 : ℝ) ^ 2 := by norm_num
  simp only [Real.norm_eq_abs]
  rw [h]
  exact Real.sqrt_sq (by norm_num)

private theorem unitSlopeMachine_precision (U : Map) :
    let V := taggedUnion (unitSlopePrefixFamily U)
    machineEuclideanPrecisionComplexity V (0 : PlanePoint) 1 = 2 ∧
      machineEuclideanPrecisionComplexity V (0 : PlanePoint) 2 = 3 := by
  let V := taggedUnion (unitSlopePrefixFamily U)
  let k (r : ℕ) := if r = 1 then 2 else 3
  have hLow (r : ℕ) (hr : r = 1 ∨ r = 2) :
      (k r : ENat) ≤ machineEuclideanPrecisionComplexity V (0 : PlanePoint) r := by
    unfold machineEuclideanPrecisionComplexity
    refine le_iInf fun q => le_iInf fun hq => ?_
    rw [KP_eq_condK, condK]
    refine le_sInf ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, w, rfl, hw⟩ := produces_taggedUnion_iff.mp hp
    have hLen : programLength (natCode i ++ w) = i + 1 + w.length := by
      change (natCode i ++ w).length = _
      rw [List.length_append, length_natCode]
    rw [hLen]
    apply ENat.natCast_le_natCast.mpr
    have hk : k r ≤ 3 := by by_cases h : r = 1 <;> simp [k, h]
    by_cases h₁ : i = 1
    · subst i
      change produces (oneWordMachine (rationalEuclideanVectorCode 2 unitSlopeCoarseCentre))
        w [] (rationalEuclideanVectorCode 2 q) at hw
      obtain ⟨_, hCode⟩ := oneWordMachine_produces.mp hw
      have hq' := congrArg (rationalEuclideanVectorDecode 2) hCode
      simp only [rationalEuclideanVectorDecode_code] at hq'
      rcases hr with rfl | rfl
      · simp [k]
      · rw [hq', unitSlopeCoarseCentre_distance] at hq
        norm_num [dyadicRadius] at hq
    · by_cases h₂ : i = 2
      · omega
      · by_cases h₃ : i = 3
        · omega
        · rw [unitSlopePrefixFamily, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃] at hw
          change rationalEuclideanVectorCode 2 q ∈
            (Part.none : Part BitString) at hw
          exact (Part.notMem_none _ hw).elim
  have hUp₁ : machineEuclideanPrecisionComplexity V (0 : PlanePoint) 1 ≤ 2 := by
    have hNear : dist (rationalEuclideanPoint unitSlopeCoarseCentre) (0 : PlanePoint) <
        dyadicRadius 1 := by rw [unitSlopeCoarseCentre_distance]; norm_num [dyadicRadius]
    refine (iInf_le_of_le unitSlopeCoarseCentre (iInf_le _ hNear)).trans ?_
    have hP : produces (unitSlopePrefixFamily U 1) [] []
        (rationalEuclideanVectorCode 2 unitSlopeCoarseCentre) := by
      simp [unitSlopePrefixFamily, oneWordMachine_produces]
    exact taggedUnion_KP_le_of_produces hP
  have hUp₂ : machineEuclideanPrecisionComplexity V (0 : PlanePoint) 2 ≤ 3 := by
    have hz : rationalEuclideanPoint (0 : Fin 2 → ℚ) = (0 : PlanePoint) := by
      ext i
      simp [rationalEuclideanPoint_apply]
    have hNear : dist (rationalEuclideanPoint (0 : Fin 2 → ℚ)) (0 : PlanePoint) <
        dyadicRadius 2 := by simpa only [hz, dist_self] using dyadicRadius_pos 2
    refine (iInf_le_of_le (0 : Fin 2 → ℚ) (iInf_le _ hNear)).trans ?_
    have hP : produces (unitSlopePrefixFamily U 2) [] []
        (rationalEuclideanVectorCode 2 0) := by
      simp [unitSlopePrefixFamily, oneWordMachine_produces]
    exact taggedUnion_KP_le_of_produces hP
  exact ⟨le_antisymm hUp₁ (hLow 1 (Or.inl rfl)), le_antisymm hUp₂ (hLow 2 (Or.inr rfl))⟩

/-- Counterexample to the first clause of Lemma 19 (lines 620–628) for
an explicitly chosen optimal prefix machine, at the origin and with
`σ = 1/2`, `t = 1`, and `r = 2`. The complexity profile has a unit
increment on the only precision cell of the partition domain. -/
theorem fiedlerStull2408_lemma19_counterexample :
    ∃ U : Map, IsOptimalPrefixConditional U ∧
      machineEuclideanPrecisionComplexity U (0 : PlanePoint) 1 = 2 ∧
      machineEuclideanPrecisionComplexity U (0 : PlanePoint) 2 = 3 ∧
      let f := rinterpolate (fun n => ((machineEuclideanPrecisionComplexity U 0 n).toNat : ℝ))
      ¬ ∃ m : ℕ, Nonempty (Chain (fun a b =>
        Red f a b ∨ Green (fun s => f s / (1 / 2 : ℝ)) 1 a b ∨ Blue f a b) 1 2 m) := by
  obtain ⟨U, hU⟩ := exists_isOptimalPrefixConditional
  let V := taggedUnion (unitSlopePrefixFamily U)
  obtain ⟨h₁, h₂⟩ := unitSlopeMachine_precision U
  refine ⟨V, unitSlopePrefixMachine_optimal U hU, h₁, h₂, ?_⟩
  let F (n : ℕ) : ℝ := (machineEuclideanPrecisionComplexity V (0 : PlanePoint) n).toNat
  have hStep : F (1 + 1) = F 1 + 1 := by
    change ((machineEuclideanPrecisionComplexity V 0 2).toNat : ℝ) =
      ((machineEuclideanPrecisionComplexity V 0 1).toNat : ℝ) + 1
    change machineEuclideanPrecisionComplexity V (0 : PlanePoint) 1 = 2 at h₁
    change machineEuclideanPrecisionComplexity V (0 : PlanePoint) 2 = 3 at h₂
    norm_num [h₁, h₂]
  let f := rinterpolate F
  let Color (a b : ℝ) := Red f a b ∨ Green (fun s => f s / (1 / 2 : ℝ)) 1 a b ∨ Blue f a b
  change ¬ ∃ m : ℕ, Nonempty (Chain (fun a b =>
    Red (rinterpolate F) a b ∨ Green (fun s => rinterpolate F s / (1 / 2 : ℝ)) 1 a b ∨
      Blue (rinterpolate F) a b) 1 2 m)
  have hDegenerate {a b : ℝ} {m : ℕ} (ha : 1 ≤ a) (hb : b ≤ 2) (p : Chain Color a b m) :
      a = b := by
    cases p with
    | nil => rfl
    | cons hab hColor tail =>
      exfalso
      have hEnd := tail.le_of.trans hb
      exact (fiedlerStull2408_lemma19_unitSlope_obstruction F 1 hStep (σ := 1 / 2) (t := 1)
        (by norm_num) (by norm_num) (by simpa only [Nat.cast_one] using ha) hab
        (by simpa only [Nat.cast_one, one_add_one_eq_two] using hEnd)) hColor
  rintro ⟨_, ⟨p⟩⟩
  have hEq : (1 : ℝ) = 2 := hDegenerate le_rfl le_rfl p
  norm_num at hEq

end Kolmogorov.PointToSet
