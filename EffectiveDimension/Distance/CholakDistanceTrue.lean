/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakDistanceCounting
import EffectiveDimension.Distance.CholakProjectionFailure
import EffectiveDimension.Projections.OracleRankLength

/-!
# The true centre for the distance problem

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 3, repaired form. Fix
the target `x`, the pin `y` and the oracle `A`, and put `O = A ⊕ y`. A
failure of the half-information estimate at `(r, s)` gives a short program
relative to `O` from the precision-`s` grid word of `ρ = |x - y|` to its
precision-`r` grid word. Through the distance stencil this program admits the
grid word of `x` at the true centre `trueCentre y r`. Every finite part of
the true row, and every crowded true bin, transfers to a finite prefix of
`O` whose centre is the true centre.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped Computability

noncomputable section

/-! ## Failure gives a short distance program -/

theorem failure_program_D (A : Set ℕ) (y x : PlanePoint) (ε : ℚ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r s : ℕ, s ≤ r →
      ¬ MixedHalfAt A y x (dist x y) ε r s →
      ∃ π : BitString, pCode (dist x y) r ∈
          optimalOraclePrefix (oracleJoin A (pointOracle y)) (π, pCode (dist x y) s) ∧
        (π.length : ℝ) ≤ (oraclePrefixComplexityNat A (xCode x r) (xCode x s) : ℝ) / 2 -
          (ε : ℝ) * r + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  set O := oracleJoin A (pointOracle y)
  obtain ⟨C₁, hC₁, h₁⟩ := conditionalGrid_mixed_equiv 1 1 (by decide) (by decide) O
  obtain ⟨C₂, hC₂, h₂⟩ := conditionalGrid_mixed_equiv 2 2 (by decide) (by decide) A
  refine ⟨C₁ + C₂, by positivity, fun r s hs hfail => ?_⟩
  set p := dist x y
  obtain ⟨π, hπ, hlen⟩ := exists_program_eq O (pCode p r) (pCode p s)
  refine ⟨π, hπ, ?_⟩
  unfold MixedHalfAt at hfail
  rw [not_le] at hfail
  obtain ⟨-, a1⟩ := h₁ (euclideanOne p) (euclideanOne p) r s
  obtain ⟨b1, -⟩ := h₂ x x r s
  have hmax : ((max r s : ℕ) : ℝ) = r := by rw [max_eq_left hs]
  rw [hmax] at a1 b1
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hlenR : (π.length : ℝ) =
      (oraclePrefixComplexityNat O (pCode p r) (pCode p s) : ℝ) := by exact_mod_cast hlen
  change (oraclePrefixComplexityNat O (pCode p r) (pCode p s) : ℝ) ≤ _ at a1
  change _ ≤ (oraclePrefixComplexityNat A (xCode x r) (xCode x s) : ℝ) + _ + _ at b1
  have hm1 : 0 ≤ C₁ * Real.logb 2 ((r : ℝ) + 2) := mul_nonneg hC₁ hL
  have hm2 : 0 ≤ C₂ * Real.logb 2 ((r : ℝ) + 2) := mul_nonneg hC₂ hL
  rw [hlenR]
  nlinarith

/-! ## The distance stencil at the true centre -/

theorem dist_le_of_coord_le {p q : PlanePoint} {η : ℝ} (h : ∀ i, |p i - q i| ≤ η) :
    dist p q ≤ 2 * η := by
  have hη : 0 ≤ η := (abs_nonneg _).trans (h 0)
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  rw [Real.sqrt_le_left (by positivity)]
  have h0 := sq_le_sq' (abs_le.mp (h 0)).1 (abs_le.mp (h 0)).2
  have h1 := sq_le_sq' (abs_le.mp (h 1)).1 (abs_le.mp (h 1)).2
  rw [sq_abs, sq_abs]
  nlinarith

theorem realDyadicGrid_dist_le (x : PlanePoint) (t : ℕ) :
    dist (rationalEuclideanPoint (realDyadicGrid x t)) x ≤ 2 / 2 ^ t := by
  have h : ∀ i, |(rationalEuclideanPoint (realDyadicGrid x t)) i - x i| ≤ 1 / 2 ^ t := by
    intro i
    obtain ⟨h1, h2⟩ := realDyadicFloor_error (x i) t
    rw [dyadicRadius_eq] at h2
    rw [rationalEuclideanPoint_apply, abs_sub_comm]
    change |(x i : ℝ) - (realDyadicFloor (x i) t : ℚ)| ≤ _
    rw [abs_of_nonneg h1]
    exact h2.le
  calc _ ≤ 2 * (1 / 2 ^ t) := dist_le_of_coord_le h
    _ = 2 / 2 ^ t := by ring

theorem trueCentre_dist_le (y : PlanePoint) (r : ℕ) :
    dist (rationalEuclideanPoint (trueCentre y r)) y ≤ 4 / 2 ^ r := by
  have h : ∀ i, |(rationalEuclideanPoint (trueCentre y r)) i - y i| ≤ 2 / 2 ^ r := fun i =>
    (trueCentre_close y r i).le
  calc _ ≤ 2 * (2 / 2 ^ r) := dist_le_of_coord_le h
    _ = 4 / 2 ^ r := by ring

/-- The distance is close to the rational distance from the true centre to a
grid floor of the target. -/
theorem rdist_trueCentre_close (y x : PlanePoint) {r s t : ℕ} (_hs : s ≤ r) (_ht : t ≤ r) :
    |dist x y - (rdist t (trueCentre y r) (realDyadicGrid x s) : ℝ)| ≤
      1 / 2 ^ t + 2 / 2 ^ s + 4 / 2 ^ r := by
  have h1 := rdist_close t (trueCentre y r) (realDyadicGrid x s)
  have h2 := realDyadicGrid_dist_le x s
  have h3 := trueCentre_dist_le y r
  set g := rationalEuclideanPoint (realDyadicGrid x s)
  set v := rationalEuclideanPoint (trueCentre y r)
  have h4 : |dist x y - dist g v| ≤ dist g x + dist v y := by
    have a := dist_triangle x g y
    have b := dist_triangle g v y
    have c := dist_triangle g x v
    have d := dist_triangle x y v
    rw [dist_comm x g] at a
    rw [dist_comm y v] at d
    rw [abs_le]; constructor <;> linarith
  rw [abs_sub_comm] at h1
  have := abs_sub_le (dist x y) (dist g v) (rdist t (trueCentre y r) (realDyadicGrid x s) : ℝ)
  linarith

theorem condCodeD_eq_pCode (p : ℝ) (v g : Q2) (s K₀ : ℕ)
    (hpy : |p - ((rdist s v (grid g s) : ℚ) : ℝ)| ≤ ((K₀ : ℝ) - 1) / (2 : ℝ) ^ s) :
    ∃ a : ℕ, a ≤ 2 * K₀ ∧ condCodeD s K₀ v g a = pCode p s := by
  obtain ⟨a, ha, hfl⟩ := floor_stencil p _ s K₀ hpy
  refine ⟨a, ha, ?_⟩
  unfold condCodeD pCode
  congr 1
  funext j
  show condValueD s K₀ v g a = realDyadicFloor p s
  unfold condValueD rationalDyadicFloor realDyadicFloor
  have hc : ⌊rdist s v (grid g s) * (2 : ℚ) ^ s⌋ =
      ⌊((rdist s v (grid g s) : ℚ) : ℝ) * 2 ^ s⌋ := by
    rw [← Rat.floor_cast (α := ℝ)]
    push_cast; rfl
  rw [hc, hfl]
  push_cast
  ring

/-- The grid word of `x` lies in the true row of any parameters that allow
the failing program and the grid complexities of `x`. -/
theorem xCode_trueRowD (A : Set ℕ) (y x : PlanePoint) (a₀ : Q2) (wA : ℚ) {r s : ℕ}
    (hs : s ≤ r) (hbox : BoxOK a₀ wA (realDyadicGrid x r)) (π : BitString)
    (hπ : pCode (dist x y) r ∈
      optimalOraclePrefix (oracleJoin A (pointOracle y)) (π, pCode (dist x y) s))
    {a : BitString} (h0 : param a 0 = r) (h1 : param a 1 = s)
    (h3 : oracleComplexity A (xCode x r) ≤ param a 3)
    (h4 : oracleComplexity A (xCode x s) ≤ param a 4) (h5 : π.length ≤ param a 5) :
    TrueRowRelD A (oracleJoin A (pointOracle y)) (trueCentre y) 8 8 a₀ wA a (xCode x r) := by
  have hg : vdec (xCode x r) = realDyadicGrid x r := vdec_vcode _
  refine ⟨⟨xCode_XRel A x hs h0 h1 h3 h4, by rw [hg]; exact hbox⟩, ?_⟩
  rw [h0, h1, hg]
  have hgs : grid (realDyadicGrid x r) s = realDyadicGrid x s :=
    rationalDyadicGrid_realDyadicGrid x hs
  have hP : (2 : ℝ) ^ s ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hs
  have hrs : (4 : ℝ) / 2 ^ r ≤ 4 / 2 ^ s := div_le_div_of_nonneg_left (by norm_num)
    (by positivity) hP
  obtain ⟨i, hi, hcode⟩ := condCodeD_eq_pCode (dist x y) (trueCentre y r) (realDyadicGrid x r)
    s 8 (by
      rw [hgs]
      have h := rdist_trueCentre_close y x hs hs
      have e : ((8 : ℕ) : ℝ) - 1 = 7 := by norm_num
      rw [e]
      have : (7 : ℝ) / 2 ^ s = 1 / 2 ^ s + 2 / 2 ^ s + 4 / 2 ^ s := by ring
      linarith)
  refine ⟨i, π, ⟨hi, h5⟩, pCode (dist x y) r, by rw [hcode]; exact hπ, ?_⟩
  rw [outValue_pCode]
  have hp := rdist_trueCentre_close y x (le_refl r) (le_refl r)
  obtain ⟨f1, f2⟩ := realDyadicFloor_error (dist x y) r
  rw [dyadicRadius_eq] at f2
  have hreal : |((realDyadicFloor (dist x y) r : ℚ) : ℝ) -
      ((rdist r (trueCentre y r) (realDyadicGrid x r) : ℚ) : ℝ)| ≤
      ((((8 : ℕ) : ℚ) / (2 : ℚ) ^ r : ℚ) : ℝ) := by
    push_cast
    have := abs_sub_le ((realDyadicFloor (dist x y) r : ℚ) : ℝ) (dist x y)
      ((rdist r (trueCentre y r) (realDyadicGrid x r) : ℚ) : ℝ)
    rw [abs_sub_comm ((realDyadicFloor (dist x y) r : ℚ) : ℝ) (dist x y), abs_of_nonneg f1] at this
    have : (8 : ℝ) / 2 ^ r = 1 / 2 ^ r + (1 / 2 ^ r + 2 / 2 ^ r + 4 / 2 ^ r) := by ring
    linarith
  have := Rat.cast_le (K := ℝ).mp (by push_cast at hreal ⊢; exact hreal :
    ((|realDyadicFloor (dist x y) r - rdist r (trueCentre y r) (realDyadicGrid x r)| : ℚ) : ℝ) ≤
      ((((8 : ℕ) : ℚ) / (2 : ℚ) ^ r : ℚ) : ℝ))
  exact this

/-! ## Ranks with a short key -/

/-- Ranking in a uniformly enumerable relation costs the complexity of the key,
not its length, plus the logarithm of a section bound. -/
theorem exists_oracleComplexity_le_key_rank (A : Set ℕ) (P : BitString → BitString → Prop)
    (hP : UniformlyREIn A P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a w : BitString), P a w → ∀ (J : ℕ) (S : BitString → Finset BitString),
      (∀ a' z, P a' z → z ∈ S a') → (S a).card < 2 ^ J →
      (oracleComplexity A w : ℝ) ≤ oracleComplexity A a + J + 2 * Real.logb 2 ((J : ℝ) + 1) + C := by
  obtain ⟨c₁, hc₁⟩ := oracleComplexity_le_framed_enumRank A P hP
  have hpc : Computable (fun xs : List BitString => pairCode xs.headI xs.tail.headI) := by
    have h1 : Computable (fun xs : List BitString => xs.headI) := Primrec.list_headI.to_comp
    have h2 : Computable (fun xs : List BitString => xs.tail.headI) :=
      Primrec.list_headI.to_comp.comp Primrec.list_tail.to_comp
    exact pairCode_computable.comp (h1.pair h2)
  obtain ⟨c₂, hc₂⟩ := oracle_tuple_bounds_composition A 2
    (fun xs => Part.some (pairCode xs.headI xs.tail.headI)) hpc.partrec.partrecIn
  obtain ⟨cn, hcn0, hcn⟩ := complexity_natBits_le A
  refine ⟨c₁ + c₂ + cn, by positivity, fun a w hw J S hS hJ => ?_⟩
  set k := enumRank A P hP a w
  have hr : k ≤ (S a).card :=
    enumRank_le_card A P hP id S hS (fun _ _ _ _ _ he => he) a w hw
  have h1 : oracleComplexity A w ≤ oracleComplexity A (pairCode a (natBits k)) + c₁ :=
    hc₁ a w hw
  have h2 := hc₂ [a, natBits k] (pairCode a (natBits k)) rfl (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
  have h3 := hcn k J (lt_of_le_of_lt hr hJ)
  have e : (oracleComplexity A w : ℝ) ≤ oracleComplexity A a + oracleComplexity A (natBits k) +
      c₂ + c₁ := by
    have : oracleComplexity A w ≤ oracleComplexity A a + oracleComplexity A (natBits k) + c₂ + c₁ :=
      by omega
    exact_mod_cast this
  linarith

/-! ## Transfer to a prefix of the joined oracle -/

/-- Some finite prefix of the joined oracle admits every target of a finite
part of the true row, and its centre is the true centre. -/
theorem exists_prefix_trueRowD_subset (A : Set ℕ) (y : PlanePoint)
    (Φ : List ℕ × ℕ →. ℕ)
    (hmono : ∀ w w' : List ℕ, w <+: w' → ∀ n v, v ∈ Φ (w, n) → v ∈ Φ (w', n))
    (huse : ∀ n v, v ∈ mapToNatFun (optimalOraclePrefix (oracleJoin A (pointOracle y))) n →
      ∃ u, v ∈ Φ (oraclePrefix (oracleIndicator (oracleJoin A (pointOracle y))) u, n))
    (K₀ B : ℕ) (a₀ : Q2) (wA : ℚ) (a : BitString) (T : Finset BitString)
    (hT : ∀ z ∈ T, TrueRowRelD A (oracleJoin A (pointOracle y)) (trueCentre y) K₀ B a₀ wA a z) :
    ∃ u, centreOf (param a 0)
        (oraclePrefix (oracleIndicator (oracleJoin A (pointOracle y))) u) =
          trueCentre y (param a 0) ∧
      ∀ z ∈ T, RowRelD A Φ K₀ B a₀ wA
        (rowKey a (oraclePrefix (oracleIndicator (oracleJoin A (pointOracle y))) u)) z := by
  classical
  set O := oracleJoin A (pointOracle y)
  set r := param a 0
  have hwit : ∀ z ∈ T, ∃ i : ℕ, ∃ π : BitString, (i ≤ 2 * K₀ ∧ π.length ≤ param a 5) ∧
      ∃ out ∈ optimalOraclePrefix O (π, condCodeD (param a 1) K₀ (trueCentre y r) (vdec z) i),
        |outValue out - rdist r (trueCentre y r) (vdec z)| ≤ (B : ℚ) / (2 : ℚ) ^ r :=
    fun z hz => (hT z hz).2
  choose! I PI hIPI OUT hOUT hclose using hwit
  let code : BitString → ℕ × ℕ := fun z =>
    (Encodable.encode (PI z, condCodeD (param a 1) K₀ (trueCentre y r) (vdec z) (I z)),
      Encodable.encode (OUT z))
  have hF : ∀ p ∈ T.image code, ∃ u, p.2 ∈ Φ (oraclePrefix (oracleIndicator O) u, p.1) := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    exact huse _ _ (mem_mapToNatFun_of_mem _ _ _ _ (hOUT z hz))
  obtain ⟨u, hu₀, hu⟩ := exists_common_prefix Φ hmono (T.image code) hF
    (centreBitPosition r (euclideanPointIndex y r) + 1)
  have hcentre : centreOf r (oraclePrefix (oracleIndicator O) u) = trueCentre y r :=
    centreOf_oraclePrefix A y r u (by omega)
  refine ⟨u, hcentre, fun z hz => ?_⟩
  rw [RowRelD_rowKey]
  refine ⟨(hT z hz).1, I z, PI z, hIPI z hz, OUT z, ?_, ?_⟩
  · rw [hcentre]
    exact mem_stringOp_of_mem Φ _ _ _ _ (hu (code z) (Finset.mem_image_of_mem code hz))
  · rw [hcentre]
    exact hclose z hz

/-- A crowded true row transfers to the row of a finite prefix of the joined
oracle whose centre is the true centre. -/
theorem exists_prefix_crowdedRow (A : Set ℕ) (y : PlanePoint)
    (Φ : List ℕ × ℕ →. ℕ) (hΦ : Partrec Φ)
    (hmono : ∀ w w' : List ℕ, w <+: w' → ∀ n v, v ∈ Φ (w, n) → v ∈ Φ (w', n))
    (huse : ∀ n v, v ∈ mapToNatFun (optimalOraclePrefix (oracleJoin A (pointOracle y))) n →
      ∃ u, v ∈ Φ (oraclePrefix (oracleIndicator (oracleJoin A (pointOracle y))) u, n))
    (hAO : TuringReducible (charOracle A) (charOracle (oracleJoin A (pointOracle y))))
    (hvO : ComputableIn {charOracle (oracleJoin A (pointOracle y))} (trueCentre y))
    (K₀ B : ℕ) (i : Fin 2) (a₀ : Q2) (wA : ℚ) (a : BitString)
    (htrue : ∃ n, 2 ^ param a 9 ≤ (enumerationPrefix (trueCrowdEnum A (oracleJoin A (pointOracle y))
      hAO (trueCentre y) hvO K₀ B i a₀ wA a) n).length) :
    ∃ w : List ℕ, centreOf (param a 0) w = trueCentre y (param a 0) ∧
      CrowdedRow A Φ hΦ K₀ B i a₀ wA (rowKey a w) := by
  classical
  set O := oracleJoin A (pointOracle y)
  set S := (TrueRowRelD_finite A O (trueCentre y) K₀ B a₀ wA a).toFinset
  obtain ⟨u, hcent, hrow⟩ := exists_prefix_trueRowD_subset A y Φ hmono huse K₀ B a₀ wA a S
    (fun z hz => (TrueRowRelD_finite A O (trueCentre y) K₀ B a₀ wA a).mem_toFinset.mp hz)
  set w := oraclePrefix (oracleIndicator O) u
  refine ⟨w, hcent, ?_⟩
  obtain ⟨n, hn⟩ := htrue
  set LC := enumerationPrefix (trueCrowdEnum A O hAO (trueCentre y) hvO K₀ B i a₀ wA a) n
  have hLCnd : LC.Nodup := enumerationPrefix_nodup_section O _ _ _ _
  have hk1 : decodeFirst (rowKey a w) = a := by simp [rowKey, decodeFirst_pairCode]
  -- each true crowded label is crowded at `w`
  have hcrowd : ∀ c ∈ LC, CrowdRel A Φ hΦ K₀ B i a₀ wA (rowKey a w) c := by
    intro c hc
    obtain ⟨hcan, m, hm⟩ := mem_enumerationPrefix_section O _ _ _ _ hc
    set LB := enumerationPrefix (trueBinEnum A O hAO (trueCentre y) hvO K₀ B i a₀ wA
      (pairCode a c)) m
    have hLBnd : LB.Nodup := enumerationPrefix_nodup_section O _ _ _ _
    have hbin : ∀ z ∈ LB.toFinset, BinRel A Φ K₀ B i a₀ wA (binKey (rowKey a w) c) z := by
      intro z hz
      have h := mem_enumerationPrefix_section O _ _ _ _ (List.mem_toFinset.mp hz)
      rw [← hcan, TrueBinRel_pairCode] at h
      obtain ⟨hzr, hlab⟩ := h
      have hzS : z ∈ S := (TrueRowRelD_finite A O (trueCentre y) K₀ B a₀ wA a).mem_toFinset.mpr hzr
      rw [BinRel_binKey', hk1]
      refine ⟨hrow z hzS, ?_⟩
      have hk2 : wdec (decodeSecond (rowKey a w)) = w := by
        simp [rowKey, decodeSecond_pairCode, wdec_wcode]
      rw [hk2, hcent, hlab]
    obtain ⟨m', hm'⟩ := exists_enumerationPrefix_card_le A (BinRel A Φ K₀ B i a₀ wA)
      (uniformlyREIn_BinRel A Φ hΦ K₀ B i a₀ wA) (binKey (rowKey a w) c) LB.toFinset hbin
    refine ⟨hcan, m', ?_⟩
    have e6 : param (decodeFirst (decodeFirst (binKey (rowKey a w) c))) 6 = param a 6 := by
      simp [binKey, rowKey, decodeFirst_pairCode]
    have e6' : param (decodeFirst (pairCode a c)) 6 = param a 6 := by
      simp [decodeFirst_pairCode]
    rw [e6]
    rw [e6'] at hm
    rw [List.toFinset_card_of_nodup hLBnd] at hm'
    exact hm.trans hm'
  obtain ⟨n', hn'⟩ := exists_enumerationPrefix_card_le A (CrowdRel A Φ hΦ K₀ B i a₀ wA)
    (uniformlyREIn_CrowdRel A Φ hΦ K₀ B i a₀ wA) (rowKey a w) LC.toFinset
    (fun c hc => hcrowd c (List.mem_toFinset.mp hc))
  refine ⟨n', ?_⟩
  rw [hk1]
  rw [List.toFinset_card_of_nodup hLCnd] at hn'
  exact hn.trans hn'

end

end Kolmogorov.PointToSet.Cholak
