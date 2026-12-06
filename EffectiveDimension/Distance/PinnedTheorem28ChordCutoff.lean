/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedTheorem28ChordSign
import EffectiveDimension.Distance.PinnedTheorem28Chord

namespace Kolmogorov.PointToSet

open scoped Computability

noncomputable section

private def signedTurn (s : Bool) (v : PlanePoint) : PlanePoint :=
  if s then -planarRotation v else planarRotation v

private theorem signedTurn_dist (s : Bool) (v w : PlanePoint) :
    dist (signedTurn s v) (signedTurn s w) = dist v w := by
  cases s
  · simp only [signedTurn, Bool.false_eq_true, ite_false, dist_eq_norm, ← planarRotation_sub,
      planarRotation_norm]
  · simp only [signedTurn, ite_true, dist_eq_norm]
    rw [show -planarRotation v - -planarRotation w = -(planarRotation v - planarRotation w) by abel,
      norm_neg, ← planarRotation_sub, planarRotation_norm]

private theorem signedTurn_inv (s : Bool) (v : PlanePoint) :
    signedTurn (!s) (signedTurn s v) = v := by
  apply PiLp.ext
  intro i
  cases s <;> fin_cases i <;> simp [signedTurn, planarRotation]

private def signedTurnQ (s : Bool) (q : Fin 2 → ℚ) : Fin 2 → ℚ :=
  if s then ![q 1, -q 0] else ![-q 1, q 0]

private theorem signedTurnQ_computable (s : Bool) :
    Computable (signedTurnQ s) := by
  have eval (i : Fin 2) : Computable (fun q : Fin 2 → ℚ => q i) :=
    Computable.fin_app.comp Computable.id (Computable.const i)
  apply computable_rational_coordinates
  intro i
  cases s <;> fin_cases i
  · simpa [signedTurnQ] using ComputableReals.computable_ratNeg.comp (eval 1)
  · simpa [signedTurnQ] using eval 0
  · simpa [signedTurnQ] using eval 1
  · simpa [signedTurnQ] using ComputableReals.computable_ratNeg.comp (eval 0)

private def signedTurnIndex (s : Bool) (i : ℕ) : ℕ :=
  @Encodable.encode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _)
    (signedTurnQ s ((@Encodable.decode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _) i).getD 0))

private theorem signedTurnIndex_computable (s : Bool) :
    Computable (signedTurnIndex s) :=
  Computable.encode.comp ((signedTurnQ_computable s).comp
    (Computable.option_getD Computable.decode (Computable.const 0)))

private theorem signedTurnIndex_center (s : Bool) (i : ℕ) :
    (euclideanPresentation 2).ι (signedTurnIndex s i) =
      signedTurn s ((euclideanPresentation 2).ι i) := by
  apply PiLp.ext
  intro j
  cases s <;> fin_cases j <;>
    simp [signedTurnIndex, signedTurnQ, signedTurn, planarRotation, euclideanPresentation]

private theorem signedTurnIndex_cost (A : Set ℕ) (s : Bool) :
    ∃ c : ℕ, ∀ i : ℕ,
      oracleNatComplexity A (signedTurnIndex s i) ≤ oracleNatComplexity A i + c := by
  have h : Computable (fun w : BitString => natBits (signedTurnIndex s (decodeBits w))) :=
    natBits_computable.comp ((signedTurnIndex_computable s).comp decodeBits_computable)
  obtain ⟨c, hc⟩ := oracle_output_map_le A _ h
  refine ⟨c, fun i => ?_⟩
  simpa [oracleNatComplexity, oracleComplexity, natBits, decodeBits_natBits] using hc (natBits i) []

private theorem pointK_le_center (A : Set ℕ) (v : PlanePoint) (r i : ℕ)
    (hi : dist ((euclideanPresentation 2).ι i) v < dyadicRadius r) :
    pinned28PointK A v r ≤ (oracleNatComplexity A i : ℝ) := by
  have h : precisionComplexity (euclideanPresentation 2) A v (dyadicRadius r) ≤
      (oracleNatComplexity A i : ENat) :=
    iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  change (precisionComplexityNat (euclideanPresentation 2) A v (dyadicRadius r) : ℝ) ≤ _
  exact_mod_cast (ENat.toNat_le_toNat h (ENat.natCast_ne_top _)).trans_eq
    (ENat.toNat_natCast _)

private theorem signedTurn_prefix_lower (A : Set ℕ) (w : PlanePoint) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (s : Bool) (v : PlanePoint) (u : ℕ),
      dist v (signedTurn s w) ≤ dyadicRadius (u + 1) →
      pinned28PointK A w u ≤ pinned28PointK A v (u + 1) + c := by
  obtain ⟨c0, h0⟩ := signedTurnIndex_cost A false
  obtain ⟨c1, h1⟩ := signedTurnIndex_cost A true
  refine ⟨(max c0 c1 : ℕ), by positivity, ?_⟩
  intro s v u hd
  obtain ⟨i, hi, hk⟩ := staticPointDimensions_attained
    (euclideanPresentation 2) A v (dyadicRadius (u + 1)) (dyadicRadius_pos _)
  have hrad : 2 * dyadicRadius (u + 1) = dyadicRadius u := by
    simp [dyadicRadius, pow_succ, mul_comm]
  have hclose : dist ((euclideanPresentation 2).ι (signedTurnIndex (!s) i)) w <
      dyadicRadius u := by
    rw [signedTurnIndex_center, ← signedTurn_inv s w, signedTurn_dist]
    have ht := dist_triangle ((euclideanPresentation 2).ι i) v (signedTurn s w)
    linarith only [ht, hi, hd, hrad]
  have hmin : pinned28PointK A v (u + 1) = (oracleNatComplexity A i : ℝ) := by
    simp [pinned28PointK, precisionComplexityNat, hk]
  have hcost : oracleNatComplexity A (signedTurnIndex (!s) i) ≤
      oracleNatComplexity A i + max c0 c1 := by
    cases s
    · exact (h1 i).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (h0 i).trans (Nat.add_le_add_left (le_max_left _ _) _)
  rw [hmin]
  exact (pointK_le_center A w u _ hclose).trans (by exact_mod_cast hcost)
/-- C2 transfers to the oriented chord for the entire prefix ending a
fixed number of bits before the annular index. The fixed loss depends
only on the pin-radius, and the single logarithmic coefficient is
chosen before the chord. Both signs are handled by finite programs. -/
theorem pinned28ChordPrefix_of_C2
    (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    (hc2 : PinnedConditionC2 A x y) :
    ∃ k C : ℕ, 0 < C ∧
      ∀ (z : PlanePoint) (hyz : y ≠ z) (_heq : dist x y = dist x z)
        (r : ℕ) (hsmall : dist y z < 1) (hr : dyadicRadius r ≤ dist y z),
        let t := pinnedChordDyadicPrecision y z hyz r hsmall hr
        ∀ u : ℕ, u ≤ t - k →
          (u : ℝ) - (C : ℝ) * Real.logb 2 ((u : ℝ) + 2) ≤
            pinned28PointK (oracleJoin A (pointOracle x)) (pinnedChordDirection y z) u := by
  let J := oracleJoin A (pointOracle x)
  let w := pinnedRadialDirection x y
  obtain ⟨b, hb, h2⟩ := hc2
  obtain ⟨c, hc, hturn⟩ := signedTurn_prefix_lower J w
  have hpow :
      Filter.Tendsto dyadicRadius Filter.atTop (nhds (0 : ℝ)) := by
    change Filter.Tendsto (fun i : ℕ => (2 : ℝ)⁻¹ ^ i) Filter.atTop (nhds 0)
    exact
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (2 : ℝ)⁻¹ by norm_num) (show (2 : ℝ)⁻¹ < 1 by norm_num))
  have hevent : ∀ᶠ i in Filter.atTop, dyadicRadius i < dist x y :=
    hpow.eventually (gt_mem_nhds (dist_pos.mpr hxy))
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp hevent
  obtain ⟨C, hC⟩ := exists_nat_gt (1 + 2 * b + c)
  have hCpos : 0 < C := by
    have hh : (0 : ℝ) < C := by linarith only [hC, hb, hc]
    exact_mod_cast hh
  refine ⟨k, C, hCpos, ?_⟩
  intro z hyz heq r hsmall hr t u hu
  let v := pinnedChordDirection y z
  let L := Real.logb 2 ((u : ℝ) + 2)
  have hL : 1 ≤ L := by
    rw [← Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by linarith only [Nat.cast_nonneg (α := ℝ) u])
  have hCL : 0 ≤ (C : ℝ) * L := mul_nonneg (by positivity) (by linarith only [hL])
  by_cases hu0 : u = 0
  · subst u
    have hnat : 0 ≤ pinned28PointK J v 0 := by unfold pinned28PointK; positivity
    change ((0 : ℕ) : ℝ) - (C : ℝ) * L ≤ pinned28PointK J v 0
    norm_cast
    linarith only [hCL, hnat]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu0
  have hut : n + 1 + k ≤ t := by omega
  have hsplit : dyadicRadius (n + 1 + k) = dyadicRadius (n + 1) * dyadicRadius k := by
    simp [dyadicRadius, pow_add]
  have hd : dist y z / dist x y ≤ dyadicRadius (n + 1) := by
    apply (div_le_iff₀ (dist_pos.mpr hxy)).mpr
    calc
      dist y z ≤ dyadicRadius t := (pinnedChordDyadicPrecision_spec y z hyz r hsmall hr).2.2
      _ ≤ dyadicRadius (n + 1 + k) := dyadicRadius_antitone hut
      _ = dyadicRadius (n + 1) * dyadicRadius k := hsplit
      _ ≤ dyadicRadius (n + 1) * dist x y :=
        mul_le_mul_of_nonneg_left (hk k le_rfl).le (dyadicRadius_pos _).le
  have hs : ∃ s : Bool, dist v (signedTurn s w) ≤ dyadicRadius (n + 1) := by
    rcases pinnedChordDirection_signedQuarterTurn x y z hxy hyz heq with h | h
    · exact ⟨false, h.trans hd⟩
    · exact ⟨true, h.trans hd⟩
  obtain ⟨s, hs⟩ := hs
  have htr := hturn s v n hs
  have h2n := (abs_le.mp (h2 n)).1
  change -(b * Real.logb 2 ((n : ℝ) + 2) + b) ≤
      pinned28PointK J w n - (n : ℝ) at h2n
  have hlog : Real.logb 2 ((n : ℝ) + 2) ≤ L :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (by dsimp [L]; push_cast; linarith)
  have hlogb := mul_le_mul_of_nonneg_left hlog hb
  have hscale := mul_le_mul_of_nonneg_left hL (show 0 ≤ 1 + b + c by positivity)
  have hCe := mul_le_mul_of_nonneg_right hC.le (show 0 ≤ L by linarith only [hL])
  change ((n + 1 : ℕ) : ℝ) - (C : ℝ) * L ≤ pinned28PointK J v (n + 1)
  push_cast
  linarith only [htr, h2n, hlogb, hscale, hCe]

/-- Slope-`σ` form of `pinned28ChordPrefix_of_C2` (Fiedler–Stull, 2408.00889, (C2)):
a lower bound `σ u - O(log u)` for the radial direction transfers to the oriented
chord for the prefix ending a fixed number of bits before the annular index. -/
theorem pinned28ChordPrefix_of_slope
    (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y) {σ : ℝ} (hσ1 : σ ≤ 1)
    (hc2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      σ * (r : ℝ) - C * Real.logb 2 ((r : ℝ) + 2) - C ≤
        (precisionComplexityNat (euclideanPresentation 2) (oracleJoin A (pointOracle x))
          (pinnedRadialDirection x y) (dyadicRadius r) : ℝ)) :
    ∃ k C : ℕ, 0 < C ∧
      ∀ (z : PlanePoint) (hyz : y ≠ z) (_heq : dist x y = dist x z)
        (r : ℕ) (hsmall : dist y z < 1) (hr : dyadicRadius r ≤ dist y z),
        let t := pinnedChordDyadicPrecision y z hyz r hsmall hr
        ∀ u : ℕ, u ≤ t - k →
          σ * (u : ℝ) - (C : ℝ) * Real.logb 2 ((u : ℝ) + 2) ≤
            pinned28PointK (oracleJoin A (pointOracle x)) (pinnedChordDirection y z) u := by
  let J := oracleJoin A (pointOracle x)
  let w := pinnedRadialDirection x y
  obtain ⟨b, hb, h2⟩ := hc2
  obtain ⟨c, hc, hturn⟩ := signedTurn_prefix_lower J w
  have hpow :
      Filter.Tendsto dyadicRadius Filter.atTop (nhds (0 : ℝ)) := by
    change Filter.Tendsto (fun i : ℕ => (2 : ℝ)⁻¹ ^ i) Filter.atTop (nhds 0)
    exact
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (2 : ℝ)⁻¹ by norm_num) (show (2 : ℝ)⁻¹ < 1 by norm_num))
  have hevent : ∀ᶠ i in Filter.atTop, dyadicRadius i < dist x y :=
    hpow.eventually (gt_mem_nhds (dist_pos.mpr hxy))
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp hevent
  obtain ⟨C, hC⟩ := exists_nat_gt (1 + 2 * b + c)
  have hCpos : 0 < C := by
    have hh : (0 : ℝ) < C := by linarith only [hC, hb, hc]
    exact_mod_cast hh
  refine ⟨k, C, hCpos, ?_⟩
  intro z hyz heq r hsmall hr t u hu
  let v := pinnedChordDirection y z
  let L := Real.logb 2 ((u : ℝ) + 2)
  have hL : 1 ≤ L := by
    rw [← Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by linarith only [Nat.cast_nonneg (α := ℝ) u])
  have hCL : 0 ≤ (C : ℝ) * L := mul_nonneg (by positivity) (by linarith only [hL])
  by_cases hu0 : u = 0
  · subst u
    have hnat : 0 ≤ pinned28PointK J v 0 := by unfold pinned28PointK; positivity
    change σ * ((0 : ℕ) : ℝ) - (C : ℝ) * L ≤ pinned28PointK J v 0
    norm_cast
    simp only [mul_zero, zero_sub]
    linarith only [hCL, hnat]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu0
  have hut : n + 1 + k ≤ t := by omega
  have hsplit : dyadicRadius (n + 1 + k) = dyadicRadius (n + 1) * dyadicRadius k := by
    simp [dyadicRadius, pow_add]
  have hd : dist y z / dist x y ≤ dyadicRadius (n + 1) := by
    apply (div_le_iff₀ (dist_pos.mpr hxy)).mpr
    calc
      dist y z ≤ dyadicRadius t := (pinnedChordDyadicPrecision_spec y z hyz r hsmall hr).2.2
      _ ≤ dyadicRadius (n + 1 + k) := dyadicRadius_antitone hut
      _ = dyadicRadius (n + 1) * dyadicRadius k := hsplit
      _ ≤ dyadicRadius (n + 1) * dist x y :=
        mul_le_mul_of_nonneg_left (hk k le_rfl).le (dyadicRadius_pos _).le
  have hs : ∃ s : Bool, dist v (signedTurn s w) ≤ dyadicRadius (n + 1) := by
    rcases pinnedChordDirection_signedQuarterTurn x y z hxy hyz heq with h | h
    · exact ⟨false, h.trans hd⟩
    · exact ⟨true, h.trans hd⟩
  obtain ⟨s, hs⟩ := hs
  have htr := hturn s v n hs
  have h2n := h2 n
  change σ * (n : ℝ) - b * Real.logb 2 ((n : ℝ) + 2) - b ≤ pinned28PointK J w n at h2n
  have hlog : Real.logb 2 ((n : ℝ) + 2) ≤ L :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (by dsimp [L]; push_cast; linarith)
  have hlogb := mul_le_mul_of_nonneg_left hlog hb
  have hscale := mul_le_mul_of_nonneg_left hL (show 0 ≤ 1 + b + c by positivity)
  have hCe := mul_le_mul_of_nonneg_right hC.le (show 0 ≤ L by linarith only [hL])
  change σ * ((n + 1 : ℕ) : ℝ) - (C : ℝ) * L ≤ pinned28PointK J v (n + 1)
  push_cast
  linarith only [htr, h2n, hlogb, hscale, hCe, hσ1]

end

end Kolmogorov.PointToSet
