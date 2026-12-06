/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStull2408GoodPartition
import EffectiveDimension.Distance.PinnedTheorem28DistanceCondition
import EffectiveDimension.Projections.LutzStullSingleScaleChain

/-!
# Fiedler–Stull (arXiv:2408.00889v2), Lemma 25

The distance gains information across a union of doubling yellow pieces.
Minimality of the number of pieces gives a two-step doubling partition,
and the relative precision chain rule pays for the final point using
the coarse point and the mixed-precision distance description.
-/

namespace Kolmogorov.PointToSet

open Set EffectiveDimension.Distance.ProfilePartitionInteger
open scoped BigOperators Computability ENNReal

private abbrev YellowDoublingPartition (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) (p : ℕ → ℝ) :=
  p 0 = a ∧ p m = b ∧ ∀ i < m,
    a ≤ p i ∧ p i ≤ p (i + 1) ∧ p (i + 1) ≤ b ∧
      p (i + 1) ≤ 2 * p i ∧ Yellow f (p i) (p (i + 1))

private theorem yellow_doubling_partition_minimal {f : ℝ → ℝ} {a b : ℝ}
    (h : ∃ m : ℕ, ∃ p : ℕ → ℝ, YellowDoublingPartition f a b m p) :
    ∃ m : ℕ, ∃ p : ℕ → ℝ, YellowDoublingPartition f a b m p ∧
      ∀ j, j + 2 ≤ m → 2 * p j < p (j + 2) := by
  classical
  obtain ⟨p, hp⟩ := Nat.find_spec h
  let m := Nat.find h
  refine ⟨m, p, hp, ?_⟩
  intro j hj
  by_contra! hShort
  let q (i : ℕ) := if i ≤ j then p i else p (i + 1)
  have hq₀ : q 0 = a := by simp [q, hp.1]
  have hq₁ : q (m - 1) = b := by
    simp only [q, ite_eq_right (show ¬ m - 1 ≤ j by omega), show m - 1 + 1 = m by omega]
    exact hp.2.1
  apply Nat.find_min h (show m - 1 < Nat.find h by change m - 1 < m; omega)
  refine ⟨q, hq₀, hq₁, ?_⟩
  intro i hi
  rcases lt_trichotomy i j with hi' | rfl | hi'
  · simpa only [q, ite_eq_left hi'.le, ite_eq_left (show i + 1 ≤ j by omega)] using hp.2.2 i (by omega)
  · simp only [q, ite_eq_left le_rfl, ite_eq_right (show ¬ i + 1 ≤ i by omega)]
    obtain ⟨h₁,h₂,_,_,hY₁⟩ := hp.2.2 i (by omega)
    obtain ⟨_,h₃,h₄,_,hY₂⟩ := hp.2.2 (i + 1) (by omega)
    exact ⟨h₁, h₂.trans h₃, h₄, hShort, yellow_join h₂ hY₁ hY₂⟩
  · simpa only [q, ite_eq_right (not_le_of_gt hi'), ite_eq_right (show ¬ i + 1 ≤ j by omega)] using
      hp.2.2 (i + 1) (by omega)

private def yellow_reconstruction_context (z : BitString) : BitString :=
  pairCode (pairCode (decodeSecond (decodeFirst z)) (decodeSecond z)) []

private theorem yellow_reconstruction_context_computable : Computable yellow_reconstruction_context := by
  have hScalar := decodeSecond_computable.comp decodeFirst_computable
  have hPair := pairCode_computable.comp (hScalar.pair decodeSecond_computable)
  have hAdvice := Computable.const (α := BitString) ([] : BitString)
  have hContext := pairCode_computable.comp (hPair.pair hAdvice)
  exact hContext.of_eq (fun _ => rfl)

private theorem distance_reconstruction_centres (B : Set ℕ) :
    ∃ C : ℕ, ∀ (y : PlanePoint) (d : ℝ) (b m j k : ℕ) (p M : ℕ → ℕ),
      dist ((euclideanPresentation 2).ι j) y < dyadicRadius (p 0) →
      dist ((euclideanPresentation 1).ι k) (euclideanOne d) < dyadicRadius b →
      (∀ i < m, p (i + 1) ≤ b ∧
        stullThreePrecisionComplexity B y d (p (i + 1)) (p (i + 1)) (p i) [] ≤ (M i : ENat)) →
      ∃ l : ℕ, dist ((euclideanPresentation 2).ι l) y < dyadicRadius (p m) ∧
        oraclePrefixComplexityNat B (natBits (euclideanCanonicalIndex 2 l))
          (pairCode (natBits (euclideanCanonicalIndex 2 j))
            (natBits (euclideanCanonicalIndex 1 k))) ≤ (∑ i ∈ Finset.range m, M i) + C * (m + 1) := by
  obtain ⟨c, hc⟩ := oraclePrefixComplexityNat_trans_condition B
  obtain ⟨e, he⟩ := oracle_condition_map_le B yellow_reconstruction_context
    yellow_reconstruction_context_computable
  obtain ⟨f, hf⟩ := oracle_condition_map_le B decodeFirst decodeFirst_computable
  obtain ⟨D, _, hD⟩ := oraclePrefixComplexityNat_self_bound B
  obtain ⟨N, hN⟩ := exists_nat_gt D
  let C := c + e + f + N
  refine ⟨C, ?_⟩
  intro y d b m j k p M hj hk hLocal
  let V := natBits (euclideanCanonicalIndex 1 k)
  let W (l : ℕ) := natBits (euclideanCanonicalIndex 2 l)
  let S := pairCode (W j) V
  let K (l : ℕ) := oraclePrefixComplexityNat B (W l) S
  have hStart : K j ≤ C := by
    have hSelf : oraclePrefixComplexityNat B (W j) (W j) ≤ N :=
      Nat.cast_le.mp ((hD (W j)).trans hN.le)
    have hProj : K j ≤ oraclePrefixComplexityNat B (W j) (W j) + f := by
      simpa only [S, decodeFirst_pairCode] using hf (W j) S
    dsimp only [C]
    omega
  have hRun : ∀ i ≤ m, ∃ l : ℕ, dist ((euclideanPresentation 2).ι l) y < dyadicRadius (p i) ∧
      K l ≤ (∑ n ∈ Finset.range i, M n) + C * (i + 1) := by
    intro i
    induction i with
    | zero =>
        intro _
        exact ⟨j, hj, by simpa only [Finset.range_zero, Finset.sum_empty, Nat.zero_add,
          Nat.mul_one] using hStart⟩
    | succ i ih =>
        intro hi
        have him : i < m := by omega
        obtain ⟨l, hl, hBound⟩ := ih him.le
        obtain ⟨l', hl', hDec⟩ := stullThreePrecisionComplexity_output_at_approximations
          B y d (p (i + 1)) (p (i + 1)) (p i) (M i) [] (hLocal i him).2 l k hl
          (hk.trans_le (dyadicRadius_antitone (hLocal i him).1))
        change oraclePrefixComplexityNat B (W l') (pairCode (pairCode V (W l)) []) ≤ M i at hDec
        have hContext : yellow_reconstruction_context (pairCode S (W l)) =
            pairCode (pairCode V (W l)) [] := by
          simp only [yellow_reconstruction_context, S, decodeFirst_pairCode, decodeSecond_pairCode]
        have hMap := he (W l') (pairCode S (W l))
        rw [hContext] at hMap
        have hStep := hc (W l) (W l') S
        change K l' ≤ K l + oraclePrefixComplexityNat B (W l') (pairCode S (W l)) + c at hStep
        refine ⟨l', hl', ?_⟩
        rw [Finset.sum_range_succ, Nat.mul_succ]
        have hC : c + e ≤ C := by dsimp only [C]; omega
        omega
  exact hRun m le_rfl

private theorem distance_reconstruction_chain_payment
    (B : Set ℕ) (y : PlanePoint) (d : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a b m : ℕ) (p M : ℕ → ℕ), p 0 = a → p m = b →
      (∀ i < m, p (i + 1) ≤ b ∧
        stullThreePrecisionComplexity B y d (p (i + 1)) (p (i + 1)) (p i) [] ≤ (M i : ENat)) →
      (precisionComplexityNat (euclideanPresentation 2) B y (dyadicRadius b) : ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) B y (dyadicRadius a) : ℝ) +
        (conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) B (euclideanOne d) y b a : ℝ) +
        (∑ i ∈ Finset.range m, (M i : ℝ)) + C * ((m : ℝ) + 1) := by
  obtain ⟨c, hc⟩ := euclideanPrecisionComplexity_canonical_attained B 2
  obtain ⟨K, hK⟩ := oracle_string_chain_quantitative B
  obtain ⟨g, hg⟩ := oracle_output_map_le B decodeSecond decodeSecond_computable
  obtain ⟨D, hRun⟩ := distance_reconstruction_centres B
  refine ⟨(D : ℝ) + c + g + 2 * |K|, by positivity, ?_⟩
  intro a b m p M hp₀ hp₁ hLocal
  obtain ⟨j, hj, hjCost⟩ := hc y a
  obtain ⟨k, hk, hkCost⟩ := conditionalPrecisionComplexityNat_output_at_approximation
    1 2 (by decide) (by decide) B (euclideanOne d) y b a j hj
  obtain ⟨l, hl, hBound⟩ := hRun y d b m j k p M (by rw [hp₀]; exact hj) hk hLocal
  let V := natBits (euclideanCanonicalIndex 1 k)
  let W (i : ℕ) := natBits (euclideanCanonicalIndex 2 i)
  let S := pairCode (W j) V
  change oracleComplexity B (W j) ≤
    precisionComplexityNat (euclideanPresentation 2) B y (dyadicRadius a) + c at hjCost
  have hjCost' := (Nat.cast_le (α := ℝ)).mpr hjCost
  push_cast at hjCost'
  change oraclePrefixComplexityNat B V (W j) ≤
    conditionalPrecisionComplexityNat 1 2 (by decide) (by decide) B (euclideanOne d) y b a at hkCost
  have hkCost' := (Nat.cast_le (α := ℝ)).mpr hkCost
  change oraclePrefixComplexityNat B (W l) S ≤ _ at hBound
  have hBound' := (Nat.cast_le (α := ℝ)).mpr hBound
  push_cast at hBound'
  rw [hp₁] at hl
  have hFine := euclideanPrecisionComplexity_le_canonical B 2 y b l hl
  have hProj := hg (pairCode S (W l)) []
  rw [decodeSecond_pairCode] at hProj
  change precisionComplexityNat (euclideanPresentation 2) B y (dyadicRadius b) ≤
    oracleComplexity B (W l) at hFine
  change oracleComplexity B (W l) ≤ oracleComplexity B (pairCode S (W l)) + g at hProj
  have hFine' := (Nat.cast_le (α := ℝ)).mpr (hFine.trans hProj)
  push_cast at hFine'
  have hStart := (hK (W j) V).1
  change (oracleComplexity B S : ℝ) ≤ _ at hStart
  have hPad : 0 ≤ ((c : ℝ) + g + 2 * |K|) * (m : ℝ) := by positivity
  nlinarith only [hFine', hBound', hStart, (hK S (W l)).1, hjCost', hkCost',
    hPad, le_abs_self K]

private theorem bounded_pinned_reconstruction (B : Set ℕ) (y : PlanePoint) (d : ℝ) (T : ℕ) :
    ∃ D : ℕ, ∀ i j : ℕ, j ≤ T →
      stullThreePrecisionComplexity B y d j j i [] ≤ (D : ENat) := by
  obtain ⟨c, hc⟩ := oracle_condition_map_le B (fun _ : BitString => ([] : BitString))
    (Computable.const [])
  let l := euclideanPointIndex y T
  let W := natBits (euclideanCanonicalIndex 2 l)
  refine ⟨oracleComplexity B W + c, ?_⟩
  intro i j hT
  unfold stullThreePrecisionComplexity
  refine iSup_le fun u => iSup_le fun _ => iSup_le fun v => iSup_le fun _ => ?_
  refine iInf_le_of_le l (iInf_le_of_le
    ((euclideanPointIndex_spec y T).trans_le (dyadicRadius_antitone hT)) ?_)
  exact ENat.natCast_le_natCast.mpr (hc W _)

private theorem fs2408_initial_sum (n R : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    (∑ i ∈ Finset.range n, if i < R then D else 0) ≤ (R : ℝ) * D := by
  classical
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have h := Finset.card_le_card (show (Finset.range n).filter (fun i => i < R) ⊆
    Finset.range R from fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
  exact mul_le_mul_of_nonneg_right (by simpa only [Finset.card_range, Nat.cast_le] using h) hD

/-- The local reconstruction estimate for a slope-`σ` yellow piece of
ratio at most two, allowing upward rounding at its endpoints. -/
def YellowDistanceReconstruction (A : Set ℕ) (x y : PlanePoint) (σ : ℝ) : Prop :=
  let f := rinterpolate (pinnedDistancePrecisionProfile A y)
  ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, ∀ a b : ℝ,
    1 ≤ a → a ≤ b → b ≤ 2 * a → R ≤ ⌈b⌉₊ → Yellow (fun s => f s / σ) a b →
    ∃ M : ℕ,
      stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y)
        ⌈b⌉₊ ⌈b⌉₊ ⌈a⌉₊ [] ≤ (M : ENat) ∧
      (M : ℝ) ≤ f b - f a - σ * (b - a) + δ * (⌈b⌉₊ : ℕ)

/-- Local reconstruction on doubling yellow pieces gives distance growth
on their union by telescoping the increments of the point profile.
Fiedler–Stull, 2309.11701 Lemma 27 and 2408.00889 Lemma 25. -/
theorem fiedlerStull_yellow_distance_growth (A : Set ℕ) (x y : PlanePoint)
    {σ : ℝ} (hσ : 0 < σ) (hRetain : PinnedConditionC4 A x y)
    (hLocalYellow : YellowDistanceReconstruction A x y σ) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ a b : ℝ, 1 ≤ a → a ≤ b → (R : ℝ) ≤ b →
      (∃ m : ℕ, ∃ p : ℕ → ℝ, p 0 = a ∧ p m = b ∧ ∀ i < m,
        a ≤ p i ∧ p i ≤ p (i + 1) ∧ p (i + 1) ≤ b ∧ p (i + 1) ≤ 2 * p i ∧
          Yellow (fun s => rinterpolate (pinnedDistancePrecisionProfile A y) s / σ) (p i) (p (i + 1))) →
      σ * (b - a) - ε * b ≤ pinned28DistanceSelf A x y ⌈b⌉₊ ⌈a⌉₊ := by
  intro ε hε
  let B := oracleJoin A (pointOracle x)
  let F := pinnedDistancePrecisionProfile A y
  let f := rinterpolate F
  let g : ℝ → ℝ := fun s => f s / σ
  let δ := ε / 64
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨H, hH, hPay⟩ := distance_reconstruction_chain_payment B y (dist x y)
  obtain ⟨R₀, hPiece⟩ := hLocalYellow (δ / 2) (by positivity)
  obtain ⟨P, hP, hRound⟩ := fiedlerStull2408_profile_ceil_error A y
  obtain ⟨N, hN⟩ := eventually_logarithmic_precision_bound H (δ / 2) (by positivity)
  let T := max R₀ N
  obtain ⟨D, hD⟩ := bounded_pinned_reconstruction B y (dist x y) T
  obtain ⟨c₁, hc₁, R₁, hR₁⟩ := hRetain
  obtain ⟨c₂, hc₂, hMap⟩ := pinned28DistanceConditionMap_proved A x y
  obtain ⟨c₃, hc₃⟩ := precisionComplexityNat_le_of_turing (d := 2) A B (oracle_joins _ _)
  let E := c₁ + c₂ + P + c₃ + H + (2 * (T : ℝ)) * ((D : ℝ) + H) + σ
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  obtain ⟨R₂, hR₂⟩ := eventually_logarithmic_precision_bound E δ hδ
  refine ⟨max R₁ R₂, ?_⟩
  intro a b ha hab hb hY
  let i := ⌈a⌉₊
  let j := ⌈b⌉₊
  let V := finiteFibreAllowance j
  have ha0 : 0 ≤ a := by linarith only [ha]
  have hb0 := ha0.trans hab
  have hbj : b ≤ (j : ℝ) := Nat.le_ceil b
  have hj2 : (j : ℝ) ≤ 2 * b := by
    linarith only [Nat.ceil_lt_add_one hb0, ha, hab]
  have hRj : max R₁ R₂ ≤ j := by exact_mod_cast (hb.trans hbj)
  have hij : i ≤ j := Nat.ceil_mono hab
  have hV : V = finiteConditionedLog j + 1 := rfl
  have hVone : 1 ≤ V := by rw [hV]; linarith only [finiteConditionedLog_one_le j]
  have hVnonneg : 0 ≤ V := by linarith only [hVone]
  have hBudget := hR₂ j (le_of_max_le_right hRj)
  change E * finiteConditionedLog j + E ≤ δ * (j : ℝ) at hBudget
  have hEV : E * V ≤ δ * (j : ℝ) := by rw [hV, mul_add, mul_one]; exact hBudget
  have hδb : δ * (j : ℝ) ≤ ε * b := by
    have h := mul_le_mul_of_nonneg_left hj2 hδ.le
    dsimp only [δ] at h ⊢
    nlinarith only [h, mul_nonneg hε.le hb0]
  rcases eq_or_lt_of_le hij with hEq | hlt
  · have hLen : b - a ≤ 1 := by
      have h := Nat.ceil_lt_add_one ha0
      change (i : ℝ) < a + 1 at h
      rw [hEq] at h
      linarith only [h, hbj]
    have hσV : σ ≤ E * V := by
      calc
        σ ≤ E := by
          dsimp only [E]
          have hTail : 0 ≤ 2 * (T : ℝ) * ((D : ℝ) + H) := by positivity
          linarith only [hc₁, hc₂, hP, hH, Nat.cast_nonneg (α := ℝ) c₃, hTail]
        _ ≤ E * V := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hVone hE
    have hS : 0 ≤ pinned28DistanceSelf A x y j i := by unfold pinned28DistanceSelf; positivity
    have hσLen := mul_le_mul_of_nonneg_left hLen hσ.le
    change σ * (b - a) - ε * b ≤ pinned28DistanceSelf A x y j i
    nlinarith only [hσLen, hσV, hEV, hδb, hS]
  obtain ⟨m, p, hp, hDouble⟩ := yellow_doubling_partition_minimal (f := g) hY
  let q (i : ℕ) := ⌈p i⌉₊
  let w (i : ℕ) := f (p (i + 1)) - f (p i) - σ * (p (i + 1) - p i)
  have hScore (i : ℕ) (hi : i < m) : 0 ≤ w i := by
    obtain ⟨_, hab', _, _, hy⟩ := hp.2.2 i hi
    have h := hy (show p (i + 1) ∈ Icc (p i) (p (i + 1)) from ⟨hab', le_rfl⟩)
    have heq (u : ℝ) : g u - u = (f u - σ * u) / σ := by
      dsimp only [g]
      apply (eq_div_iff hσ.ne').2
      rw [sub_mul, div_mul_cancel₀ _ hσ.ne']
      ring
    change g (p i) - p i ≤ g (p (i + 1)) - p (i + 1) at h
    rw [heq, heq] at h
    have h' := (div_le_div_iff_of_pos_right hσ).mp h
    dsimp only [w]
    linarith only [h']
  have hIndex : ∀ n ≤ m, (n : ℝ) ≤ 2 * p n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases n with _ | n
      · rw [hp.1]
        norm_num
        linarith only [ha]
      · rcases n with _ | n
        · have h := (hp.2.2 0 (by omega)).2.1
          rw [hp.1] at h
          norm_num
          linarith only [ha, h]
        · have h₁ := ih n (by omega) (by omega)
          have h₂ := (hDouble n (by omega)).le
          have h₃ := (hp.2.2 n (by omega)).1
          push_cast
          linarith only [ha, h₁, h₂, h₃]
  have hLocal (n : ℕ) (hn : n < m) : ∃ M : ℕ,
      stullThreePrecisionComplexity B y (dist x y) (q (n + 1)) (q (n + 1)) (q n) [] ≤ (M : ENat) ∧
      (M : ℝ) + H ≤ w n + δ * (q (n + 1) : ℝ) +
        (if n < 2 * T then (D : ℝ) + H else 0) := by
    obtain ⟨hₐ, hab', _, hb', hc⟩ := hp.2.2 n hn
    let v := q n
    let u := q (n + 1)
    have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
    have hδu := mul_nonneg hδ.le hu0
    have hpos_a : 1 ≤ p n := ha.trans hₐ
    by_cases hSmall : u ≤ T
    · have hT : (u : ℝ) ≤ T := by exact_mod_cast hSmall
      have hu := (Nat.le_ceil (p (n + 1))).trans hT
      have hi' := hIndex (n + 1) (by omega)
      have hIdx : n < 2 * T := by
        have h : (n : ℝ) + 1 ≤ 2 * T := by push_cast at hi'; linarith only [hi', hu]
        exact_mod_cast (show (n : ℝ) < 2 * (T : ℝ) by linarith only [h])
      refine ⟨D, hD v u hSmall, ?_⟩
      rw [ite_eq_left hIdx]
      linarith only [hScore n hn, hδu]
    · have hLarge := (lt_of_not_ge hSmall).le
      have hR₀ : R₀ ≤ u := (le_max_left R₀ N).trans hLarge
      have hN' : N ≤ u := (le_max_right R₀ N).trans hLarge
      have hLog := hN u hN'
      change H * finiteConditionedLog u + H ≤ δ / 2 * (u : ℝ) at hLog
      let allowance := finiteFibreAllowance u
      have huL : allowance = finiteConditionedLog u + 1 := rfl
      have hLA : 1 ≤ allowance := by rw [huL]; linarith only [finiteConditionedLog_one_le u]
      have hLog' : H * allowance ≤ δ / 2 * (u : ℝ) := by
        rw [huL, mul_add, mul_one]
        exact hLog
      have hPayH : H ≤ H * allowance := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hLA hH
      obtain ⟨M, hDec, hCost⟩ :=
        hPiece (p n) (p (n + 1)) hpos_a hab' hb' hR₀ hc
      refine ⟨M, hDec, ?_⟩
      have hIte : 0 ≤ (if n < 2 * T then (D : ℝ) + H else 0) := by split <;> positivity
      change (M : ℝ) ≤ w n + δ / 2 * (u : ℝ) at hCost
      change (M : ℝ) + H ≤ w n + δ * (u : ℝ) + _
      nlinarith only [hCost, hPayH, hLog', hIte]
  classical
  let M (n : ℕ) := if hn : n < m then Classical.choose (hLocal n hn) else 0
  have hM (n : ℕ) (hn : n < m) :
      stullThreePrecisionComplexity B y (dist x y) (q (n + 1)) (q (n + 1)) (q n) [] ≤
        (M n : ENat) ∧
      (M n : ℝ) + H ≤ w n + δ * (q (n + 1) : ℝ) +
        (if n < 2 * T then (D : ℝ) + H else 0) := by
    simp only [M, dite_eq_left hn]
    exact Classical.choose_spec (hLocal n hn)
  have hq₀ : q 0 = i := by simp only [q, hp.1, i]
  have hq₁ : q m = j := by simp only [q, hp.2.1, j]
  have hOut := hPay i j m q M hq₀ hq₁ (fun n hn =>
    ⟨Nat.ceil_le.mpr ((hp.2.2 n hn).2.2.1.trans hbj), (hM n hn).1⟩)
  have hRounding := Finset.sum_le_sum (s := Finset.range m) (fun n hn =>
    (hM n (Finset.mem_range.mp hn)).2)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at hRounding
  have hScoreSum : ∀ n, (∑ k ∈ Finset.range n, w k) = f (p n) - f (p 0) - σ * (p n - p 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; dsimp only [w]; ring
  rw [hScoreSum m, hp.1, hp.2.1] at hRounding
  have hSmallSum := fs2408_initial_sum m (2 * T) ((D : ℝ) + H) (by positivity)
  push_cast at hSmallSum
  have hreal : ∑ n ∈ Finset.range m, p (n + 1) ≤ 4 * b :=
    fs2408_good_endpoint_sum p m b hb0 hp.2.1 (fun n hn =>
      ⟨by linarith only [ha, (hp.2.2 n hn).1], (hp.2.2 n hn).2.1, (hp.2.2 n hn).2.2.1⟩)
      (fun n hn => (hDouble n hn).le)
  have hCeil : ∑ n ∈ Finset.range m, (q (n + 1) : ℝ) ≤ 8 * b := by
    have h := Finset.sum_le_sum (s := Finset.range m) (fun n hn => show (q (n + 1) : ℝ) ≤
      2 * p (n + 1) from by
        obtain ⟨h₁, h₂, _, _, _⟩ := hp.2.2 n (Finset.mem_range.mp hn)
        have h := Nat.ceil_lt_add_one (show 0 ≤ p (n + 1) by linarith only [ha, h₁, h₂])
        change (q (n + 1) : ℝ) < p (n + 1) + 1 at h
        linarith only [h, ha, h₁, h₂])
    rw [← Finset.mul_sum] at h
    linarith only [h, hreal]
  have hRet := hR₁ j (le_of_max_le_left hRj)
  have hMono := hc₃ y i
  have hApprox₀ := (hRound a ha0).2
  have hApprox₁ := (hRound b hb0).1
  let K (u : ℕ) : ℝ := (precisionComplexityNat (euclideanPresentation 2) B y (dyadicRadius u) : ℝ)
  change F j ≤ K j + c₁ * finiteConditionedLog j + c₁ at hRet
  have hOracle : K i ≤ F i + (c₃ : ℝ) := by
    dsimp only [K, F, pinnedDistancePrecisionProfile]
    exact_mod_cast hMono
  change F i - f a ≤ P * finiteFibreAllowance i at hApprox₀
  have haR := hApprox₀.trans (mul_le_mul_of_nonneg_left
    (add_le_add (stullLocal_log_mono i j hij) (le_rfl (a := (1 : ℝ)))) hP)
  change F i - f a ≤ P * V at haR
  change 0 ≤ F j - f b at hApprox₁
  change K j ≤ K i + pinned28DistanceOnPoint A x y j i +
    (∑ n ∈ Finset.range m, (M n : ℝ)) + H * ((m : ℝ) + 1) at hOut
  have hDistance := hMap j i hlt
  change pinned28DistanceOnPoint A x y j i ≤
    pinned28DistanceSelf A x y j i + (c₂ * finiteConditionedLog j + c₂) at hDistance
  have hConst := mul_le_mul_of_nonneg_left hVone
    (show 0 ≤ (c₃ : ℝ) + H + 2 * (T : ℝ) * ((D : ℝ) + H) by positivity)
  change ((c₃ : ℝ) + H + 2 * (T : ℝ) * ((D : ℝ) + H)) * 1 ≤
    ((c₃ : ℝ) + H + 2 * (T : ℝ) * ((D : ℝ) + H)) * V at hConst
  rw [hV] at hConst
  have hσV := mul_nonneg hσ.le hVnonneg
  have hGrowthPayment : σ * (b - a) ≤ pinned28DistanceSelf A x y j i +
      δ * (∑ n ∈ Finset.range m, (q (n + 1) : ℝ)) + δ * (j : ℝ) := by
    dsimp only [E] at hEV
    rw [hV] at hEV hσV haR
    nlinarith only [hOut, hRounding, hSmallSum, hRet, hOracle, haR, hApprox₁, hDistance, hConst,
      hEV, hσV]
  have hεq := mul_le_mul_of_nonneg_left hCeil hδ.le
  have hεj := mul_le_mul_of_nonneg_left hj2 hδ.le
  dsimp only [δ] at hGrowthPayment hεq hεj
  have hεb := mul_nonneg hε.le hb0
  change _ ≤ pinned28DistanceSelf A x y j i
  nlinarith only [hGrowthPayment, hεq, hεj, hεb]

/-- The direction condition of §4 gives the local slope-`σ` yellow
reconstruction estimate. -/
theorem fiedlerStull2408_yellow_distance_reconstruction
    (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y) {σ : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hC4 : FiedlerStull2408C4 A σ x y) :
    YellowDistanceReconstruction A x y σ := by
  change ∀ δ : ℝ, 0 < δ → _
  intro δ hδ
  let F := pinnedDistancePrecisionProfile A y
  let f := rinterpolate F
  let g : ℝ → ℝ := fun s => f s / σ
  obtain ⟨R₀, hPiece⟩ := fs2408_pinned_piece A x y hxy hσ hσ1 hC4 (δ / 2) (by positivity)
  obtain ⟨P, hP, hRound⟩ := fiedlerStull2408_profile_ceil_error A y
  obtain ⟨U, hU, hUpper⟩ := finiteFibre_self_chain_lower A y
  obtain ⟨R₁, hR₁⟩ := eventually_logarithmic_precision_bound (P + U) (δ / 2) (by positivity)
  refine ⟨max R₀ R₁, ?_⟩
  intro a b ha hab hd hR hy
  let v := ⌈a⌉₊
  let u := ⌈b⌉₊
  let V := finiteFibreAllowance u
  have hv := Nat.ceil_mono hab
  obtain ⟨M, hDec, hCost⟩ := hPiece a b ha hab hd (le_of_max_le_left hR) (Or.inl hy)
  refine ⟨M, hDec, ?_⟩
  have hlog := hR₁ u (le_of_max_le_right hR)
  have hBudget : (P + U) * V ≤ δ / 2 * (u : ℝ) := by
    change (P + U) * (finiteConditionedLog u + 1) ≤ _
    rw [mul_add, mul_one]
    exact hlog
  have hV : 0 ≤ V := by
    change 0 ≤ finiteConditionedLog u + 1
    linarith only [finiteConditionedLog_one_le u]
  have hScore : 0 ≤ f b - f a - σ * (b - a) := by
    have heq (s : ℝ) : g s - s = (f s - σ * s) / σ := by
      dsimp only [g]
      apply (eq_div_iff hσ.ne').2
      rw [sub_mul, div_mul_cancel₀ _ hσ.ne']
      ring
    have h := hy (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
    change g a - a ≤ g b - b at h
    rw [heq, heq] at h
    linarith only [(div_le_div_iff_of_pos_right hσ).mp h]
  have hCharge : fiedlerStull2408PartitionCharge A y σ a b ≤
      f b - f a - σ * (b - a) + (P + U) * V := by
    classical
    unfold fiedlerStull2408PartitionCharge
    by_cases ht : Teal g a b
    · rw [ite_eq_left ht]
      linarith only [hScore, mul_nonneg (add_nonneg hP hU) hV]
    · rw [ite_eq_right ht]
      refine (min_le_left _ _).trans ?_
      have ht₁ := (hRound b (by linarith only [ha, hab])).2
      have ht₂ := (hRound a (by linarith only [ha])).1
      have ht₃ := hUpper v u hv
      change F u - f b ≤ P * V at ht₁
      change 0 ≤ F v - f a at ht₂
      change F v + finiteFibreConditionCost A y y u v ≤ F u + U * V at ht₃
      nlinarith only [ht₁, ht₂, ht₃]
  change (M : ℝ) ≤ f b - f a - σ * (b - a) + δ * (u : ℝ)
  nlinarith only [hCharge, hCost, hBudget]

/-- Lemma 25 (lines 991–1001), for every sufficiently large right endpoint.
The yellow interval can be any real interval admitting a finite cover by
successive doubling yellow pieces. Condition (C3) supplies retention and
condition (C4) supplies the direction estimates. -/
theorem fiedlerStull2408_lemma25 (A : Set ℕ) (x y : PlanePoint) (hxy : x ≠ y)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hRetain : PinnedConditionC4 A x y) (hC4 : FiedlerStull2408C4 A σ x y) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ a b : ℝ, 1 ≤ a → a ≤ b → (R : ℝ) ≤ b →
      (∃ m : ℕ, ∃ p : ℕ → ℝ, p 0 = a ∧ p m = b ∧ ∀ i < m,
        a ≤ p i ∧ p i ≤ p (i + 1) ∧ p (i + 1) ≤ b ∧ p (i + 1) ≤ 2 * p i ∧
          Yellow (fun s => rinterpolate (pinnedDistancePrecisionProfile A y) s / σ) (p i) (p (i + 1))) →
      σ * (b - a) - ε * b ≤ pinned28DistanceSelf A x y ⌈b⌉₊ ⌈a⌉₊ :=
  fiedlerStull_yellow_distance_growth A x y hσ hRetain
    (fiedlerStull2408_yellow_distance_reconstruction A x y hxy hσ hσ1 hC4)

end Kolmogorov.PointToSet
