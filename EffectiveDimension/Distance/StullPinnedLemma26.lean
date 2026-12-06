/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.StullPinnedLemmas23and24

/-!
# Stull, pinned distances, Lemma 26 (good-partition sum)

Stull, "Pinned Distance Sets Using Effective Dimension" (arXiv:2207.12501v2), Section 4.2.
A partition `{[a_i, a_{i+1}]}_{i<k}` of `[1, r]` is good if

* (G1) every piece is yellow or teal for `f(s) = K_s(y)`;
* (G2) `a_{i+1} ≤ 2 a_i`;
* (G3) as printed, `a_{i+2} > a_i`.

**Lemma 26.** For a good partition,
`K^x_r(y | ‖x - y‖) ≤ εr + Σ_{i ∈ Bad} (K_{a_{i+1}, a_i}(y | y) - (a_{i+1} - a_i))`,
where `Bad` is the set of pieces that are not teal.

Two repairs to the printed statement:

* The printed (G3) holds for every strictly increasing endpoint list, and the error sum
  `Σ ε a_{i+1}` is then `Θ(εr²)` for the unit partition. The proof of Lemma 27 produces the
  doubling form; we use its terminal-capped version `min(2a_i, r) ≤ a_{i+2}`, which is what
  the greedy integer construction satisfies (`pinnedGoodPartitionEndpoint_two_step`).
* The lemma is stated without hypotheses but uses the standing assumptions D1–D3 of the proof
  of Theorem 22 (through Corollary 25). We carry them; only `x ≠ y` and D3 are used.

The statement is "for every positive rational `ε` and every sufficiently large `r`, for every
good partition of `[1, r]`". Everything is relativized to a base oracle `A`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open scoped BigOperators

/-- Endpoint sum of a capped-doubling partition: `Σ_{i<k} a_{i+1} ≤ 5r`. -/
theorem goodPartition_endpoint_sum_le_five (b : ℕ → ℕ) (k r : ℕ) (hk : b k = r)
    (hinc : ∀ i < k, b i < b (i + 1))
    (hG3 : ∀ i, i + 2 ≤ k → min (2 * b i) r ≤ b (i + 2)) :
    ∑ i ∈ Finset.range k, b (i + 1) ≤ 5 * r := by
  have hmono : ∀ i j, i ≤ j → j ≤ k → b i ≤ b j := by
    intro i j hij hjk
    induction j with
    | zero => have : i = 0 := by omega
              subst this; exact le_rfl
    | succ j ih =>
        rcases Nat.eq_or_lt_of_le hij with h | h
        · rw [h]
        · exact le_trans (ih (by omega) (by omega)) (hinc j (by omega)).le
  have hlt : ∀ j, j < k → b j < r := by
    intro j hj
    rw [← hk]
    exact lt_of_lt_of_le (hinc j hj) (hmono (j + 1) k (by omega) le_rfl)
  have h2 : ∀ i, i + 3 ≤ k → 2 * b i ≤ b (i + 2) := by
    intro i hi
    have hg := hG3 i (by omega)
    have hr := hlt (i + 2) (by omega)
    omega
  let T : ℕ → ℕ := fun n => ∑ i ∈ Finset.range n, b (i + 1)
  have hT : ∀ n, T (n + 1) = T n + b (n + 1) := fun n => Finset.sum_range_succ _ _
  have hclaim : ∀ i, i + 2 ≤ k → T (i + 1) ≤ 2 * b (i + 1) + 2 * b i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      match i, ih, hi with
      | 0, _, _ =>
          have : T 1 = b 1 := by simp [T]
          show T 1 ≤ 2 * b 1 + 2 * b 0
          omega
      | 1, _, _ =>
          have h1 : T 2 = b 1 + b 2 := by simp [T, Finset.sum_range_succ]
          show T 2 ≤ 2 * b 2 + 2 * b 1
          omega
      | (j + 2), ih, hi =>
          have hprev : T (j + 1) ≤ 2 * b (j + 1) + 2 * b j := ih j (by omega) (by omega)
          have e1 : T (j + 2) = T (j + 1) + b (j + 2) := hT (j + 1)
          have e2 : T (j + 3) = T (j + 2) + b (j + 3) := hT (j + 2)
          have d1 : 2 * b j ≤ b (j + 2) := h2 j (by omega)
          have d2 : 2 * b (j + 1) ≤ b (j + 3) := h2 (j + 1) (by omega)
          show T (j + 3) ≤ 2 * b (j + 3) + 2 * b (j + 2)
          omega
  change T k ≤ 5 * r
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · interval_cases k
    · simp [T]
    · have : T 1 = b 1 := by simp [T]
      omega
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hc : T (m + 1) ≤ 2 * b (m + 1) + 2 * b m := hclaim m le_rfl
    have e : T (m + 2) = T (m + 1) + b (m + 2) := hT (m + 1)
    have hb1 : b (m + 1) ≤ r := (hlt (m + 1) (by omega)).le
    have hb0 : b m ≤ r := (hlt m (by omega)).le
    omega

/-- Bounded output precision gives bounded conditional complexity, uniformly in the
condition precision. -/
theorem pinnedDistance_conditional_bounded_low_scales
    (B : Set ℕ) (y : PlanePoint) (d : ℝ) (N : ℕ) :
    ∃ D : ℕ, ∀ a r : ℕ, a ≤ N →
      conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
        B y (euclideanOne d) a r ≤ D := by
  obtain ⟨c, hc⟩ :=
    oracle_condition_map_le B (fun _ : BitString => ([] : BitString))
      (Computable.const [])
  let i := euclideanPointIndex y N
  let w := natBits (euclideanCanonicalIndex 2 i)
  refine ⟨oracleComplexity B w + c, ?_⟩
  intro a r ha
  apply conditionalPrecisionComplexityNat_le_of_approximants
    2 1 (by decide) (by decide) B y (euclideanOne d) a r
  intro j hj
  refine ⟨i, lt_of_lt_of_le (euclideanPointIndex_spec y N)
    (dyadicRadius_antitone ha), ?_⟩
  exact hc w (natBits (euclideanCanonicalIndex 1 j))

private theorem sum_ite_lt_le (k R : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∑ j ∈ Finset.range k, (if j < R then c else 0) ≤ R * c := by
  have h : ∀ k, ∑ j ∈ Finset.range k, (if j < R then c else 0) = (min k R : ℕ) * c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        by_cases hk : k < R
        · rw [ite_eq_left hk, min_eq_left (by omega : k + 1 ≤ R), min_eq_left hk.le]
          push_cast; ring
        · rw [ite_eq_right hk, min_eq_right (by omega : R ≤ k + 1), min_eq_right (by omega : R ≤ k)]
          ring
  rw [h]
  have : ((min k R : ℕ) : ℝ) ≤ R := by exact_mod_cast min_le_right k R
  nlinarith

open Classical in
/-- **Stull (2022), Lemma 26** with the repaired (G3) and the standing hypotheses D1–D3. -/
theorem stull_pinned_lemma26 (A : Set ℕ) (x y : PlanePoint) (C : ℕ)
    (h : PinnedDistanceTheorem22Hypotheses A x y C) :
    ∀ ε : ℚ, 0 < ε → ∃ R : ℕ, ∀ (r k : ℕ) (a : ℕ → ℕ), R ≤ r →
      a 0 = 1 → a k = r → (∀ i < k, a i < a (i + 1)) →
      (∀ i < k, PinnedDistanceYellowInterval (pinnedDistancePrecisionProfile A y) (a i) (a (i + 1)) ∨
        PinnedDistanceTealInterval (pinnedDistancePrecisionProfile A y) (a i) (a (i + 1))) →
      (∀ i < k, a (i + 1) ≤ 2 * a i) →
      (∀ i, i + 2 ≤ k → min (2 * a i) r ≤ a (i + 2)) →
      (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
          (oracleJoin A (pointOracle x)) y (euclideanOne (dist x y)) r r : ℝ) ≤
        (ε : ℝ) * r +
          ∑ i ∈ (Finset.range k).filter
              (fun i => ¬ PinnedDistanceTealInterval (pinnedDistancePrecisionProfile A y)
                (a i) (a (i + 1))),
            ((conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y
                (a (i + 1)) (a i) : ℝ) - ((a (i + 1) : ℝ) - a i)) := by
  intro ε hε
  have hε₀ : (0 : ℝ) < ε := by exact_mod_cast hε
  let B := oracleJoin A (pointOracle x)
  let F := pinnedDistancePrecisionProfile A y
  let ε' : ℚ := ε / 20
  have hε' : 0 < ε' := by dsimp [ε']; positivity
  have hε'r : ((ε' : ℚ) : ℝ) = (ε : ℝ) / 20 := by dsimp [ε']; push_cast; ring
  obtain ⟨R25, h25⟩ := stull_pinned_corollary25 A x y C h ε' hε'
  obtain ⟨cL, hL⟩ := precisionComplexity_le_coarse_add_conditional 2 (by norm_num) A
  obtain ⟨cc, hcc⟩ := pinnedDistance_conditional_le_coarse_add_threePrecision B
  let c₁ : ℝ := (oracleComplexity B ([] : BitString) : ℝ) + cc
  have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; positivity
  have hcL : 0 ≤ |cL| := abs_nonneg cL
  obtain ⟨R₁, hR₁⟩ := exists_nat_gt ((|cL| + c₁) / ((ε : ℝ) / 20))
  let R := max R25 R₁
  obtain ⟨D, hD⟩ := pinnedDistance_conditional_bounded_low_scales B y (dist x y) R
  obtain ⟨R₂, hR₂⟩ := exists_nat_gt ((D + R * (|cL| + c₁)) / ((ε : ℝ) / 2))
  refine ⟨max R R₂, ?_⟩
  intro r k a hr ha0 hak hinc hG1 hG2 hG3
  have hRr : R ≤ r := le_trans (le_max_left _ _) hr
  have hR₂r : R₂ ≤ r := le_trans (le_max_right _ _) hr
  -- basic facts on the endpoints
  have hmono : ∀ i j, i ≤ j → j ≤ k → a i ≤ a j := by
    intro i j hij hjk
    induction j with
    | zero => have : i = 0 := by omega
              subst this; exact le_rfl
    | succ j ih =>
        rcases Nat.eq_or_lt_of_le hij with h | h
        · rw [h]
        · exact le_trans (ih (by omega) (by omega)) (hinc j (by omega)).le
  have hge : ∀ j, j ≤ k → j + 1 ≤ a j := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih => have := hinc j (by omega); have := ih (by omega); omega
  have hle_r : ∀ j, j ≤ k → a j ≤ r := fun j hj => hak ▸ hmono j k hj le_rfl
  have hRε : |cL| + c₁ ≤ (ε : ℝ) / 20 * R := by
    have h1 : (|cL| + c₁) / ((ε : ℝ) / 20) < R₁ := hR₁
    have h2 : (R₁ : ℝ) ≤ R := by exact_mod_cast le_max_right R25 R₁
    have h3 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (ε : ℝ) / 20)).1 h1
    nlinarith
  let Kyy : ℕ → ℕ → ℝ := fun u v =>
    (conditionalPrecisionComplexityNat 2 2 (by decide) (by decide) A y y u v : ℝ)
  let X : ℕ → ℝ := fun u =>
    (conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
      B y (euclideanOne (dist x y)) u r : ℝ)
  let bad : ℕ → ℝ := fun j =>
    if PinnedDistanceTealInterval F (a j) (a (j + 1)) then 0
    else Kyy (a (j + 1)) (a j) - ((a (j + 1) : ℝ) - a j)
  let hfun : ℕ → ℝ := fun j =>
    bad j + (if j < R then |cL| + c₁ else 0) + 2 * ((ε : ℝ) / 20) * a (j + 1)
  -- the yellow lower bound
  have hyellow_low : ∀ j < k, ¬ PinnedDistanceTealInterval F (a j) (a (j + 1)) →
      -|cL| ≤ Kyy (a (j + 1)) (a j) - ((a (j + 1) : ℝ) - a j) := by
    intro j hj hnt
    have hY := (hG1 j hj).resolve_right hnt
    have hy := hY.2 (a (j + 1)) (hinc j hj).le le_rfl
    have hc := hL y (a (j + 1)) (a j)
    simp only [pinnedDistancePrecisionProfile] at hy
    dsimp only [Kyy]
    linarith [le_abs_self cL]
  have hpos : ∀ j < k, 0 ≤ hfun j := by
    intro j hj
    have ha1 : (0 : ℝ) ≤ a (j + 1) := Nat.cast_nonneg _
    have hεa : 0 ≤ 2 * ((ε : ℝ) / 20) * a (j + 1) := by positivity
    dsimp only [hfun, bad]
    by_cases ht : PinnedDistanceTealInterval F (a j) (a (j + 1))
    · rw [ite_eq_left ht]
      by_cases hjR : j < R
      · rw [ite_eq_left hjR]; linarith
      · rw [ite_eq_right hjR]; linarith
    · rw [ite_eq_right ht]
      have hlow := hyellow_low j hj ht
      by_cases hjR : j < R
      · rw [ite_eq_left hjR]; linarith
      · rw [ite_eq_right hjR]
        have hRa : (R : ℝ) ≤ a (j + 1) := by
          have := hge (j + 1) (by omega)
          exact_mod_cast (show R ≤ a (j + 1) by omega)
        have : (ε : ℝ) / 20 * R ≤ (ε : ℝ) / 20 * a (j + 1) :=
          mul_le_mul_of_nonneg_left hRa (by positivity)
        linarith
  -- telescoping
  have hR1pos : 1 ≤ R := by
    have h0 : (0 : ℝ) < R₁ := lt_of_le_of_lt (by positivity) hR₁
    have h1 : 0 < R₁ := by exact_mod_cast h0
    exact le_trans h1 (le_max_right _ _)
  have hmain : ∀ i, i ≤ k → X (a i) ≤ D + ∑ j ∈ Finset.range i, hfun j := by
    intro i
    induction i with
    | zero =>
        intro _
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        dsimp only [X]
        rw [ha0]
        exact_mod_cast hD 1 r (by omega)
    | succ i ih =>
        intro hi
        have hik : i < k := by omega
        have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range (i + 1), hfun j :=
          Finset.sum_nonneg (fun j hj => hpos j (by
            have := Finset.mem_range.mp hj; omega))
        by_cases hsmall : a (i + 1) ≤ R
        · have hX : X (a (i + 1)) ≤ D := by
            dsimp only [X]; exact_mod_cast hD (a (i + 1)) r hsmall
          linarith
        · push Not at hsmall
          have hprev := ih hik.le
          rw [Finset.sum_range_succ]
          have hR25 : R25 ≤ a (i + 1) := by
            have : R25 ≤ R := le_max_left _ _
            omega
          obtain ⟨hYc, hTc⟩ :=
            h25 (a i) (a (i + 1)) (hinc i hik).le (hG2 i hik) hR25
          have hbr : a (i + 1) ≤ r := hle_r (i + 1) hi
          have hRa : (R : ℝ) ≤ a (i + 1) := by exact_mod_cast hsmall.le
          have hεR : (ε : ℝ) / 20 * R ≤ (ε : ℝ) / 20 * a (i + 1) :=
            mul_le_mul_of_nonneg_left hRa (by positivity)
          have hite : c₁ ≤ (if i < R then |cL| + c₁ else 0) + (ε : ℝ) / 20 * a (i + 1) := by
            by_cases hiR : i < R
            · rw [ite_eq_left hiR]
              have : (0 : ℝ) ≤ (ε : ℝ) / 20 * a (i + 1) := by positivity
              linarith
            · rw [ite_eq_right hiR]; linarith
          by_cases ht : PinnedDistanceTealInterval F (a i) (a (i + 1))
          · have h3 := hTc ht
            rw [hε'r] at h3
            have hchain := hcc y (dist x y) (a i) (a (i + 1)) r _ [] hbr h3
            have hfl : (⌊(ε : ℝ) / 20 * a (i + 1)⌋₊ : ℝ) ≤ (ε : ℝ) / 20 * a (i + 1) :=
              Nat.floor_le (by positivity)
            have hX : X (a (i + 1)) ≤ X (a i) + (ε : ℝ) / 20 * a (i + 1) + c₁ := by
              dsimp only [X, c₁]
              have := hchain
              have hcast : ((conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
                  B y (euclideanOne (dist x y)) (a (i + 1)) r : ℕ) : ℝ) ≤
                  ((conditionalPrecisionComplexityNat 2 1 (by decide) (by decide)
                    B y (euclideanOne (dist x y)) (a i) r : ℕ) : ℝ) +
                  (⌊(ε : ℝ) / 20 * a (i + 1)⌋₊ : ℝ) +
                  (oracleComplexity B [] : ℝ) + cc := by exact_mod_cast hchain
              linarith
            have hb : bad i = 0 := by dsimp only [bad]; rw [ite_eq_left ht]
            dsimp only [hfun]
            rw [hb]
            linarith
          · have hY := (hG1 i hik).resolve_right ht
            have h3 := hYc hY
            rw [hε'r] at h3
            have hchain := hcc y (dist x y) (a i) (a (i + 1)) r _ [] hbr h3
            have hlow := hyellow_low i hik ht
            have hval : 0 ≤ Kyy (a (i + 1)) (a i) - ((a (i + 1) : ℝ) - a i) +
                (ε : ℝ) / 20 * a (i + 1) := by linarith
            have hfl : (⌊Kyy (a (i + 1)) (a i) - ((a (i + 1) : ℝ) - a i) +
                (ε : ℝ) / 20 * a (i + 1)⌋₊ : ℝ) ≤
                Kyy (a (i + 1)) (a i) - ((a (i + 1) : ℝ) - a i) +
                  (ε : ℝ) / 20 * a (i + 1) := Nat.floor_le hval
            have hcast := (Nat.cast_le (α := ℝ)).2 hchain
            simp only [Nat.cast_add] at hcast
            have hb : bad i = Kyy (a (i + 1)) (a i) - ((a (i + 1) : ℝ) - a i) := by
              dsimp only [bad]; rw [ite_eq_right ht]
            dsimp only [hfun]
            rw [hb]
            dsimp only [X, c₁, Kyy] at hprev hcast hfl hlow hite ⊢
            linarith
  have hfinal := hmain k le_rfl
  rw [hak] at hfinal
  -- split the sum
  have hsplit : ∑ j ∈ Finset.range k, hfun j =
      ∑ j ∈ Finset.range k, bad j +
        ∑ j ∈ Finset.range k, (if j < R then |cL| + c₁ else 0) +
        2 * ((ε : ℝ) / 20) * ∑ j ∈ Finset.range k, (a (j + 1) : ℝ) := by
    simp only [hfun, Finset.sum_add_distrib, Finset.mul_sum]
  have hbad : ∑ j ∈ Finset.range k, bad j =
      ∑ i ∈ (Finset.range k).filter
          (fun i => ¬ PinnedDistanceTealInterval F (a i) (a (i + 1))),
        (Kyy (a (i + 1)) (a i) - ((a (i + 1) : ℝ) - a i)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [bad]
    by_cases ht : PinnedDistanceTealInterval F (a j) (a (j + 1))
    · rw [ite_eq_left ht, ite_eq_right (not_not.mpr ht)]
    · rw [ite_eq_right ht, ite_eq_left ht]
  have hind := sum_ite_lt_le k R (|cL| + c₁) (by positivity)
  have hend : ∑ j ∈ Finset.range k, (a (j + 1) : ℝ) ≤ 5 * r := by
    have := goodPartition_endpoint_sum_le_five a k r hak hinc hG3
    exact_mod_cast this
  have hR₂' : D + R * (|cL| + c₁) ≤ (ε : ℝ) / 2 * r := by
    have h1 : (D + R * (|cL| + c₁)) / ((ε : ℝ) / 2) < R₂ := hR₂
    have h2 : (R₂ : ℝ) ≤ r := by exact_mod_cast hR₂r
    have h3 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (ε : ℝ) / 2)).1 h1
    nlinarith
  change X r ≤ (ε : ℝ) * r + ∑ i ∈ (Finset.range k).filter
      (fun i => ¬ PinnedDistanceTealInterval F (a i) (a (i + 1))),
    (Kyy (a (i + 1)) (a i) - ((a (i + 1) : ℝ) - a i))
  rw [← hbad]
  have hεend : 2 * ((ε : ℝ) / 20) * ∑ j ∈ Finset.range k, (a (j + 1) : ℝ) ≤
      2 * ((ε : ℝ) / 20) * (5 * r) :=
    mul_le_mul_of_nonneg_left hend (by positivity)
  rw [hsplit] at hfinal
  nlinarith

end

end Kolmogorov.PointToSet
