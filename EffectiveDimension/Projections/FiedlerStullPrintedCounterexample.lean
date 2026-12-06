/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullPrintedLemmas
import EffectiveDimension.Projections.FiedlerStullBlockMaskCoding

/-!
# The printed condition (2) of `D_s(A)` fails

Fiedler--Stull, *Universal Sets for Projections* (arXiv:2411.16001v2), definition of
`e ∈ D_s(A)` and Lemma 19, second sentence.

The printed condition (2) asks `K^A_r(e) ≥ r - ⌊(1-s)/s⌋ r_n - c log r` for
`⌊r_n/s⌋ ≤ r ≤ r_{n+1}`. The erased block of `d^s_θ` has length `⌊r_n/s⌋ - r_n`, which is
`⌊(1-s)/s⌋ r_n` only up to the fractional part of `(1-s)/s`. If `(1-s)/s` is not an integer,
every `e ∈ D_s` has `K^A_{⌊r_n/s⌋}(e) ≤ r_n + O(log r_n)` relative to an oracle `A` that lists
the covers of `D_s` at the scales `⌊r_n/s⌋`, so no `e ∈ D_s` lies in `D_s(A)`.
-/

namespace Kolmogorov.PointToSet

open Classical
open scoped ENNReal Computability

noncomputable section

private theorem pcPrecision_le_index (A : Set ℕ) (x : PlanePoint) (δ : ℝ) (i : ℕ)
    (hi : dist ((euclideanPresentation 2).ι i) x < δ) :
    precisionComplexityNat (euclideanPresentation 2) A x δ ≤ oracleNatComplexity A i := by
  have h : precisionComplexity (euclideanPresentation 2) A x δ ≤
      (oracleNatComplexity A i : ENat) :=
    iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  unfold precisionComplexityNat
  exact (ENat.toNat_le_toNat h (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)

private theorem pcEnumeration (T : Finset ℕ) (k : ℕ) (h : T.card ≤ 2 ^ k) :
    ∃ f : ℕ → ℕ, ∀ x ∈ T, ∃ i < 2 ^ k, f i = x := by
  refine ⟨fun i => if hi : i < T.card then ((T.equivFin.symm ⟨i, hi⟩ : T) : ℕ) else 0,
    fun x hx => ?_⟩
  refine ⟨(T.equivFin ⟨x, hx⟩ : ℕ), lt_of_lt_of_le (T.equivFin ⟨x, hx⟩).isLt h, ?_⟩
  simp

private theorem pcRetained_succ (u : ℕ → ℕ) (n : ℕ) :
    ((Finset.range (u n + 1)).filter
      (fun i => i ∈ (fiedlerStullBlockErasure u)ᶜ)).card ≤ fiedlerStullSparsePrecision n + 1 := by
  have hsub : (Finset.range (u n + 1)).filter (fun i => i ∈ (fiedlerStullBlockErasure u)ᶜ) ⊆
      insert (u n) (Finset.range (fiedlerStullSparsePrecision n)) := by
    intro i hi
    obtain ⟨hir, him⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp hir
    rcases Nat.lt_or_ge i (u n) with hlt | hge
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_range.mpr
      by_contra! h
      exact him ⟨n, h, hlt⟩
    · exact Finset.mem_insert.mpr (Or.inl (by omega))
  refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
  simp

/-- At scale `u n` the direction set is covered by `2^(r_n + 3)` presentation centers. -/
private theorem pcCover (u : ℕ → ℕ) (n : ℕ) :
    ∃ f : ℕ → ℕ, ∀ e ∈ fiedlerStullDirectionSet u,
      ∃ i < 2 ^ (fiedlerStullSparsePrecision n + 3),
        dist ((euclideanPresentation 2).ι (f i)) e < dyadicRadius (u n) := by
  obtain ⟨L, hL, W, hW, hcover, -⟩ :=
    binaryImage_level_cover (fiedlerStullBlockErasure u)ᶜ (u n + 1)
  choose d hd using hW
  have hdense : ∀ (k : Fin 4) (j : Fin L), ∃ i : ℕ,
      dist (stullProjectionAngle (((k : ℕ) : ℝ) + d j)) ((euclideanPresentation 2).ι i) <
        dyadicRadius (u n + 1) :=
    fun k j => Metric.denseRange_iff.mp (euclideanPresentation 2).dense _ _
      (dyadicRadius_pos _)
  choose idx hidx using hdense
  let T : Finset ℕ := Finset.univ.image (fun p : Fin 4 × Fin L => idx p.1 p.2)
  have hT : T.card ≤ 2 ^ (fiedlerStullSparsePrecision n + 3) := by
    calc
      T.card ≤ (Finset.univ : Finset (Fin 4 × Fin L)).card := Finset.card_image_le
      _ = 4 * L := by simp
      _ ≤ 4 * 2 ^ (fiedlerStullSparsePrecision n + 1) :=
        Nat.mul_le_mul_left 4 (hL.trans (Nat.pow_le_pow_right (by norm_num)
          (by convert pcRetained_succ u n)))
      _ = 2 ^ (fiedlerStullSparsePrecision n + 3) := by ring
  obtain ⟨f, hf⟩ := pcEnumeration T _ hT
  refine ⟨f, fun e he => ?_⟩
  obtain ⟨θ, ⟨h0, hπ, -⟩, rfl⟩ := he
  have hfl0 : 0 ≤ ⌊θ⌋ := Int.floor_nonneg.mpr h0.le
  have hfl4 : ⌊θ⌋ < 4 := by
    rw [Int.floor_lt]
    push_cast
    linarith [Real.pi_lt_four]
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hfl0
  have hk4 : k < 4 := by omega
  have ht : binaryReal (fun i => if i ∈ fiedlerStullBlockErasure u then false
      else signedBinaryBit θ i) ∈ binaryImage (fiedlerStullBlockErasure u)ᶜ := by
    refine ⟨signedBinaryBit θ, ?_⟩
    apply congrArg binaryReal
    funext i
    by_cases hi : i ∈ fiedlerStullBlockErasure u <;> simp [hi]
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover ht)
  rw [hd j] at hj
  have hang : fiedlerStullMaskedAngle (fiedlerStullBlockErasure u) θ =
      (k : ℝ) + binaryReal (fun i => if i ∈ fiedlerStullBlockErasure u then false
        else signedBinaryBit θ i) := by
    unfold fiedlerStullMaskedAngle
    rw [hk]
    simp
  obtain ⟨i, hi, hfi⟩ := hf (idx ⟨k, hk4⟩ j)
    (Finset.mem_image.mpr ⟨(⟨k, hk4⟩, j), Finset.mem_univ _, rfl⟩)
  refine ⟨i, hi, ?_⟩
  rw [hfi]
  have h1 := hidx ⟨k, hk4⟩ j
  have h2 : dist (stullProjectionAngle (fiedlerStullMaskedAngle (fiedlerStullBlockErasure u) θ))
      (stullProjectionAngle (((k : ℕ) : ℝ) + d j)) ≤ dyadicRadius (u n + 1) := by
    rw [hang]
    refine (fsAngle_forward _ _).trans ?_
    rw [Real.dist_eq, add_sub_add_left_eq_sub, abs_of_nonneg (sub_nonneg.mpr hj.1)]
    have h3 := hj.2
    change _ - d j ≤ (2 : ℝ)⁻¹ ^ (u n + 1)
    linarith
  have hhalf : dyadicRadius (u n + 1) + dyadicRadius (u n + 1) = dyadicRadius (u n) := by
    change (2 : ℝ)⁻¹ ^ (u n + 1) + (2 : ℝ)⁻¹ ^ (u n + 1) = (2 : ℝ)⁻¹ ^ (u n)
    rw [pow_succ]
    ring
  calc
    _ ≤ dist ((euclideanPresentation 2).ι (idx ⟨k, hk4⟩ j))
        (stullProjectionAngle (((k : ℕ) : ℝ) + d j)) +
        dist (stullProjectionAngle (((k : ℕ) : ℝ) + d j))
          (stullProjectionAngle (fiedlerStullMaskedAngle (fiedlerStullBlockErasure u) θ)) :=
      dist_triangle _ _ _
    _ < dyadicRadius (u n + 1) + dyadicRadius (u n + 1) := by
      refine add_lt_add_of_lt_of_le ?_ ?_
      · rw [dist_comm]
        exact h1
      · rw [dist_comm]
        exact h2
    _ = _ := hhalf

/-- An oracle `A` for which every direction of the set has precision complexity at most `r_n`
plus a logarithmic term at the scale `u n`, for every `n`. -/
theorem exists_fiedlerStullDirectionSet_table (u : ℕ → ℕ) :
    ∃ A : Set ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, ∀ e ∈ fiedlerStullDirectionSet u,
      (precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius (u n)) : ℝ) ≤
        ((fiedlerStullSparsePrecision n + 3 : ℕ) : ℝ) + 2 * Real.logb 2 ((n : ℝ) + 2) +
          2 * Real.logb 2 (((fiedlerStullSparsePrecision n + 3 : ℕ) : ℝ) + 2) + D := by
  choose f hf using pcCover u
  obtain ⟨A, hA⟩ := exists_fiedlerStullNatTableOracle (fun n i => natBits (f n i))
  obtain ⟨D, hD0, hD⟩ := fiedlerStull_nat_table_bound A (fun n i => natBits (f n i)) hA
  refine ⟨A, D, hD0, fun n e he => ?_⟩
  obtain ⟨i, hi, hdist⟩ := hf n e he
  have h1 := pcPrecision_le_index A e _ _ hdist
  have h2 := hD n (fiedlerStullSparsePrecision n + 3) i hi
  have h1' : (precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius (u n)) : ℝ) ≤
      (oracleComplexity A (natBits (f n i)) : ℝ) := by exact_mod_cast h1
  exact h1'.trans h2

private theorem plContradiction {a u F f c D K L L1 L2 L3 : ℝ}
    (hlow : u - F * a - c * L1 ≤ K) (hK : K ≤ a + 3 + 2 * L2 + 2 * L3 + D)
    (hu : a * (1 + f) - 1 ≤ u - F * a)
    (hL1 : L1 ≤ 2 * L) (hL2 : L2 ≤ L) (hL3 : L3 ≤ 2 * L) (hL0 : 0 ≤ L)
    (hc : 0 ≤ c) (hD : 0 ≤ D) (hf : 0 < f) (ha : 2 ≤ a)
    (hR : (2 * c + 10 + D) * L + (2 * c + 10 + D) ≤ f / 2 * a) : False := by
  nlinarith [mul_le_mul_of_nonneg_left hL1 hc, mul_nonneg hD hL0, mul_pos hf (by linarith : 0 < a)]

/-- **The printed condition (2) of `D_s(A)` is false.** If `(1-s)/s` is not an integer, there
is an oracle `A` such that no direction of `D_s` satisfies the printed definition of
`e ∈ D_s(A)`. -/
theorem fiedlerStull_lemma19_printed_false {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hfrac : (⌊(1 - s) / s⌋₊ : ℝ) < (1 - s) / s) :
    ∃ A : Set ℕ, ∀ e ∈ fiedlerStullDs s, ¬ FiedlerStullDsMember s A e := by
  obtain ⟨A, D, hD0, hK⟩ := exists_fiedlerStullDirectionSet_table
    (fun n => ⌊(fiedlerStullSparsePrecision n : ℝ) / s⌋₊)
  refine ⟨A, fun e he hmem => ?_⟩
  obtain ⟨c, hc0, hc⟩ := hmem
  obtain ⟨U0, hU0⟩ := fiedlerStullDs_bound s
  obtain ⟨f, hf⟩ : ∃ f : ℝ, f = (1 - s) / s - (⌊(1 - s) / s⌋₊ : ℝ) := ⟨_, rfl⟩
  have hfpos : 0 < f := by rw [hf]; exact sub_pos.mpr hfrac
  obtain ⟨R, hR⟩ := eventually_logarithmic_precision_bound (2 * c + 10 + D) (f / 2)
    (by positivity)
  obtain ⟨m, hmU, hmR, hmK⟩ : ∃ m : ℕ, U0 ≤ m ∧ R ≤ m ∧ ⌈1 / s⌉₊ ≤ m :=
    ⟨max (max U0 R) ⌈1 / s⌉₊, by omega, by omega, by omega⟩
  have ham : m + 2 ≤ fiedlerStullSparsePrecision m := fsPrecision_ge m
  have hau : fiedlerStullSparsePrecision m ≤ ⌊(fiedlerStullSparsePrecision m : ℝ) / s⌋₊ :=
    fiedlerStullDs_precision_le_floor hs hs1.le m
  have hnext : ⌊(fiedlerStullSparsePrecision m : ℝ) / s⌋₊ ≤
      fiedlerStullSparsePrecision (m + 1) := by
    have h1 := hU0 m
    have h2 : fiedlerStullSparsePrecision m + 1 ≤ 2 ^ fiedlerStullSparsePrecision m :=
      Nat.lt_two_pow_self
    have h3 : 2 ^ (fiedlerStullSparsePrecision m + 1) ≤
        2 ^ (2 ^ fiedlerStullSparsePrecision m) :=
      Nat.pow_le_pow_right (by norm_num) h2
    have h4 : 2 ^ (fiedlerStullSparsePrecision m + 1) = 2 * 2 ^ fiedlerStullSparsePrecision m :=
      pow_succ' 2 _
    change _ ≤ 2 ^ (2 ^ fiedlerStullSparsePrecision m)
    omega
  have hmem2 : (⌊(fiedlerStullSparsePrecision m : ℝ) / s⌋₊ : ℝ) -
      (⌊(1 - s) / s⌋₊ : ℝ) * (fiedlerStullSparsePrecision m : ℝ) -
      c * Real.logb 2 (⌊(fiedlerStullSparsePrecision m : ℝ) / s⌋₊ : ℝ) ≤
      finiteFibrePointCost A e ⌊(fiedlerStullSparsePrecision m : ℝ) / s⌋₊ :=
    (hc (m + 1) (by omega)).2 _ le_rfl hnext
  have hKm := hK m e he
  push_cast at hKm
  -- real facts
  have hmR' : (m : ℝ) + 2 ≤ (fiedlerStullSparsePrecision m : ℝ) := by exact_mod_cast ham
  have hauR : (fiedlerStullSparsePrecision m : ℝ) ≤
      (⌊(fiedlerStullSparsePrecision m : ℝ) / s⌋₊ : ℝ) := by exact_mod_cast hau
  have hfl : ⌊(fiedlerStullSparsePrecision m : ℝ) / s⌋₊ ≤
      fiedlerStullSparsePrecision m * fiedlerStullSparsePrecision m :=
    (fiedlerStullDs_floor_le s m).trans
      (Nat.mul_le_mul_right _ (hmK.trans (by omega)))
  have hflR : (⌊(fiedlerStullSparsePrecision m : ℝ) / s⌋₊ : ℝ) ≤
      ((fiedlerStullSparsePrecision m : ℝ) + 2) ^ 2 := by
    have h : (⌊(fiedlerStullSparsePrecision m : ℝ) / s⌋₊ : ℝ) ≤
        (fiedlerStullSparsePrecision m : ℝ) * (fiedlerStullSparsePrecision m : ℝ) := by
      exact_mod_cast hfl
    nlinarith [Nat.cast_nonneg (α := ℝ) (fiedlerStullSparsePrecision m)]
  have hfloor := Nat.lt_floor_add_one ((fiedlerStullSparsePrecision m : ℝ) / s)
  have hinv : 1 / s = 1 + (⌊(1 - s) / s⌋₊ : ℝ) + f := by
    have h : (1 - s) / s = 1 / s - 1 := by field_simp
    rw [hf, h]
    ring
  have hu : (fiedlerStullSparsePrecision m : ℝ) * (1 + f) - 1 ≤
      (⌊(fiedlerStullSparsePrecision m : ℝ) / s⌋₊ : ℝ) -
        (⌊(1 - s) / s⌋₊ : ℝ) * (fiedlerStullSparsePrecision m : ℝ) := by
    have h : (fiedlerStullSparsePrecision m : ℝ) / s =
        (fiedlerStullSparsePrecision m : ℝ) * (1 / s) := by ring
    rw [hinv] at h
    nlinarith [h, hfloor]
  have ha2 : (2 : ℝ) ≤ fiedlerStullSparsePrecision m := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hL0 : 0 ≤ Real.logb 2 ((fiedlerStullSparsePrecision m : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hlogsq : ∀ x : ℝ, 0 < x → x ≤ ((fiedlerStullSparsePrecision m : ℝ) + 2) ^ 2 →
      Real.logb 2 x ≤ 2 * Real.logb 2 ((fiedlerStullSparsePrecision m : ℝ) + 2) := by
    intro x hx hxle
    calc Real.logb 2 x ≤ Real.logb 2 (((fiedlerStullSparsePrecision m : ℝ) + 2) ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) hx hxle
      _ = 2 * Real.logb 2 ((fiedlerStullSparsePrecision m : ℝ) + 2) := by
          rw [Real.logb_pow]
          norm_num
  have hL1 := hlogsq _ (by linarith) hflR
  have hL3 := hlogsq ((fiedlerStullSparsePrecision m : ℝ) + 3 + 2) (by linarith)
    (by nlinarith)
  have hL2 : Real.logb 2 ((m : ℝ) + 2) ≤
      Real.logb 2 ((fiedlerStullSparsePrecision m : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hRm := hR (fiedlerStullSparsePrecision m) (hmR.trans (by omega))
  exact plContradiction hmem2 hKm hu hL1 hL2 hL3 hL0 hc0 hD0 hfpos ha2 hRm

/-- Fiedler--Stull, **Lemma 19**, second sentence, is false as printed whenever `(1-s)/s`
is not an integer: some countable family of oracles has no common direction in the sets
`D_s(A_i)` of the printed definition. -/
theorem not_fiedlerStull_lemma19_printed {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hfrac : (⌊(1 - s) / s⌋₊ : ℝ) < (1 - s) / s) :
    ¬ ∀ A : ℕ → Set ℕ, ∃ e ∈ fiedlerStullDs s, ∀ i, FiedlerStullDsMember s (A i) e := by
  intro h
  obtain ⟨A, hA⟩ := fiedlerStull_lemma19_printed_false hs hs1 hfrac
  obtain ⟨e, he, hmem⟩ := h (fun _ => A)
  exact hA e he (hmem 0)

/-- The printed second sentence of Lemma 19 fails for `s = 2/5`, where `(1-s)/s = 3/2`. -/
theorem not_fiedlerStull_lemma19_printed_twoFifths :
    ¬ ∀ A : ℕ → Set ℕ, ∃ e ∈ fiedlerStullDs (2 / 5 : ℝ),
      ∀ i, FiedlerStullDsMember (2 / 5 : ℝ) (A i) e := by
  refine not_fiedlerStull_lemma19_printed (by norm_num) (by norm_num) ?_
  have h : (1 - (2 / 5 : ℝ)) / (2 / 5) = 3 / 2 := by norm_num
  rw [h]
  have h1 : ⌊(3 / 2 : ℝ)⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  rw [h1]
  norm_num

end

end Kolmogorov.PointToSet
