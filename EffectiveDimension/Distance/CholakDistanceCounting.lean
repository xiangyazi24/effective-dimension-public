/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakDistanceDecoder

/-!
# Counting common targets of a separated pair of centres

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 3, repaired form. The
row of a kept centre is the union of its crowded bins whose window holds few
far centres. Double counting bounds the heavy labels, so the rows stay
dense. A centre `u` spans a thin parallelogram with a target `d` of the row
of `v` only when `u` is near `v` (per-parent cap) or lies in the window of
the label of `d`. Lemma 1 then gives two centres with many common targets,
each decoded by the two-annulus decoder from `kS + 2m + 4q + O(log)` bits.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped Computability

noncomputable section

/-! ## Windows -/

/-- The width of the slope window. -/
def windowWidth (lam R : ℝ) : ℕ := ⌈2 * (1 + R / lam) / lam⌉₊ + 1

open Classical in
/-- The number of far centres whose connecting slope lies in the window of
the label `j` at `v`. -/
def windowCount (V : Finset BitString) (q cw : ℕ) (i : Fin 2) (v : BitString) (j : ℤ) : ℕ :=
  (V.filter (fun u => ¬ NearCells q u v ∧
    |(2 : ℝ) ^ q * ((slope i (vdec v) (vdec u) : ℚ) : ℝ) - (j : ℝ)| ≤ cw)).card

/-- The thin-parallelogram relation of Lemma 1. -/
def BadD (q : ℕ) (d u v : BitString) : Prop :=
  NearCells q u v ∨
    |((det2 (sub2 (vdec d) (vdec v)) (sub2 (vdec u) (vdec v)) : ℚ) : ℝ)| < (1 / (2 : ℝ) ^ q) ^ 2

theorem oth_eq_of_ne {i k : Fin 2} (h : k ≠ i) : k = oth i := by
  fin_cases i <;> fin_cases k <;> simp_all [oth]

/-- A far centre spanning a thin parallelogram with a target lies in the window
of the target's label. -/
theorem window_of_thin (i : Fin 2) (q : ℕ) (lam R : ℝ) (hq : 2 / (2 : ℝ) ^ q ≤ lam)
    (d u v : BitString) (hDl : lam ≤ |((sub2 (vdec d) (vdec v) i : ℚ) : ℝ)|)
    (hDo : |((sub2 (vdec d) (vdec v) (oth i) : ℚ) : ℝ)| ≤ R) (hfar : ¬ NearCells q u v)
    (hthin : |((det2 (sub2 (vdec d) (vdec v)) (sub2 (vdec u) (vdec v)) : ℚ) : ℝ)| <
      (1 / (2 : ℝ) ^ q) ^ 2) :
    |(2 : ℝ) ^ q * ((slope i (vdec v) (vdec u) : ℚ) : ℝ) -
      (slopeLabel i q (vdec v) (vdec d) : ℝ)| ≤ windowWidth lam R := by
  have hpos : (0 : ℝ) < 2 ^ q := by positivity
  set h : ℝ := 1 / 2 ^ q
  have hh : 0 < h := by positivity
  have hlam : 2 * h ≤ lam := by simp only [h]; rw [← mul_div_assoc, mul_one]; exact hq
  obtain ⟨k, hk⟩ := sep_of_not_near hfar
  set D := sub2 (vdec d) (vdec v)
  set W := sub2 (vdec u) (vdec v)
  have hWk : ∀ k, ((W k : ℚ) : ℝ) = ((vdec u k : ℚ) : ℝ) - (vdec v k : ℚ) := by
    intro k; simp [W, sub2]
  have hW : h ≤ |((W i : ℚ) : ℝ)| ∨ h ≤ |((W (oth i) : ℚ) : ℝ)| := by
    by_cases hki : k = i
    · left; rw [hWk, ← hki]; exact hk
    · right; rw [hWk, ← oth_eq_of_ne hki]; exact hk
  have hdet : |((D i : ℚ) : ℝ) * (W (oth i) : ℚ) - ((D (oth i) : ℚ) : ℝ) * (W i : ℚ)| < h ^ 2 := by
    have e : |((D i : ℚ) : ℝ) * (W (oth i) : ℚ) - ((D (oth i) : ℚ) : ℝ) * (W i : ℚ)| =
        |((det2 D W : ℚ) : ℝ)| := by
      fin_cases i
      · simp [det2, oth]
      · simp only [det2, oth]
        push_cast
        rw [← abs_neg]
        congr 1
        simp
    rw [e]; exact hthin
  have hb := window_slope_bound _ _ _ _ lam R h hh hlam hDl hDo hW hdet
  have hslope (g : Q2) : ((slope i (vdec v) g : ℚ) : ℝ) =
      ((sub2 g (vdec v) (oth i) : ℚ) : ℝ) / ((sub2 g (vdec v) i : ℚ) : ℝ) := by
    simp [slope]
  have hfl := Int.floor_le ((2 : ℝ) ^ q * ((slope i (vdec v) (vdec d) : ℚ) : ℝ))
  have hfl2 := Int.lt_floor_add_one ((2 : ℝ) ^ q * ((slope i (vdec v) (vdec d) : ℚ) : ℝ))
  have hlab : (slopeLabel i q (vdec v) (vdec d) : ℝ) =
      ⌊(2 : ℝ) ^ q * ((slope i (vdec v) (vdec d) : ℚ) : ℝ)⌋ := by
    unfold slopeLabel
    rw [← Rat.floor_cast (α := ℝ)]
    push_cast; rfl
  have hmul : |(2 : ℝ) ^ q * ((slope i (vdec v) (vdec u) : ℚ) : ℝ) -
      (2 : ℝ) ^ q * ((slope i (vdec v) (vdec d) : ℚ) : ℝ)| ≤ 2 * (1 + R / lam) / lam := by
    rw [← mul_sub, abs_mul, abs_of_pos hpos, hslope, hslope]
    have e : 2 * (1 + R / lam) / lam = 2 ^ q * (2 * (1 + R / lam) * h / lam) := by
      simp only [h]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hb hpos.le
  have hceil : 2 * (1 + R / lam) / lam + 1 ≤ (windowWidth lam R : ℝ) := by
    unfold windowWidth; push_cast
    linarith [Nat.le_ceil (2 * (1 + R / lam) / lam)]
  rw [hlab]
  have := abs_le.mp hmul
  rw [abs_le]; constructor <;> linarith

section Counting

variable (A : Set ℕ) (Φ : List ℕ × ℕ →. ℕ) (hΦ : Partrec Φ) (K₀ B : ℕ) (i : Fin 2)
  (a₀ : Q2) (wA : ℚ) (b₀ : Q2) (wB : ℚ)

theorem BinRel_binKey' (k c z : BitString) :
    BinRel A Φ K₀ B i a₀ wA (binKey k c) z ↔
      RowRelD A Φ K₀ B a₀ wA k z ∧
        slopeLabel i (param (decodeFirst k) 2)
          (centreOf (param (decodeFirst k) 0) (wdec (decodeSecond k))) (vdec z) = zdecode c := by
  simp [BinRel, binKey, decodeFirst_pairCode, decodeSecond_pairCode]

/-- The row of a nominated centre: at least `2^{Q+T-1}` admitted targets in
crowded bins whose windows hold fewer than `2^M` far centres. -/
theorem exists_row_D (a : BitString) (w : List ℕ) (v : BitString)
    (hcentre : centreOf (param a 0) w = vdec v)
    (hcr : CrowdedRow A Φ hΦ K₀ B i a₀ wA (rowKey a w)) (V : Finset BitString) (cw M : ℕ)
    (H1 : (2 * cw + 1) * V.card * 2 ≤ 2 ^ (M + param a 9)) (Xs : Finset BitString)
    (hXs : ∀ d, XRelD A a₀ wA a d → d ∈ Xs) :
    ∃ N ⊆ Xs, 2 ^ param a 6 * 2 ^ param a 9 ≤ 2 * N.card ∧
      ∀ d ∈ N, RowRelD A Φ K₀ B a₀ wA (rowKey a w) d ∧
        windowCount V (param a 2) cw i v (slopeLabel i (param a 2) (vdec v) (vdec d)) < 2 ^ M := by
  classical
  set q := param a 2
  have hk1 : decodeFirst (rowKey a w) = a := by simp [rowKey, decodeFirst_pairCode]
  have hk2 : wdec (decodeSecond (rowKey a w)) = w := by
    simp [rowKey, decodeSecond_pairCode, wdec_wcode]
  obtain ⟨n, hn⟩ := hcr
  rw [hk1] at hn
  set LCl := enumerationPrefix (crowdEnum A Φ hΦ K₀ B i a₀ wA (rowKey a w)) n
  have hLCnd : LCl.Nodup := enumerationPrefix_nodup_section A _ _ _ _
  set LC := LCl.toFinset
  have hLCcard : LC.card = LCl.length := List.toFinset_card_of_nodup hLCnd
  have hLCrel : ∀ c ∈ LC, CrowdRel A Φ hΦ K₀ B i a₀ wA (rowKey a w) c := fun c hc =>
    mem_enumerationPrefix_section A _ _ _ _ (List.mem_toFinset.mp hc)
  -- the bins
  have hbin : ∀ c ∈ LC, ∃ m, 2 ^ param a 6 ≤
      (enumerationPrefix (binEnum A Φ hΦ K₀ B i a₀ wA (binKey (rowKey a w) c)) m).length := by
    intro c hc
    obtain ⟨-, m, hm⟩ := hLCrel c hc
    refine ⟨m, ?_⟩
    simpa [binKey, decodeFirst_pairCode, hk1] using hm
  choose! NB hNB using hbin
  set Bin : BitString → Finset BitString := fun c =>
    (enumerationPrefix (binEnum A Φ hΦ K₀ B i a₀ wA (binKey (rowKey a w) c)) (NB c)).toFinset
  have hBincard : ∀ c ∈ LC, 2 ^ param a 6 ≤ (Bin c).card := by
    intro c hc
    have hnd : (enumerationPrefix (binEnum A Φ hΦ K₀ B i a₀ wA (binKey (rowKey a w) c))
        (NB c)).Nodup := enumerationPrefix_nodup_section A _ _ _ _
    simp only [Bin]
    rw [List.toFinset_card_of_nodup hnd]
    exact hNB c hc
  have hBinrel : ∀ c z, z ∈ Bin c → RowRelD A Φ K₀ B a₀ wA (rowKey a w) z ∧
      slopeLabel i q (vdec v) (vdec z) = zdecode c := by
    intro c z hz
    have h := mem_enumerationPrefix_section A _ _ _ _ (List.mem_toFinset.mp hz)
    rw [BinRel_binKey', hk1, hk2, hcentre] at h
    exact h
  -- heavy labels
  set P : BitString → BitString → Prop := fun u c => ¬ NearCells q u v ∧
    |(2 : ℝ) ^ q * ((slope i (vdec v) (vdec u) : ℚ) : ℝ) - (zdecode c : ℝ)| ≤ cw
  have hcnt : ∀ c, windowCount V q cw i v (zdecode c) = (V.filter (fun u => P u c)).card := by
    intro c; simp only [windowCount, P]
  set LH := LC.filter (fun c => 2 ^ M ≤ (V.filter (fun u => P u c)).card)
  have hLH : LH.card * 2 ^ M ≤ V.card * (2 * cw + 1) := by
    refine heavy_card_mul_le LC V P (2 * cw + 1) M (fun u _ => ?_)
    have hinj : Set.InjOn zdecode (LC.filter (P u) : Set BitString) := by
      intro c₁ h₁ c₂ h₂ he
      have e₁ := (hLCrel c₁ (Finset.mem_filter.mp h₁).1).1
      have e₂ := (hLCrel c₂ (Finset.mem_filter.mp h₂).1).1
      rw [← e₁, ← e₂, he]
    calc (LC.filter (P u)).card = ((LC.filter (P u)).image zdecode).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((LC.image zdecode).filter (fun j : ℤ =>
            |(2 : ℝ) ^ q * ((slope i (vdec v) (vdec u) : ℚ) : ℝ) - (j : ℝ)| ≤ cw)).card := by
          refine Finset.card_le_card (fun j hj => ?_)
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
          obtain ⟨hcLC, -, hw⟩ := Finset.mem_filter.mp hc
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hcLC, hw⟩
      _ ≤ 2 * cw + 1 := int_window_card_le _ _ _
  have hLH2 : 2 * LH.card ≤ 2 ^ param a 9 := by
    have h1 : 2 * LH.card * 2 ^ M ≤ 2 ^ param a 9 * 2 ^ M := by
      calc 2 * LH.card * 2 ^ M = 2 * (LH.card * 2 ^ M) := by ring
        _ ≤ 2 * (V.card * (2 * cw + 1)) := Nat.mul_le_mul_left _ hLH
        _ = (2 * cw + 1) * V.card * 2 := by ring
        _ ≤ 2 ^ (M + param a 9) := H1
        _ = 2 ^ param a 9 * 2 ^ M := by rw [pow_add]; ring
    exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  set LN := LC.filter (fun c => ¬ 2 ^ M ≤ (V.filter (fun u => P u c)).card)
  have hLNcard : LN.card + LH.card = LC.card := by
    rw [add_comm]; exact Finset.card_filter_add_card_filter_not _
  have hLN : 2 ^ param a 9 ≤ 2 * LN.card := by omega
  -- the row
  refine ⟨LN.biUnion Bin, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨c, hc, hzc⟩ := Finset.mem_biUnion.mp hz
    have h := (hBinrel c z hzc).1
    rw [RowRelD_rowKey] at h
    exact hXs z h.1
  · have hdisj : (LN : Set BitString).PairwiseDisjoint Bin := by
      intro c₁ h₁ c₂ h₂ hne
      refine Finset.disjoint_left.mpr (fun z hz₁ hz₂ => hne ?_)
      have e₁ := (hLCrel c₁ (Finset.mem_filter.mp h₁).1).1
      have e₂ := (hLCrel c₂ (Finset.mem_filter.mp h₂).1).1
      rw [← e₁, ← e₂, ← (hBinrel c₁ z hz₁).2, ← (hBinrel c₂ z hz₂).2]
    rw [Finset.card_biUnion hdisj]
    have hsum : LN.card * 2 ^ param a 6 ≤ ∑ c ∈ LN, (Bin c).card := by
      calc LN.card * 2 ^ param a 6 = ∑ c ∈ LN, 2 ^ param a 6 := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum (fun c hc => hBincard c (Finset.mem_filter.mp hc).1)
    calc 2 ^ param a 6 * 2 ^ param a 9 ≤ 2 ^ param a 6 * (2 * LN.card) :=
          Nat.mul_le_mul_left _ hLN
      _ = 2 * (LN.card * 2 ^ param a 6) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hsum
  · intro z hz
    obtain ⟨c, hc, hzc⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hrow, hlab⟩ := hBinrel c z hzc
    refine ⟨hrow, ?_⟩
    rw [hlab, hcnt]
    exact Nat.lt_of_not_le (Finset.mem_filter.mp hc).2

open Classical in
/-- The thin-parallelogram partners of a target among kept centres: the
near ones (per-parent cap) and the far ones in the window of its label. -/
theorem bad_card_le (a : BitString) (V : Finset BitString)
    (hV : ∀ z ∈ V, KeptD A Φ hΦ K₀ B i a₀ wA b₀ wB a z) (lam R : ℝ)
    (hq : 2 / (2 : ℝ) ^ param a 2 ≤ lam) (d v : BitString)
    (hDl : lam ≤ |((sub2 (vdec d) (vdec v) i : ℚ) : ℝ)|)
    (hDo : |((sub2 (vdec d) (vdec v) (oth i) : ℚ) : ℝ)| ≤ R) :
    (V.filter (fun u => BadD (param a 2) d u v)).card ≤
      capOf a * 9 + windowCount V (param a 2) (windowWidth lam R) i v
        (slopeLabel i (param a 2) (vdec v) (vdec d)) := by
  classical
  set q := param a 2
  have hsub : V.filter (fun u => BadD q d u v) ⊆
      V.filter (fun u => NearCells q u v) ∪ V.filter (fun u => ¬ NearCells q u v ∧
        |(2 : ℝ) ^ q * ((slope i (vdec v) (vdec u) : ℚ) : ℝ) -
          ((slopeLabel i q (vdec v) (vdec d) : ℤ) : ℝ)| ≤ (windowWidth lam R : ℕ)) := by
    intro u hu
    obtain ⟨huV, hb⟩ := Finset.mem_filter.mp hu
    by_cases hn : NearCells q u v
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huV, hn⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huV, hn, ?_⟩)
      rcases hb with hb | hb
      · exact absurd hb hn
      · exact window_of_thin i q lam R hq d u v hDl hDo hn hb
  have hnear : (V.filter (fun u => NearCells q u v)).card ≤ capOf a * 9 :=
    calc _ ≤ capOf a * (cellsAround q v).card :=
          capped_neighbour_card_le V (parentOf a) (cellsAround q v)
            (fun u => NearCells q u v) (capOf a)
            (fun c _ => gkept_parent_card_le A _ _ a V hV c)
            (fun u _ hn => gridCode_mem_cellsAround hn)
      _ ≤ capOf a * 9 := Nat.mul_le_mul_left _ (cellsAround_card_le _ _)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add hnear le_rfl

theorem abs_det2_swap (z gu gv : Q2) :
    |det2 (sub2 z gu) (sub2 gv gu)| = |det2 (sub2 z gv) (sub2 gu gv)| := by
  rw [← abs_neg]
  congr 1
  simp only [det2, sub2]
  ring

theorem offset_natAbs_lt_D {k : ℤ} {q ℓ : ℕ} {E : ℝ} (hE : E + 1 < 2 ^ ℓ) (_hE0 : 0 ≤ E)
    (h : |(k : ℝ)| ≤ E * (2 ^ q) ^ 2 + 1) : k.natAbs < 2 ^ (2 * q + ℓ) := by
  have hq : (1 : ℝ) ≤ (2 ^ q) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have e : (2 : ℝ) ^ (2 * q + ℓ) = (2 ^ q) ^ 2 * 2 ^ ℓ := by rw [pow_add, pow_mul']
  have : ((k.natAbs : ℕ) : ℝ) < 2 ^ (2 * q + ℓ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, e]
    nlinarith
  exact_mod_cast this

/-- Two separated kept centres with dense rows decode many common targets:
`2(Q+T) ≤ kX + kS + 2m + 4q`, up to the length of the parameter record and
logarithms. -/
theorem decoding_count_D (lam R : ℝ)
    (hAB : ∀ x y : Q2, BoxOK a₀ wA x → BoxOK b₀ wB y →
      lam ≤ |((x i : ℚ) : ℝ) - (y i : ℚ)| ∧ ∀ k, |((x k : ℚ) : ℝ) - (y k : ℚ)| ≤ R)
    (hBB : ∀ y y' : Q2, BoxOK b₀ wB y → BoxOK b₀ wB y' →
      ∀ k, |((y k : ℚ) : ℝ) - (y' k : ℚ)| ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : BitString) (V : Finset BitString) (M : ℕ),
      (∀ z ∈ V, KeptD A Φ hΦ K₀ B i a₀ wA b₀ wB a z) → V.Nonempty →
      2 / (2 : ℝ) ^ param a 2 ≤ lam →
      (2 * windowWidth lam R + 1) * V.card * 2 ≤ 2 ^ (M + param a 9) →
      (9 * 2 ^ param a 8 + 2 ^ M) * 16 * (2 ^ param a 3) ^ 2 ≤
        (2 ^ param a 6 * 2 ^ param a 9) ^ 2 * V.card →
      (2 * (param a 6 + param a 9) : ℝ) ≤ param a 3 + param a 4 + 2 * param a 5 +
        4 * param a 2 + a.length + 2 * Real.logb 2 ((a.length : ℝ) + 1) +
        4 * Real.logb 2 ((param a 5 : ℝ) + 1) + 8 * Real.logb 2 ((param a 2 : ℝ) + 1) + C := by
  classical
  obtain ⟨Cd, hCd⟩ := decoderOutD_complexity_le Φ K₀ B a₀ wA A hΦ
  obtain ⟨cl, hcl0, hcl⟩ := complexity_le_of_length_le A
  obtain ⟨cz, hcz0, hcz⟩ := complexity_zcode_le A
  obtain ⟨cn, hcn0, hcn⟩ := complexity_natBits_le A
  set E : ℝ := 12 * R ^ 2 * (2 * B + 2)
  have hE0 : 0 ≤ E := by positivity
  obtain ⟨ℓO, hℓO⟩ := exists_nat_gt (E + 1)
  have hℓO' : E + 1 < 2 ^ ℓO := hℓO.trans (by exact_mod_cast Nat.lt_two_pow_self)
  set ℓK : ℕ := 2 * K₀ + 1
  set CK : ℝ := ℓK + 2 * Real.logb 2 ((ℓK : ℝ) + 1) + cn
  have hCK : 0 ≤ CK := by
    have : 0 ≤ Real.logb 2 ((ℓK : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) ℓK; linarith)
    positivity
  set CS : ℝ := 1 + 2 * Real.logb 2 ((1 : ℝ) + 1) + cn
  have hCS : 0 ≤ CS := by
    have : 0 ≤ Real.logb 2 ((1 : ℝ) + 1) := Real.logb_nonneg (by norm_num) (by norm_num)
    positivity
  have hlO : 0 ≤ Real.logb 2 ((ℓO : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) ℓO; linarith)
  refine ⟨3 * cl + 2 * CK + CS + 2 * ℓO + 4 * Real.logb 2 ((ℓO : ℝ) + 1) + 2 * cz + Cd + 2,
    by positivity, ?_⟩
  intro a V M hV hVne hq H1 H2
  set r := param a 0
  set s := param a 1
  set q := param a 2
  set kX := param a 3
  set kS := param a 4
  set m := param a 5
  set Q := param a 6
  set b := param a 8
  set T := param a 9
  set cw := windowWidth lam R
  -- the targets
  set Xs : Finset BitString := (XRelD_finite A a₀ wA a).toFinset
  have hXmem : ∀ d, XRelD A a₀ wA a d → d ∈ Xs := fun d hd => (Set.Finite.mem_toFinset _).mpr hd
  have hXrel : ∀ d ∈ Xs, XRelD A a₀ wA a d := fun d hd => by
    have h := (XRelD_finite A a₀ wA a).mem_toFinset.mp hd
    exact h
  have hXcard : Xs.card ≤ 2 ^ kX :=
    oracleConditionalSublevel_card_le A [] Xs kX (fun d hd => (hXrel d hd).1.2.1)
  clear_value Xs
  -- witnesses for the kept centres
  have hwit : ∀ v ∈ V, ∃ w : List ℕ, vcode (centreOf r w) = v ∧
      CrowdedRow A Φ hΦ K₀ B i a₀ wA (rowKey a w) := by
    intro v hv
    obtain ⟨-, -, -, w, hw, hL⟩ := GKept.nom A _ _ (hV v hv)
    exact ⟨w, hw, hL⟩
  choose! W hW hWL using hwit
  have hboxV : ∀ v ∈ V, BoxOK b₀ wB (vdec v) := fun v hv => (GKept.nom A _ _ (hV v hv)).2.1
  have hcentre : ∀ v ∈ V, centreOf r (W v) = vdec v := by
    intro v hv
    have h := congrArg vdec (hW v hv)
    rwa [vdec_vcode] at h
  -- the rows
  have hrow : ∀ v ∈ V, ∃ N ⊆ Xs, 2 ^ Q * 2 ^ T ≤ 2 * N.card ∧
      ∀ d ∈ N, RowRelD A Φ K₀ B a₀ wA (rowKey a (W v)) d ∧
        windowCount V q cw i v (slopeLabel i q (vdec v) (vdec d)) < 2 ^ M :=
    fun v hv => exists_row_D A Φ hΦ K₀ B i a₀ wA a (W v) v (hcentre v hv) (hWL v hv) V cw M H1
      Xs hXmem
  choose! N hNsub hNcard hNrow using hrow
  obtain ⟨v₀, hv₀⟩ := hVne
  have hXpos : 0 < Xs.card := by
    have h1 := hNcard v₀ hv₀
    have h2 := Finset.card_le_card (hNsub v₀ hv₀)
    have : 0 < 2 ^ Q * 2 ^ T := by positivity
    omega
  have hXne : Xs.Nonempty := Finset.card_pos.mp hXpos
  set P : ℝ := 2 ^ Q * 2 ^ T
  have hP : 0 < P := by positivity
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = P / (2 * Xs.card) := ⟨_, rfl⟩
  have hXR : (0 : ℝ) < Xs.card := by exact_mod_cast hXpos
  have hα : 0 < α := by rw [hαdef]; positivity
  have hXle : (Xs.card : ℝ) ≤ 2 ^ kX := by exact_mod_cast hXcard
  have hwide : ∀ v ∈ V, α * (Xs.card : ℝ) ≤ ((N v).card : ℝ) := by
    intro v hv
    have : α * (Xs.card : ℝ) = P / 2 := by rw [hαdef]; field_simp
    rw [this, div_le_iff₀ (by norm_num)]
    have h := hNcard v hv
    have : ((2 ^ Q * 2 ^ T : ℕ) : ℝ) ≤ ((2 * (N v).card : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    simp only [P]; linarith
  have hnar : ∀ v ∈ V, ∀ d ∈ N v,
      ((V.filter fun u => BadD q d u v).card : ℝ) ≤ α ^ 2 / 4 * (V.card : ℝ) := by
    intro v hv d hd
    have hdX := hXrel d (hNsub v hv hd)
    obtain ⟨hDl, hDo⟩ := hAB _ _ hdX.2 (hboxV v hv)
    have hsub (k : Fin 2) : ((sub2 (vdec d) (vdec v) k : ℚ) : ℝ) =
        ((vdec d k : ℚ) : ℝ) - (vdec v k : ℚ) := by simp [sub2]
    have hbad : (V.filter fun u => BadD q d u v).card ≤
        capOf a * 9 + windowCount V q cw i v (slopeLabel i q (vdec v) (vdec d)) :=
      bad_card_le A Φ hΦ K₀ B i a₀ wA b₀ wB a V hV lam R hq d v
      (by rw [hsub]; exact hDl) (by rw [hsub]; exact hDo _)
    have hwc := (hNrow v hv d hd).2
    have h1 : (V.filter fun u => BadD q d u v).card ≤ 9 * 2 ^ b + 2 ^ M := by
      have hc : capOf a = 2 ^ b := rfl
      rw [hc] at hbad
      omega
    have h1R : ((V.filter fun u => BadD q d u v).card : ℝ) ≤ 9 * 2 ^ b + 2 ^ M := by
      exact_mod_cast h1
    refine h1R.trans ?_
    have hn : ((9 * 2 ^ b + 2 ^ M) * 16 * (2 ^ kX) ^ 2 : ℝ) ≤ P ^ 2 * V.card := by
      simp only [P]; exact_mod_cast H2
    have hX2 : (Xs.card : ℝ) ^ 2 ≤ (2 ^ kX) ^ 2 := pow_le_pow_left₀ hXR.le hXle 2
    have : α ^ 2 / 4 * (V.card : ℝ) = P ^ 2 * V.card / (16 * (Xs.card : ℝ) ^ 2) := by
      rw [hαdef, div_pow]; field_simp; ring
    rw [this, le_div_iff₀ (by positivity)]
    have hb0 : (0 : ℝ) ≤ 9 * 2 ^ b + 2 ^ M := by positivity
    calc ((9 : ℝ) * 2 ^ b + 2 ^ M) * (16 * (Xs.card : ℝ) ^ 2)
        ≤ (9 * 2 ^ b + 2 ^ M) * (16 * (2 ^ kX) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX2 (by norm_num)) hb0
      _ = (9 * 2 ^ b + 2 ^ M) * 16 * (2 ^ kX) ^ 2 := by ring
      _ ≤ _ := hn
  have key := lemma1 Xs V N (fun d u v => BadD q d u v) α hXne ⟨v₀, hv₀⟩ hα hNsub hwide
    (fun v hv d hd => by convert hnar v hv d hd using 3)
  obtain ⟨u, hu, v, hv, hcount⟩ := key
  obtain ⟨D, hDmem, hcount⟩ : ∃ D : Finset BitString,
      (∀ d ∈ D, d ∈ Xs ∧ d ∈ N u ∧ d ∈ N v ∧ ¬ BadD q d u v) ∧
        α ^ 2 / 2 * (Xs.card : ℝ) < D.card :=
    ⟨_, fun d hd => by simp only [Finset.mem_filter] at hd; exact hd, hcount⟩
  have hDpos : 0 < D.card := by
    have : (0 : ℝ) < D.card := lt_of_le_of_lt (by positivity) hcount
    exact_mod_cast this
  obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp hDpos
  set gu := vdec u
  set gv := vdec v
  set τ : ℝ := (1 / 2 ^ q) ^ 2
  have hτ : 0 < τ := by positivity
  have hτE : E / τ + 1 = E * (2 ^ q) ^ 2 + 1 := by
    simp only [τ]; field_simp
  -- the decoding bound
  set c : BitString := pairCode (wcode (W u)) (wcode (W v))
  set Tb : ℝ := kS + (a.length + 2 * Real.logb 2 ((a.length : ℝ) + 1) + cl) +
    2 * (m + 2 * Real.logb 2 ((m : ℝ) + 1) + cl) + 2 * CK + CS +
    2 * ((2 * q + ℓO : ℕ) + 2 * Real.logb 2 (((2 * q + ℓO : ℕ) : ℝ) + 1) + cz) + Cd
  have hdecode : ∀ d ∈ D, (oraclePrefixComplexityNat A d c : ℝ) ≤ Tb := by
    intro d hd
    obtain ⟨hdX, hdu, hdv, hnb⟩ := hDmem d hd
    have hRu := (RowRelD_rowKey A Φ K₀ B a₀ wA a (W u) d).mp (hNrow u hu d hdu).1
    have hRv := (RowRelD_rowKey A Φ K₀ B a₀ wA a (W v) d).mp (hNrow v hv d hdv).1
    obtain ⟨hXd, au, πu, ⟨hau, hπu⟩, ou, hou, hcu⟩ := hRu
    obtain ⟨-, av, πv, ⟨hav, hπv⟩, ov, hov, hcv⟩ := hRv
    have hz : gridCode d r = d := hXd.1.1
    obtain ⟨g, hgbox, hgu, hgv, hside, hmem⟩ :=
      mem_decoderOutD Φ K₀ B a₀ wA hz hXd.2 hou hov hcu hcv
    have ecu : centreOf (param a 0) (W u) = gu := hcentre u hu
    have ecv : centreOf (param a 0) (W v) = gv := hcentre v hv
    rw [ecu, ecv] at hmem hside
    rw [ecu] at hgu hcu
    rw [ecv] at hgv hcv
    -- the determinant
    have hdet : τ ≤ |((det2 (sub2 (vdec d) gu) (sub2 gv gu) : ℚ) : ℝ)| := by
      simp only [BadD, not_or, not_lt] at hnb
      have e := abs_det2_swap (vdec d) gu gv
      rw [← Rat.cast_abs, e, Rat.cast_abs]
      exact hnb.2
    have hRb : ∀ k, |((g k : ℚ) : ℝ) - gu k| ≤ R ∧ |((vdec d k : ℚ) : ℝ) - gu k| ≤ R ∧
        |((g k : ℚ) : ℝ) - gv k| ≤ R ∧ |((vdec d k : ℚ) : ℝ) - gv k| ≤ R ∧
        |((gv k : ℚ) : ℝ) - gu k| ≤ R := fun k =>
      ⟨(hAB _ _ hgbox (hboxV u hu)).2 k, (hAB _ _ hXd.2 (hboxV u hu)).2 k,
        (hAB _ _ hgbox (hboxV v hv)).2 k, (hAB _ _ hXd.2 (hboxV v hv)).2 k,
        hBB _ _ (hboxV v hv) (hboxV u hu) k⟩
    have hoffb (k : Fin 2) : (gridOffset (g k) (vdec d k) r).natAbs < 2 ^ (2 * q + ℓO) := by
      have h := decoder_offset_bound r B gu gv g (vdec d) (outValue ou) (outValue ov) R τ hτ
        hRb hgu hcu hgv hcv hside hdet k
      have e : 12 * R ^ 2 * (2 * B + 2) / τ + 1 = E * (2 ^ q) ^ 2 + 1 := by rw [← hτE]
      rw [e] at h
      exact offset_natAbs_lt_D hℓO' hE0 h
    have hK := hCd _ c d (by simp) hmem
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hK
    have hKR : (oraclePrefixComplexityNat A d c : ℝ) ≤
        (oracleComplexity A (gridCode d s) : ℝ) + oracleComplexity A a + oracleComplexity A πu +
        oracleComplexity A πv + oracleComplexity A (natBits au) +
        oracleComplexity A (natBits av) +
        oracleComplexity A (natBits (cond (sideBit gu gv (vdec d)) 1 0)) +
        oracleComplexity A (zcode (gridOffset (g 0) (vdec d 0) r)) +
        oracleComplexity A (zcode (gridOffset (g 1) (vdec d 1) r)) + Cd := by
      have := hK
      push_cast [add_assoc] at this ⊢
      exact_mod_cast this
    have k0 : (oracleComplexity A (gridCode d s) : ℝ) ≤ kS := by exact_mod_cast hXd.1.2.2
    have k1 := hcl a a.length le_rfl
    have k2 := hcl πu m hπu
    have k3 := hcl πv m hπv
    have hK₀lt : 2 * K₀ < 2 ^ ℓK := lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
    have hK₀ (n : ℕ) (hn : n ≤ 2 * K₀) : (oracleComplexity A (natBits n) : ℝ) ≤ CK :=
      hcn n ℓK (lt_of_le_of_lt hn hK₀lt)
    have k4 := hK₀ au hau
    have k5 := hK₀ av hav
    have k8 : (oracleComplexity A (natBits (cond (sideBit gu gv (vdec d)) 1 0)) : ℝ) ≤ CS := by
      have h := hcn (cond (sideBit gu gv (vdec d)) 1 0) 1 (by cases sideBit gu gv (vdec d) <;> simp)
      simpa [CS] using h
    have k6 := hcz _ _ (hoffb 0)
    have k7 := hcz _ _ (hoffb 1)
    simp only [Tb]
    linarith
  -- Kraft
  set K : ℕ := ⌊Tb⌋₊
  have hDle : D.card ≤ 2 ^ K := oracleConditionalSublevel_card_le A c D K (fun d hd => by
    have := hdecode d hd
    exact Nat.le_floor this)
  have hT0 : 0 ≤ Tb := le_trans (Nat.cast_nonneg _) (hdecode d₀ hd₀)
  have hKT : (K : ℝ) ≤ Tb := Nat.floor_le hT0
  have hlt : (2 : ℝ) ^ (2 * (Q + T)) < 2 ^ (kX + K + 3) := by
    have h1 : α ^ 2 / 2 * (Xs.card : ℝ) = (2 : ℝ) ^ (2 * (Q + T)) / (8 * Xs.card) := by
      rw [hαdef, div_pow]
      have : P ^ 2 = (2 : ℝ) ^ (2 * (Q + T)) := by
        simp only [P]; rw [← pow_add, ← pow_mul, mul_comm (Q + T) 2]
      rw [this]; field_simp; ring
    rw [h1, div_lt_iff₀ (by positivity)] at hcount
    have hD : (D.card : ℝ) ≤ 2 ^ K := by exact_mod_cast hDle
    calc (2 : ℝ) ^ (2 * (Q + T)) < D.card * (8 * Xs.card) := hcount
      _ ≤ 2 ^ K * (8 * 2 ^ kX) := by gcongr
      _ = 2 ^ (kX + K + 3) := by ring
  have hlt' : 2 * (Q + T) < kX + K + 3 :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
  have hle : (2 * (Q + T) : ℝ) ≤ kX + K + 2 := by
    have : 2 * (Q + T) ≤ kX + K + 2 := by omega
    exact_mod_cast this
  have hlog : Real.logb 2 (((2 * q + ℓO : ℕ) : ℝ) + 1) ≤
      Real.logb 2 (((2 * q : ℕ) : ℝ) + 1) + Real.logb 2 ((ℓO : ℝ) + 1) := by
    push_cast
    exact logb_add_le_add_logb (by positivity) (Nat.cast_nonneg _)
  have hlog2 : Real.logb 2 (((2 * q : ℕ) : ℝ) + 1) ≤ 2 * Real.logb 2 ((q : ℝ) + 1) := by
    have := logb_add_le_add_logb (Nat.cast_nonneg (α := ℝ) q) (Nat.cast_nonneg (α := ℝ) q)
    have e : ((2 * q : ℕ) : ℝ) + 1 = (q : ℝ) + q + 1 := by push_cast; ring
    rw [e]; linarith
  have hqO : (((2 * q + ℓO : ℕ) : ℝ)) = 2 * q + ℓO := by push_cast; ring
  linarith [hqO, hlog, hlog2]

end Counting

end

end Kolmogorov.PointToSet.Cholak
