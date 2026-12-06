/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakDistanceDirection
import EffectiveDimension.Distance.CholakTheoremFourScale

/-!
# Theorem 3 (repaired) at one scale

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 3, in repaired form. Fix the target `x`, the pin `y`
and the oracle `A`, put `O = A ⊕ y` and `e = (x - y)/|x - y|`. At one
precision `r` with parent precision `q`, a failure of the half-information
bound together with retention forces one of three inequalities, each with a
logarithmic error:

* `2εr − 4q − 2δr ≤ O(log r)` (the centre of `y` is kept, and the decoding
  count of a separated pair applies);
* `K^A_{q-2}(y) ≤ 2δr + O(log r)` (the centre of `y` is dropped or cheap);
* `K^O_{q-c}(e) ≤ 2δr + O(log r)` (the true row has few crowded labels).
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped Computability

noncomputable section

/-! ## Sections of the true bins -/

section TrueSections

variable (A O : Set ℕ) (hAO : TuringReducible (charOracle A) (charOracle O)) (vO : ℕ → Q2)
  (hvO : ComputableIn {charOracle O} vO) (K₀ B : ℕ) (i : Fin 2) (a₀ : Q2) (wA : ℚ)

theorem TrueBinRel_finite (k : BitString) : {z | TrueBinRel A O vO K₀ B i a₀ wA k z}.Finite :=
  (TrueRowRelD_finite A O vO K₀ B a₀ wA (decodeFirst k)).subset (fun _ hz => hz.1)

/-- The finite section of a true bin. -/
def binF (k : BitString) : Finset BitString := (TrueBinRel_finite A O vO K₀ B i a₀ wA k).toFinset

theorem mem_binF {k z : BitString} : z ∈ binF A O vO K₀ B i a₀ wA k ↔ TrueBinRel A O vO K₀ B i a₀ wA k z :=
  Set.Finite.mem_toFinset _

theorem trueCrowded_iff (k : BitString) :
    TrueCrowded A O hAO vO hvO K₀ B i a₀ wA k ↔
      2 ^ param (decodeFirst k) 6 ≤ (binF A O vO K₀ B i a₀ wA k).card := by
  constructor
  · rintro ⟨n, hn⟩
    exact hn.trans (enumerationPrefix_length_le O _ _ k _
      (fun z hz => (mem_binF A O vO K₀ B i a₀ wA).mpr hz) n)
  · intro h
    obtain ⟨n, hn⟩ := exists_enumerationPrefix_card_le O (TrueBinRel A O vO K₀ B i a₀ wA)
      (uniformlyREIn_TrueBinRel A O hAO vO hvO K₀ B i a₀ wA) k (binF A O vO K₀ B i a₀ wA k)
      (fun z hz => (mem_binF A O vO K₀ B i a₀ wA).mp hz)
    exact ⟨n, h.trans hn⟩

/-- The labels of the targets of a true row. -/
def labelImage (a : BitString) : Finset BitString :=
  (TrueRowRelD_finite A O vO K₀ B a₀ wA a).toFinset.image
    (fun z => zcode (slopeLabel i (param a 2) (vO (param a 0)) (vdec z)))

theorem trueCrowdRel_mem_labelImage {a c : BitString}
    (h : TrueCrowdRel A O hAO vO hvO K₀ B i a₀ wA a c) :
    c ∈ labelImage A O vO K₀ B i a₀ wA a := by
  obtain ⟨hcan, hcr⟩ := h
  rw [trueCrowded_iff] at hcr
  have hpos : 0 < (binF A O vO K₀ B i a₀ wA (pairCode a c)).card :=
    lt_of_lt_of_le (pow_pos two_pos _) hcr
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  have hz' := (mem_binF A O vO K₀ B i a₀ wA).mp hz
  unfold TrueBinRel at hz'
  rw [decodeFirst_pairCode, decodeSecond_pairCode] at hz'
  obtain ⟨hrow, hlab⟩ := hz'
  refine Finset.mem_image.mpr ⟨z, (TrueRowRelD_finite A O vO K₀ B a₀ wA a).mem_toFinset.mpr hrow, ?_⟩
  rw [hlab, hcan]

theorem TrueCrowdRel_finite (a : BitString) :
    {c | TrueCrowdRel A O hAO vO hvO K₀ B i a₀ wA a c}.Finite :=
  (labelImage A O vO K₀ B i a₀ wA a).finite_toSet.subset
    (fun _ hc => trueCrowdRel_mem_labelImage A O hAO vO hvO K₀ B i a₀ wA hc)

/-- The finite set of crowded true labels. -/
def crowdF (a : BitString) : Finset BitString :=
  (TrueCrowdRel_finite A O hAO vO hvO K₀ B i a₀ wA a).toFinset

theorem mem_crowdF {a c : BitString} :
    c ∈ crowdF A O hAO vO hvO K₀ B i a₀ wA a ↔ TrueCrowdRel A O hAO vO hvO K₀ B i a₀ wA a c :=
  Set.Finite.mem_toFinset _

theorem crowdF_card_le (a : BitString) :
    (crowdF A O hAO vO hvO K₀ B i a₀ wA a).card ≤
      (TrueRowRelD_finite A O vO K₀ B a₀ wA a).toFinset.card :=
  (Finset.card_le_card fun _ hc => trueCrowdRel_mem_labelImage A O hAO vO hvO K₀ B i a₀ wA
    ((mem_crowdF A O hAO vO hvO K₀ B i a₀ wA).mp hc)).trans Finset.card_image_le

theorem TrueBinRel_congr {a a' : BitString} (h0 : param a 0 = param a' 0)
    (h1 : param a 1 = param a' 1) (h2 : param a 2 = param a' 2) (h3 : param a 3 = param a' 3)
    (h4 : param a 4 = param a' 4) (h5 : param a 5 = param a' 5) (c z : BitString) :
    TrueBinRel A O vO K₀ B i a₀ wA (pairCode a c) z ↔
      TrueBinRel A O vO K₀ B i a₀ wA (pairCode a' c) z := by
  simp only [TrueBinRel, TrueRowRelD, XRelD, XRel, decodeFirst_pairCode, decodeSecond_pairCode,
    h0, h1, h2, h3, h4, h5]

theorem binF_congr {a a' : BitString} (h0 : param a 0 = param a' 0)
    (h1 : param a 1 = param a' 1) (h2 : param a 2 = param a' 2) (h3 : param a 3 = param a' 3)
    (h4 : param a 4 = param a' 4) (h5 : param a 5 = param a' 5) (c : BitString) :
    binF A O vO K₀ B i a₀ wA (pairCode a c) = binF A O vO K₀ B i a₀ wA (pairCode a' c) := by
  ext z
  rw [mem_binF, mem_binF]
  exact TrueBinRel_congr A O vO K₀ B i a₀ wA h0 h1 h2 h3 h4 h5 c z

theorem crowdF_congr {a a' : BitString} (h0 : param a 0 = param a' 0)
    (h1 : param a 1 = param a' 1) (h2 : param a 2 = param a' 2) (h3 : param a 3 = param a' 3)
    (h4 : param a 4 = param a' 4) (h5 : param a 5 = param a' 5) (h6 : param a 6 = param a' 6) :
    crowdF A O hAO vO hvO K₀ B i a₀ wA a = crowdF A O hAO vO hvO K₀ B i a₀ wA a' := by
  ext c
  rw [mem_crowdF, mem_crowdF]
  unfold TrueCrowdRel
  rw [trueCrowded_iff, trueCrowded_iff, decodeFirst_pairCode, decodeFirst_pairCode, h6,
    binF_congr A O vO K₀ B i a₀ wA h0 h1 h2 h3 h4 h5 c]

include hAO hvO in
/-- Ranking a target inside a true bin costs the complexity of the label,
the length of the parameter record and the logarithm of the bin size. -/
theorem exists_bin_rank :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a c z : BitString) (J : ℕ),
      TrueBinRel A O vO K₀ B i a₀ wA (pairCode a c) z →
      (binF A O vO K₀ B i a₀ wA (pairCode a c)).card < 2 ^ J →
      (oracleComplexity O z : ℝ) ≤ oracleComplexity O c + a.length +
        2 * Real.logb 2 ((a.length : ℝ) + 1) + J + 2 * Real.logb 2 ((J : ℝ) + 1) + C := by
  obtain ⟨C₁, hC₁, hrank⟩ := exists_oracleComplexity_le_key_rank O
    (TrueBinRel A O vO K₀ B i a₀ wA) (uniformlyREIn_TrueBinRel A O hAO vO hvO K₀ B i a₀ wA)
  have hpc : Computable (fun xs : List BitString => pairCode xs.headI xs.tail.headI) := by
    have h1 : Computable (fun xs : List BitString => xs.headI) := Primrec.list_headI.to_comp
    have h2 : Computable (fun xs : List BitString => xs.tail.headI) :=
      Primrec.list_headI.to_comp.comp Primrec.list_tail.to_comp
    exact pairCode_computable.comp (h1.pair h2)
  obtain ⟨c₂, hc₂⟩ := oracle_tuple_bounds_composition O 2
    (fun xs => Part.some (pairCode xs.headI xs.tail.headI)) hpc.partrec.partrecIn
  obtain ⟨cl, hcl0, hcl⟩ := complexity_le_of_length_le O
  refine ⟨C₁ + c₂ + cl, by positivity, fun a c z J hz hJ => ?_⟩
  have h1 := hrank (pairCode a c) z hz J (binF A O vO K₀ B i a₀ wA)
    (fun k z' hz' => (mem_binF A O vO K₀ B i a₀ wA).mpr hz') hJ
  have h2 := hc₂ [a, c] (pairCode a c) rfl (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
  have h2' : (oracleComplexity O (pairCode a c) : ℝ) ≤
      oracleComplexity O a + oracleComplexity O c + c₂ := by exact_mod_cast h2
  have h3 := hcl a a.length le_rfl
  linarith

end TrueSections

/-! ## The scale theorem -/

/-- A ten-entry parameter record whose entries are linear in `r` has
logarithmic length. -/
theorem paramCode_length_log10 {Cp : ℝ} (hCp : 1 ≤ Cp) (r : ℕ) (l : List ℕ) (hl : l.length = 10)
    (h : ∀ n ∈ l, (n : ℝ) ≤ Cp * ((r : ℝ) + 2)) :
    ((paramCode l).length : ℝ) ≤
      20 * Real.logb 2 ((r : ℝ) + 2) + (20 * Real.logb 2 (Cp + 1) + 30) := by
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ⌈Cp * ((r : ℝ) + 2)⌉₊ := ⟨_, rfl⟩
  have hlt : ∀ n ∈ l, n < 2 ^ (Nat.log 2 P + 1) := by
    intro n hn
    have h1 : n ≤ P := by
      have h2 : (n : ℝ) ≤ P := (h n hn).trans (hP ▸ Nat.le_ceil _)
      exact_mod_cast h2
    exact lt_of_le_of_lt h1 (Nat.lt_pow_succ_log_self (by norm_num) P)
  have hlen := paramCode_length_le l _ hlt
  rw [hl] at hlen
  have hlen' : ((paramCode l).length : ℝ) ≤ 10 * (2 * ((Nat.log 2 P : ℕ) + 1 : ℝ) + 1) := by
    exact_mod_cast hlen
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hL0 : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := Real.logb_nonneg (by norm_num) (by linarith)
  have hC0 : 0 ≤ Real.logb 2 (Cp + 1) := Real.logb_nonneg (by norm_num) (by linarith)
  have hlog : (Nat.log 2 P : ℝ) ≤ Real.logb 2 (Cp + 1) + Real.logb 2 ((r : ℝ) + 2) := by
    rcases Nat.eq_zero_or_pos P with hP0 | hP0
    · rw [hP0]; simp only [Nat.log_zero_right, Nat.cast_zero]; linarith
    · have h1 := Real.natLog_le_logb P 2
      push_cast at h1
      have hPpos : (0 : ℝ) < P := by exact_mod_cast hP0
      have hP1 : (P : ℝ) ≤ Cp * ((r : ℝ) + 2) + 1 := by
        rw [hP]; exact (Nat.ceil_lt_add_one (by positivity)).le
      refine h1.trans (logb_le_lin (by linarith) hPpos hr0 ?_)
      have : Cp * ((r : ℝ) + 2) + 1 ≤ (Cp + 1) * ((r : ℝ) + 2) := by
        have : (1 : ℝ) ≤ (r : ℝ) + 2 := by linarith
        linarith
      linarith
  linarith

theorem lt_add_sub_succ (b k : ℕ) : k < b + (k + 1 - b) := by omega

/-- The window hypothesis of the counting step. -/
theorem window_budget_aux (W N cw kE T : ℕ) (hW : W * 2 ≤ 2 ^ cw) (hN : N ≤ 2 ^ kE) :
    W * N * 2 ≤ 2 ^ ((kE + cw - T) + T) := by
  calc W * N * 2 = W * 2 * N := by ring
    _ ≤ 2 ^ cw * 2 ^ kE := Nat.mul_le_mul hW hN
    _ = 2 ^ (cw + kE) := (pow_add _ _ _).symm
    _ ≤ 2 ^ ((kE + cw - T) + T) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The density hypothesis of the counting step. -/
theorem density_budget_aux (b kX Q T l N kE cw : ℕ) (hV : 2 ^ l ≤ N)
    (hi : b + 2 * kX + 9 ≤ 2 * (Q + T) + l) (hii : kE + cw + 2 * kX + 5 ≤ 2 * Q + 3 * T + l) :
    (9 * 2 ^ b + 2 ^ (kE + cw - T)) * 16 * (2 ^ kX) ^ 2 ≤ (2 ^ Q * 2 ^ T) ^ 2 * N := by
  obtain ⟨E, hE⟩ : ∃ E, E + 1 = 2 * Q + 2 * T + l := ⟨2 * Q + 2 * T + l - 1, by omega⟩
  have hb8 : 2 ^ (b + 2 * kX + 8) ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hM4 : 2 ^ ((kE + cw - T) + 2 * kX + 4) ≤ 2 ^ E :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2 : 2 ^ (b + 2 * kX + 8) = 256 * (2 ^ b * (2 ^ kX) ^ 2) := by ring
  have e3 : 2 ^ ((kE + cw - T) + 2 * kX + 4) = 16 * (2 ^ (kE + cw - T) * (2 ^ kX) ^ 2) := by
    ring
  have e4 : (2 ^ Q * 2 ^ T) ^ 2 * 2 ^ l = 2 ^ E * 2 := by
    rw [← pow_succ, hE]; ring
  rw [e2] at hb8
  rw [e3] at hM4
  calc (9 * 2 ^ b + 2 ^ (kE + cw - T)) * 16 * (2 ^ kX) ^ 2
      = 144 * (2 ^ b * (2 ^ kX) ^ 2) + 16 * (2 ^ (kE + cw - T) * (2 ^ kX) ^ 2) := by ring
    _ ≤ 2 ^ E * 2 := by omega
    _ = (2 ^ Q * 2 ^ T) ^ 2 * 2 ^ l := e4.symm
    _ ≤ (2 ^ Q * 2 ^ T) ^ 2 * N := Nat.mul_le_mul_left _ hV

/-- Theorem 3 (repaired) at one scale. -/
theorem theorem3_scale (A : Set ℕ) (x y : PlanePoint) (δ ε : ℚ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (i : Fin 2) (a₀ : Q2) (wA : ℚ) (b₀ : Q2) (wB : ℚ) {lam R : ℝ} (hlam : 0 < lam)
    (hAB : ∀ x' y' : Q2, BoxOK a₀ wA x' → BoxOK b₀ wB y' →
      lam ≤ |((x' i : ℚ) : ℝ) - (y' i : ℚ)| ∧ ∀ k, |((x' k : ℚ) : ℝ) - (y' k : ℚ)| ≤ R)
    (hBB : ∀ y₁ y₂ : Q2, BoxOK b₀ wB y₁ → BoxOK b₀ wB y₂ →
      ∀ k, |((y₁ k : ℚ) : ℝ) - (y₂ k : ℚ)| ≤ R)
    (hxi : lam ≤ |x i - y i|) (hxo : |x (oth i) - y (oth i)| ≤ R) :
    ∃ c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ r s q : ℕ, s ≤ r → 2 ≤ q → c ≤ q → q < r →
      2 / (2 : ℝ) ^ q ≤ lam →
      BoxOK a₀ wA (realDyadicGrid x r) → BoxOK b₀ wB (trueCentre y r) →
      RetainsPointAt A y x δ r → ¬ MixedHalfAt A y x (dist x y) ε r s →
      2 * (ε : ℝ) * r - 4 * q - 2 * (δ : ℝ) * r ≤ C * Real.logb 2 ((r : ℝ) + 2) + C ∨
      (precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius (q - 2)) : ℝ) ≤
        2 * (δ : ℝ) * r + C * Real.logb 2 ((r : ℝ) + 2) + C ∨
      (precisionComplexityNat (euclideanPresentation 2) (oracleJoin A (pointOracle y))
          (pinnedRadialDirection y x) (dyadicRadius (q - c)) : ℝ) ≤
        2 * (δ : ℝ) * r + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  classical
  set O := oracleJoin A (pointOracle y) with hO
  obtain ⟨Φ, hΦ, hmono, huse⟩ := exists_universal_string_operator O
  have hAO : TuringReducible (charOracle A) (charOracle O) := oracle_joins A (pointOracle y)
  have hvO : ComputableIn {charOracle O} (trueCentre y) := trueCentre_computableIn A y
  -- constants
  obtain ⟨C₁, hC₁, hfail⟩ := failure_program_D A y x ε
  obtain ⟨C₂, hC₂, hchain⟩ := grid_chain A x
  obtain ⟨C₃, hC₃, hret⟩ := retention_grid A y x δ
  obtain ⟨C₄, hC₄, hbinr⟩ := exists_bin_rank A O hAO (trueCentre y) hvO 8 8 i a₀ wA
  obtain ⟨C₉, hC₉, hcrowdr⟩ := exists_oracleComplexity_le_short_rank O
    (TrueCrowdRel A O hAO (trueCentre y) hvO 8 8 i a₀ wA)
    (uniformlyREIn_TrueCrowdRel A O hAO (trueCentre y) hvO 8 8 i a₀ wA)
  obtain ⟨C₅, hC₅, hrankV⟩ := exists_oracleComplexity_le_short_rank A
    (KeptD A Φ hΦ 8 8 i a₀ wA b₀ wB) (uniformlyREIn_GKept A _ _)
  obtain ⟨C₆, hC₆, hcount⟩ := decoding_count_D A Φ hΦ 8 8 i a₀ wA b₀ wB lam R hAB hBB
  obtain ⟨C₇, hC₇, hover⟩ := overloadedParent_complexity_le_rank_budget A
    (NomRelD A Φ hΦ 8 8 i a₀ wA b₀ wB) (uniformlyREIn_NomRelD A Φ hΦ 8 8 i a₀ wA b₀ wB)
    parentOf parentOf_computable capOf capOf_computable (fun a => pow_pos two_pos _)
  obtain ⟨c₈, hc₈⟩ := oracle_precision_parameter_finite_cost A
    (fun _ : Unit => fun p : BitString × ℕ => gridCode p.1 p.2)
    (fun _ => gridCode_computable Computable.fst Computable.snd)
  obtain ⟨c₀, hc₀⟩ := trueCentre_complexity_le A
  obtain ⟨Mx, hMx, hlinx⟩ := advisedGridCode_complexity_linear_at_point 2 (by decide) A x
  obtain ⟨Me, hMe, hline⟩ := advisedGridCode_complexity_linear_at_point 2 (by decide) A y
  obtain ⟨cd, Cd, hdir⟩ := direction_precision_le_label O y x i hlam hxi hxo
  obtain ⟨cw, hcw⟩ : ∃ cw : ℕ, (2 * windowWidth lam R + 1) * 2 ≤ 2 ^ cw :=
    ⟨_, Nat.lt_two_pow_self.le⟩
  -- derived constants
  obtain ⟨Cp, hCp⟩ : ∃ Cp : ℝ, Cp = 1 + 2 * Mx + 3 * C₁ + Me + 4 + |c₀| := ⟨_, rfl⟩
  have hCp1 : 1 ≤ Cp := by rw [hCp]; linarith [abs_nonneg c₀]
  obtain ⟨Da, hDa⟩ : ∃ Da : ℝ, Da = 20 * Real.logb 2 (Cp + 1) + 30 := ⟨_, rfl⟩
  have hDa0 : 0 ≤ Da := by
    rw [hDa]; have := Real.logb_nonneg (b := 2) (by norm_num) (show (1 : ℝ) ≤ Cp + 1 by linarith)
    linarith
  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ, Kb = Cp + 2 * Da + 90 := ⟨_, rfl⟩
  have hKb1 : 1 ≤ Kb := by rw [hKb]; linarith
  obtain ⟨lK, hlK⟩ : ∃ lK : ℝ, lK = Real.logb 2 Kb := ⟨_, rfl⟩
  have hlK0 : 0 ≤ lK := by rw [hlK]; exact Real.logb_nonneg (by norm_num) hKb1
  have hcw0 : (0 : ℝ) ≤ cw := Nat.cast_nonneg cw
  -- the retention loss and the crowding loss
  obtain ⟨K3, hK3⟩ : ∃ K : ℝ, K = 3 * Da + 6 * lK + C₃ + C₄ + C₉ + 5 := ⟨_, rfl⟩
  obtain ⟨K4, hK4⟩ : ∃ K : ℝ, K = 2 * Da + 2 * lK + 3 + C₉ := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 2 * Da + 2 * lK + C₅ + 11 := ⟨_, rfl⟩
  obtain ⟨Kθ, hKθ⟩ : ∃ K : ℝ, K = 2 * K3 + K4 + cw + 2 * Da + 2 * lK + C₅ + 10 := ⟨_, rfl⟩
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = 400 + 4 * C₁ + 4 * C₂ + 8 * C₃ + 8 * C₄ + 8 * C₉ + 8 * C₅ +
    4 * C₆ + 4 * C₇ + 4 * |c₈| + 4 * |Cd| + 80 * Da + 80 * lK + 8 * cw := ⟨_, rfl⟩
  have hCf0 : 0 ≤ Cf := by rw [hCf]; positivity
  refine ⟨cd, Cf, hCf0, ?_⟩
  intro r s q hs hq2 hcdq hqr hlamq hboxX hboxY hretain hnot
  -- notation
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.logb 2 ((r : ℝ) + 2) := ⟨_, rfl⟩
  rw [← hL]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hL0 : 0 ≤ L := by rw [hL]; exact Real.logb_nonneg (by norm_num) (by linarith)
  have hLr : L ≤ 2 * ((r : ℝ) + 2) := by rw [hL]; exact logb_two_le_two_mul (by linarith)
  have hlog : ∀ y : ℝ, 0 < y → y ≤ Kb * ((r : ℝ) + 2) → Real.logb 2 y ≤ lK + L := by
    intro y hy h
    rw [hlK, hL]
    exact logb_le_lin (by linarith) hy hr0 h
  have hsr : (s : ℝ) ≤ r := by exact_mod_cast hs
  have hDar : Da ≤ Da * ((r : ℝ) + 2) := le_mul_of_one_le_right hDa0 (by linarith)
  have hlog' : ∀ y : ℝ, 0 < y → y ≤ Cp * ((r : ℝ) + 2) + 2 * (20 * L + Da) + 3 →
      Real.logb 2 y ≤ lK + L := by
    intro y hy h
    refine hlog y hy ?_
    rw [hKb]
    linarith only [h, hLr, hDar, hr0]
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hq' : (q : ℝ) ≤ r := by exact_mod_cast hqr.le
  -- the failure program
  obtain ⟨π, hπ, hm⟩ := hfail r s hs hnot
  rw [← hL] at hm
  -- complexities
  obtain ⟨kX, hkX⟩ : ∃ k, k = oracleComplexity A (xCode x r) := ⟨_, rfl⟩
  obtain ⟨kS, hkS⟩ : ∃ k, k = oracleComplexity A (xCode x s) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ k, k = oraclePrefixComplexityNat A (xCode x r) (xCode x s) := ⟨_, rfl⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z, z = vcode (trueCentre y r) := ⟨_, rfl⟩
  obtain ⟨kE, hkE⟩ : ∃ k, k = oracleComplexity A z₀ := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ k, k = π.length := ⟨_, rfl⟩
  rw [← hJ, ← hmdef] at hm
  have hch := hchain r s hs
  rw [← hkX, ← hkS, ← hJ, ← hL] at hch
  have hXlin : (kX : ℝ) + 1 ≤ Mx * ((r : ℝ) + 2) := by rw [hkX]; exact hlinx [] r
  have hSlin : (kS : ℝ) + 1 ≤ Mx * ((r : ℝ) + 2) := by
    have h1 : (kS : ℝ) + 1 ≤ Mx * ((s : ℝ) + 2) := by rw [hkS]; exact hlinx [] s
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hMx.le)
  have hJlin : (J : ℝ) + 1 ≤ Mx * ((r : ℝ) + 2) := by rw [hJ]; exact hlinx (xCode x s) r
  have hElin : (kE : ℝ) ≤ (Me + 4 + |c₀|) * ((r : ℝ) + 2) := by
    have h1 := hc₀ y r
    have h2 := hline [] r
    have h3 : Real.logb 2 ((r : ℝ) + 1) ≤ 2 * ((r : ℝ) + 1) := logb_two_le_two_mul (by linarith)
    have h4 : (kE : ℝ) ≤ (oracleComplexity A (vcode (realDyadicGrid y r)) : ℝ) +
        2 * Real.logb 2 ((r : ℝ) + 1) + c₀ := by rw [hkE, hz₀]; exact h1
    have h5 : (oracleComplexity A (vcode (realDyadicGrid y r)) : ℝ) + 1 ≤ Me * ((r : ℝ) + 2) := h2
    have h6 : |c₀| ≤ |c₀| * ((r : ℝ) + 2) := le_mul_of_one_le_right (abs_nonneg c₀) (by linarith)
    linarith [le_abs_self c₀]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmlin : (m : ℝ) ≤ (Mx + 3 * C₁) * ((r : ℝ) + 2) := by
    have : (ε : ℝ) * r ≥ 0 := mul_nonneg (by exact_mod_cast hε) hr0
    have h1 : C₁ * L ≤ C₁ * (2 * ((r : ℝ) + 2)) := mul_le_mul_of_nonneg_left hLr hC₁
    have h2 : C₁ ≤ C₁ * ((r : ℝ) + 2) := le_mul_of_one_le_right hC₁ (by linarith)
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    linarith
  -- the label of the target and its complexity
  obtain ⟨j₀, hj₀⟩ : ∃ j, j = slopeLabel i q (trueCentre y r) (realDyadicGrid x r) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ k, k = oracleComplexity O (zcode j₀) := ⟨_, rfl⟩
  -- the parameter records
  obtain ⟨a₀', ha₀'⟩ : ∃ a, a = paramCode [r, s, q, kX, kS, m, 0, 0, 0, 0] := ⟨_, rfl⟩
  obtain ⟨binS, hbinSdef⟩ : ∃ S, S = binF A O (trueCentre y) 8 8 i a₀ wA (pairCode a₀' (zcode j₀)) :=
    ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Nat.log 2 binS.card := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ a, a = paramCode [r, s, q, kX, kS, m, Q, 0, 0, 0] := ⟨_, rfl⟩
  obtain ⟨crS, hcrSdef⟩ : ∃ S, S = crowdF A O hAO (trueCentre y) hvO 8 8 i a₀ wA a₁ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = Nat.log 2 crS.card := ⟨_, rfl⟩
  obtain ⟨Rb, hRb⟩ : ∃ R : ℝ, R = (kE : ℝ) + 2 * ((Q : ℝ) + T) - 2 * kX - (40 * L + 2 * L + Λ) :=
    ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = ⌊Rb⌋₊ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = paramCode [r, s, q, kX, kS, m, Q, kE, b, T] := ⟨_, rfl⟩
  have hp (j : ℕ) (hj : j < 10) : param a j = [r, s, q, kX, kS, m, Q, kE, b, T][j] := by
    rw [ha]; exact param_paramCode _ j (by simpa using hj)
  have hpA (j : ℕ) (hj : j < 10) : param a₀' j = [r, s, q, kX, kS, m, 0, 0, 0, 0][j] := by
    rw [ha₀']; exact param_paramCode _ j (by simpa using hj)
  have hpB (j : ℕ) (hj : j < 10) : param a₁ j = [r, s, q, kX, kS, m, Q, 0, 0, 0][j] := by
    rw [ha₁]; exact param_paramCode _ j (by simpa using hj)
  have hp0 : param a 0 = r := hp 0 (by norm_num)
  have hp1 : param a 1 = s := hp 1 (by norm_num)
  have hp2 : param a 2 = q := hp 2 (by norm_num)
  have hp3 : param a 3 = kX := hp 3 (by norm_num)
  have hp4 : param a 4 = kS := hp 4 (by norm_num)
  have hp5 : param a 5 = m := hp 5 (by norm_num)
  have hp6 : param a 6 = Q := hp 6 (by norm_num)
  have hp7 : param a 7 = kE := hp 7 (by norm_num)
  have hp8 : param a 8 = b := hp 8 (by norm_num)
  have hp9 : param a 9 = T := hp 9 (by norm_num)
  have hbinS : binF A O (trueCentre y) 8 8 i a₀ wA (pairCode a (zcode j₀)) = binS := by
    rw [hbinSdef]
    exact binF_congr A O (trueCentre y) 8 8 i a₀ wA
      (by rw [hp0, hpA 0 (by norm_num)]; rfl) (by rw [hp1, hpA 1 (by norm_num)]; rfl)
      (by rw [hp2, hpA 2 (by norm_num)]; rfl) (by rw [hp3, hpA 3 (by norm_num)]; rfl)
      (by rw [hp4, hpA 4 (by norm_num)]; rfl) (by rw [hp5, hpA 5 (by norm_num)]; rfl) _
  have hcrS : crowdF A O hAO (trueCentre y) hvO 8 8 i a₀ wA a = crS := by
    rw [hcrSdef]
    exact crowdF_congr A O hAO (trueCentre y) hvO 8 8 i a₀ wA
      (by rw [hp0, hpB 0 (by norm_num)]; rfl) (by rw [hp1, hpB 1 (by norm_num)]; rfl)
      (by rw [hp2, hpB 2 (by norm_num)]; rfl) (by rw [hp3, hpB 3 (by norm_num)]; rfl)
      (by rw [hp4, hpB 4 (by norm_num)]; rfl) (by rw [hp5, hpB 5 (by norm_num)]; rfl)
      (by rw [hp6, hpB 6 (by norm_num)]; rfl)
  -- the target lies in the true bin of its label
  have hxrow : TrueRowRelD A O (trueCentre y) 8 8 a₀ wA a (xCode x r) :=
    xCode_trueRowD A y x a₀ wA hs hboxX π hπ hp0 hp1
      (by rw [hp3, hkX]) (by rw [hp4, hkS]) (by rw [hp5, hmdef])
  have hvdec : vdec (xCode x r) = realDyadicGrid x r := vdec_vcode _
  have hxbin : TrueBinRel A O (trueCentre y) 8 8 i a₀ wA (pairCode a (zcode j₀)) (xCode x r) :=
    (TrueBinRel_pairCode A O (trueCentre y) 8 8 i a₀ wA a j₀ _).mpr
      ⟨hxrow, by rw [hp2, hp0, hvdec, hj₀]⟩
  have hbinpos : 0 < binS.card := by
    rw [← hbinS]
    exact Finset.card_pos.mpr ⟨_, (mem_binF A O (trueCentre y) 8 8 i a₀ wA).mpr hxbin⟩
  have hQle : 2 ^ Q ≤ binS.card := by rw [hQ]; exact Nat.pow_log_le_self 2 hbinpos.ne'
  have hQlt : binS.card < 2 ^ (Q + 1) := by rw [hQ]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  -- the label is crowded
  have hcrowd : TrueCrowdRel A O hAO (trueCentre y) hvO 8 8 i a₀ wA a (zcode j₀) := by
    refine ⟨by rw [zdecode_zcode], ?_⟩
    rw [trueCrowded_iff, decodeFirst_pairCode, hp6, hbinS]
    exact hQle
  have hcrpos : 0 < crS.card := by
    rw [← hcrS]
    exact Finset.card_pos.mpr ⟨_, (mem_crowdF A O hAO (trueCentre y) hvO 8 8 i a₀ wA).mpr hcrowd⟩
  have hTle : 2 ^ T ≤ crS.card := by rw [hT]; exact Nat.pow_log_le_self 2 hcrpos.ne'
  have hTlt : crS.card < 2 ^ (T + 1) := by rw [hT]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  -- sizes of `Q` and `T`
  have hQX : Q ≤ kX := by
    have hc : binS.card ≤ 2 ^ kX := by
      refine oracleConditionalSublevel_card_le A [] binS kX (fun z hz => ?_)
      rw [hbinSdef] at hz
      have h := ((mem_binF A O (trueCentre y) 8 8 i a₀ wA).mp hz).1.1.1.2.1
      rw [decodeFirst_pairCode, hpA 3 (by norm_num)] at h
      exact h
    rw [hQ]; exact log_le_of_card_le hc
  have hTX : T ≤ kX := by
    have hc : crS.card ≤ 2 ^ kX := by
      refine (le_of_eq_of_le (by rw [hcrSdef]) (crowdF_card_le A O hAO (trueCentre y) hvO 8 8 i
        a₀ wA a₁)).trans ?_
      refine oracleConditionalSublevel_card_le A [] _ kX (fun z hz => ?_)
      have h := ((TrueRowRelD_finite A O (trueCentre y) 8 8 a₀ wA a₁).mem_toFinset.mp hz).1.1.2.1
      rw [hpB 3 (by norm_num)] at h
      exact h
    rw [hT]; exact log_le_of_card_le hc
  have hQXr : (Q : ℝ) ≤ kX := by exact_mod_cast hQX
  have hTXr : (T : ℝ) ≤ kX := by exact_mod_cast hTX
  -- parameter sizes
  have hRble : Rb ≤ kE + 2 * kX := by
    have : (0 : ℝ) ≤ 40 * L + 2 * L + Λ := by rw [hΛ]; positivity
    rw [hRb]; linarith
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hbE : (b : ℝ) ≤ kE + 2 * kX := by
    rw [hb]
    rcases le_or_gt 0 Rb with h | h
    · exact (Nat.floor_le h).trans hRble
    · rw [Nat.floor_eq_zero.mpr (by linarith)]; push_cast; positivity
  have hr2 : (0 : ℝ) ≤ (r : ℝ) + 2 := by linarith
  have hc1 : (r : ℝ) ≤ Cp * ((r : ℝ) + 2) := by
    have : (r : ℝ) ≤ 1 * ((r : ℝ) + 2) := by linarith
    exact this.trans (mul_le_mul_of_nonneg_right hCp1 hr2)
  have hc2 : Mx * ((r : ℝ) + 2) ≤ Cp * ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right (by rw [hCp]; linarith [abs_nonneg c₀]) hr2
  have hc3 : (Mx + 3 * C₁) * ((r : ℝ) + 2) ≤ Cp * ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right (by rw [hCp]; linarith [abs_nonneg c₀]) hr2
  have hc4 : (Me + 4 + |c₀|) * ((r : ℝ) + 2) ≤ Cp * ((r : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right (by rw [hCp]; linarith [abs_nonneg c₀]) hr2
  have hbE' : (b : ℝ) ≤ Cp * ((r : ℝ) + 2) := by
    have h1 : (Me + 4 + |c₀| + 2 * Mx) * ((r : ℝ) + 2) ≤ Cp * ((r : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right (by rw [hCp]; linarith [abs_nonneg c₀]) hr2
    have hk0 : (0 : ℝ) ≤ kX := Nat.cast_nonneg kX
    linarith
  have halen : (a.length : ℝ) ≤ 20 * L + Da := by
    rw [ha, hL, hDa]
    refine paramCode_length_log10 hCp1 r _ (by rfl) ?_
    intro n hn
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
    rcases hn with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;>
      linarith only [hc1, hc2, hc3, hc4, hq', hsr, hXlin, hSlin, hmlin, hQXr, hTXr, hElin, hbE',
        hq0]
  have ha0 : (0 : ℝ) ≤ a.length := Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hkX0 : (0 : ℝ) ≤ kX := Nat.cast_nonneg kX
  -- the crowd rank: the label is cheap relative to the number of crowded labels
  have hHT : (H : ℝ) ≤ T + 42 * L + K4 := by
    have h1 := hcrowdr a (zcode j₀) hcrowd (T + 1)
      (fun a' => crowdF A O hAO (trueCentre y) hvO 8 8 i a₀ wA a')
      (fun a' z hz => (mem_crowdF A O hAO (trueCentre y) hvO 8 8 i a₀ wA).mpr hz)
      (by rw [hcrS]; exact hTlt)
    rw [← hH] at h1
    push_cast at h1
    have h2 : Real.logb 2 ((T : ℝ) + 1 + 2 * a.length + 2) ≤ lK + L :=
      hlog' _ (by positivity) (by linarith only [hTXr, hXlin, hc2, halen])
    rw [hK4]
    linarith only [h1, h2, halen]
  -- the retention bound for `Q + T`
  have htlow : (kX : ℝ) - (Q + T) ≤ (δ : ℝ) * r + 74 * L + K3 := by
    have h1 := hret r hretain
    rw [← hkX, ← hL] at h1
    have h2 := hbinr a (zcode j₀) (xCode x r) (Q + 1) hxbin (by rw [hbinS]; exact hQlt)
    rw [← hH] at h2
    push_cast at h2
    have h3 : Real.logb 2 ((a.length : ℝ) + 1) ≤ lK + L :=
      hlog' _ (by positivity) (by linarith only [halen, hc1, hr0, hL0, hDa0])
    have h4 : Real.logb 2 ((Q : ℝ) + 1 + 1) ≤ lK + L :=
      hlog' _ (by positivity) (by linarith only [hQXr, hXlin, hc2, hL0, hDa0])
    rw [hK3]
    rw [hK4] at hHT
    linarith only [h1, h2, h3, h4, hHT, halen]
  have hCfL : (400 + 4 * C₁ + 4 * C₂) * L ≤ Cf * L :=
    mul_le_mul_of_nonneg_right (by
      rw [hCf]; linarith [abs_nonneg c₈, abs_nonneg Cd, hC₃, hC₄, hC₉, hC₅, hC₆, hC₇, hDa0, hlK0,
        hcw0]) hL0
  have hC₁L := mul_nonneg hC₁ hL0
  have hC₂L := mul_nonneg hC₂ hL0
  have hlogq : Real.logb 2 ((q : ℝ) + 1) ≤ lK + L :=
    hlog' _ (by positivity) (by linarith only [hq', hc1, hL0, hDa0])
  have hc8 := le_abs_self c₈
  have hc8' := abs_nonneg c₈
  have hCd := le_abs_self Cd
  have hCd' := abs_nonneg Cd
  have hδr : (0 : ℝ) ≤ δ * r := mul_nonneg (by exact_mod_cast hδ) hr0
  -- the parent of the true centre
  have hgrid0 : gridCode z₀ (param a 0) = z₀ := by
    rw [hp0, hz₀, gridCode_vcode]
    unfold trueCentre
    rw [grid_grid _ le_rfl]
  have hparent : (precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius (q - 2)) : ℝ)
      ≤ oracleComplexity A (gridCode z₀ q) := by
    have h := trueCentre_parent_precision A y hq2 hqr
    rw [hz₀, gridCode_vcode]
    exact_mod_cast h
  have hpc : (oracleComplexity A (gridCode z₀ q) : ℝ) ≤
      kE + 2 * Real.logb 2 ((q : ℝ) + 1) + c₈ := by
    have := hc₈ () z₀ q
    rw [hkE]
    exact this
  rcases le_or_gt 0 Rb with hRb0 | hRb0
  swap
  · -- the centre itself is cheap
    right; left
    have h1 : (kE : ℝ) < 2 * kX - 2 * (Q + T) + 42 * L + Λ := by
      rw [hRb] at hRb0; linarith only [hRb0]
    rw [hΛ] at h1
    rw [hK3] at htlow
    rw [hCf]
    rw [hCf] at hCfL
    linarith only [hparent, hpc, hlogq, h1, htlow, hL0, hlK0, hDa0, hC₃, hC₄, hC₉, hC₅, hC₇, hc8,
      hCfL, hC₁, hC₂, hC₆, hC₁L, hC₂L, hc8', hcw0, hCd']
  rcases lt_or_ge (H : ℝ) (2 * (δ : ℝ) * r + 232 * L + Kθ) with hHs | hHl
  · -- the label is cheap: the direction is cheap
    right; right
    have h1 := hdir q r hcdq hqr.le
    rw [← hj₀, ← hH] at h1
    rw [hKθ, hK3, hK4] at hHs
    rw [hCf]
    rw [hCf] at hCfL
    linarith only [h1, hHs, hlogq, hL0, hlK0, hDa0, hC₃, hC₄, hC₉, hC₅, hC₇, hc8,
      hCfL, hC₁, hC₂, hC₆, hC₁L, hC₂L, hc8', hcw0, hCd, hCd']
  have hbfl : (b : ℝ) ≤ Rb := hb ▸ Nat.floor_le hRb0
  have hbgt : Rb - 1 < b := hb ▸ Nat.sub_one_lt_floor Rb
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  -- the true centre is nominated
  obtain ⟨n, hn⟩ := exists_enumerationPrefix_card_le O
    (TrueCrowdRel A O hAO (trueCentre y) hvO 8 8 i a₀ wA)
    (uniformlyREIn_TrueCrowdRel A O hAO (trueCentre y) hvO 8 8 i a₀ wA) a crS
    (fun z hz => by
      rw [← hcrS] at hz; exact (mem_crowdF A O hAO (trueCentre y) hvO 8 8 i a₀ wA).mp hz)
  obtain ⟨w, hcent, hrow⟩ := exists_prefix_crowdedRow A y Φ hΦ hmono huse hAO hvO 8 8 i a₀ wA a
    ⟨n, by rw [hp9]; exact hTle.trans hn⟩
  have hnom : NomRelD A Φ hΦ 8 8 i a₀ wA b₀ wB a z₀ :=
    ⟨hgrid0, by rw [hz₀, vdec_vcode]; exact hboxY, by rw [hp7, hkE], w,
      by rw [hcent, hp0, hz₀], hrow⟩
  by_cases hkept : KeptD A Φ hΦ 8 8 i a₀ wA b₀ wB a z₀
  · -- kept: count the common targets
    left
    obtain ⟨V, hVdef⟩ : ∃ V : Finset BitString,
        V = (KeptD_finite A Φ hΦ 8 8 i a₀ wA b₀ wB a).toFinset := ⟨_, rfl⟩
    have hVmem : ∀ z, z ∈ V ↔ KeptD A Φ hΦ 8 8 i a₀ wA b₀ wB a z :=
      fun z => by rw [hVdef]; exact Set.Finite.mem_toFinset _
    have hVne : V.Nonempty := ⟨z₀, (hVmem z₀).mpr hkept⟩
    have hVcard : V.card ≤ 2 ^ kE := by
      refine oracleConditionalSublevel_card_le A [] V kE (fun z hz => ?_)
      have h := (GKept.nom A _ _ ((hVmem z).mp hz)).2.2.1
      rw [hp7] at h
      exact h
    have hlogV : Nat.log 2 V.card ≤ kE := log_le_of_card_le hVcard
    have hlogV' : (Nat.log 2 V.card : ℝ) ≤ kE := by exact_mod_cast hlogV
    have hrk := hrankV a z₀ hkept (Nat.log 2 V.card + 1)
      (fun a' => (KeptD_finite A Φ hΦ 8 8 i a₀ wA b₀ wB a').toFinset)
      (fun a' z hz => (Set.Finite.mem_toFinset _).mpr hz)
      (by rw [← hVdef]; exact Nat.lt_pow_succ_log_self (by norm_num) _)
    rw [← hkE] at hrk
    push_cast at hrk
    have hl : Real.logb 2 ((Nat.log 2 V.card : ℝ) + 1 + 2 * a.length + 2) ≤ lK + L :=
      hlog' _ (by positivity) (by linarith only [hlogV', hElin, hc4, halen])
    have hiR : (b : ℝ) + 2 * kX + 9 ≤ 2 * ((Q : ℝ) + T) + Nat.log 2 V.card := by
      rw [hRb, hΛ] at hbfl
      linarith only [hbfl, hrk, hl, halen]
    have hiiR : (kE : ℝ) + cw + 2 * kX + 5 ≤ 2 * (Q : ℝ) + 3 * T + Nat.log 2 V.card := by
      rw [hKθ] at hHl
      linarith only [hHl, hHT, htlow, hrk, hl, halen]
    have hi : b + 2 * kX + 9 ≤ 2 * (Q + T) + Nat.log 2 V.card := by exact_mod_cast hiR
    have hii : kE + cw + 2 * kX + 5 ≤ 2 * Q + 3 * T + Nat.log 2 V.card := by exact_mod_cast hiiR
    have hH1 : (2 * windowWidth lam R + 1) * V.card * 2 ≤ 2 ^ ((kE + cw - T) + param a 9) := by
      rw [hp9]; exact window_budget_aux _ _ cw kE T hcw hVcard
    have hH2 : (9 * 2 ^ param a 8 + 2 ^ (kE + cw - T)) * 16 * (2 ^ param a 3) ^ 2 ≤
        (2 ^ param a 6 * 2 ^ param a 9) ^ 2 * V.card := by
      rw [hp8, hp3, hp6, hp9]
      exact density_budget_aux b kX Q T _ _ kE cw
        (Nat.pow_log_le_self 2 (Finset.card_pos.mpr hVne).ne') hi hii
    have hdc := hcount a V (kE + cw - T) (fun z hz => (hVmem z).mp hz) hVne
      (by rw [hp2]; exact hlamq) hH1 hH2
    rw [hp6, hp9, hp3, hp4, hp5, hp2] at hdc
    have hla : Real.logb 2 ((a.length : ℝ) + 1) ≤ lK + L :=
      hlog' _ (by positivity) (by linarith only [halen, hc1, hr0, hL0, hDa0])
    have hlm : Real.logb 2 ((m : ℝ) + 1) ≤ lK + L :=
      hlog' _ (by positivity) (by linarith only [hmlin, hc3, hL0, hDa0])
    have hεr : (0 : ℝ) ≤ ε := by exact_mod_cast hε
    rw [hK3] at htlow
    rw [hCf]
    rw [hCf] at hCfL
    linarith only [hdc, hm, hch, htlow, hla, hlm, hlogq, halen, hCfL, hL0, hlK0, hDa0,
      hC₃, hC₄, hC₉, hC₅, hC₇, hc8, hC₁, hC₂, hC₆, hC₁L, hC₂L, hc8', hcw0, hCd']
  · -- dropped: the parent is overloaded
    right; left
    have hov := overloaded_of_not_gkept A _ _ hnom hkept
    have hS'card : ((oracleSublevel_finite A [] (param a 7)).toFinset).card ≤ 2 ^ kE := by
      refine oracleConditionalSublevel_card_le A [] _ kE (fun z hz => ?_)
      have h := (Set.Finite.mem_toFinset _).mp hz
      rw [hp7] at h
      exact h
    have hh := hover (fun a' => (oracleSublevel_finite A [] (param a' 7)).toFinset)
      (fun a' w hw => (Set.Finite.mem_toFinset _).mpr hw.2.2.1) a (parentOf a z₀) (kE + 1 - b)
      hov (by
        show _ < 2 ^ param a 8 * 2 ^ (kE + 1 - b)
        rw [hp8, ← pow_add]
        exact lt_of_le_of_lt hS'card (Nat.pow_lt_pow_right (by norm_num)
          (lt_add_sub_succ b kE)))
    have hpar : parentOf a z₀ = gridCode z₀ q := by unfold parentOf; rw [hp2]
    rw [hpar] at hh
    have hJb : ((kE + 1 - b : ℕ) : ℝ) ≤ 2 * (δ : ℝ) * r + 190 * L + 2 * K3 + Λ + 2 := by
      have hpos : 0 ≤ 2 * (δ : ℝ) * r + 190 * L + 2 * K3 + Λ + 2 := by
        rw [hK3, hΛ]; positivity
      rcases le_total b (kE + 1) with hle | hle
      · rw [Nat.cast_sub hle]; push_cast
        rw [hRb] at hbgt
        linarith only [hbgt, htlow, hL0]
      · rw [Nat.sub_eq_zero_of_le hle]; push_cast; exact hpos
    have hJ0 : (0 : ℝ) ≤ ((kE + 1 - b : ℕ) : ℝ) := Nat.cast_nonneg _
    have hJk : ((kE + 1 - b : ℕ) : ℝ) ≤ kE + 1 := by exact_mod_cast Nat.sub_le _ _
    have hl : Real.logb 2 (((kE + 1 - b : ℕ) : ℝ) + 2 * a.length + 2) ≤ lK + L :=
      hlog' _ (by positivity) (by linarith only [hJk, hElin, hc4, halen])
    rw [hK3] at hJb
    rw [hΛ] at hJb
    rw [hCf]
    rw [hCf] at hCfL
    linarith only [hparent, hh, hl, hJb, halen, hL0, hlK0, hDa0, hC₃, hC₄, hC₉, hC₅, hC₇,
      hc8, hCfL, hC₁, hC₂, hC₆, hC₁L, hC₂L, hc8', hcw0, hCd']

end

end Kolmogorov.PointToSet.Cholak
