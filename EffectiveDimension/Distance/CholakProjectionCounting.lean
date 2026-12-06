/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakProjectionBounds
import EffectiveDimension.Oracle.LiteralLength

/-!
# Counting common targets of a separated pair

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 4, §5, steps 6 and 7.
Lemma 1 applied to the kept centre cells and their rows gives two cells
with non-adjacent parents and many common targets. Each common target is
decoded from its coarse floor, the parameter record, the two admitting
programs, two stencil indices and two integer offsets, conditioned on the
two candidate strings. Kraft's inequality then bounds the number of common
targets, which yields the counting inequality of step 7.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped Computability

noncomputable section

/-! ## Literal costs -/

theorem complexity_le_of_length_le (A : Set ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (s : BitString) (ℓ : ℕ), s.length ≤ ℓ →
      (oracleComplexity A s : ℝ) ≤ ℓ + 2 * Real.logb 2 ((ℓ : ℝ) + 1) + c := by
  obtain ⟨c, hc⟩ := oracleComplexity_le_length_add_log A
  refine ⟨|c|, abs_nonneg _, fun s ℓ h => ?_⟩
  have h1 := hc s
  have hl : (s.length : ℝ) ≤ ℓ := by exact_mod_cast h
  have h2 : Real.logb 2 ((s.length : ℝ) + 1) ≤ Real.logb 2 ((ℓ : ℝ) + 1) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  linarith [le_abs_self c]

theorem complexity_natBits_le (A : Set ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n ℓ : ℕ, n < 2 ^ ℓ →
      (oracleComplexity A (natBits n) : ℝ) ≤ ℓ + 2 * Real.logb 2 ((ℓ : ℝ) + 1) + c := by
  obtain ⟨c, hc0, hc⟩ := complexity_le_of_length_le A
  exact ⟨c, hc0, fun n ℓ h => hc _ ℓ (length_natBits_le_of_lt h)⟩

theorem zcode_computable : Computable zcode :=
  (natBits_computable.comp Computable.encode).of_eq (fun _ => rfl)

theorem complexity_zcode_le (A : Set ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (k : ℤ) (ℓ : ℕ), k.natAbs < 2 ^ ℓ →
      (oracleComplexity A (zcode k) : ℝ) ≤ ℓ + 2 * Real.logb 2 ((ℓ : ℝ) + 1) + c := by
  obtain ⟨c₀, hc₀, h₀⟩ := complexity_natBits_le A
  have hpos : Computable (fun w : BitString => zcode ((decodeBits w : ℕ) : ℤ)) :=
    zcode_computable.comp (ComputableReals.primrec_natCastInt.to_comp.comp decodeBits_computable)
  have hneg : Computable (fun w : BitString => zcode (-((decodeBits w : ℕ) : ℤ))) := by
    have h := ComputableReals.primrec_natSubInt.to_comp.comp (Computable.const 0)
      decodeBits_computable
    exact (zcode_computable.comp h).of_eq (fun w => by simp)
  obtain ⟨c₁, h₁⟩ := oracle_output_map_le A _ hpos
  obtain ⟨c₂, h₂⟩ := oracle_output_map_le A _ hneg
  refine ⟨c₀ + c₁ + c₂, by positivity, fun k ℓ hk => ?_⟩
  have hb := h₀ k.natAbs ℓ hk
  have hdec : decodeBits (natBits k.natAbs) = k.natAbs := by
    simp [natBits, decodeBits_natBits]
  rcases Int.natAbs_eq k with h | h
  · have e := h₁ (natBits k.natAbs) []
    simp only [hdec] at e
    rw [← h] at e
    have e' : (oracleComplexity A (zcode k) : ℝ) ≤
        (oracleComplexity A (natBits k.natAbs) : ℝ) + c₁ := by exact_mod_cast e
    have : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg _
    linarith
  · have e := h₂ (natBits k.natAbs) []
    simp only [hdec] at e
    rw [← h] at e
    have e' : (oracleComplexity A (zcode k) : ℝ) ≤
        (oracleComplexity A (natBits k.natAbs) : ℝ) + c₂ := by exact_mod_cast e
    have : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    linarith

theorem logb_add_le_add_logb {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.logb 2 (x + y + 1) ≤ Real.logb 2 (x + 1) + Real.logb 2 (y + 1) := by
  rw [← Real.logb_mul (by positivity) (by positivity)]
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)

theorem offset_natAbs_lt {k : ℤ} {q B : ℕ}
    (h : |(k : ℝ)| ≤ 8 * B * 2 ^ q + 1) : k.natAbs < 2 ^ (q + (8 * B + 1)) := by
  have hpow : ((8 * B + 1 : ℕ) : ℝ) + 1 ≤ 2 ^ (8 * B + 1) := by
    have := Nat.lt_two_pow_self (n := 8 * B + 1)
    exact_mod_cast this
  have hq : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  have : ((k.natAbs : ℕ) : ℝ) < 2 ^ (q + (8 * B + 1)) := by
    rw [Nat.cast_natAbs, Int.cast_abs, pow_add]
    push_cast at hpow
    nlinarith
  exact_mod_cast this

/-! ## The counting inequality -/

section Counting

variable (A : Set ℕ) (Φ : List ℕ × ℕ →. ℕ) (hΦ : Partrec Φ) (K₀ B : ℕ) (e₀ : Q2)

/-- Separated kept cells with large rows force the counting inequality:
`2t ≤ kX + kS + 2m + 2q`, up to the length of the parameter record and
logarithms of the parameters. -/
theorem decoding_count (he₀ : ∀ i, |(e₀ i : ℝ)| ≤ 3 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : BitString) (V : Finset BitString),
      (∀ z ∈ V, KeptRel A Φ hΦ K₀ B e₀ a z) → V.Nonempty →
      (144 : ℝ) / 2 ^ param a 0 ≤ (1 / 2 ^ param a 2) ^ 2 →
      ((9 * 2 ^ param a 8 * 4 * (2 ^ param a 3) ^ 2 : ℕ) : ℝ) ≤
        ((2 ^ param a 6) ^ 2 * V.card : ℕ) →
      (2 * param a 6 : ℝ) ≤ param a 3 + param a 4 + 2 * param a 5 + 2 * param a 2 +
        a.length + 2 * Real.logb 2 ((a.length : ℝ) + 1) +
        4 * Real.logb 2 ((param a 5 : ℝ) + 1) + 4 * Real.logb 2 ((param a 2 : ℝ) + 1) + C := by
  classical
  obtain ⟨Cd, hCd⟩ := decoderOut_complexity_le Φ K₀ A hΦ
  obtain ⟨cl, hcl0, hcl⟩ := complexity_le_of_length_le A
  obtain ⟨cz, hcz0, hcz⟩ := complexity_zcode_le A
  obtain ⟨cn, hcn0, hcn⟩ := complexity_natBits_le A
  set ℓB : ℕ := 8 * B + 1
  set ℓK : ℕ := 2 * K₀ + 1
  set CK : ℝ := ℓK + 2 * Real.logb 2 ((ℓK : ℝ) + 1) + cn
  have hCK : 0 ≤ CK := by
    have : 0 ≤ Real.logb 2 ((ℓK : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) ℓK; linarith)
    positivity
  have hlB : 0 ≤ Real.logb 2 ((ℓB : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) ℓB; linarith)
  refine ⟨3 * cl + 2 * CK + 2 * ℓB + 4 * Real.logb 2 ((ℓB : ℝ) + 1) + 2 * cz + Cd + 1,
    by positivity, ?_⟩
  intro a V hV hVne hrq hnarrow
  set r := param a 0
  set s := param a 1
  set q := param a 2
  set kX := param a 3
  set kS := param a 4
  set m := param a 5
  set t := param a 6
  set b := param a 8
  -- the targets
  set Xs : Finset BitString := (XRel_finite A a).toFinset
  have hXmem : ∀ d, XRel A a d → d ∈ Xs := fun d hd => (Set.Finite.mem_toFinset _).mpr hd
  have hXcard : Xs.card ≤ 2 ^ kX :=
    oracleConditionalSublevel_card_le A [] Xs kX
      (fun d hd => ((Set.Finite.mem_toFinset _).mp hd).2.1)
  -- witnesses for the kept cells
  have hwit : ∀ v ∈ V, ∃ w : List ℕ, vcode (centreOf r w) = v ∧
      LargeRow A Φ hΦ K₀ B t (rowKey a w) := by
    intro v hv
    obtain ⟨-, -, -, w, hw, hL⟩ := KeptRel.nom A Φ hΦ K₀ B e₀ (hV v hv)
    exact ⟨w, hw, hL⟩
  choose! W hW hWL using hwit
  have hchart : ∀ v ∈ V, chartOK e₀ r (vdec v) := fun v hv =>
    (KeptRel.nom A Φ hΦ K₀ B e₀ (hV v hv)).2.1
  have hcentre : ∀ v ∈ V, centreOf r (W v) = vdec v := by
    intro v hv
    have h := congrArg vdec (hW v hv)
    rwa [vdec_vcode] at h
  -- the rows
  clear_value Xs
  obtain ⟨N, hNdef⟩ : ∃ N : BitString → Finset BitString, N = fun v =>
      Xs.filter (fun d => RowRel A Φ K₀ B (rowKey a (W v)) d) := ⟨_, rfl⟩
  have hNmem : ∀ v d, d ∈ N v ↔ d ∈ Xs ∧ RowRel A Φ K₀ B (rowKey a (W v)) d := by
    intro v d; rw [hNdef, Finset.mem_filter]
  have hNsub : ∀ v ∈ V, N v ⊆ Xs := fun v _ d hd => ((hNmem v d).mp hd).1
  have hNcard : ∀ v ∈ V, 2 ^ t ≤ (N v).card := by
    intro v hv
    obtain ⟨n, hn⟩ := hWL v hv
    refine hn.trans ?_
    unfold rowEnum at hn ⊢
    refine enumerationPrefix_length_le A _ _ _ (N v) (fun d hd => ?_) n
    refine (hNmem v d).mpr ⟨hXmem d ?_, hd⟩
    exact ((RowRel_rowKey A Φ K₀ B a (W v) d).mp hd).1
  obtain ⟨v₀, hv₀⟩ := hVne
  have hXpos : 0 < Xs.card := by
    have h1 := hNcard v₀ hv₀
    have h2 := Finset.card_le_card (hNsub v₀ hv₀)
    have : 0 < 2 ^ t := by positivity
    omega
  have hXne : Xs.Nonempty := Finset.card_pos.mp hXpos
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = 2 ^ t / Xs.card := ⟨_, rfl⟩
  have hXR : (0 : ℝ) < Xs.card := by exact_mod_cast hXpos
  have hα : 0 < α := by rw [hαdef]; positivity
  have hXle : (Xs.card : ℝ) ≤ 2 ^ kX := by exact_mod_cast hXcard
  have hwide : ∀ v ∈ V, α * (Xs.card : ℝ) ≤ ((N v).card : ℝ) := by
    intro v hv
    have : α * (Xs.card : ℝ) = 2 ^ t := by rw [hαdef, div_mul_cancel₀ _ hXR.ne']
    rw [this]
    exact_mod_cast hNcard v hv
  have hnar : ∀ v ∈ V, ∀ d ∈ N v,
      ((V.filter fun u => NearCells q u v).card : ℝ) ≤ α ^ 2 / 4 * (V.card : ℝ) := by
    intro v _ _ _
    have h1 : ((V.filter fun u => NearCells q u v).card : ℝ) ≤ 9 * 2 ^ b := by
      have := near_card_le A Φ hΦ K₀ B e₀ a V hV v
      have h : ((V.filter fun u => NearCells q u v).card : ℝ) ≤ ((capOf a * 9 : ℕ) : ℝ) := by
        exact_mod_cast this
      have hc : capOf a = 2 ^ b := rfl
      rw [hc] at h
      push_cast at h
      linarith
    refine h1.trans ?_
    have hn : (9 * 2 ^ b * 4 * (2 ^ kX) ^ 2 : ℝ) ≤ (2 ^ t) ^ 2 * V.card := by
      exact_mod_cast hnarrow
    have hX2 : (Xs.card : ℝ) ^ 2 ≤ (2 ^ kX) ^ 2 := pow_le_pow_left₀ hXR.le hXle 2
    have : α ^ 2 / 4 * (V.card : ℝ) = (2 ^ t) ^ 2 * V.card / (4 * (Xs.card : ℝ) ^ 2) := by
      rw [hαdef, div_pow]; field_simp
    rw [this, le_div_iff₀ (by positivity)]
    have hb0 : (0 : ℝ) ≤ 9 * 2 ^ b := by positivity
    calc (9 * 2 ^ b : ℝ) * (4 * (Xs.card : ℝ) ^ 2)
        ≤ 9 * 2 ^ b * (4 * (2 ^ kX) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX2 (by norm_num)) hb0
      _ = 9 * 2 ^ b * 4 * (2 ^ kX) ^ 2 := by ring
      _ ≤ _ := hn
  have key := lemma1 Xs V N (fun _ u v => NearCells q u v) α hXne ⟨v₀, hv₀⟩ hα hNsub hwide
    (fun v hv d hd => by convert hnar v hv d hd using 3; congr)
  obtain ⟨u, hu, v, hv, hcount⟩ := key
  obtain ⟨D, hDmem, hcount⟩ : ∃ D : Finset BitString,
      (∀ d ∈ D, d ∈ Xs ∧ d ∈ N u ∧ d ∈ N v ∧ ¬ NearCells q u v) ∧
        α ^ 2 / 2 * (Xs.card : ℝ) < D.card :=
    ⟨_, fun d hd => by simp only [Finset.mem_filter] at hd; exact hd, hcount⟩
  have hDpos : 0 < D.card := by
    have : (0 : ℝ) < D.card := lt_of_le_of_lt (by positivity) hcount
    exact_mod_cast this
  obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp hDpos
  have hsep : ¬ NearCells q u v := (hDmem d₀ hd₀).2.2.2
  -- geometry of the separated pair
  set gu := vdec u
  set gv := vdec v
  have hgu : ∀ i, |(gu i : ℝ)| ≤ 2 := chart_coord_le (hchart u hu) he₀
  have hgv : ∀ i, |(gv i : ℝ)| ≤ 2 := chart_coord_le (hchart v hv) he₀
  obtain ⟨i₀, hi₀⟩ := sep_of_not_near hsep
  have hdet : (1 / 2 ^ q) / 2 ≤ |((det2 gu gv : ℚ) : ℝ)| :=
    det2_ge_of_chart (hchart u hu) (hchart v hv) i₀ hi₀ hrq
  set τ : ℝ := (1 / 2 ^ q) / 2
  have hτ : 0 < τ := by positivity
  have hτB : 4 * (B : ℝ) / τ + 1 = 8 * B * 2 ^ q + 1 := by
    simp only [τ]; field_simp; ring
  -- the decoding bound
  set c : BitString := pairCode (wcode (W u)) (wcode (W v))
  set T : ℝ := kS + (a.length + 2 * Real.logb 2 ((a.length : ℝ) + 1) + cl) +
    2 * (m + 2 * Real.logb 2 ((m : ℝ) + 1) + cl) + 2 * CK +
    2 * ((q + ℓB : ℕ) + 2 * Real.logb 2 (((q + ℓB : ℕ) : ℝ) + 1) + cz) + Cd
  have hdecode : ∀ d ∈ D, (oraclePrefixComplexityNat A d c : ℝ) ≤ T := by
    intro d hd
    obtain ⟨hdX, hdu, hdv, -⟩ := hDmem d hd
    have hRu := ((RowRel_rowKey A Φ K₀ B a (W u) d).mp ((hNmem u d).mp hdu).2)
    have hRv := ((RowRel_rowKey A Φ K₀ B a (W v) d).mp ((hNmem v d).mp hdv).2)
    obtain ⟨hXd, au, πu, ⟨hau, hπu⟩, ou, hou, hcu⟩ := hRu
    obtain ⟨-, av, πv, ⟨hav, hπv⟩, ov, hov, hcv⟩ := hRv
    have hz : gridCode d r = d := hXd.1
    have hmem := mem_decoderOut Φ K₀ hz hou hov
    rw [hcentre u hu, hcentre v hv] at hmem
    set p := stripSolve gu gv (outValue ou) (outValue ov)
    have hoff (o' : BitString) (g : Q2) (hc : |outValue o' - dot g (vdec d)| ≤ (B : ℚ) / 2 ^ r) :
        |((outValue o' - dot g (vdec d) : ℚ) : ℝ)| ≤ B / 2 ^ r := by
      have := Rat.cast_le (K := ℝ).mpr hc
      push_cast at this ⊢
      exact this
    rw [hcentre u hu] at hcu
    rw [hcentre v hv] at hcv
    have hcu' := hoff ou gu hcu
    have hcv' := hoff ov gv hcv
    have hoffb (i : Fin 2) : (gridOffset (p i) (vdec d i) r).natAbs < 2 ^ (q + ℓB) := by
      have h := gridOffset_abs_le gu gv (vdec d) (outValue ou) (outValue ov) r B τ hτ hgu hgv
        hdet hcu' hcv' i
      rw [hτB] at h
      exact offset_natAbs_lt h
    have hK := hCd _ c d (by simp) hmem
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hK
    have hKR : (oraclePrefixComplexityNat A d c : ℝ) ≤
        (oracleComplexity A (gridCode d s) : ℝ) + oracleComplexity A a + oracleComplexity A πu +
        oracleComplexity A πv + oracleComplexity A (natBits au) +
        oracleComplexity A (natBits av) + oracleComplexity A (zcode (gridOffset (p 0) (vdec d 0) r)) +
        oracleComplexity A (zcode (gridOffset (p 1) (vdec d 1) r)) + Cd := by
      have := hK
      push_cast [add_assoc] at this ⊢
      exact_mod_cast this
    have k0 : (oracleComplexity A (gridCode d s) : ℝ) ≤ kS := by exact_mod_cast hXd.2.2
    have k1 := hcl a a.length le_rfl
    have k2 := hcl πu m hπu
    have k3 := hcl πv m hπv
    have hK₀lt : 2 * K₀ < 2 ^ ℓK := lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
    have hK₀ (n : ℕ) (hn : n ≤ 2 * K₀) : (oracleComplexity A (natBits n) : ℝ) ≤ CK :=
      hcn n ℓK (lt_of_le_of_lt hn hK₀lt)
    have k4 := hK₀ au hau
    have k5 := hK₀ av hav
    have k6 := hcz _ _ (hoffb 0)
    have k7 := hcz _ _ (hoffb 1)
    simp only [T]
    linarith
  -- Kraft
  set K : ℕ := ⌊T⌋₊
  have hDle : D.card ≤ 2 ^ K := oracleConditionalSublevel_card_le A c D K (fun d hd => by
    have := hdecode d hd
    exact Nat.le_floor this)
  have hT0 : 0 ≤ T := le_trans (Nat.cast_nonneg _) (hdecode d₀ hd₀)
  have hKT : (K : ℝ) ≤ T := Nat.floor_le hT0
  have hlt : (2 : ℝ) ^ (2 * t) < 2 ^ (kX + K + 1) := by
    have h1 : α ^ 2 / 2 * (Xs.card : ℝ) = (2 : ℝ) ^ (2 * t) / (2 * Xs.card) := by
      rw [hαdef, div_pow, ← pow_mul, mul_comm t 2]; field_simp
    rw [h1, div_lt_iff₀ (by positivity)] at hcount
    have hD : (D.card : ℝ) ≤ 2 ^ K := by exact_mod_cast hDle
    calc (2 : ℝ) ^ (2 * t) < D.card * (2 * Xs.card) := hcount
      _ ≤ 2 ^ K * (2 * 2 ^ kX) := by gcongr
      _ = 2 ^ (kX + K + 1) := by ring
  have hlt' : 2 * t < kX + K + 1 :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
  have hle : (2 * t : ℝ) ≤ kX + K := by exact_mod_cast Nat.lt_succ_iff.mp hlt'
  have hlog : Real.logb 2 (((q + ℓB : ℕ) : ℝ) + 1) ≤
      Real.logb 2 ((q : ℝ) + 1) + Real.logb 2 ((ℓB : ℝ) + 1) := by
    push_cast
    exact logb_add_le_add_logb (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hqB : (((q + ℓB : ℕ) : ℝ)) = q + ℓB := by push_cast; ring
  linarith [hqB, hlog]

end Counting

end

end Kolmogorov.PointToSet.Cholak
