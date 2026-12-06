/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FixedWindowMeshProfile
import EffectiveDimension.Projections.LineIncidenceComplexity

namespace Kolmogorov.PointToSet
open scoped Computability
noncomputable section

private theorem tube_windowLog_one_le (n : ℕ) : 1 ≤ windowLog n := by
  unfold windowLog
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
    (by linarith only [Nat.cast_nonneg (α := ℝ) n])

private theorem tube_advice_pair_computable :
    Computable (fun p : (ℕ × BitString) × BitString =>
      pairCode (natBits p.1.1) p.2) := by
  have hn : Computable (fun p : (ℕ × BitString) × BitString => p.1.1) :=
    Computable.fst.comp Computable.fst
  exact Computable.comp
    (f := fun p : BitString × BitString => pairCode p.1 p.2)
    (g := fun p : (ℕ × BitString) × BitString => (natBits p.1.1, p.2))
    pairCode_computable ((natBits_computable.comp hn).pair Computable.snd)

/-- The enumeration key for incident tubes consists of the conditional
point word itself and a single unconditional line-complexity budget.
On the normalized charts the additional conditional complexity is
bounded by a uniform logarithmic term, independently of the point
word's length or complexity. Csörnyei–Stull, Proposition 3.6 and
the finite catalogue construction for Theorem 3.7, equation (14). -/
theorem fw_tube_advice_cost (A : Set ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (n : ℕ) (x ell : PlanePoint),
      InUnitSquare x → InUnitSquare ell →
      (oraclePrefixComplexityNat A
        (lineTubeAdvice (oracleComplexity A (fwWord ell n)) n
          (FrostmanDyadic.coord n x)) (fwWord x n) : ℝ) ≤
        c * windowLog n := by
  obtain ⟨L, hL, hlinear⟩ := dyadicCell_conditional_complexity_linear A
  obtain ⟨C, hC, hmap⟩ := oracle_output_parameter_condition_map_le A
    (fun b (_ : BitString) (w : BitString) => pairCode (natBits b) w)
    tube_advice_pair_computable
  obtain ⟨c₀, hignore⟩ := oracle_condition_map_le A
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  have hlogL : 0 ≤ Real.logb 2 (L+1) :=
    Real.logb_nonneg (by norm_num) (by linarith only [hL])
  let D : ℝ := (oracleComplexity A ([] : BitString) : ℝ) +
    (c₀ : ℝ) + 2 * Real.logb 2 (L+1) + C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨2+D, by positivity, ?_⟩
  intro n x ell _ hell
  let a : ℕ := oracleComplexity A (fwWord ell n)
  let w := fwWord x n
  have ha : (a : ℝ) ≤ L * ((n : ℝ)+2) :=
    hlinear n (FrostmanDyadic.coord n ell) [] (coord_normalized_of_unit hell n)
  have hn : (2 : ℝ) ≤ (n : ℝ)+2 := by
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hlog : Real.logb 2 ((a : ℝ)+2) ≤ Real.logb 2 (L+1)+windowLog n := by
    calc
      _ ≤ Real.logb 2 ((L+1)*((n : ℝ)+2)) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
        nlinarith only [ha, hn]
      _ = _ := by
        unfold windowLog
        exact Real.logb_mul (by positivity) (by positivity)
  have hempty : (oraclePrefixComplexityNat A ([] : BitString) w : ℝ) ≤
      (oracleComplexity A ([] : BitString) : ℝ) + (c₀ : ℝ) := by
    have h := hignore ([] : BitString) w
    change oraclePrefixComplexityNat A [] w ≤ oracleComplexity A [] + c₀ at h
    exact_mod_cast h
  have hkey := hmap a ([] : BitString) w
  change (oraclePrefixComplexityNat A (pairCode (natBits a) w) w : ℝ) ≤
    (oraclePrefixComplexityNat A ([] : BitString) w : ℝ) +
      2 * Real.logb 2 ((a : ℝ)+2) + C at hkey
  have hDlog : D ≤ D * windowLog n := by
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (tube_windowLog_one_le n) hD)
  -- The point-chart premise is redundant for this finite-word bound.
  -- It is retained in the contract for the normalized catalogue application.
  have hword : w = dyadicCellWord n (FrostmanDyadic.coord n x) := rfl
  change (oraclePrefixComplexityNat A
    (pairCode (natBits a) (dyadicCellWord n (FrostmanDyadic.coord n x))) w : ℝ) ≤
      (2+D) * windowLog n
  rw [← hword, add_mul]
  dsimp only [D] at hDlog ⊢
  linarith only [hkey, hempty, hlog, hDlog]

-- A dyadic size exponent loses less than one bit relative to the
-- real logarithm of a nonempty family's cardinality.
private theorem tube_log_card_bounds (n : ℕ) (W : Finset DyadicCellCode)
    (hW : IsNormalizedDyadicFamily n W) (hne : W.Nonempty) :
    ∃ k : ℕ, k ≤ 2*n ∧ 2^k ≤ W.card ∧
      Real.logb 2 (W.card : ℝ) ≤ (k : ℝ)+1 := by
  let k := Nat.log 2 W.card
  have hc : W.card ≠ 0 := Nat.ne_of_gt (Finset.card_pos.mpr hne)
  have hupper := normalizedDyadicFamily_card_le n W hW
  have hstrict : W.card < 2^(2*n+1) := by
    refine hupper.trans_lt ?_
    rw [pow_succ]
    have hp : 0 < (2 : ℕ)^(2*n) := by positivity
    omega
  have hk : k ≤ 2*n :=
    Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hc hstrict)
  have hpow : 2^k ≤ W.card := Nat.pow_log_le_self 2 hc
  have hnext : W.card < 2^(k+1) :=
    Nat.lt_pow_succ_log_self (by norm_num) W.card
  have hnextR : (W.card : ℝ) ≤ (2 : ℝ)^(k+1 : ℕ) := by
    exact_mod_cast hnext.le
  have hpos : 0 < (W.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hne
  have hlog : Real.logb 2 (W.card : ℝ) ≤ (k : ℝ)+1 := by
    calc
      _ ≤ Real.logb 2 ((2 : ℝ)^(k+1 : ℕ)) :=
        Real.logb_le_logb_of_le (by norm_num) hpos hnextR
      _ = _ := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
          mul_one, Nat.cast_add, Nat.cast_one]
  exact ⟨k, hk, hpow, hlog⟩

-- The cap can always be clipped at the fine scale for rates at most one.
-- Keep the actual finite witness; do not trim its cardinality here.
private theorem tube_clipped_rational_cap
    (n u v : ℕ) (hv : 0 < v) (huv : u ≤ v)
    (W : Finset DyadicCellCode) (hne : W.Nonempty)
    (E : ℝ) (hE : 0 ≤ E)
    (hcap : ∀ m ≤ n, ∀ Q : DyadicCellCode,
      (dyadicDescendantCount (dyadicAddressFamily n W) m Q : ℝ) ≤
        (2 : ℝ)^E * (2 : ℝ)^(-((u : ℝ)/(v : ℝ))*(m : ℝ)) * (W.card : ℝ)) :
    ∃ e : ℕ, e ≤ n ∧ (e : ℝ) ≤ E+1 ∧
      IsDyadicNonconcentratedRational (dyadicAddressFamily n W) u v
        (((2^e : ℕ) : ℚ)/((1:ℕ):ℚ)) := by
  classical
  let e := min n ⌈E⌉₊
  have he : e ≤ n := min_le_left _ _
  have heceil : e ≤ ⌈E⌉₊ := min_le_right _ _
  have heR : (e : ℝ) ≤ E+1 := by
    have h : (e : ℝ) ≤ (⌈E⌉₊ : ℕ) := by exact_mod_cast heceil
    exact h.trans (Nat.ceil_lt_add_one hE).le
  refine ⟨e, he, heR, ?_⟩
  refine rational_of_descendantCount_le (F := dyadicAddressFamily n W)
    hne hv (by positivity) ?_
  intro m hm Q
  have hC : (((((2^e : ℕ) : ℚ)/((1:ℕ):ℚ) : ℚ)) : ℝ) =
      (2 : ℝ)^e := by push_cast; ring
  rw [hC]
  change (dyadicDescendantCount (dyadicAddressFamily n W) m Q : ℝ) ≤
    (2 : ℝ)^e * (2 : ℝ)^(-((u : ℝ)/(v : ℝ))*(m : ℝ)) * (W.card : ℝ)
  by_cases hceil : ⌈E⌉₊ ≤ n
  · have heq : e = ⌈E⌉₊ := min_eq_right hceil
    have hpow : (2 : ℝ)^E ≤ (2 : ℝ)^e := by
      rw [← Real.rpow_natCast, heq]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil E)
    exact (hcap m hm Q).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity))
  · have heq : e = n := min_eq_left (by omega)
    have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
    have hs : (u : ℝ)/(v : ℝ) ≤ 1 := by
      apply (div_le_iff₀ hvR).mpr
      simpa only [one_mul] using (show (u : ℝ) ≤ (v : ℝ) by exact_mod_cast huv)
    have hmr : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
    have hsm : ((u : ℝ)/(v : ℝ))*(m : ℝ) ≤ (m : ℝ) := by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg m : 0 ≤ (m : ℝ)))
    have hexp : 0 ≤ (n : ℝ) + (-((u : ℝ)/(v : ℝ))*(m : ℝ)) := by
      linarith only [hmr, hsm]
    have hfactor : (1 : ℝ) ≤ (2 : ℝ)^e *
        (2 : ℝ)^(-((u : ℝ)/(v : ℝ))*(m : ℝ)) := by
      rw [heq, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      simpa only [Real.rpow_zero] using
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp)
    have hcount : dyadicDescendantCount (dyadicAddressFamily n W) m Q ≤ W.card := by
      unfold dyadicDescendantCount
      exact Finset.card_le_card (Finset.filter_subset _ _)
    calc
      _ ≤ (W.card : ℝ) := by exact_mod_cast hcount
      _ ≤ _ := by
        simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg W.card : 0 ≤ (W.card : ℝ)))

/-- At an incident normalized point-line pair with an all-level
conditional line profile of rational rate u/v and additive defect H,
the point cell belongs to the existing enumerable point catalogue
for a size threshold 2^k and a rational nonconcentration cap 2^e.
The size exponent loses only a logarithmic term, and the cap exponent
is bounded by H plus the mesh loss and a logarithmic term. The
witness need only have at least 2^k tubes; no exact fibre-size
selection or incidence gain is asserted here.
Csörnyei–Stull, Propositions 3.4 and 3.6, and the tube-witness step
toward Theorem 3.7, equation (14). -/
theorem fw_line_point_witness
    (A : Set ℕ) (u v d : ℕ) (hv : 0 < v)
    (hu : 0 < u) (huv : u ≤ v) (hd : 0 < d) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (n : ℕ) (x ell : PlanePoint) (H : ℝ), 0 ≤ H →
      InUnitSquare x → InUnitSquare ell →
      x 1 = ell 0 * x 0 + ell 1 →
      (∀ j ≤ n, ((u : ℝ)/(v : ℝ)) * (j : ℝ) - H ≤ fwC A ell x j n) →
      ∃ k e : ℕ,
        k ≤ 2*n ∧ e ≤ n ∧
        fwC A ell x n n - c * windowLog n ≤ (k : ℝ) ∧
        (e : ℝ) ≤ H + ((u : ℝ)/(v : ℝ)) * (n : ℝ)/(d : ℝ) +
          c * windowLog n ∧
        FrostmanDyadic.coord n x ∈ linePointFamily A
          (oracleComplexity A (fwWord x n),
           oracleComplexity A (fwWord ell n), k, e, u, v) n := by
  classical
  obtain ⟨b, hb, hAdvice⟩ := fw_tube_advice_cost A
  obtain ⟨a, ha, hMesh⟩ := dyadic_finite_mesh_profile_additive_defect A
    (lineTubeRelation A) (uniformlyREIn_lineTubeRelation A) d hd
  let c : ℝ := b+a+1
  refine ⟨c, by dsimp [c]; positivity, ?_⟩
  intro n x ell H hH hx hell hinc hRate
  let r : ℝ := (u : ℝ)/(v : ℝ)
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hr : 0 < r := div_pos huR hvR
  have hr1 : r ≤ 1 := by
    dsimp only [r]
    apply (div_le_iff₀ hvR).mpr
    simpa only [one_mul] using (show (u : ℝ) ≤ (v : ℝ) by exact_mod_cast huv)
  let ax := oracleComplexity A (fwWord x n)
  let al := oracleComplexity A (fwWord ell n)
  let Qx := FrostmanDyadic.coord n x
  let Ql := FrostmanDyadic.coord n ell
  let T := lineTubeFamily A al n Qx
  let w := fwWord x n
  let w' := lineTubeAdvice al n Qx
  have hT : IsNormalizedDyadicFamily n T :=
    fun Q hQ => normalized_of_mem_fiber (lineTubeFamily_subset A al n Qx hQ)
  have hQl : Ql ∈ T := by
    apply (mem_lineTubeFamily A al n Qx Ql).mpr
    refine ⟨(mem_dyadicCellComplexityFiber A al n [] Ql).mpr
      ⟨coord_normalized_of_unit hell n, le_rfl⟩, tubeMeets_of_onLine n hinc⟩
  have hEnum : EnumeratesDyadicFamily (lineTubeRelation A) n w' T :=
    enumerates_lineTubeFamily A al n Qx (coord_normalized_of_unit hx n)
  have hlog := tube_windowLog_one_le n
  have hlog0 := windowLog_nonneg n
  have hB : 0 ≤ b * windowLog n := mul_nonneg hb hlog0
  have hkey : (oraclePrefixComplexityNat A w' w : ℝ) ≤ b * windowLog n :=
    hAdvice n x ell hx hell
  obtain ⟨W, hsub, hKeep, hsize, -, hcap⟩ :=
    hMesh n ell w w' T r H (b * windowLog n)
      hr.le (hr1.trans (by norm_num)) hH hB hkey hell hT hEnum hQl hRate
  have hne : W.Nonempty := ⟨Ql, hKeep⟩
  have hW : IsNormalizedDyadicFamily n W := fun Q hQ => hT Q (hsub hQ)
  obtain ⟨k, hk, hkpow, hklog⟩ := tube_log_card_bounds n W hW hne
  have hpos : 0 < (W.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hne
  have hsizeLog := (Real.le_logb_iff_rpow_le (by norm_num) hpos).mpr hsize
  change fwC A ell x n n - b * windowLog n - a * windowLog n ≤
    Real.logb 2 (W.card : ℝ) at hsizeLog
  have hcLog : c * windowLog n =
      b * windowLog n + a * windowLog n + windowLog n := by
    dsimp only [c]
    ring
  have hklower : fwC A ell x n n - c * windowLog n ≤ (k : ℝ) := by
    rw [hcLog]
    linarith only [hsizeLog, hklog, hlog]
  let E : ℝ := H + b * windowLog n + r * (n : ℝ)/(d : ℝ) + a * windowLog n
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hcap' : ∀ m ≤ n, ∀ Q : DyadicCellCode,
      (dyadicDescendantCount (dyadicAddressFamily n W) m Q : ℝ) ≤
        (2 : ℝ)^E * (2 : ℝ)^(-((u : ℝ)/(v : ℝ))*(m : ℝ)) * (W.card : ℝ) :=
    hcap
  obtain ⟨e, he, heBound, hrat⟩ :=
    tube_clipped_rational_cap n u v hv huv W hne E hE hcap'
  have heUpper : (e : ℝ) ≤ H + r * (n : ℝ)/(d : ℝ) + c * windowLog n := by
    rw [hcLog]
    dsimp only [E] at heBound
    linarith only [heBound, hlog]
  let p : LinePointParams := (ax, al, k, e, u, v)
  have hQxfib : Qx ∈ dyadicCellComplexityFiber A ax n [] :=
    (mem_dyadicCellComplexityFiber A ax n [] Qx).mpr
      ⟨coord_normalized_of_unit hx n, le_rfl⟩
  have hWfib : W ⊆ dyadicCellComplexityFiber A al n [] :=
    hsub.trans (lineTubeFamily_subset A al n Qx)
  have hmeet : ∀ L ∈ W, DyadicTubeMeetsPointCell n
      (cellCodeAddress Qx) (cellCodeAddress L) :=
    fun L hL => ((mem_lineTubeFamily A al n Qx L).mp (hsub hL)).2
  have hmem : Qx ∈ linePointFamily A p n :=
    mem_linePointFamily_of_tubes (p := p) hQxfib W hWfib hkpow hmeet hrat
  exact ⟨k, e, hk, he, hklower, heUpper, hmem⟩

end
end Kolmogorov.PointToSet
