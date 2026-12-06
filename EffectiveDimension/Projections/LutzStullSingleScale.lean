/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.LutzStullAngleComplexity

/-! # Single-scale Lutz–Stull pointwise projection theorems

* `stull_optimalOracles_theorem23_singleScale`: Stull, *Optimal oracles for
  point-to-set principles* (arXiv 2101.11152v2), Theorem 23 (planar, attributed
  to Lutz–Stull), with the typo repairs `s - log s` and `K_r(z) - εr`, for an
  arbitrary base oracle `B ≤_T C`; `stull_optimalOracles_theorem23` is the
  unrelativized (`B = ∅`), rational-`η` reading.
* `lutzStull_theorem9_singleScale`: Lutz–Stull, *Projection theorems using
  effective dimension* (arXiv 1711.02124v2), Theorem 9, in ambient dimension
  `2+n`, with the extra hypothesis that all coordinates of `e` are nonzero.

Repository reading. `K^{C,θ}` is precision complexity relative to
`oracleJoin C (pointOracle (euclideanOne θ))` and `K^{A,e}` relative to
`oracleJoin A (pointOracle e)`. `O(log r)` is `c * log₂ (r+2) + c` with `c`
chosen after the point, the oracles, the direction and `η`, and before `ε`
and `r`. Each oracle has its own optimal machine, so `c` cannot be uniform
in the oracle `C ⊕ θ` (hence in `θ`). The coefficient of `ε r` obtained is
`1 + d/(1-η)`, which is at most the printed `1 + 2d/(1-η)`.
-/

namespace Kolmogorov.PointToSet

open scoped Computability ENNReal NNReal RealInnerProductSpace

/-! ### Elementary facts -/

theorem ss_log_linear (A : ℝ) (hA : 0 ≤ A) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → (A + 1) * Real.logb 2 ((r : ℝ) + 2) + A < r := by
  refine ⟨⌈(5 * A + 7) ^ 2⌉₊, fun r hr => ?_⟩
  have hr' : (5 * A + 7) ^ 2 ≤ (r : ℝ) := by
    have := Nat.ceil_le.mp hr
    exact_mod_cast this
  set t := Real.sqrt ((r : ℝ) + 2) with ht
  have hr2 : (0 : ℝ) ≤ (r : ℝ) + 2 := by positivity
  have htsq : t ^ 2 = (r : ℝ) + 2 := Real.sq_sqrt hr2
  have ht1 : 5 * A + 7 ≤ t := by
    rw [ht]
    apply Real.le_sqrt_of_sq_le
    linarith
  have hlog : Real.logb 2 ((r : ℝ) + 2) = 2 * Real.logb 2 t := by
    rw [← htsq, Real.logb_pow]
    push_cast; ring
  have ht0 : 0 < t := by linarith
  have hlt : Real.logb 2 t ≤ 2 * t := by
    have hl := Real.log_le_sub_one_of_pos ht0
    have hl2 : (1/2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith [mul_lt_mul_of_pos_left hl2 ht0]
  rw [hlog]
  have hA1 : 0 ≤ A + 1 := by linarith
  have h1 : (A + 1) * (2 * Real.logb 2 t) ≤ (A + 1) * (4 * t) := by
    apply mul_le_mul_of_nonneg_left _ hA1; linarith
  have h2 : (5 * A + 7) * t ≤ t * t := mul_le_mul_of_nonneg_right ht1 ht0.le
  have h3 : (A + 3) * 7 ≤ (A + 3) * t := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

theorem ss_stullAngle_norm (θ : ℝ) : ‖stullProjectionAngle θ‖ = 1 := by
  have hs : ‖stullProjectionAngle θ‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [stullProjectionAngle, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith only [hs, norm_nonneg (stullProjectionAngle θ)]

theorem ss_piLpCongrLeft_one {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ (1 : Equiv.Perm (Fin d)) v = v := by
  ext i
  simp [LinearIsometryEquiv.piLpCongrLeft_apply]
  rfl

theorem ss_sphereOmittedPair_zero (x : EuclideanSpace ℝ (Fin (2+0))) :
    sphereOmittedPair x = x := by
  ext i
  simp [sphereOmittedPair]

/-- A logarithmic precision upper bound for a fixed rational point. -/
theorem ss_precision_rational_const {d : ℕ} (B : Set ℕ) (v : Fin d → ℚ) :
    ∃ k : ℕ, ∀ r : ℕ,
      precisionComplexityNat (euclideanPresentation d) B (rationalEuclideanPoint v)
        (dyadicRadius r) ≤ k := by
  let j := decodeBits (rationalEuclideanVectorCode d v)
  refine ⟨oracleNatComplexity B j, fun r => ?_⟩
  have hj : dist ((euclideanPresentation d).ι j) (rationalEuclideanPoint v) < dyadicRadius r := by
    rw [euclideanPresentation_rationalVectorCode_center, dist_self]
    exact dyadicRadius_pos r
  have h : precisionComplexity (euclideanPresentation d) B (rationalEuclideanPoint v)
      (dyadicRadius r) ≤ (oracleNatComplexity B j : ENat) :=
    iInf_le_of_le j (iInf_le_of_le hj le_rfl)
  unfold precisionComplexityNat
  exact (ENat.toNat_le_toNat h (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)

/-- A conditional complexity given the code of the empty block costs at
least the unconditional complexity, up to a constant. -/
theorem ss_conditional_emptyBlock (B : Set ℕ) :
    ∃ c : ℕ, ∀ (X : BitString) (v : Fin 0 → ℚ),
      oracleComplexity B X ≤ oraclePrefixComplexityNat B X (rationalEuclideanVectorCode 0 v) + c := by
  obtain ⟨a, ha⟩ := oracle_conditional_remove_short_info B
  obtain ⟨b, hb⟩ := oracle_condition_map_le B decodeSecond decodeSecond_computable
  let Y0 := rationalEuclideanVectorCode 0 (fun i => Fin.elim0 i)
  refine ⟨a + b + oracleComplexity B Y0, fun X v => ?_⟩
  have hv : v = fun i => Fin.elim0 i := Subsingleton.elim _ _
  have hY : rationalEuclideanVectorCode 0 v = Y0 := by rw [hv]
  rw [hY]
  have h1 := ha X [] Y0
  have h2 := hb X (pairCode [] Y0)
  rw [decodeSecond_pairCode] at h2
  change oraclePrefixComplexityNat B X [] ≤ _
  omega

/-- A coordinate permutation is a rationally computable isometry. -/
theorem ss_perm_rationallyComputable {d : ℕ} (π : Equiv.Perm (Fin d)) :
    RationallyComputableMap d d (LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π) := by
  let g : (Fin d → ℚ) × ℕ → (Fin d → ℚ) := fun x i => x.1 (π.symm i)
  have hp : Primrec (fun p : Fin d → ℚ => fun i => p (π.symm i)) := by
    rw [Primrec.fin_curry]
    exact Primrec.fin_app.comp Primrec.fst
      ((Primrec.dom_finite (fun i : Fin d => π.symm i)).comp Primrec.snd)
  refine ⟨g, (hp.to_comp.comp Computable.fst).of_eq fun x => rfl, fun p k => ?_⟩
  have heq : rationalEuclideanPoint (g (p, k)) =
      LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π (rationalEuclideanPoint p) := by
    ext i
    simp [g, rationalEuclideanPoint_apply, LinearIsometryEquiv.piLpCongrLeft_apply]
  rw [heq, dist_self]
  exact dyadicRadius_pos k

/-- Every coordinate permutation of a logarithmically known point is
logarithmically known. -/
theorem LogPrecisionKnown.perm {d : ℕ} {O : Set ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : LogPrecisionKnown O x) (π : Equiv.Perm (Fin d)) :
    LogPrecisionKnown O (LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π x) := by
  obtain ⟨c, hc⟩ := hx
  obtain ⟨K, hK, h⟩ := (ss_perm_rationallyComputable π).precision_le_of_lipschitz
    (LinearIsometryEquiv.lipschitzWith _) O
  refine ⟨c + K, fun r => ?_⟩
  have := h x r
  have := hc r
  linarith

/-! ### The planar theorem (Stull, Theorem 23) -/

/-- **Stull, Optimal oracles, Theorem 23** (planar Lutz–Stull projection
theorem), single-scale form, relative to a base oracle `B ≤_T C`.
Hypothesis (1) is `s - log₂ s ≤ K^B_s(θ)` for all `s ≤ r`; hypothesis (2) is
`K^B_r(z) - εr ≤ K^{C,θ}_r(z)`. The constant `c` depends on `B, C, z, θ, η`
only, and not on `ε ≥ 0` or `r`. -/
theorem stull_optimalOracles_theorem23_singleScale (B C : Set ℕ)
    (hBC : charOracle B ≤ᵀ charOracle C) (z : EuclideanSpace ℝ (Fin 2))
    (θ : ℝ) (hθ : θ ∈ Set.Icc 0 Real.pi)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (hηdim : ENNReal.ofReal η < (staticPointDimensions (euclideanPresentation 2) B z).1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (ε : ℝ) (r : ℕ), 0 ≤ ε →
      (∀ s : ℕ, s ≤ r →
        (s : ℝ) - Real.logb 2 s ≤
          (precisionComplexityNat realPresentation B θ (dyadicRadius s) : ℝ)) →
      (precisionComplexityNat (euclideanPresentation 2) B z (dyadicRadius r) : ℝ) - ε * r ≤
        (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin C (pointOracle (euclideanOne θ))) z (dyadicRadius r) : ℝ) →
      η * r - ε * r - (4 * ε / (1 - η)) * r - (c * Real.logb 2 ((r : ℝ) + 2) + c) ≤
        (precisionComplexityNat realPresentation
          (oracleJoin C (pointOracle (euclideanOne θ)))
          (inner ℝ (stullProjectionAngle θ) z) (dyadicRadius r) : ℝ) := by
  set O := oracleJoin C (pointOracle (euclideanOne θ)) with hOdef
  set e := stullProjectionAngle θ with hedef
  have hpi4 := Real.pi_lt_four
  have hθ4 : θ ∈ Set.Icc (-4 : ℝ) 4 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hgap : 0 < 1 - η := by linarith
  by_cases hnz : Real.cos θ ≠ 0 ∧ Real.sin θ ≠ 0
  · -- generic directions: apply the single-scale chain with `n = 0`
    have hBO : charOracle B ≤ᵀ charOracle O := hBC.trans (oracle_joins C _)
    have hne : ∀ i : Fin (2+0), e i ≠ 0 := by
      intro i
      fin_cases i
      · simpa [hedef, stullProjectionAngle] using hnz.1
      · simpa [hedef, stullProjectionAngle] using hnz.2
    have hO : ∀ π : Equiv.Perm (Fin (2+0)), LogPrecisionKnown O
        (LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e) :=
      fun π => ss_angle_logKnown C θ hθ4 π
    have heO : LogPrecisionKnown O e := by
      have h := hO 1
      rwa [ss_piLpCongrLeft_one] at h
    -- converting hypothesis (1) to the logarithmic slope hypothesis
    choose cπ hcπ hang using fun π : Equiv.Perm (Fin 2) => ss_angle_precision_le B θ hθ π
    obtain ⟨f, hf⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv B 2
    obtain ⟨k, hk⟩ := ss_conditional_emptyBlock B
    let S : ℝ := (∑ π, cπ π) + |f| + (k : ℝ) + 5
    have hS : 0 ≤ S := by
      have := Finset.sum_nonneg (fun π (_ : π ∈ Finset.univ) => hcπ π)
      dsimp [S]; positivity
    obtain ⟨H, hH, hmain⟩ := lutzStull_projection_singleScale (n := 0) B O hBO e z
      (ss_stullAngle_norm θ) hne heO hO η S hη0.le hη1 hS hηdim
    refine ⟨H, hH, fun ε r hε hslope hni => ?_⟩
    have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := Real.logb_nonneg (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) r])
    have hslope' : ∀ (π : Equiv.Perm (Fin (2+0))) (u : ℕ), u ≤ r →
        let v := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
        (u : ℝ) - (S * Real.logb 2 ((r : ℝ) + 2) + S) ≤
          (oraclePrefixComplexityNat B
            (rationalEuclideanVectorCode 2 (realDyadicGrid (sphereOmittedPair v) u))
            (rationalEuclideanVectorCode 0 (realDyadicGrid (sphereRetainedBlock v) u)) : ℝ) := by
      intro π u hu
      dsimp only
      rw [ss_sphereOmittedPair_zero]
      set v := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
      have h1 := hslope u hu
      have h2 := hang π u
      have h3 := (hf v u).1
      have h4 : (oracleComplexity B (rationalEuclideanVectorCode 2 (realDyadicGrid v u)) : ℝ) ≤
          (oraclePrefixComplexityNat B
            (rationalEuclideanVectorCode 2 (realDyadicGrid v u))
            (rationalEuclideanVectorCode 0 (realDyadicGrid (sphereRetainedBlock v) u)) : ℝ) + k := by
        exact_mod_cast hk _ _
      have hur : (u : ℝ) ≤ r := by exact_mod_cast hu
      have hLu : Real.logb 2 ((u : ℝ) + 2) ≤ Real.logb 2 ((r : ℝ) + 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      have hlogu : Real.logb 2 (u : ℝ) ≤ Real.logb 2 ((r : ℝ) + 2) := by
        rcases Nat.eq_zero_or_pos u with h0 | h0
        · rw [h0, Nat.cast_zero, Real.logb_zero]; exact hL
        · exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h0) (by linarith)
      have hLu0 : 0 ≤ Real.logb 2 ((u : ℝ) + 2) := Real.logb_nonneg (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) u])
      have hcs : cπ π ≤ ∑ π, cπ π :=
        Finset.single_le_sum (fun π _ => hcπ π) (Finset.mem_univ π)
      have hsum0 : 0 ≤ ∑ π, cπ π := Finset.sum_nonneg (fun π _ => hcπ π)
      have e1 : cπ π * Real.logb 2 ((u : ℝ) + 2) ≤ (∑ π, cπ π) * Real.logb 2 ((r : ℝ) + 2) :=
        mul_le_mul hcs hLu hLu0 hsum0
      have e2 : (4 + |f| + (k : ℝ) + 1) * 0 ≤ (4 + |f| + (k : ℝ) + 1) *
          Real.logb 2 ((r : ℝ) + 2) := by
        apply mul_le_mul_of_nonneg_left hL; positivity
      have e3 : S * Real.logb 2 ((r : ℝ) + 2) = (∑ π, cπ π) * Real.logb 2 ((r : ℝ) + 2) +
          (|f| + (k : ℝ) + 5) * Real.logb 2 ((r : ℝ) + 2) := by
        dsimp [S]; ring
      have e4 : (4 : ℝ) * Real.logb 2 ((r : ℝ) + 2) + Real.logb 2 ((r : ℝ) + 2) ≤
          (|f| + (k : ℝ) + 5) * Real.logb 2 ((r : ℝ) + 2) := by
        have : (5 : ℝ) ≤ |f| + (k : ℝ) + 5 := by
          linarith [abs_nonneg f, Nat.cast_nonneg (α := ℝ) k]
        nlinarith
      have e5 : 4 * Real.logb 2 ((u : ℝ) + 2) ≤ 4 * Real.logb 2 ((r : ℝ) + 2) := by linarith
      dsimp [S] at e3 ⊢
      linarith [le_abs_self f, Nat.cast_nonneg (α := ℝ) k]
    have hres := hmain ε r hε hslope' hni
    have hcoef : (1 + ((2 + 0 : ℕ) : ℝ) / (1 - η)) * (ε * (r : ℝ)) ≤
        ε * r + (4 * ε / (1 - η)) * r := by
      have h2 : ((2 + 0 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2]
      have hεr := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) r)
      have : 2 / (1 - η) * (ε * r) ≤ 4 * ε / (1 - η) * r := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hgap.le
        nlinarith
      nlinarith
    linarith
  · -- degenerate directions: hypothesis (1) fails at all large scales
    have hrat : ∃ v : Fin 2 → ℚ, e = rationalEuclideanPoint v := by
      rcases not_and_or.mp hnz with hc | hs
      · simp only [ne_eq, not_not] at hc
        have hθ2 : θ = Real.pi / 2 := by
          apply Real.injOn_cos ⟨hθ.1, hθ.2⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
          rw [hc, Real.cos_pi_div_two]
        refine ⟨![0, 1], ?_⟩
        ext i; fin_cases i <;> simp [hedef, stullProjectionAngle, hθ2, rationalEuclideanPoint_apply]
      · simp only [ne_eq, not_not] at hs
        rcases eq_or_lt_of_le hθ.2 with hpi | hlt
        · refine ⟨![-1, 0], ?_⟩
          ext i; fin_cases i <;> simp [hedef, stullProjectionAngle, hpi, rationalEuclideanPoint_apply]
        · have h0 : θ = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hθ.1, Real.pi_pos])
            hlt).mp hs
          refine ⟨![1, 0], ?_⟩
          ext i; fin_cases i <;> simp [hedef, stullProjectionAngle, h0, rationalEuclideanPoint_apply]
    obtain ⟨v, hv⟩ := hrat
    obtain ⟨k0, hk0⟩ := ss_precision_rational_const B v
    obtain ⟨c1, hc1, hang⟩ := ss_angle_precision_le B θ hθ 1
    rw [ss_piLpCongrLeft_one, ← hedef, hv] at hang
    obtain ⟨R, hR⟩ := ss_log_linear ((k0 : ℝ) + c1) (by positivity)
    refine ⟨R, Nat.cast_nonneg R, fun ε r hε hslope hni => ?_⟩
    have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := Real.logb_nonneg (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) r])
    by_cases hRr : R ≤ r
    · exfalso
      have h1 := hslope r le_rfl
      have h2 := hang r
      have h3 : (precisionComplexityNat (euclideanPresentation 2) B (rationalEuclideanPoint v)
          (dyadicRadius r) : ℝ) ≤ k0 := by exact_mod_cast hk0 r
      have h4 := hR r hRr
      have hlogr : Real.logb 2 (r : ℝ) ≤ Real.logb 2 ((r : ℝ) + 2) := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · rw [h0, Nat.cast_zero, Real.logb_zero]
          exact Real.logb_nonneg (by norm_num) (by norm_num)
        · exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h0) (by linarith)
      have h5 : c1 * Real.logb 2 ((r : ℝ) + 2) ≤ ((k0 : ℝ) + c1) * Real.logb 2 ((r : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k0]) hL
      nlinarith
    · have hrR : (r : ℝ) ≤ R := by exact_mod_cast (le_of_lt (lt_of_not_ge hRr))
      have hηr : η * (r : ℝ) ≤ r := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
      have hεr := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) r)
      have h4' : 0 ≤ 4 * ε / (1 - η) * r := by
        apply mul_nonneg (div_nonneg (by linarith) hgap.le) (Nat.cast_nonneg _)
      have hRL := mul_nonneg (Nat.cast_nonneg (α := ℝ) R) hL
      have hpos := Nat.cast_nonneg (α := ℝ)
        (precisionComplexityNat realPresentation O (inner ℝ e z) (dyadicRadius r))
      linarith

/-- **Stull, Optimal oracles, Theorem 23**, read as printed (unrelativized
`K_s(θ)`, `K_r(z)` and `dim z`; `η ∈ ℚ ∩ (0,1) ∩ (0, dim z)`; `ε > 0`), in its
single-scale form: `∀ z C θ η, ∃ c, ∀ ε r, (1) → (2) → conclusion`, with
`O(log r)` read as `c * log₂ (r+2) + c`. -/
theorem stull_optimalOracles_theorem23 (z : EuclideanSpace ℝ (Fin 2)) (C : Set ℕ)
    (θ : ℝ) (hθ : θ ∈ Set.Icc 0 Real.pi) (η : ℚ) (hη0 : 0 < η) (hη1 : η < 1)
    (hηdim : ENNReal.ofReal (η : ℝ) <
      (staticPointDimensions (euclideanPresentation 2) ∅ z).1) :
    ∃ c : ℝ, ∀ (ε : ℝ) (r : ℕ), 0 < ε →
      (∀ s : ℕ, s ≤ r →
        (s : ℝ) - Real.logb 2 s ≤
          (precisionComplexityNat realPresentation ∅ θ (dyadicRadius s) : ℝ)) →
      (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin C (pointOracle (euclideanOne θ))) z (dyadicRadius r) : ℝ) ≥
        (precisionComplexityNat (euclideanPresentation 2) ∅ z (dyadicRadius r) : ℝ) - ε * r →
      (precisionComplexityNat realPresentation
          (oracleJoin C (pointOracle (euclideanOne θ)))
          (inner ℝ (stullProjectionAngle θ) z) (dyadicRadius r) : ℝ) ≥
        (η : ℝ) * r - ε * r - (4 * ε / (1 - η)) * r - (c * Real.logb 2 ((r : ℝ) + 2) + c) := by
  have hempty : charOracle (∅ : Set ℕ) ≤ᵀ charOracle C := by
    have he : charOracle (∅ : Set ℕ) = (fun _ : ℕ => Part.some (0 : ℕ)) := by
      funext k
      simp [charOracle]
    rw [he]
    exact (Partrec.const' (Part.some (0 : ℕ))).recursiveIn
  obtain ⟨c, -, h⟩ := stull_optimalOracles_theorem23_singleScale ∅ C hempty z θ hθ η
    (by exact_mod_cast hη0) (by exact_mod_cast hη1) hηdim
  exact ⟨c, fun ε r hε h1 h2 => h ε r hε.le h1 h2⟩

/-! ### The `n`-dimensional theorem (Lutz–Stull, Theorem 9) -/

/-- **Lutz–Stull, Projection theorems using effective dimension, Theorem 9**,
single-scale form in ambient dimension `2+n`, relative to a base oracle
`B ≤_T A`, assuming all coordinates of `e` are nonzero. Hypothesis (1) is the
library's formalization of `K^{e-{e_i,e_j}}_s(e) ≥ s - log s` (conditional
complexity of the omitted pair given the retained block, for every coordinate
permutation, at every `s ≤ r`). The constant `c` depends on `B, A, e, z, η`
and not on `ε ≥ 0` or `r`; the coefficient `d/(1-η)` (with `d = 2+n`)
improves the printed `2d/(1-η)`. -/
theorem lutzStull_theorem9_singleScale {n : ℕ} (B A : Set ℕ)
    (hBA : charOracle B ≤ᵀ charOracle A)
    (e z : EuclideanSpace ℝ (Fin (2+n))) (he : ‖e‖ = 1) (hne : ∀ i, e i ≠ 0)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (hηdim : ENNReal.ofReal η <
      (staticPointDimensions (euclideanPresentation (2+n)) B z).1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (ε : ℝ) (r : ℕ), 0 ≤ ε →
      (∀ s : ℕ, s ≤ r → ∀ π : Equiv.Perm (Fin (2+n)),
        let v := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
        (s : ℝ) - Real.logb 2 s ≤
          (oraclePrefixComplexityNat B
            (rationalEuclideanVectorCode 2 (realDyadicGrid (sphereOmittedPair v) s))
            (rationalEuclideanVectorCode n (realDyadicGrid (sphereRetainedBlock v) s)) : ℝ)) →
      (precisionComplexityNat (euclideanPresentation (2+n)) B z (dyadicRadius r) : ℝ) - ε * r ≤
        (precisionComplexityNat (euclideanPresentation (2+n))
          (oracleJoin A (pointOracle e)) z (dyadicRadius r) : ℝ) →
      η * r - ε * r - (2 * ((2+n : ℕ) : ℝ) * ε / (1 - η)) * r -
          (c * Real.logb 2 ((r : ℝ) + 2) + c) ≤
        (precisionComplexityNat realPresentation (oracleJoin A (pointOracle e))
          (inner ℝ e z) (dyadicRadius r) : ℝ) := by
  set O := oracleJoin A (pointOracle e)
  have hBO : charOracle B ≤ᵀ charOracle O := hBA.trans (oracle_joins A _)
  have heO : LogPrecisionKnown O e :=
    (logPrecisionKnown_pointOracle e).mono (oracle_joins_right _ _)
  have hgap : 0 < 1 - η := by linarith
  obtain ⟨H, hH, hmain⟩ := lutzStull_projection_singleScale B O hBO e z he hne heO
    (fun π => heO.perm π) η 1 hη0.le hη1 zero_le_one hηdim
  refine ⟨H, hH, fun ε r hε hslope hni => ?_⟩
  have hL : 0 ≤ Real.logb 2 ((r : ℝ) + 2) := Real.logb_nonneg (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hslope' : ∀ (π : Equiv.Perm (Fin (2+n))) (u : ℕ), u ≤ r →
      let v := LinearIsometryEquiv.piLpCongrLeft (𝕜 := ℝ) 2 ℝ π e
      (u : ℝ) - (1 * Real.logb 2 ((r : ℝ) + 2) + 1) ≤
        (oraclePrefixComplexityNat B
          (rationalEuclideanVectorCode 2 (realDyadicGrid (sphereOmittedPair v) u))
          (rationalEuclideanVectorCode n (realDyadicGrid (sphereRetainedBlock v) u)) : ℝ) := by
    intro π u hu
    have h := hslope u hu π
    have hur : (u : ℝ) ≤ r := by exact_mod_cast hu
    have hlogu : Real.logb 2 (u : ℝ) ≤ Real.logb 2 ((r : ℝ) + 2) := by
      rcases Nat.eq_zero_or_pos u with h0 | h0
      · rw [h0, Nat.cast_zero, Real.logb_zero]; exact hL
      · exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h0) (by linarith)
    dsimp only at h ⊢
    linarith
  have hres := hmain ε r hε hslope' hni
  have hcoef : (1 + ((2 + n : ℕ) : ℝ) / (1 - η)) * (ε * (r : ℝ)) ≤
      ε * r + (2 * ((2+n : ℕ) : ℝ) * ε / (1 - η)) * r := by
    have hεr := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) r)
    have hd := Nat.cast_nonneg (α := ℝ) (2+n)
    have : ((2 + n : ℕ) : ℝ) / (1 - η) * (ε * r) ≤ 2 * ((2+n : ℕ) : ℝ) * ε / (1 - η) * r := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hgap.le
      nlinarith [mul_nonneg hd hεr]
    nlinarith
  linarith

end Kolmogorov.PointToSet
