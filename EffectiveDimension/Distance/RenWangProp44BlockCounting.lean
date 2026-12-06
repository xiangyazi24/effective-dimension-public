/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RWHighLowOS
import EffectiveDimension.Geometry.RWThickening
import EffectiveDimension.Geometry.RWTwoScale
import EffectiveDimension.Geometry.OSInductionFine
import EffectiveDimension.Geometry.OSBranchDict
import EffectiveDimension.Geometry.OSSmallSubset

/-!
# Ren–Wang, Proposition 4.4: elementary tools

Source: K. Ren, H. Wang, arXiv:2308.08819v3, proof of Proposition 4.4 (text l. 522–600).

* `osNear_of_osMeets`: a tube through a square is near it (thickness `4`);
* `card_filter_osAnc_eq_le`: an ancestor fibre has at most `4^{n-m}` cells;
* `IsDyadicNonconcentrated.two_rpow_le`, `.one_le`: `|S| ≥ C⁻¹ δ^{-s}` and `C ≥ 1` (the facts
  `|P|_δ ≥ C₀⁻¹ δ^{-t}`, `M ≥ C₀⁻¹ δ^{-s}` used in the case `s + t ≥ 2`);
* `nonconc_coarse_of_blocks`: a set of `Δ`-squares carrying blocks of comparable size of a `(δ, t, C)`-set
  is a `(Δ, t)`-set (the paper's "`P₁^Δ` is a `(Δ, t, C₀)`-set by uniformity");
* `card_filter_osNear_le`: a tube is near at most `(2c+1) δ^{-1}` squares (the base case `n = 1`);
* `rw_high_low_count`: Proposition 2.6 (`rw_high_low_os`) at thickness `6`, with `ρ = S δ`, `S = 2^j`, and
  explicit absolute constants.
-/

namespace Kolmogorov.PointToSet

open Finset

noncomputable section

theorem osNear_mono {n K K' : ℕ} (h : K ≤ K') {p T : ℤ × ℤ} (hp : osNear n K p T) :
    osNear n K' p T := by
  unfold osNear at *
  refine hp.trans ?_
  have : (K : ℤ) ≤ K' := by exact_mod_cast h
  have h2 : (0 : ℤ) ≤ 2 ^ n := by positivity
  exact mul_le_mul_of_nonneg_right this h2

/-- A tube through a square is near it. -/
theorem osNear_of_osMeets {n : ℕ} {p T : ℤ × ℤ} (hp : OSUnitCell n p) (hT : OSSlopeOK n T)
    (h : osMeets n p T) : osNear n 4 p T := by
  obtain ⟨X, a, B, hX0, hX1, ha0, ha1, hB0, hB1, hY0, hY1⟩ := h
  obtain ⟨hp0, hp1, -, -⟩ := hp
  obtain ⟨hT0, hT1⟩ := hT
  set sd := FrostmanDyadic.side n with hsd
  have hsu : sd * (2 : ℝ) ^ n = 1 := osSide_mul_two_pow n
  have hs0 : 0 < sd := FrostmanDyadic.side_pos n
  have hu : (0 : ℝ) < 2 ^ n := by positivity
  have hp0' : (0 : ℝ) ≤ p.1 := by exact_mod_cast hp0
  have hp1' : (p.1 : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hp1
  have hT0' : -(2 : ℝ) ^ n ≤ T.1 := by exact_mod_cast hT0
  have hT1' : (T.1 : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hT1
  -- the slope `a` lies in `[-1, 1]`
  have haL : -1 ≤ a := by nlinarith
  have haU : a ≤ 1 := by nlinarith
  have hpa : (p.1 : ℝ) * (a - T.1 * sd) ≤ 1 := by
    have : (p.1 : ℝ) * (a - T.1 * sd) ≤ p.1 * sd := by
      apply mul_le_mul_of_nonneg_left _ hp0'; linarith
    nlinarith
  have hpa0 : 0 ≤ (p.1 : ℝ) * (a - T.1 * sd) := mul_nonneg hp0' (by linarith)
  have hX : |a * (X - p.1)| ≤ 1 := by
    rw [abs_mul]
    have h1 : |a| ≤ 1 := abs_le.mpr ⟨haL, haU⟩
    have h2 : |X - p.1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg a, abs_nonneg (X - p.1)]
  have hE : |(T.1 : ℝ) * sd * p.1 + T.2 - p.2| ≤ 4 := by
    have e : (T.1 : ℝ) * sd * p.1 + T.2 - p.2 =
        (a * X + B - p.2) - (B - T.2) - a * (X - p.1) - p.1 * (a - T.1 * sd) := by ring
    rw [e]
    have := abs_le.mp hX
    rw [abs_le]; constructor <;> linarith
  unfold osNear
  have key : ((T.1 * p.1 + T.2 * 2 ^ n - p.2 * 2 ^ n : ℤ) : ℝ) =
      2 ^ n * ((T.1 : ℝ) * sd * p.1 + T.2 - p.2) := by
    push_cast
    have : (T.1 : ℝ) * p.1 = 2 ^ n * ((T.1 : ℝ) * sd * p.1) := by
      calc (T.1 : ℝ) * p.1 = (sd * 2 ^ n) * (T.1 * p.1) := by rw [hsu, one_mul]
        _ = _ := by ring
    rw [this]; ring
  have : |((T.1 * p.1 + T.2 * 2 ^ n - p.2 * 2 ^ n : ℤ) : ℝ)| ≤ ((4 * 2 ^ n : ℤ) : ℝ) := by
    rw [key, abs_mul, abs_of_pos hu]; push_cast; nlinarith
  rw [← Int.cast_abs] at this
  exact_mod_cast this

/-- An ancestor fibre has at most `4^{n-m}` cells. -/
theorem card_filter_osAnc_eq_le {m n : ℕ} (S : Finset (ℤ × ℤ)) (U : ℤ × ℤ) :
    (S.filter fun T => osAnc m n T = U).card ≤ 4 ^ (n - m) := by
  set d : ℤ := 2 ^ (n - m) with hd
  have hd0 : 0 < d := by positivity
  let f : ℤ × ℤ → ℤ × ℤ := fun T => (T.1 % d, T.2 % d)
  have hmaps : ∀ T ∈ S.filter (fun T => osAnc m n T = U), f T ∈ (Ico 0 d) ×ˢ (Ico 0 d) := by
    intro T _
    simp only [f, mem_product, mem_Ico]
    exact ⟨⟨Int.emod_nonneg _ hd0.ne', Int.emod_lt_of_pos _ hd0⟩,
      Int.emod_nonneg _ hd0.ne', Int.emod_lt_of_pos _ hd0⟩
  have hinj : Set.InjOn f (S.filter (fun T => osAnc m n T = U)) := by
    intro x hx y hy hxy
    simp only [coe_filter, Set.mem_ofPred_eq, osAnc_eq] at hx hy
    have h1 : x.1 / d = y.1 / d := by
      have := congrArg Prod.fst (hx.2.trans hy.2.symm); exact this
    have h2 : x.2 / d = y.2 / d := by
      have := congrArg Prod.snd (hx.2.trans hy.2.symm); exact this
    simp only [f, Prod.mk.injEq] at hxy
    refine Prod.ext ?_ ?_
    · rw [← Int.mul_ediv_add_emod x.1 d, ← Int.mul_ediv_add_emod y.1 d, h1, hxy.1]
    · rw [← Int.mul_ediv_add_emod x.2 d, ← Int.mul_ediv_add_emod y.2 d, h2, hxy.2]
  have := card_le_card_of_injOn f hmaps hinj
  rw [card_product, Int.card_Ico, sub_zero] at this
  have e : d.toNat = 2 ^ (n - m) := by
    rw [hd]; exact_mod_cast Int.toNat_natCast (2 ^ (n - m))
  rw [e, ← mul_pow] at this
  exact this

/-- `|S| ≥ C⁻¹ δ^{-s}` for a `(δ, s, C)`-set. -/
theorem IsDyadicNonconcentrated.two_rpow_le {n : ℕ} {s C : ℝ} {S : Finset (ℤ × ℤ)}
    (h : IsDyadicNonconcentrated n s C S) : (2 : ℝ) ^ (s * n) ≤ C * S.card := by
  obtain ⟨⟨q, hq⟩, -, -, hcount⟩ := h
  have h1 := hcount n le_rfl q
  have h2 : (1 : ℝ) ≤ (dyadicDescendants n n S q).card := by
    have : 0 < (dyadicDescendants n n S q).card :=
      card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, osAnc_self n q⟩⟩
    exact_mod_cast this
  rw [side_rpow_eq_two_rpow] at h1
  have h3 : (1 : ℝ) ≤ C * (2 : ℝ) ^ (-(s * n)) * S.card := h2.trans h1
  have h4 : (2 : ℝ) ^ (s * n) * (2 : ℝ) ^ (-(s * n)) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have h5 : (0 : ℝ) < (2 : ℝ) ^ (s * n) := by positivity
  calc (2 : ℝ) ^ (s * n) = (2 : ℝ) ^ (s * n) * 1 := by ring
    _ ≤ (2 : ℝ) ^ (s * n) * (C * (2 : ℝ) ^ (-(s * n)) * S.card) := by gcongr
    _ = ((2 : ℝ) ^ (s * n) * (2 : ℝ) ^ (-(s * n))) * (C * S.card) := by ring
    _ = C * S.card := by rw [h4, one_mul]

/-- The constant of a `(δ, s, C)`-set of unit squares is at least `1`. -/
theorem IsDyadicNonconcentrated.one_le {n : ℕ} {s C : ℝ} {S : Finset (ℤ × ℤ)}
    (h : IsDyadicNonconcentrated n s C S) (hS : ∀ q ∈ S, OSUnitCell n q) : 1 ≤ C := by
  obtain ⟨hne, -, -, hcount⟩ := h
  have h1 := hcount 0 (Nat.zero_le n) (0, 0)
  have e : dyadicDescendants 0 n S (0, 0) = S := by
    refine filter_true_of_mem fun q hq => ?_
    obtain ⟨h0, h1, h2, h3⟩ := hS q hq
    show osAnc 0 n q = (0, 0)
    rw [osAnc_eq, Nat.sub_zero]
    exact Prod.ext (Int.ediv_eq_zero_of_lt h0 h1) (Int.ediv_eq_zero_of_lt h2 h3)
  rw [e, FrostmanDyadic.side, pow_zero, Real.one_rpow, mul_one] at h1
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  by_contra hC; push Not at hC
  have : C * S.card < 1 * S.card := mul_lt_mul_of_pos_right hC hpos
  linarith

/-- **Coarse `(Δ, t)`-sets from uniform blocks.** If `Q₁` carries blocks `P̄_Q ⊆ P₀ ∩ Q` of size in
`[2^k, 2^{k+1})` with `|P₀| ≤ A Σ |P̄_Q|`, and `P₀` is a `(δ, t, C)`-set, then `Q₁` is a `(Δ, t, 2AC)`-set. -/
theorem nonconc_coarse_of_blocks {n' N : ℕ} (hn'N : n' ≤ N) {t C A : ℝ} {P0 Q1 : Finset (ℤ × ℤ)}
    {Pb : ℤ × ℤ → Finset (ℤ × ℤ)} {k : ℕ} (hP0 : IsDyadicNonconcentrated N t C P0)
    (hQ1 : Q1.Nonempty) (hA : 0 ≤ A) (hmass : (P0.card : ℝ) ≤ A * ∑ Q ∈ Q1, ((Pb Q).card : ℝ))
    (hPb : ∀ Q ∈ Q1, Pb Q ⊆ P0.filter (fun p => osAnc n' N p = Q) ∧ 2 ^ k ≤ (Pb Q).card ∧
      (Pb Q).card < 2 * 2 ^ k) :
    IsDyadicNonconcentrated n' t (2 * A * C) Q1 := by
  obtain ⟨-, ht, hC, hcount⟩ := hP0
  refine ⟨hQ1, ht, by positivity, fun l hl Z => ?_⟩
  set D := dyadicDescendants l n' Q1 Z with hD
  have hDQ : D ⊆ Q1 := filter_subset _ _
  have hdisj : (D : Set (ℤ × ℤ)).PairwiseDisjoint Pb := by
    intro Q hQ Q' hQ' hne
    refine disjoint_left.mpr fun p hp hp' => hne ?_
    have a := (mem_filter.mp ((hPb Q (hDQ hQ)).1 hp)).2
    have b := (mem_filter.mp ((hPb Q' (hDQ hQ')).1 hp')).2
    rw [← a, ← b]
  have hsub : D.biUnion Pb ⊆ dyadicDescendants l N P0 Z := by
    intro p hp
    obtain ⟨Q, hQ, hpQ⟩ := mem_biUnion.mp hp
    have hp' := mem_filter.mp ((hPb Q (hDQ hQ)).1 hpQ)
    refine mem_filter.mpr ⟨hp'.1, ?_⟩
    have hQZ : osAnc l n' Q = Z := (mem_filter.mp hQ).2
    show osAnc l N p = Z
    rw [← osAnc_comp hl hn'N, hp'.2, hQZ]
  have h1 : (2 : ℝ) ^ k * D.card ≤ ((dyadicDescendants l N P0 Z).card : ℝ) := by
    have : 2 ^ k * D.card ≤ (dyadicDescendants l N P0 Z).card := by
      calc 2 ^ k * D.card = ∑ _Q ∈ D, 2 ^ k := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ Q ∈ D, (Pb Q).card := sum_le_sum fun Q hQ => (hPb Q (hDQ hQ)).2.1
        _ = (D.biUnion Pb).card := (card_biUnion hdisj).symm
        _ ≤ _ := card_le_card hsub
    exact_mod_cast this
  have h2 := hcount l (hl.trans hn'N) Z
  have hsum : ∑ Q ∈ Q1, ((Pb Q).card : ℝ) ≤ 2 * 2 ^ k * Q1.card := by
    have : ∑ Q ∈ Q1, (Pb Q).card ≤ ∑ _Q ∈ Q1, 2 * 2 ^ k := sum_le_sum fun Q hQ => (hPb Q hQ).2.2.le
    rw [sum_const, smul_eq_mul] at this
    have h' : ((∑ Q ∈ Q1, (Pb Q).card : ℕ) : ℝ) ≤ ((Q1.card * (2 * 2 ^ k) : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h'; linarith
  have hsd : 0 ≤ FrostmanDyadic.side l ^ t := Real.rpow_nonneg (FrostmanDyadic.side_pos l).le t
  have h3 : (2 : ℝ) ^ k * D.card ≤ (2 : ℝ) ^ k * (2 * A * C * FrostmanDyadic.side l ^ t * Q1.card) := by
    calc (2 : ℝ) ^ k * D.card ≤ C * FrostmanDyadic.side l ^ t * P0.card := h1.trans h2
      _ ≤ C * FrostmanDyadic.side l ^ t * (A * (2 * 2 ^ k * Q1.card)) := by
          gcongr; exact hmass.trans (mul_le_mul_of_nonneg_left hsum hA)
      _ = _ := by ring
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- **Base case**: a tube is near at most `(2c+1) 2^n` squares of `[0,1)²`. -/
theorem card_filter_osNear_le {n c : ℕ} {S : Finset (ℤ × ℤ)} (hS : ∀ q ∈ S, OSUnitCell n q)
    (T : ℤ × ℤ) : (S.filter fun q => osNear n c q T).card ≤ (2 * c + 1) * 2 ^ n := by
  set S' := S.filter fun q => osNear n c q T
  set d : ℤ := 2 ^ n with hd
  have hd0 : 0 < d := by positivity
  have himg : S'.image Prod.fst ⊆ Ico 0 d := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
    obtain ⟨h0, h1, -, -⟩ := hS q (mem_filter.mp hq).1
    exact mem_Ico.mpr ⟨h0, h1⟩
  have hfib : ∀ x ∈ S'.image Prod.fst, (S'.filter fun q => q.1 = x).card ≤ 2 * c + 1 := by
    intro x _
    set A : ℤ := T.1 * x + T.2 * d
    have hsub : S'.filter (fun q => q.1 = x) ⊆
        (Icc (A / d - c) (A / d + c)).image (fun y => (x, y)) := by
      intro q hq
      obtain ⟨hq1, hqx⟩ := mem_filter.mp hq
      have hnear := (mem_filter.mp hq1).2
      unfold osNear at hnear
      rw [hqx] at hnear
      obtain ⟨hl, hu⟩ := abs_le.mp hnear
      refine mem_image.mpr ⟨q.2, mem_Icc.mpr ⟨?_, ?_⟩, Prod.ext hqx.symm rfl⟩
      · have e : (A + (-(c : ℤ)) * d) / d = A / d + -(c : ℤ) := Int.add_mul_ediv_right _ _ hd0.ne'
        have h3 : (A + (-(c : ℤ)) * d) / d < q.2 + 1 := by
          rw [Int.ediv_lt_iff_lt_mul hd0]; simp only [A] at *; nlinarith
        omega
      · have e : (A + (c : ℤ) * d) / d = A / d + c := Int.add_mul_ediv_right _ _ hd0.ne'
        have h3 : q.2 ≤ (A + (c : ℤ) * d) / d := by
          rw [Int.le_ediv_iff_mul_le hd0]; simp only [A] at *; nlinarith
        omega
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [Int.card_Icc]; omega
  have h := card_le_mul_card_image S' (2 * c + 1) hfib
  have h2 : (S'.image Prod.fst).card ≤ 2 ^ n := by
    have := card_le_card himg
    rw [Int.card_Ico, sub_zero] at this
    have e : d.toNat = 2 ^ n := by rw [hd]; exact_mod_cast Int.toNat_natCast (2 ^ n)
    rwa [e] at this
  exact h.trans (Nat.mul_le_mul_left _ h2)

/-- **Proposition 2.6 at thickness `6`**, with `S = 2^j` (`ρ = 2^j δ`) and the low part at thickness
`c' 2^j`. -/
theorem rw_high_low_count {N' j c' : ℕ} {P : Finset (ℤ × ℤ)} (hP : ∀ p ∈ P, OSUnitCell N' p)
    {w : ℤ × ℤ → ℝ} (hw : ∀ p, 0 ≤ w p) {Tset : Finset (ℤ × ℤ)}
    (hT : ∀ T ∈ Tset, OSSlopeOK N' T) :
    ∑ p ∈ P, w p * ((Tset.filter (osNear N' 6 p)).card : ℝ) ≤
      Real.exp 54 * (2 / 2 ^ j * (∑ p ∈ P, w p * ((Tset.filter (osNear N' (c' * 2 ^ j) p)).card : ℝ) +
          Real.exp (-((c' : ℝ) ^ 2 / 20)) * (∑ p ∈ P, w p) * Tset.card) +
        200 * Real.sqrt (2 ^ j * 2 ^ N' * (∑ p ∈ P, w p ^ 2) * Tset.card)) := by
  set u : ℝ := 2 ^ N' with hu
  set x : ℝ := 2 ^ j with hx
  have hu0 : 0 < u := by positivity
  have hx1 : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hx0 : 0 < x := by linarith
  have hρ : 0 < x / u := by positivity
  have h := rw_high_low_os (n := N') (K := 6) (D := c' * 2 ^ j) hρ hP hw hT
  set I6 := ∑ p ∈ P, w p * ((Tset.filter (osNear N' 6 p)).card : ℝ)
  set ID := ∑ p ∈ P, w p * ((Tset.filter (osNear N' (c' * 2 ^ j) p)).card : ℝ)
  set W := ∑ p ∈ P, w p
  set W2 := ∑ p ∈ P, w p ^ 2
  set τ : ℝ := (Tset.card : ℝ)
  have hID : 0 ≤ ID := sum_nonneg fun p _ => mul_nonneg (hw p) (Nat.cast_nonneg _)
  have hW : 0 ≤ W := sum_nonneg fun p _ => hw p
  have hW2 : 0 ≤ W2 := sum_nonneg fun p _ => sq_nonneg _
  have hτ : 0 ≤ τ := Nat.cast_nonneg _
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_lt_d2
  -- the low coefficient
  have hLc : Real.pi / ((1 / u) ^ 2 / 4 + (x / u) ^ 2) *
      Real.sqrt (2 * Real.pi * ((1 / u) ^ 2 + 4 * (x / u) ^ 2)) ≤
      Real.pi * Real.sqrt (10 * Real.pi) * (u / x) := by
    have e1 : Real.pi / ((1 / u) ^ 2 / 4 + (x / u) ^ 2) ≤ Real.pi * (u / x) ^ 2 := by
      have hb : 0 < (x / u) ^ 2 := by positivity
      calc Real.pi / ((1 / u) ^ 2 / 4 + (x / u) ^ 2) ≤ Real.pi / (x / u) ^ 2 :=
            div_le_div_of_nonneg_left hpi.le hb (by have := sq_nonneg (1 / u); linarith)
        _ = Real.pi * (u / x) ^ 2 := by field_simp
    have e2 : Real.sqrt (2 * Real.pi * ((1 / u) ^ 2 + 4 * (x / u) ^ 2)) ≤
        Real.sqrt (10 * Real.pi) * (x / u) := by
      have : 2 * Real.pi * ((1 / u) ^ 2 + 4 * (x / u) ^ 2) ≤ 10 * Real.pi * (x / u) ^ 2 := by
        have : (1 / u) ^ 2 ≤ (x / u) ^ 2 := by
          gcongr
        nlinarith
      calc _ ≤ Real.sqrt (10 * Real.pi * (x / u) ^ 2) := Real.sqrt_le_sqrt this
        _ = Real.sqrt (10 * Real.pi) * (x / u) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hρ.le]
    calc _ ≤ Real.pi * (u / x) ^ 2 * (Real.sqrt (10 * Real.pi) * (x / u)) :=
          mul_le_mul e1 e2 (Real.sqrt_nonneg _) (by positivity)
      _ = Real.pi * Real.sqrt (10 * Real.pi) * (u / x) := by field_simp
  -- the Gaussian tail
  have hEt : Real.exp (-(((c' * 2 ^ j : ℕ) : ℝ) * (1 / u)) ^ 2 / (4 * ((1 / u) ^ 2 + 4 * (x / u) ^ 2))) ≤
      Real.exp (-((c' : ℝ) ^ 2 / 20)) := by
    apply Real.exp_le_exp.mpr
    have e : (((c' * 2 ^ j : ℕ) : ℝ) * (1 / u)) ^ 2 / (4 * ((1 / u) ^ 2 + 4 * (x / u) ^ 2)) =
        (c' : ℝ) ^ 2 * x ^ 2 / (4 + 16 * x ^ 2) := by
      push_cast; rw [← hx]; field_simp; ring
    rw [neg_div, e, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (0 : ℝ) ≤ (c' : ℝ) ^ 2 := sq_nonneg _
    have hx2 : (1 : ℝ) ≤ x ^ 2 := by nlinarith
    nlinarith [mul_nonneg this (sub_nonneg.mpr hx2)]
  -- the high coefficient
  have hHc : 2 * Real.sqrt (32 * Real.pi * 4 ^ N' * W2) *
      Real.sqrt (8 * Real.pi ^ 2 * (40 + 120 * (x / u * 2 ^ N')) * 2 ^ N' * τ) ≤
      2 * Real.sqrt (40960 * Real.pi ^ 3) * u * Real.sqrt (x * u * W2 * τ) := by
    have e4 : (4 : ℝ) ^ N' = u ^ 2 := by
      rw [hu, ← pow_mul, mul_comm, pow_mul]; norm_num
    have e5 : x / u * 2 ^ N' = x := by rw [← hu]; field_simp
    rw [e4, e5, ← hu, mul_assoc 2, ← Real.sqrt_mul (by positivity)]
    have : 32 * Real.pi * u ^ 2 * W2 * (8 * Real.pi ^ 2 * (40 + 120 * x) * u * τ) ≤
        40960 * Real.pi ^ 3 * u ^ 2 * (x * u * W2 * τ) := by
      have h40 : 40 + 120 * x ≤ 160 * x := by linarith
      have hA : 0 ≤ 32 * Real.pi * u ^ 2 * W2 * (8 * Real.pi ^ 2 * u * τ) := by positivity
      nlinarith
    calc 2 * Real.sqrt (32 * Real.pi * u ^ 2 * W2 * (8 * Real.pi ^ 2 * (40 + 120 * x) * u * τ))
        ≤ 2 * Real.sqrt (40960 * Real.pi ^ 3 * u ^ 2 * (x * u * W2 * τ)) := by
          gcongr
      _ = _ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hu0.le]
          ring
  have hs10 : Real.sqrt (10 * Real.pi) ≤ 8 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have hs4 : Real.sqrt (40960 * Real.pi ^ 3) ≤ 400 * Real.pi := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 40960 * Real.pi ^ 3 ≤ 160000 * Real.pi ^ 2 := by
      have : 40960 * Real.pi ≤ 160000 := by linarith
      nlinarith [sq_nonneg Real.pi]
    nlinarith
  have hsq : 0 ≤ Real.sqrt (x * u * W2 * τ) := Real.sqrt_nonneg _
  have hstep : 4 * Real.pi * u * Real.exp (-54) * I6 ≤
      Real.pi * Real.sqrt (10 * Real.pi) * (u / x) * (ID + Real.exp (-((c' : ℝ) ^ 2 / 20)) * W * τ) +
        2 * Real.sqrt (40960 * Real.pi ^ 3) * u * Real.sqrt (x * u * W2 * τ) := by
    have e7 : -(5 + ((6 : ℕ) + 1 : ℝ) ^ 2) = -54 := by norm_num
    rw [e7] at h
    refine h.trans (add_le_add ?_ hHc)
    refine mul_le_mul hLc ?_ (by positivity) (by positivity)
    gcongr
  -- divide by `4 π u e^{-54}`
  have hpos : 0 < 4 * Real.pi * u * Real.exp (-54) := by positivity
  rw [← mul_le_mul_iff_of_pos_left hpos]
  refine hstep.trans ?_
  have eexp : Real.exp (-54) * Real.exp 54 = 1 := by rw [← Real.exp_add]; simp
  have hB : 0 ≤ ID + Real.exp (-((c' : ℝ) ^ 2 / 20)) * W * τ := by positivity
  have hrhs : 4 * Real.pi * u * Real.exp (-54) * (Real.exp 54 * (2 / x * (ID +
      Real.exp (-((c' : ℝ) ^ 2 / 20)) * W * τ) + 200 * Real.sqrt (x * u * W2 * τ))) =
      8 * Real.pi * (u / x) * (ID + Real.exp (-((c' : ℝ) ^ 2 / 20)) * W * τ) +
        800 * Real.pi * u * Real.sqrt (x * u * W2 * τ) := by
    have : 4 * Real.pi * u * Real.exp (-54) * Real.exp 54 = 4 * Real.pi * u := by
      rw [mul_assoc (4 * Real.pi * u), eexp, mul_one]
    calc _ = (4 * Real.pi * u * Real.exp (-54) * Real.exp 54) * (2 / x * (ID +
          Real.exp (-((c' : ℝ) ^ 2 / 20)) * W * τ) + 200 * Real.sqrt (x * u * W2 * τ)) := by ring
      _ = _ := by rw [this]; field_simp; ring
  have hux : 0 ≤ u / x := by positivity
  rw [show (2 : ℝ) ^ j * 2 ^ N' * W2 * τ = x * u * W2 * τ by rw [hx, hu]]
  rw [hrhs]
  refine add_le_add ?_ ?_
  · have : Real.pi * Real.sqrt (10 * Real.pi) ≤ 8 * Real.pi := by nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hux) hB
  · have : 2 * Real.sqrt (40960 * Real.pi ^ 3) ≤ 800 * Real.pi := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hu0.le) hsq

end

end Kolmogorov.PointToSet
