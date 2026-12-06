/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSInductionCoarse

/-!
# Orponen–Shmerkin, Proposition 5.2: the fine scale (§5.1)

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, §5.1 (text l. 1236–1405). Fix a Δ-square `Q`
(level `m`) and squares `p ⊂ Q` (level `n`) with tube families `T(p)`, each inside a `(δ, s, C₁)`-set
of `M` tubes through `p` and with `M ≤ c₀ |T(p)|`.

* Tube groups are indexed by the level-`(n-m)` ancestors (`(δ/Δ)`-tubes) of the tubes of `T(p)`. One dyadic class
  of group sizes keeps a `1/(K+1)` fraction of `T(p)` (`exists_thick_class`); `T_fin(p)` is the union
  of these groups ((5.13)), and the number `M(p)` of groups is pigeonholed over `p` ((5.14)).
* The rescaled family `T_Q(S_Q p)` consists of the tubes `(T₁ / 2^m, c)` of `osMeets_resc`, one per
  `T ∈ T_fin(p)`. Its slope set is the set of group slopes, so it has between `M(p)/7` and `7 M(p)`
  elements, and it is a `(δ/Δ, s)`-set by the group lower bound ((5.18), `os_resc_nonconc`).
* (5.12): every rescaled tube `U'` comes with a whole group of tubes `T*` with
  `T*₁ / 2^m = U'₁` and `|osRescInt T* - U'₂| ≤ 7` (`osRescInt_close`); each `T*` serves at most `13`
  rescaled tubes. This double count replaces the separated subfamily of Lemmas 5.7–5.8.

`os_induction_fine` states the result with explicit constants (`s ≤ 1`, `C₁ ≥ 1`).
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- Monotonicity of nonconcentration in the constant. -/
theorem IsDyadicNonconcentrated.mono_const {n : ℕ} {s C C' : ℝ} {S : Finset (ℤ × ℤ)}
    (hS : IsDyadicNonconcentrated n s C S) (hCC' : C ≤ C') : IsDyadicNonconcentrated n s C' S := by
  obtain ⟨hne, hs, hC, hcount⟩ := hS
  refine ⟨hne, hs, hC.trans hCC', fun l hl Q => (hcount l hl Q).trans ?_⟩
  have := Real.rpow_nonneg (FrostmanDyadic.side_pos l).le s
  gcongr

/-- `(T₁ / 2^m) / 2^{n-m-l} = T₁ / 2^{n-l}`. -/
theorem ediv_two_pow_comp {m n l : ℕ} (hl : l ≤ n - m) (hmn : m ≤ n) (x : ℤ) :
    x / 2 ^ m / 2 ^ (n - m - l) = x / 2 ^ (n - l) := by
  rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_add]
  congr 2; omega

/-- **The rescaled family is a `(δ/Δ, s)`-set ((5.18)).** Let `TQ` be tubes at level `n - m` through
the square `q`, each with slope index `T₁ / 2^m` for some `T ∈ F ⊆ S`, where `S` is a `(δ, s, C₁)`-set of
tubes through `p`. If every slope `u` of `TQ` carries at least `2^j` tubes of `F` (a group) and
`M = |S| ≤ c 2^j |TQ|`, then `TQ` is a `(δ/Δ, s, 336 c C₁)`-set. -/
theorem os_resc_nonconc {m n : ℕ} (hmn : m ≤ n) {s C₁ c : ℝ} (hs1 : s ≤ 1) (hC₁ : 1 ≤ C₁)
    {p q : ℤ × ℤ} (hp : OSUnitCell n p) (hq : OSUnitCell (n - m) q) {S F TQ : Finset (ℤ × ℤ)}
    (hS : IsDyadicNonconcentrated n s C₁ S) (hSg : ∀ T ∈ S, OSSlopeOK n T ∧ osMeets n p T)
    (hFS : F ⊆ S) (hTQ : ∀ U ∈ TQ, OSSlopeOK (n - m) U ∧ osMeets (n - m) q U)
    (hTQne : TQ.Nonempty) {j : ℕ}
    (hpack : ∀ U ∈ TQ, 2 ^ j ≤ (F.filter fun T => T.1 / 2 ^ m = U.1).card)
    (hM : (S.card : ℝ) ≤ c * 2 ^ j * TQ.card) :
    IsDyadicNonconcentrated (n - m) s (336 * c * C₁) TQ := by
  classical
  have hs0 : 0 ≤ s := hS.2.1
  have hTQpos : (0 : ℝ) < TQ.card := by exact_mod_cast hTQne.card_pos
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hS.1.card_pos
  have hj : (0 : ℝ) < 2 ^ j := by positivity
  have hc : 0 ≤ c := by
    by_contra h; push Not at h
    have : c * 2 ^ j * TQ.card < 0 := by
      have := mul_neg_of_neg_of_pos h hj; nlinarith
    linarith
  refine ⟨hTQne, hs0, by positivity, fun l hl R => ?_⟩
  set σw := (TQ.image Prod.fst).filter (fun u => u / 2 ^ (n - m - l) = R.1) with hσw
  -- the box is covered by the slope fibres over `σw`
  have hbox : ((dyadicDescendants l (n - m) TQ R).card : ℝ) ≤ 7 * σw.card := by
    have hsub : dyadicDescendants l (n - m) TQ R ⊆ σw.biUnion (fun u => TQ.filter (·.1 = u)) := by
      intro U hU
      obtain ⟨hUT, hUR⟩ := mem_filter.mp hU
      rw [os_dyadicAncestor_eq] at hUR
      rw [mem_biUnion]
      refine ⟨U.1, mem_filter.mpr ⟨mem_image_of_mem _ hUT, ?_⟩, mem_filter.mpr ⟨hUT, rfl⟩⟩
      rw [← hUR]
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have h2 : ∑ u ∈ σw, (TQ.filter (·.1 = u)).card ≤ ∑ _u ∈ σw, 7 :=
      sum_le_sum fun u _ => card_slopeFibre_le hq TQ hTQ u
    rw [sum_const, smul_eq_mul] at h2
    have : (dyadicDescendants l (n - m) TQ R).card ≤ σw.card * 7 := h1.trans h2
    have : ((dyadicDescendants l (n - m) TQ R).card : ℝ) ≤ ((σw.card * 7 : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at this; linarith
  -- groups over `σw` lie in one window of slopes at level `l`
  set u₀ : ℤ := R.1 * 2 ^ (n - l)
  set ℓ : ℕ := 2 ^ (n - l) - 1 with hℓ
  have hℓz : (ℓ : ℤ) = 2 ^ (n - l) - 1 := by
    rw [hℓ, Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; ring
  have hwin : (σw.card : ℝ) * 2 ^ j ≤ ((S.filter fun T => u₀ ≤ T.1 ∧ T.1 ≤ u₀ + ℓ).card : ℝ) := by
    have hsub : σw.biUnion (fun u => F.filter fun T => T.1 / 2 ^ m = u) ⊆
        S.filter fun T => u₀ ≤ T.1 ∧ T.1 ≤ u₀ + ℓ := by
      intro T hT
      obtain ⟨u, hu, hTu⟩ := mem_biUnion.mp hT
      obtain ⟨hTF, hTu'⟩ := mem_filter.mp hTu
      have hu' := (mem_filter.mp hu).2
      have e : T.1 / 2 ^ (n - l) = R.1 := by
        rw [← ediv_two_pow_comp hl hmn, hTu', hu']
      have hK : (0 : ℤ) < 2 ^ (n - l) := by positivity
      have a1 := Int.ediv_mul_le T.1 hK.ne'
      have a2 := Int.lt_ediv_add_one_mul_self T.1 hK
      rw [e] at a1 a2
      refine mem_filter.mpr ⟨hFS hTF, ?_, ?_⟩
      · show R.1 * 2 ^ (n - l) ≤ T.1; linarith
      · rw [hℓz]; show T.1 ≤ R.1 * 2 ^ (n - l) + (2 ^ (n - l) - 1); linarith
    have hdisj : ∀ u ∈ σw, ∀ v ∈ σw, u ≠ v → Disjoint (F.filter fun T => T.1 / 2 ^ m = u)
        (F.filter fun T => T.1 / 2 ^ m = v) := fun u _ v _ huv =>
      disjoint_filter.mpr fun T _ h1 h2 => huv (h1.symm.trans h2)
    have h1 : σw.card * 2 ^ j ≤ ∑ u ∈ σw, (F.filter fun T => T.1 / 2 ^ m = u).card := by
      calc σw.card * 2 ^ j = ∑ _u ∈ σw, 2 ^ j := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum fun u hu => by
          obtain ⟨hu1, -⟩ := mem_filter.mp hu
          obtain ⟨U, hU, rfl⟩ := mem_image.mp hu1
          exact hpack U hU
    rw [← card_biUnion hdisj] at h1
    have := h1.trans (card_le_card hsub)
    exact_mod_cast this
  have hwin2 := card_slopeWindow_le_nc hp hSg hs0 hC₁ hS u₀ ℓ
  -- `2(2ℓ+6)δ ≤ 12 · 2⁻ˡ`
  have hscale : (2 * (2 * (ℓ : ℝ) + 6) * FrostmanDyadic.side n) ^ s ≤
      12 * (FrostmanDyadic.side l) ^ s := by
    have hsl : FrostmanDyadic.side l = FrostmanDyadic.side n * 2 ^ (n - l) := by
      have := side_eq_mul_two_pow (n := n) (k := n - l) (by omega)
      rwa [show n - (n - l) = l by omega] at this
    have hℓr : (ℓ : ℝ) = 2 ^ (n - l) - 1 := by exact_mod_cast hℓz
    have hle : 2 * (2 * (ℓ : ℝ) + 6) * FrostmanDyadic.side n ≤ 12 * FrostmanDyadic.side l := by
      rw [hsl, hℓr]
      have : (1 : ℝ) ≤ 2 ^ (n - l) := one_le_pow₀ (by norm_num)
      have := FrostmanDyadic.side_pos n
      nlinarith
    calc (2 * (2 * (ℓ : ℝ) + 6) * FrostmanDyadic.side n) ^ s ≤ (12 * FrostmanDyadic.side l) ^ s :=
          Real.rpow_le_rpow (by have := FrostmanDyadic.side_pos n; positivity) hle hs0
      _ = 12 ^ s * (FrostmanDyadic.side l) ^ s :=
          Real.mul_rpow (by norm_num) (FrostmanDyadic.side_pos l).le
      _ ≤ 12 * (FrostmanDyadic.side l) ^ s := by
          have h12 : (12 : ℝ) ^ s ≤ 12 := by
            calc (12 : ℝ) ^ s ≤ 12 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
              _ = 12 := Real.rpow_one 12
          exact mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg (FrostmanDyadic.side_pos l).le _)
  have hsp : 0 ≤ (FrostmanDyadic.side l) ^ s := Real.rpow_nonneg (FrostmanDyadic.side_pos l).le _
  have hC0 : (0 : ℝ) ≤ C₁ := by linarith
  -- assemble
  have h3 : (σw.card : ℝ) * 2 ^ j ≤ 48 * C₁ * (FrostmanDyadic.side l) ^ s * S.card := by
    calc (σw.card : ℝ) * 2 ^ j ≤ 4 * C₁ * (2 * (2 * (ℓ : ℝ) + 6) * FrostmanDyadic.side n) ^ s * S.card :=
          hwin.trans hwin2
      _ ≤ 4 * C₁ * (12 * (FrostmanDyadic.side l) ^ s) * S.card := by gcongr
      _ = 48 * C₁ * (FrostmanDyadic.side l) ^ s * S.card := by ring
  have h4 : (σw.card : ℝ) * 2 ^ j ≤ (48 * c * C₁ * (FrostmanDyadic.side l) ^ s * TQ.card) * 2 ^ j := by
    have := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 48 * C₁ * (FrostmanDyadic.side l) ^ s)
    nlinarith
  have h5 := le_of_mul_le_mul_right h4 hj
  calc ((dyadicDescendants l (n - m) TQ R).card : ℝ) ≤ 7 * σw.card := hbox
    _ ≤ 7 * (48 * c * C₁ * (FrostmanDyadic.side l) ^ s * TQ.card) := by gcongr
    _ = 336 * c * C₁ * (FrostmanDyadic.side l) ^ s * TQ.card := by ring

/-- **Orponen–Shmerkin, Proposition 5.2, fine part (§5.1), with the slopes of the rescaled
families.** For squares `p ⊂ Q` in `Pc` with tube
families `T(p) ⊆ S(p)`, `S(p)` a `(δ, s, C₁)`-set of `M` tubes through `p` and `M ≤ c₀ |T(p)|`, there are
`P_Q ⊆ Pc` with `|Pc| ≤ (K+1)|P_Q|`, subfamilies `T_fin(p) ⊆ T(p)` with `M ≤ c₀ (K+1) |T_fin(p)|`, and a
`(δ/Δ, s, C_Q, M_Q)`-nice configuration `(S_Q(P_Q), T_Q)` with `C_Q = 98 · 4704 c₀ (K+1) C₁` and
(5.12): `|T_Q| M ≤ 364 c₀ (K+1) M_Q |∪_{p ∈ P_Q} T_fin(p)|`. -/
theorem os_induction_fine_slopes {m n K : ℕ} (hmn : m ≤ n) {s C₁ c₀ : ℝ} (hs1 : s ≤ 1) (hC₁ : 1 ≤ C₁)
    (hc₀ : 0 < c₀) {M : ℕ} (hM : 0 < M) (hMK : M ≤ 2 ^ K)
    (Q : ℤ × ℤ) (Pc : Finset (ℤ × ℤ)) (hPc : Pc.Nonempty)
    (Sp Tf : ℤ × ℤ → Finset (ℤ × ℤ))
    (hP : ∀ p ∈ Pc, OSUnitCell n p ∧ osAnc m n p = Q ∧ Tf p ⊆ Sp p ∧
      IsDyadicNonconcentrated n s C₁ (Sp p) ∧ (Sp p).card = M ∧
      (∀ T ∈ Sp p, OSSlopeOK n T ∧ osMeets n p T) ∧ (M : ℝ) ≤ c₀ * (Tf p).card) :
    ∃ PQ ⊆ Pc, ∃ Tfin : ℤ × ℤ → Finset (ℤ × ℤ), ∃ TQ : Finset (ℤ × ℤ), ∃ MQ : ℕ,
      Pc.card ≤ (K + 1) * PQ.card ∧ 0 < MQ ∧
      (∀ p ∈ PQ, Tfin p ⊆ Tf p ∧ (M : ℝ) ≤ c₀ * (K + 1) * (Tfin p).card) ∧
      OSNice (n - m) s (98 * (4704 * c₀ * (K + 1) * C₁)) MQ (PQ.image (osResc m n Q)) TQ ∧
      (TQ.card : ℝ) * M ≤ 364 * c₀ * (K + 1) * MQ * (PQ.biUnion Tfin).card ∧
      ∀ p ∈ PQ, ∃ F ⊆ TQ, F.card = MQ ∧
        IsDyadicNonconcentrated (n - m) s (98 * (4704 * c₀ * (K + 1) * C₁)) F ∧
        (∀ U ∈ F, OSSlopeOK (n - m) U ∧ osMeets (n - m) (osResc m n Q p) U ∧
          U.1 ∈ (Tfin p).image (fun T => T.1 / 2 ^ m)) ∧
        ((Tfin p).image (fun T => T.1 / 2 ^ m)).card ≤ 98 * MQ := by
  classical
  set L : ℕ := K + 1 with hL
  have hLK : ((L : ℕ) : ℝ) = (K : ℝ) + 1 := by simp [hL]
  have hLr : (1 : ℝ) ≤ L := by rw [hLK]; have : (0 : ℝ) ≤ K := by positivity
                               linarith
  have hnm : n - m ≤ n := Nat.sub_le n m
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set π : ℤ × ℤ → ℤ × ℤ := osAnc (n - m) n with hπ
  have hπ1 : ∀ T : ℤ × ℤ, (π T).1 = T.1 / 2 ^ m := by
    intro T; simp only [hπ, osAnc_eq]; rw [show n - (n - m) = m by omega]
  have hTfS : ∀ p ∈ Pc, ∀ T ∈ Tf p, T ∈ Sp p := fun p hp T hT => (hP p hp).2.2.1 hT
  have hTfK : ∀ p ∈ Pc, (Tf p).card ≤ 2 ^ K := fun p hp =>
    ((card_le_card (hP p hp).2.2.1).trans (le_of_eq (hP p hp).2.2.2.2.1)).trans hMK
  -- Step 1: the group class of each `p` ((5.13)).
  have h1 : ∀ p ∈ Pc, ∃ j, j ≤ K ∧ (Tf p).card ≤ (K + 1) * ∑ U ∈ ((Tf p).image π).filter
      (fun U => Nat.log 2 (osFib (n - m) n (Tf p) U) = j), osFib (n - m) n (Tf p) U :=
    fun p hp => exists_thick_class (n - m) n (Tf p) (hTfK p hp)
  choose! jp hjpK hjp using h1
  set cls : ℤ × ℤ → Finset (ℤ × ℤ) := fun p => ((Tf p).image π).filter
    (fun U => Nat.log 2 (osFib (n - m) n (Tf p) U) = jp p) with hcls
  set Tfin : ℤ × ℤ → Finset (ℤ × ℤ) := fun p => (Tf p).filter (fun T => π T ∈ cls p) with hTfin
  have hfinsub : ∀ p, Tfin p ⊆ Tf p := fun p => filter_subset _ _
  have hfincard : ∀ p, (Tfin p).card = ∑ U ∈ cls p, osFib (n - m) n (Tf p) U :=
    fun p => card_filter_anc_mem (n - m) n (Tf p) (cls p)
  have hclsfib : ∀ p, ∀ U ∈ cls p, 2 ^ jp p ≤ osFib (n - m) n (Tf p) U ∧
      osFib (n - m) n (Tf p) U < 2 * 2 ^ jp p := by
    intro p U hU
    obtain ⟨hUi, hUj⟩ := mem_filter.mp hU
    rw [← hUj]; exact pow_log_bounds (osFib_ne_zero hUi)
  have hfinlow : ∀ p ∈ Pc, (M : ℝ) ≤ c₀ * L * (Tfin p).card := by
    intro p hp
    have h := hjp p hp
    rw [← hfincard] at h
    have h' : ((Tf p).card : ℝ) ≤ L * (Tfin p).card := by exact_mod_cast h
    have := (hP p hp).2.2.2.2.2.2
    nlinarith
  have hkey : ∀ p ∈ Pc, (M : ℝ) ≤ 2 * c₀ * L * 2 ^ jp p * (cls p).card := by
    intro p hp
    have h2 : (Tfin p).card ≤ (cls p).card * (2 * 2 ^ jp p) := by
      rw [hfincard]
      calc ∑ U ∈ cls p, osFib (n - m) n (Tf p) U ≤ ∑ _U ∈ cls p, 2 * 2 ^ jp p :=
            sum_le_sum fun U hU => (hclsfib p U hU).2.le
        _ = _ := by rw [sum_const, smul_eq_mul]
    have h2' : ((Tfin p).card : ℝ) ≤ (cls p).card * (2 * 2 ^ jp p) := by exact_mod_cast h2
    have := hfinlow p hp
    have hc : 0 ≤ c₀ * L := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2' hc]
  have hclsK : ∀ p ∈ Pc, (cls p).card ≤ 2 ^ K := fun p hp =>
    ((card_le_card (filter_subset _ _)).trans card_image_le).trans (hTfK p hp)
  have hclspos : ∀ p ∈ Pc, 0 < (cls p).card := by
    intro p hp
    by_contra h; push Not at h
    have h0 : (cls p).card = 0 := Nat.le_zero.mp h
    have := hkey p hp
    rw [h0, Nat.cast_zero, mul_zero] at this; linarith
  -- Step 2: pigeonhole the number of groups ((5.14)).
  obtain ⟨i, -, hi⟩ := exists_large_weighted_class Pc (fun _ => 1) (fun p => Nat.log 2 (cls p).card)
    K (fun p hp => log_two_le_of_le_two_pow (hclsK p hp))
  simp only [sum_const, smul_eq_mul, mul_one] at hi
  set PQ := Pc.filter (fun p => Nat.log 2 (cls p).card = i) with hPQ
  have hPQPc : PQ ⊆ Pc := filter_subset _ _
  have hPQsize : ∀ p ∈ PQ, 2 ^ i ≤ (cls p).card ∧ (cls p).card < 2 * 2 ^ i := by
    intro p hp
    obtain ⟨hpPc, hpi⟩ := mem_filter.mp hp
    rw [← hpi]; exact pow_log_bounds (hclspos p hpPc).ne'
  have hPQne : PQ.Nonempty := by
    rw [← card_pos]; by_contra h; push Not at h
    rw [Nat.le_zero.mp h, mul_zero] at hi
    have := hPc.card_pos; omega
  -- Step 3: the rescaled families.
  have hR : ∀ p ∈ Pc, ∀ T ∈ Sp p, ∃ c : ℤ, osRescInt m n Q T ≤ c ∧ c ≤ osRescInt m n Q T + 2 ∧
      OSSlopeOK (n - m) (T.1 / 2 ^ m, c) ∧ osMeets (n - m) (osResc m n Q p) (T.1 / 2 ^ m, c) :=
    fun p hp T hT => osMeets_resc hmn (hP p hp).1 ((hP p hp).2.2.2.2.2.1 T hT).1
      ((hP p hp).2.2.2.2.2.1 T hT).2 (hP p hp).2.1
  choose! R hR1 hR2 hR3 hR4 using hR
  set TQq : ℤ × ℤ → Finset (ℤ × ℤ) := fun p => (Tfin p).image (fun T => (T.1 / 2 ^ m, R p T))
    with hTQq
  set σ : ℤ × ℤ → Finset ℤ := fun p => (TQq p).image Prod.fst with hσ
  have hTQg : ∀ p ∈ Pc, ∀ U ∈ TQq p, OSSlopeOK (n - m) U ∧ osMeets (n - m) (osResc m n Q p) U := by
    intro p hp U hU
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hU
    have hTS := hTfS p hp T (hfinsub p hT)
    exact ⟨hR3 p hp T hTS, hR4 p hp T hTS⟩
  have hq : ∀ p ∈ Pc, OSUnitCell (n - m) (osResc m n Q p) := fun p hp => osResc_unitCell (hP p hp).2.1
  have hσTQ : ∀ p, (σ p).card ≤ (TQq p).card := fun p => card_image_le
  have hTQσ : ∀ p ∈ Pc, (TQq p).card ≤ 7 * (σ p).card := by
    intro p hp
    have hsub : TQq p ⊆ (σ p).biUnion (fun u => (TQq p).filter (·.1 = u)) := by
      intro U hU; rw [mem_biUnion]
      exact ⟨U.1, mem_image_of_mem _ hU, mem_filter.mpr ⟨hU, rfl⟩⟩
    have h2 : ∑ u ∈ σ p, ((TQq p).filter (·.1 = u)).card ≤ ∑ _u ∈ σ p, 7 :=
      sum_le_sum fun u _ => card_slopeFibre_le (hq p hp) (TQq p) (hTQg p hp) u
    rw [sum_const, smul_eq_mul] at h2
    have := (card_le_card hsub).trans (card_biUnion_le.trans h2)
    linarith
  have hσcls : ∀ p, (σ p).card ≤ (cls p).card := by
    intro p
    have hsub : σ p ⊆ (cls p).image Prod.fst := by
      intro u hu
      obtain ⟨U, hU, rfl⟩ := mem_image.mp hu
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hU
      exact mem_image.mpr ⟨π T, (mem_filter.mp hT).2, hπ1 T⟩
    exact (card_le_card hsub).trans card_image_le
  have hclsσ : ∀ p ∈ Pc, (cls p).card ≤ 7 * (σ p).card := by
    intro p hp
    have hpc : OSUnitCell (n - m) (π p) := OSUnitCell_ancestor hnm (hP p hp).1
    have hclsg : ∀ U ∈ cls p, OSSlopeOK (n - m) U ∧ osMeets (n - m) (π p) U := by
      intro U hU
      obtain ⟨T, hT, rfl⟩ := mem_image.mp (mem_filter.mp hU).1
      have hTT := (hP p hp).2.2.2.2.2.1 T (hTfS p hp T hT)
      exact ⟨OSSlopeOK_ancestor hnm hTT.1, osMeets_ancestor hnm hTT.2⟩
    have hsub : cls p ⊆ (σ p).biUnion (fun u => (cls p).filter (·.1 = u)) := by
      intro U hU; rw [mem_biUnion]
      refine ⟨U.1, ?_, mem_filter.mpr ⟨hU, rfl⟩⟩
      obtain ⟨T, hT, rfl⟩ := mem_image.mp (mem_filter.mp hU).1
      have hTfin : T ∈ Tfin p := mem_filter.mpr ⟨hT, hU⟩
      rw [hπ1]
      exact mem_image.mpr ⟨_, mem_image_of_mem _ hTfin, rfl⟩
    have h2 : ∑ u ∈ σ p, ((cls p).filter (·.1 = u)).card ≤ ∑ _u ∈ σ p, 7 :=
      sum_le_sum fun u _ => card_slopeFibre_le hpc (cls p) hclsg u
    rw [sum_const, smul_eq_mul] at h2
    have := (card_le_card hsub).trans (card_biUnion_le.trans h2)
    linarith
  -- groups behind each rescaled tube
  have hpack0 : ∀ p ∈ Pc, ∀ T ∈ Tfin p, (Tf p).filter (fun T' => π T' = π T) ⊆
      (Tfin p).filter (fun T' => T'.1 / 2 ^ m = T.1 / 2 ^ m) := by
    intro p hp T hT T' hT'
    obtain ⟨hT'f, hT'π⟩ := mem_filter.mp hT'
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hT'f, ?_⟩, ?_⟩
    · rw [hT'π]; exact (mem_filter.mp hT).2
    · rw [← hπ1, ← hπ1, hT'π]
  have hpacksize : ∀ p ∈ Pc, ∀ T ∈ Tfin p, 2 ^ jp p ≤ ((Tf p).filter (fun T' => π T' = π T)).card :=
    fun p hp T hT => (hclsfib p (π T) (mem_filter.mp hT).2).1
  -- Step 4: nonconcentration of the rescaled families ((5.18)).
  have hnc : ∀ p ∈ Pc, IsDyadicNonconcentrated (n - m) s (4704 * c₀ * L * C₁) (TQq p) := by
    intro p hp
    have hne : (TQq p).Nonempty := by
      rw [← card_pos]
      have := hclspos p hp; have := hclsσ p hp; have := hσTQ p; omega
    have hpack : ∀ U ∈ TQq p, 2 ^ jp p ≤ ((Tfin p).filter fun T => T.1 / 2 ^ m = U.1).card := by
      intro U hU
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hU
      exact (hpacksize p hp T hT).trans (card_le_card (hpack0 p hp T hT))
    have hMc : ((Sp p).card : ℝ) ≤ 14 * c₀ * L * 2 ^ jp p * (TQq p).card := by
      rw [(hP p hp).2.2.2.2.1]
      have h1 := hkey p hp
      have h2 : ((cls p).card : ℝ) ≤ 7 * (TQq p).card := by
        have := (hclsσ p hp).trans (Nat.mul_le_mul_left 7 (hσTQ p)); exact_mod_cast this
      have hc : (0 : ℝ) ≤ 2 * c₀ * L * 2 ^ jp p := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2 hc]
    have := os_resc_nonconc hmn hs1 hC₁ (hP p hp).1 (hq p hp) (hP p hp).2.2.2.1
      (hP p hp).2.2.2.2.2.1 (fun T hT => hTfS p hp T (hfinsub p hT)) (hTQg p hp) hne hpack hMc
    convert this using 1; ring
  -- Step 5: the common size `M_Q` and trimming.
  set MQ := PQ.inf' hPQne (fun p => (TQq p).card) with hMQ
  have hMQle : ∀ p ∈ PQ, MQ ≤ (TQq p).card := fun p hp => inf'_le _ hp
  obtain ⟨pmin, hpmin, hpmineq⟩ := exists_mem_eq_inf' hPQne (fun p => (TQq p).card)
  have hiMQ : 2 ^ i ≤ 7 * MQ := by
    rw [hMQ, hpmineq]
    have := (hPQsize pmin hpmin).1.trans ((hclsσ pmin (hPQPc hpmin)).trans
      (Nat.mul_le_mul_left 7 (hσTQ pmin)))
    exact this
  have hMQpos : 0 < MQ := by
    have := Nat.one_le_two_pow (n := i); omega
  have hTQup : ∀ p ∈ PQ, (TQq p).card ≤ 98 * MQ := by
    intro p hp
    have h1 := (hTQσ p (hPQPc hp)).trans (Nat.mul_le_mul_left 7 (hσcls p))
    have h2 := (hPQsize p hp).2
    omega
  have hE : ∀ p ∈ PQ, ∃ F ⊆ TQq p, F.card = MQ ∧
      IsDyadicNonconcentrated (n - m) s (98 * (4704 * c₀ * L * C₁)) F := by
    intro p hp
    exact exists_trim (hnc p (hPQPc hp)) hMQpos (hMQle p hp)
      (by exact_mod_cast hTQup p hp)
  choose! TQt hTQtsub hTQtcard hTQtnc using hE
  set TQ := PQ.biUnion TQt with hTQdef
  set TQall := PQ.biUnion Tfin with hTQall
  refine ⟨PQ, hPQPc, Tfin, TQ, MQ, hi, hMQpos, fun p hp => ⟨hfinsub p, ?_⟩, ?_, ?_, ?_⟩
  · rw [← hLK]; exact hfinlow p (hPQPc hp)
  · -- the nice configuration
    intro q hq'
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq'
    refine ⟨TQt p, subset_biUnion_of_mem TQt hp, ?_, hTQtcard p hp, fun U hU =>
      hTQg p (hPQPc hp) U (hTQtsub p hp hU)⟩
    rw [← hLK]; exact hTQtnc p hp
  · -- (5.12)
    set near : ℤ × ℤ → ℤ × ℤ → Prop := fun Ts U => Ts.1 / 2 ^ m = U.1 ∧
      osRescInt m n Q Ts - 5 ≤ U.2 ∧ U.2 ≤ osRescInt m n Q Ts + 7 with hnear
    have ha : ∀ U ∈ TQ, (M : ℝ) ≤ 28 * c₀ * L * MQ * (TQall.filter fun Ts => near Ts U).card := by
      intro U hU
      obtain ⟨p, hp, hUp⟩ := mem_biUnion.mp hU
      have hpPc := hPQPc hp
      obtain ⟨T, hT, rfl⟩ := mem_image.mp (hTQtsub p hp hUp)
      have hTS := hTfS p hpPc T (hfinsub p hT)
      have hsub : (Tf p).filter (fun T' => π T' = π T) ⊆ TQall.filter fun Ts => near Ts
          (T.1 / 2 ^ m, R p T) := by
        intro T' hT'
        have hT'fin := (mem_filter.mp (hpack0 p hpPc T hT hT')).1
        have hsl := (mem_filter.mp (hpack0 p hpPc T hT hT')).2
        have hT'S := hTfS p hpPc T' (hfinsub p hT'fin)
        have hcl := osRescInt_close hmn (hP p hpPc).1 ((hP p hpPc).2.2.2.2.2.1 T hTS).1
          ((hP p hpPc).2.2.2.2.2.1 T hTS).2
          ((hP p hpPc).2.2.2.2.2.1 T' hT'S).2 (hP p hpPc).2.1 hsl.symm
        rw [abs_le] at hcl
        have r1 := hR1 p hpPc T hTS
        have r2 := hR2 p hpPc T hTS
        refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨p, hp, hT'fin⟩, hsl, ?_, ?_⟩ <;>
          simp only <;> omega
      have hsize : (2 : ℝ) ^ jp p ≤ (TQall.filter fun Ts => near Ts (T.1 / 2 ^ m, R p T)).card := by
        have := (hpacksize p hpPc T hT).trans (card_le_card hsub); exact_mod_cast this
      have h1 := hkey p hpPc
      have h2 : ((cls p).card : ℝ) ≤ 2 * 2 ^ i := by exact_mod_cast (hPQsize p hp).2.le
      have h3 : (2 : ℝ) ^ i ≤ 7 * MQ := by exact_mod_cast hiMQ
      have hc : (0 : ℝ) ≤ 2 * c₀ * L * 2 ^ jp p := by positivity
      have h4 : (M : ℝ) ≤ 28 * c₀ * L * MQ * 2 ^ jp p := by
        nlinarith [mul_le_mul_of_nonneg_left h2 hc]
      have hc2 : (0 : ℝ) ≤ 28 * c₀ * L * MQ := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsize hc2]
    -- each `T*` is near at most `13` rescaled tubes
    have hb : ∀ Ts ∈ TQall, (TQ.filter fun U => near Ts U).card ≤ 13 := by
      intro Ts _
      have hsub : TQ.filter (fun U => near Ts U) ⊆ ({Ts.1 / 2 ^ m} : Finset ℤ) ×ˢ
          Icc (osRescInt m n Q Ts - 5) (osRescInt m n Q Ts + 7) := by
        intro U hU
        obtain ⟨-, h1, h2, h3⟩ := mem_filter.mp hU
        rw [mem_product, mem_singleton, mem_Icc]
        exact ⟨h1.symm, h2, h3⟩
      refine (card_le_card hsub).trans ?_
      simp only [card_product, card_singleton, Int.card_Icc, one_mul]; omega
    have hdc : ∑ U ∈ TQ, (TQall.filter fun Ts => near Ts U).card =
        ∑ Ts ∈ TQall, (TQ.filter fun U => near Ts U).card := by
      simp only [card_filter]; exact sum_comm
    have hsum : ∑ U ∈ TQ, (TQall.filter fun Ts => near Ts U).card ≤ 13 * TQall.card := by
      rw [hdc]
      calc ∑ Ts ∈ TQall, (TQ.filter fun U => near Ts U).card ≤ ∑ _Ts ∈ TQall, 13 :=
            sum_le_sum hb
        _ = 13 * TQall.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hsum' : (∑ U ∈ TQ, ((TQall.filter fun Ts => near Ts U).card : ℝ)) ≤ 13 * TQall.card := by
      exact_mod_cast hsum
    have hc2 : (0 : ℝ) ≤ 28 * c₀ * L * MQ := by positivity
    calc (TQ.card : ℝ) * M = ∑ _U ∈ TQ, (M : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ U ∈ TQ, 28 * c₀ * L * MQ * ((TQall.filter fun Ts => near Ts U).card : ℝ) :=
          sum_le_sum ha
      _ = 28 * c₀ * L * MQ * ∑ U ∈ TQ, ((TQall.filter fun Ts => near Ts U).card : ℝ) := by
          rw [mul_sum]
      _ ≤ 28 * c₀ * L * MQ * (13 * TQall.card) := mul_le_mul_of_nonneg_left hsum' hc2
      _ = 364 * c₀ * (K + 1) * MQ * TQall.card := by rw [hLK]; ring
  · -- the per-square families and their slopes ((5.11) of 2301.10199)
    intro p hp
    have hσeq : (Tfin p).image (fun T => T.1 / 2 ^ m) = σ p := by
      rw [hσ, hTQq]; simp only [image_image, Function.comp_def]
    refine ⟨TQt p, subset_biUnion_of_mem TQt hp, hTQtcard p hp, ?_, fun U hU => ?_, ?_⟩
    · rw [← hLK]; exact hTQtnc p hp
    · obtain ⟨g1, g2⟩ := hTQg p (hPQPc hp) U (hTQtsub p hp hU)
      refine ⟨g1, g2, ?_⟩
      obtain ⟨T, hT, rfl⟩ := mem_image.mp (hTQtsub p hp hU)
      exact mem_image_of_mem _ hT
    · rw [hσeq]; exact (hσTQ p).trans (hTQup p hp)

/-- **Orponen–Shmerkin, Proposition 5.2, fine part (§5.1).** -/
theorem os_induction_fine {m n K : ℕ} (hmn : m ≤ n) {s C₁ c₀ : ℝ} (hs1 : s ≤ 1) (hC₁ : 1 ≤ C₁)
    (hc₀ : 0 < c₀) {M : ℕ} (hM : 0 < M) (hMK : M ≤ 2 ^ K)
    (Q : ℤ × ℤ) (Pc : Finset (ℤ × ℤ)) (hPc : Pc.Nonempty)
    (Sp Tf : ℤ × ℤ → Finset (ℤ × ℤ))
    (hP : ∀ p ∈ Pc, OSUnitCell n p ∧ osAnc m n p = Q ∧ Tf p ⊆ Sp p ∧
      IsDyadicNonconcentrated n s C₁ (Sp p) ∧ (Sp p).card = M ∧
      (∀ T ∈ Sp p, OSSlopeOK n T ∧ osMeets n p T) ∧ (M : ℝ) ≤ c₀ * (Tf p).card) :
    ∃ PQ ⊆ Pc, ∃ Tfin : ℤ × ℤ → Finset (ℤ × ℤ), ∃ TQ : Finset (ℤ × ℤ), ∃ MQ : ℕ,
      Pc.card ≤ (K + 1) * PQ.card ∧ 0 < MQ ∧
      (∀ p ∈ PQ, Tfin p ⊆ Tf p ∧ (M : ℝ) ≤ c₀ * (K + 1) * (Tfin p).card) ∧
      OSNice (n - m) s (98 * (4704 * c₀ * (K + 1) * C₁)) MQ (PQ.image (osResc m n Q)) TQ ∧
      (TQ.card : ℝ) * M ≤ 364 * c₀ * (K + 1) * MQ * (PQ.biUnion Tfin).card := by
  obtain ⟨PQ, h1, Tfin, TQ, MQ, h2, h3, h4, h5, h6, -⟩ :=
    os_induction_fine_slopes (K := K) hmn hs1 hC₁ hc₀ hM hMK Q Pc hPc Sp Tf hP
  exact ⟨PQ, h1, Tfin, TQ, MQ, h2, h3, h4, h5, h6⟩

end

end Kolmogorov.PointToSet
