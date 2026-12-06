/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSThickTubes

/-!
# Orponen–Shmerkin, Proposition 4.1: covering thin tubes by thick tubes without losing separation

Source: T. Orponen, P. Shmerkin, arXiv:2106.03338v3, §4, Proposition 4.1 and its proof (text l. 905–1030).
In the dyadic encoding of `OSDualTubes`, a δ-tube is a level-`n` cell, a Δ-tube is a level-`m` cell
(`m ≤ n`), and the Δ-tube containing `T` is its ancestor `osAnc m n T`.

The paper's losses `⪅_Δ` are replaced by explicit factors `K + 1`, where every `|T(p)|` and `|P|` is at
most `2^K`; this is the `≈_δ` form used in the paper's applications (Proposition 5.2).

* `exists_large_weighted_class`: the weighted pigeonhole over the dyadic classes `0, …, K`.
* `osFib m n S U`: the number of tubes of `S` inside the Δ-tube `U`.
* `sum_osFib_le_desc`: thick tubes below a common ancestor carry at most the descendants of that
  ancestor.
* `os_thick_cover`: Proposition 4.1. There are `P' ⊆ P` with `|P| ≤ (K+1)|P'|`, a family `TΔ` of
  Δ-tubes that is `(Δ, s, 4(K+1)² C₁)`-nonconcentrated, and `H > 0` with
  `H |TΔ| ≤ M |P'| ≤ 8 (K+1)² H |TΔ|`, such that every `U ∈ TΔ` contains at least `H` incidences
  `(p, T)` with `p ∈ P'`, `T ∈ T(p)`, `T ⊂ U`.

The paper restricts the second pigeonhole to `2^j ≥ c|P|Δ²` (printed as `c|P|Δ` in (4.5)); here every dyadic class `0, …, K` is kept, so the cutoff is not needed.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- `log₂ x ≤ K` when `x ≤ 2^K`. -/
theorem log_two_le_of_le_two_pow {x K : ℕ} (h : x ≤ 2 ^ K) : Nat.log 2 x ≤ K :=
  (Nat.log_mono_right h).trans (Nat.log_pow (by norm_num) K).le

/-- **Weighted pigeonhole.** If every weight class index lies in `0, …, K`, some class carries at
least a `1/(K+1)` fraction of the total mass. -/
theorem exists_large_weighted_class {β : Type*} (A : Finset β) (c w : β → ℕ) (K : ℕ)
    (hw : ∀ b ∈ A, w b ≤ K) :
    ∃ j ≤ K, ∑ b ∈ A, c b ≤ (K + 1) * ∑ b ∈ A.filter (fun b => w b = j), c b := by
  have hmaps : ∀ b ∈ A, w b ∈ range (K + 1) := fun b hb =>
    mem_range.mpr (Nat.lt_succ_of_le (hw b hb))
  have hsum : ∑ j ∈ range (K + 1), ∑ b ∈ A.filter (fun b => w b = j), c b = ∑ b ∈ A, c b :=
    sum_fiberwise_of_maps_to hmaps c
  by_contra hcon
  push Not at hcon
  have : ∑ j ∈ range (K + 1), (K + 1) * ∑ b ∈ A.filter (fun b => w b = j), c b <
      ∑ _j ∈ range (K + 1), ∑ b ∈ A, c b :=
    sum_lt_sum_of_nonempty (by simp) fun j hj => hcon j (Nat.lt_succ_iff.mp (mem_range.mp hj))
  rw [← mul_sum, hsum, sum_const, card_range, smul_eq_mul, mul_comm] at this
  exact lt_irrefl _ this

/-- Double counting of memberships. -/
theorem sum_card_filter_mem {ι β : Type*} [DecidableEq β] (D : Finset β) (P : Finset ι) (t : ι → Finset β) :
    ∑ U ∈ D, (P.filter fun p => U ∈ t p).card = ∑ p ∈ P, (D.filter fun U => U ∈ t p).card := by
  simp only [card_filter]
  exact sum_comm

/-- The number of level-`n` tubes of `S` inside the level-`m` tube `U`. -/
def osFib (m n : ℕ) (S : Finset (ℤ × ℤ)) (U : ℤ × ℤ) : ℕ :=
  (S.filter fun T => osAnc m n T = U).card

/-- Fibres over distinct thick tubes are disjoint, so their total is at most `|S|`. -/
theorem sum_osFib_le_card (m n : ℕ) (S D : Finset (ℤ × ℤ)) :
    ∑ U ∈ D, osFib m n S U ≤ S.card := by
  unfold osFib
  rw [← card_biUnion (fun U _ V _ hUV => disjoint_filter.mpr fun T _ h1 h2 => hUV (h1.symm.trans h2))]
  exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)

/-- Thick tubes below a common level-`l` ancestor `R` carry at most the level-`n` descendants of `R`. -/
theorem sum_osFib_le_desc {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) (S D : Finset (ℤ × ℤ))
    (R : ℤ × ℤ) (hD : ∀ U ∈ D, dyadicAncestor l m U = R) :
    ∑ U ∈ D, osFib m n S U ≤ (dyadicDescendants l n S R).card := by
  unfold osFib
  rw [← card_biUnion (fun U _ V _ hUV => disjoint_filter.mpr fun T _ h1 h2 => hUV (h1.symm.trans h2))]
  apply card_le_card
  intro T hT
  simp only [mem_biUnion, mem_filter] at hT
  obtain ⟨U, hU, hTS, hTU⟩ := hT
  simp only [dyadicDescendants, mem_filter]
  refine ⟨hTS, ?_⟩
  have := osAnc_comp hlm hmn T
  simp only [osAnc] at this hTU
  rw [← this, hTU, hD U hU]

/-- A thick tube that meets `S` has a nonempty fibre. -/
theorem osFib_ne_zero {m n : ℕ} {S : Finset (ℤ × ℤ)} {U : ℤ × ℤ} (hU : U ∈ S.image (osAnc m n)) :
    osFib m n S U ≠ 0 := by
  obtain ⟨T, hT, rfl⟩ := mem_image.mp hU
  exact (card_pos.mpr ⟨T, mem_filter.mpr (⟨hT, rfl⟩ : T ∈ S ∧ osAnc m n T = osAnc m n T)⟩).ne'

/-- **First pigeonhole (proof of Proposition 4.1, (4.1)).** Some dyadic class of fibre sizes carries a
`1/(K+1)` fraction of `S`. -/
theorem exists_thick_class (m n : ℕ) {K : ℕ} (S : Finset (ℤ × ℤ)) (hK : S.card ≤ 2 ^ K) :
    ∃ j ≤ K, S.card ≤ (K + 1) * ∑ U ∈ (S.image (osAnc m n)).filter
      (fun U => Nat.log 2 (osFib m n S U) = j), osFib m n S U := by
  have hw : ∀ U ∈ S.image (osAnc m n), Nat.log 2 (osFib m n S U) ≤ K := fun U _ =>
    log_two_le_of_le_two_pow (((sum_osFib_le_card m n S {U}).trans_eq' (by simp)).trans hK)
  obtain ⟨j, hjK, hj⟩ := exists_large_weighted_class (S.image (osAnc m n)) (osFib m n S)
    (fun U => Nat.log 2 (osFib m n S U)) K hw
  refine ⟨j, hjK, le_of_eq_of_le ?_ hj⟩
  exact card_eq_sum_card_image (osAnc m n) S

/-- **Orponen–Shmerkin, Proposition 4.1.** Let `T(p)`, `p ∈ P`, be `(δ, s, C₁)`-sets of δ-tubes
(level `n`) with `M/2 ≤ |T(p)| ≤ M`, and let `|P|, |T(p)| ≤ 2^K`. Then for `m ≤ n` there are `P' ⊆ P`
with `|P| ≤ (K+1)|P'|`, a `(Δ, s, 4(K+1)² C₁)`-set `TΔ` of Δ-tubes (level `m`), and `H > 0` with
`H |TΔ| ≤ M |P'| ≤ 8 (K+1)² H |TΔ|`, such that every `U ∈ TΔ` contains at least `H` pairs `(p, T)` with
`p ∈ P'`, `T ∈ T(p)`, `T ⊂ U`. -/
theorem os_thick_cover {ι : Type*} [DecidableEq ι] {m n K : ℕ} (hmn : m ≤ n) {s C₁ M : ℝ}
    (P : Finset ι) (hP : P.Nonempty) (Tf : ι → Finset (ℤ × ℤ))
    (hT : ∀ p ∈ P, IsDyadicNonconcentrated n s C₁ (Tf p))
    (hM1 : ∀ p ∈ P, M ≤ 2 * ((Tf p).card : ℝ)) (hM2 : ∀ p ∈ P, ((Tf p).card : ℝ) ≤ M)
    (hK : ∀ p ∈ P, (Tf p).card ≤ 2 ^ K) (hPK : P.card ≤ 2 ^ K) :
    ∃ P' ⊆ P, ∃ TΔ : Finset (ℤ × ℤ), ∃ H : ℕ,
      P.card ≤ (K + 1) * P'.card ∧
      IsDyadicNonconcentrated m s (4 * (K + 1) ^ 2 * C₁) TΔ ∧ 0 < H ∧
      M * P'.card ≤ 8 * (K + 1) ^ 2 * H * TΔ.card ∧
      (H : ℝ) * TΔ.card ≤ M * P'.card ∧
      (∀ U ∈ TΔ, H ≤ ∑ p ∈ P', osFib m n (Tf p) U) ∧
      ∀ U ∈ TΔ, ∃ p ∈ P', ∃ T ∈ Tf p, osAnc m n T = U := by
  classical
  -- First pigeonhole: the thick class `T_Δ(p)` of each `p`.
  have h1 : ∀ p ∈ P, ∃ j, j ≤ K ∧ (Tf p).card ≤ (K + 1) * ∑ U ∈ ((Tf p).image (osAnc m n)).filter
      (fun U => Nat.log 2 (osFib m n (Tf p) U) = j), osFib m n (Tf p) U :=
    fun p hp => exists_thick_class m n (Tf p) (hK p hp)
  choose! jf hjfK hjf using h1
  set thick : ι → Finset (ℤ × ℤ) := fun p => ((Tf p).image (osAnc m n)).filter
    (fun U => Nat.log 2 (osFib m n (Tf p) U) = jf p) with hthick
  -- Second pigeonhole: a common class `j` for `p ∈ P'`.
  obtain ⟨j, -, hj⟩ := exists_large_weighted_class P (fun _ => 1) jf K hjfK
  simp only [sum_const, smul_eq_mul, mul_one] at hj
  set P1 := P.filter (fun p => jf p = j) with hP1
  have hP1P : P1 ⊆ P := filter_subset _ _
  have hA1 : ∀ p ∈ P1, (Tf p).card ≤ (K + 1) * ∑ U ∈ thick p, osFib m n (Tf p) U :=
    fun p hp => hjf p (hP1P hp)
  have hfib : ∀ p ∈ P1, ∀ U ∈ thick p,
      2 ^ j ≤ osFib m n (Tf p) U ∧ osFib m n (Tf p) U < 2 ^ (j + 1) := by
    intro p hp U hU
    have hpj : jf p = j := (mem_filter.mp hp).2
    obtain ⟨hUi, hUl⟩ := mem_filter.mp hU
    rw [← hpj, ← hUl]
    exact ⟨Nat.pow_log_le_self 2 (osFib_ne_zero hUi), Nat.lt_pow_succ_log_self (by norm_num) _⟩
  have hthickA : ∀ p ∈ P1, ∀ U ∈ thick p, ∃ T ∈ Tf p, osAnc m n T = U := by
    intro p _ U hU
    exact mem_image.mp (mem_filter.mp hU).1
  clear_value thick
  -- Third pigeonhole: the multiplicity `cnt U = |{p ∈ P' : U ∈ T_Δ(p)}|`.
  set A := P1.biUnion thick with hA
  set cnt : ℤ × ℤ → ℕ := fun U => (P1.filter fun p => U ∈ thick p).card with hcnt
  have hcntP : ∀ U, cnt U ≤ P.card := fun U =>
    (card_le_card (filter_subset _ _)).trans (card_le_card hP1P)
  obtain ⟨j', -, hj'⟩ := exists_large_weighted_class A cnt (fun U => Nat.log 2 (cnt U)) K
    (fun U _ => log_two_le_of_le_two_pow ((hcntP U).trans hPK))
  set TΔ := A.filter (fun U => Nat.log 2 (cnt U) = j') with hTΔ
  have hdc : ∑ U ∈ A, cnt U = ∑ p ∈ P1, (thick p).card := by
    rw [sum_card_filter_mem]
    refine sum_congr rfl fun p hp => ?_
    congr 1
    ext U
    simp only [mem_filter, hA, mem_biUnion]
    exact ⟨fun h => h.2, fun h => ⟨⟨p, hp, h⟩, h⟩⟩
  have hcnt_lo : ∀ U ∈ TΔ, 2 ^ j' ≤ cnt U := by
    intro U hU
    obtain ⟨hUA, hUl⟩ := mem_filter.mp hU
    obtain ⟨p, hp, hUp⟩ := mem_biUnion.mp hUA
    have hne : cnt U ≠ 0 := (card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hUp⟩⟩).ne'
    rw [← hUl]; exact Nat.pow_log_le_self 2 hne
  have hcnt_hi : ∀ U ∈ TΔ, cnt U < 2 ^ (j' + 1) := by
    intro U hU
    rw [← (mem_filter.mp hU).2]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  -- The total mass `Σ_{p ∈ P'} |T(p)|` against `H |TΔ|`.
  have hsumT : ∑ p ∈ P1, (Tf p).card ≤ 4 * (K + 1) ^ 2 * (2 ^ j * 2 ^ j') * TΔ.card := by
    have hb : ∀ p ∈ P1, ∑ U ∈ thick p, osFib m n (Tf p) U ≤ (thick p).card * 2 ^ (j + 1) := by
      intro p hp
      calc ∑ U ∈ thick p, osFib m n (Tf p) U ≤ ∑ _U ∈ thick p, 2 ^ (j + 1) :=
            sum_le_sum fun U hU => (hfib p hp U hU).2.le
        _ = (thick p).card * 2 ^ (j + 1) := by rw [sum_const, smul_eq_mul]
    have hd : ∑ U ∈ TΔ, cnt U ≤ TΔ.card * 2 ^ (j' + 1) := by
      calc ∑ U ∈ TΔ, cnt U ≤ ∑ _U ∈ TΔ, 2 ^ (j' + 1) := sum_le_sum fun U hU => (hcnt_hi U hU).le
        _ = TΔ.card * 2 ^ (j' + 1) := by rw [sum_const, smul_eq_mul]
    calc ∑ p ∈ P1, (Tf p).card ≤ ∑ p ∈ P1, (K + 1) * ((thick p).card * 2 ^ (j + 1)) :=
          sum_le_sum fun p hp => (hA1 p hp).trans (Nat.mul_le_mul_left _ (hb p hp))
      _ = (K + 1) * 2 ^ (j + 1) * ∑ p ∈ P1, (thick p).card := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ (K + 1) * 2 ^ (j + 1) * ((K + 1) * ∑ U ∈ TΔ, cnt U) :=
          Nat.mul_le_mul_left _ (hdc ▸ hj')
      _ ≤ (K + 1) * 2 ^ (j + 1) * ((K + 1) * (TΔ.card * 2 ^ (j' + 1))) := by gcongr
      _ = 4 * (K + 1) ^ 2 * (2 ^ j * 2 ^ j') * TΔ.card := by ring
  -- Nonemptiness.
  have hP1card : P.card ≤ (K + 1) * P1.card := hj
  obtain ⟨p0, hp0⟩ : P1.Nonempty := by
    rw [← card_pos]
    have := hP.card_pos
    by_contra h0; push Not at h0
    rw [Nat.le_zero.mp h0, mul_zero] at hP1card; omega
  have hthick0 : (thick p0).Nonempty := by
    have h := hA1 p0 hp0
    have hTne := ((hT p0 (hP1P hp0)).1).card_pos
    rw [nonempty_iff_ne_empty]; rintro he
    rw [he, sum_empty, mul_zero] at h; omega
  have hTΔne : TΔ.Nonempty := by
    apply nonempty_of_sum_ne_zero (f := cnt)
    intro h0
    have h := hdc ▸ hj'
    rw [h0, mul_zero] at h
    have : (thick p0).card ≤ ∑ p ∈ P1, (thick p).card :=
      single_le_sum (f := fun p => (thick p).card) (fun _ _ => Nat.zero_le _) hp0
    have := hthick0.card_pos
    omega
  -- Property (2): every `U ∈ TΔ` carries `H` incidences.
  have hprop2 : ∀ U ∈ TΔ, 2 ^ j * 2 ^ j' ≤ ∑ p ∈ P1, osFib m n (Tf p) U := by
    intro U hU
    calc 2 ^ j * 2 ^ j' ≤ 2 ^ j * cnt U := Nat.mul_le_mul_left _ (hcnt_lo U hU)
      _ = ∑ _p ∈ P1.filter (fun p => U ∈ thick p), 2 ^ j := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ P1.filter (fun p => U ∈ thick p), osFib m n (Tf p) U :=
          sum_le_sum fun p hp => (hfib p (mem_filter.mp hp).1 U (mem_filter.mp hp).2).1
      _ ≤ ∑ p ∈ P1, osFib m n (Tf p) U := sum_le_sum_of_subset (filter_subset _ _)
  -- Real-valued bookkeeping.
  have hHpos : (0 : ℝ) < 2 ^ j * 2 ^ j' := by positivity
  have hsumT' : (∑ p ∈ P1, ((Tf p).card : ℝ)) ≤
      4 * (K + 1) ^ 2 * ((2 ^ j * 2 ^ j' : ℕ) : ℝ) * TΔ.card := by
    have := (Nat.cast_le (α := ℝ)).mpr hsumT
    push_cast at this ⊢; exact this
  have hsumM : (∑ p ∈ P1, ((Tf p).card : ℝ)) ≤ M * P1.card := by
    calc (∑ p ∈ P1, ((Tf p).card : ℝ)) ≤ ∑ _p ∈ P1, M := sum_le_sum fun p hp => hM2 p (hP1P hp)
      _ = M * P1.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
  obtain ⟨_, hs, hC₁, _⟩ := hT p0 (hP1P hp0)
  refine ⟨P1, hP1P, TΔ, 2 ^ j * 2 ^ j', hP1card, ⟨hTΔne, hs, by positivity, ?_⟩, by positivity,
    ?_, ?_, hprop2, ?_⟩
  · -- Property (1): nonconcentration of `TΔ`.
    intro l hl R
    set D := dyadicDescendants l m TΔ R with hD
    have hDT : ∀ U ∈ D, U ∈ TΔ := fun U hU => (mem_filter.mp hU).1
    have key : 2 ^ j * 2 ^ j' * D.card ≤ ∑ p ∈ P1, (dyadicDescendants l n (Tf p) R).card := by
      calc 2 ^ j * 2 ^ j' * D.card = 2 ^ j * ∑ _U ∈ D, 2 ^ j' := by
            rw [sum_const, smul_eq_mul]; ring
        _ ≤ 2 ^ j * ∑ U ∈ D, cnt U :=
            Nat.mul_le_mul_left _ (sum_le_sum fun U hU => hcnt_lo U (hDT U hU))
        _ = ∑ p ∈ P1, ∑ _U ∈ D.filter (fun U => U ∈ thick p), 2 ^ j := by
            rw [sum_card_filter_mem, mul_sum]
            exact sum_congr rfl fun _ _ => by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ p ∈ P1, ∑ U ∈ D.filter (fun U => U ∈ thick p), osFib m n (Tf p) U :=
            sum_le_sum fun p hp => sum_le_sum fun U hU => (hfib p hp U (mem_filter.mp hU).2).1
        _ ≤ ∑ p ∈ P1, (dyadicDescendants l n (Tf p) R).card :=
            sum_le_sum fun p _ => sum_osFib_le_desc hl hmn (Tf p) _ R fun U hU =>
              (mem_filter.mp (mem_filter.mp hU).1).2
    have key' : ((2 ^ j * 2 ^ j' : ℕ) : ℝ) * D.card ≤
        ∑ p ∈ P1, ((dyadicDescendants l n (Tf p) R).card : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr key
      push_cast at this ⊢; exact this
    have hsp : 0 ≤ (FrostmanDyadic.side l) ^ s := Real.rpow_nonneg (FrostmanDyadic.side_pos l).le _
    have hdesc : ∑ p ∈ P1, ((dyadicDescendants l n (Tf p) R).card : ℝ) ≤
        C₁ * (FrostmanDyadic.side l) ^ s * ∑ p ∈ P1, ((Tf p).card : ℝ) := by
      rw [mul_sum]
      exact sum_le_sum fun p hp => (hT p (hP1P hp)).2.2.2 l (hl.trans hmn) R
    have hH : (0 : ℝ) < ((2 ^ j * 2 ^ j' : ℕ) : ℝ) := by exact_mod_cast hHpos
    have h3 := mul_le_mul_of_nonneg_left hsumT' (mul_nonneg hC₁ hsp)
    have : ((2 ^ j * 2 ^ j' : ℕ) : ℝ) * D.card ≤ ((2 ^ j * 2 ^ j' : ℕ) : ℝ) *
        (4 * (K + 1) ^ 2 * C₁ * (FrostmanDyadic.side l) ^ s * TΔ.card) := by
      nlinarith
    exact le_of_mul_le_mul_left this hH
  · -- `M |P'| ≤ 8 (K+1)² H |TΔ|`.
    have : M * P1.card ≤ 2 * ∑ p ∈ P1, ((Tf p).card : ℝ) := by
      calc M * P1.card = ∑ _p ∈ P1, M := by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ p ∈ P1, 2 * ((Tf p).card : ℝ) := sum_le_sum fun p hp => hM1 p (hP1P hp)
        _ = 2 * ∑ p ∈ P1, ((Tf p).card : ℝ) := by rw [mul_sum]
    linarith
  · -- `H |TΔ| ≤ M |P'|`.
    have h2 : (2 ^ j * 2 ^ j') * TΔ.card ≤ ∑ p ∈ P1, (Tf p).card := by
      calc (2 ^ j * 2 ^ j') * TΔ.card = ∑ _U ∈ TΔ, 2 ^ j * 2 ^ j' := by
            rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ U ∈ TΔ, ∑ p ∈ P1, osFib m n (Tf p) U := sum_le_sum hprop2
        _ = ∑ p ∈ P1, ∑ U ∈ TΔ, osFib m n (Tf p) U := sum_comm
        _ ≤ ∑ p ∈ P1, (Tf p).card := sum_le_sum fun p _ => sum_osFib_le_card m n (Tf p) TΔ
    have := (Nat.cast_le (α := ℝ)).mpr h2
    push_cast at this ⊢
    linarith
  · -- Every `U ∈ TΔ` is the Δ-tube of some `T ∈ T(p)`, `p ∈ P'`.
    intro U hU
    obtain ⟨p, hp, hUp⟩ := mem_biUnion.mp (mem_filter.mp hU).1
    exact ⟨p, hp, hthickA p hp U hUp⟩

end

end Kolmogorov.PointToSet
