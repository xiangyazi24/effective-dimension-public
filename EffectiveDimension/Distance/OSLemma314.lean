/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSProp37
import EffectiveDimension.Geometry.DeltaPluennecke

/-!
# Orponen–Shmerkin, Lemma 3.14

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, Lemma 3.14 and its proof (text l. 935–966).

`os_lemma_314`: let `0 < β ≤ α < 1` and `γ ∈ (α − β, 1]`. There are `χ > 0` and `δ₀ > 0` such that for
`δ ∈ (0, δ₀]`, finite `A ⊆ δℤ` with `|A| ≤ δ^{-α}`, a `(δ, β, δ^{-χ})`-set `B` and a `(δ, γ, δ^{-χ})`-set `C`
in `δℤ ∩ [−2, 2]` with `|A + cB|_δ ≤ δ^{-χ}|A|` for every `c ∈ C`, there is `E ⊆ B × B` with
`|E| ≤ δ^χ |B|²` such that

  `|A' + (b₁ − b₂)C'|_δ ≥ δ^{-χ} |A|`   for `(b₁, b₂) ∉ E` and `A' ⊆ A`, `C' ⊆ C` with `|A'||C'| ≥ δ^χ |A||C|`.

## Relation to the printed statement and counting conventions

The printed Lemma 3.14 inherits the setting of Theorem 3.1: a dyadic mesh
`δ`, `A, B ⊆ [0, 1]`, `C ⊆ [1, 2]`, and, in particular, the unnormalized
target counting inequality `|C ∩ ball(x,r)| ≤ δ^{-χ} r^γ`. The formal theorem
here is an adaptation, not a literal transcription. The mesh is any positive
real `δ ≤ δ₀` (not necessarily dyadic); `A` is an arbitrary finite scaled
lattice set with the stated cardinality bound and no fixed spatial interval;
`B` and `C` are supported in `δℤ ∩ [-2, 2]`. Both coefficient sets must be
nonempty, and `IsDeltaSetZ δ s K D` uses the normalized nonconcentration
inequality `|D ∩ ball(x,r)| ≤ K r^s |D|` for the scaled set `D`, every real
center `x`, and `δ ≤ r ≤ 1`. In particular, for `C` the right-hand side
contains the additional factor `|C|`; the printed unnormalized hypothesis
is not being identified with this normalized one.

In the formal statement and the display above, `|S|_δ` means `deltaCount δ S`,
the cardinality of `deltaCells δ S = {⌊x/δ⌋ : x ∈ S}`. For positive `δ` this
counts the occupied half-open grid intervals `[kδ, (k+1)δ)`, `k ∈ ℤ`.
It is exactly ordinary cardinality on a finite subset of `δℤ` and is
comparable to the scale-`δ` covering number on bounded sets, rather than
being defined as a minimum over arbitrary covers. This specifies the formal
count independently of the paper's discretized covering-number notation.

These extensions and changes of convention are justified directly by the
imported `os_prop_37` interface: it allows positive real meshes, uses
normalized one- and two-dimensional nonconcentration, bounds the scaled
coefficient sets in `[-2, 2]`, and gives its conclusion in `deltaCount`.
The proof applies it to the four coefficient sets `B, B, C, -C` and the
planar set `C × B`, absorbing the product of the nonconcentration constants
by choosing `2χ ≤ ε`, where `ε` is supplied by Proposition 3.7. The set `A`
enters only through its cardinality, the small-sum hypothesis and the
bounded-set Plünnecke estimate `deltaCount_sum_le`; no fixed spatial
restriction on `A` is needed. The conclusion and small-sum assumptions
are expressed directly in the grid-count convention, not by an assertion
of exact equivalence to the printed covering-number inequalities.

## Expansion exponent

The paper states the lower bound `δ^{-(β+γ−α)/4}|A|`; its proof gives `δ^{-(σ−α)/2}|A|` with
`σ = min{(α+β+γ)/2, (1+α)/2}`, which is smaller when `β + γ > 1`. Theorem 3.1 only uses the bound `δ^{-χ}|A|`
with the same `χ` as in the hypotheses, which is the form here. The proof is the paper's, with the
uniform Plünnecke inequality `deltaCount_sum_le` (O'Regan–Shmerkin–Wang, Proposition 2.2) for three summands in
place of Ruzsa's form: the cubic loss only costs a smaller `χ`.
-/

namespace Kolmogorov.PointToSet

open MeasureTheory Metric Set
open scoped Pointwise

variable {δ : ℝ}

/-! ### Sets of multiples of `δ` -/

/-- The scaled lattice set `δA ⊆ ℝ` for finite `A ⊆ ℤ` (Orponen–Shmerkin, Lemma 3.14). -/
def scZ (δ : ℝ) (A : Finset ℤ) : Set ℝ := (fun k : ℤ => (k : ℝ) * δ) '' ↑A

/-- The scaled finite lattice set is bounded (Orponen–Shmerkin, Lemma 3.14). -/
theorem isBounded_scZ (δ : ℝ) (A : Finset ℤ) : Bornology.IsBounded (scZ δ A) :=
  (A.finite_toSet.image _).isBounded

/-- Scaling preserves inclusion of the finite lattice sets in Lemma 3.14. -/
theorem scZ_mono {A A' : Finset ℤ} (h : A' ⊆ A) : scZ δ A' ⊆ scZ δ A :=
  image_mono (Finset.coe_subset.2 h)

/-- At positive mesh size, the number of occupied mesh cells of a scaled lattice set is its cardinality (Lemma 3.14). -/
theorem deltaCount_scZ (hδ : 0 < δ) (A : Finset ℤ) : deltaCount δ (scZ δ A) = A.card := by
  have : deltaCells δ (scZ δ A) = ↑A := by
    ext k
    simp only [deltaCells, scZ, mem_image, Finset.mem_coe, exists_exists_and_eq_and,
      mul_div_cancel_right₀ _ hδ.ne', Int.floor_intCast, exists_eq_right]
  rw [deltaCount, this, Set.ncard_coe_finset]

/-- The occupied-cell count is monotone under inclusion in a bounded set (Lemma 3.14). -/
theorem deltaCount_mono (hδ : 0 < δ) {Y Y' : Set ℝ} (h : Y ⊆ Y') (hY' : Bornology.IsBounded Y') :
    deltaCount δ Y ≤ deltaCount δ Y' :=
  Set.ncard_le_ncard (image_mono h) (deltaCells_finite_of_bounded hδ hY')

/-- Increasing the nonconcentration constant preserves the one-dimensional delta-set property (Lemma 3.14). -/
theorem IsDeltaSetZ.mono_const (hδ : 0 < δ) {s C C' : ℝ} {A : Finset ℤ} (h : IsDeltaSetZ δ s C A)
    (hC : C ≤ C') : IsDeltaSetZ δ s C' A := by
  refine ⟨h.1, fun x r hr hr1 => (h.2 x r hr hr1).trans ?_⟩
  have : 0 ≤ r ^ s := Real.rpow_nonneg (hδ.le.trans hr) _
  gcongr

/-- Reflection preserves the delta-set nonconcentration bound (Lemma 3.14). -/
theorem IsDeltaSetZ.neg {s C : ℝ} {A : Finset ℤ} (h : IsDeltaSetZ δ s C A) :
    IsDeltaSetZ δ s C (A.image Neg.neg) := by
  classical
  refine ⟨h.1.image _, fun x r hr hr1 => ?_⟩
  rw [Finset.filter_image, Finset.card_image_of_injective _ neg_injective,
    Finset.card_image_of_injective _ neg_injective]
  have e : (A.filter fun k : ℤ => |((-k : ℤ) : ℝ) * δ - x| < r) = A.filter fun k : ℤ => |(k : ℝ) * δ - -x| < r := by
    refine Finset.filter_congr fun k _ => ?_
    rw [show ((-k : ℤ) : ℝ) * δ - x = -((k : ℝ) * δ - -x) by push_cast; ring, abs_neg]
  rw [e]
  exact h.2 (-x) r hr hr1

/-- Products of δ-sets add the nonconcentration exponents and multiply the constants (Proposition 3.7, Lemma 3.14). -/
theorem IsDeltaSetZ.prod (hδ : 0 < δ) {a b K₁ K₂ : ℝ} {U V : Finset ℤ} (hU : IsDeltaSetZ δ a K₁ U)
    (hV : IsDeltaSetZ δ b K₂ V) (hK₁ : 0 ≤ K₁) : IsDeltaSetZ2 δ (a + b) (K₁ * K₂) (U ×ˢ V) := by
  classical
  refine ⟨hU.1.product hV.1, fun x r hr hr1 => ?_⟩
  have hr0 : 0 < r := hδ.trans_le hr
  have e : ((U ×ˢ V).filter fun p => dist (corner2 δ p) x < r) =
      (U.filter fun k : ℤ => |(k : ℝ) * δ - x.1| < r) ×ˢ (V.filter fun k : ℤ => |(k : ℝ) * δ - x.2| < r) := by
    rw [← Finset.filter_product]
    refine Finset.filter_congr fun p _ => ?_
    simp only [corner2, Prod.dist_eq, Real.dist_eq, max_lt_iff]
  rw [e, Finset.card_product, Finset.card_product]
  push_cast
  have h1 := hU.2 x.1 r hr hr1
  have h2 := hV.2 x.2 r hr hr1
  have h0 : (0 : ℝ) ≤ (U.filter fun k : ℤ => |(k : ℝ) * δ - x.1| < r).card := Nat.cast_nonneg _
  calc ((U.filter fun k : ℤ => |(k : ℝ) * δ - x.1| < r).card : ℝ) *
        (V.filter fun k : ℤ => |(k : ℝ) * δ - x.2| < r).card
      ≤ (K₁ * r ^ a * U.card) * (K₂ * r ^ b * V.card) :=
        mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
    _ = K₁ * K₂ * r ^ (a + b) * (U.card * V.card) := by rw [Real.rpow_add hr0]; ring

/-- Increasing the nonconcentration constant preserves the planar delta-set property (Proposition 3.7 and Lemma 3.14). -/
theorem IsDeltaSetZ2.mono_const (hδ : 0 < δ) {β C C' : ℝ} {P : Finset (ℤ × ℤ)} (h : IsDeltaSetZ2 δ β C P)
    (hC : C ≤ C') : IsDeltaSetZ2 δ β C' P := by
  refine ⟨h.1, fun x r hr hr1 => (h.2 x r hr hr1).trans ?_⟩
  have : 0 ≤ r ^ β := Real.rpow_nonneg (hδ.le.trans hr) _
  gcongr

/-! ### Lemma 3.14 -/

/-- The projection in Proposition 3.7 lies in the three-summand set used in the proof of Lemma 3.14. -/
theorem os314_mem_sum {δ : ℝ} {B C' : Finset ℤ} {q : ℤ × ℤ × ℤ × ℤ} {w : ℤ × ℤ} (hw : w ∈ C' ×ˢ B) :
    os37Form δ q w ∈ ((q.1 : ℝ) * δ - q.2.1 * δ) • scZ δ C' + ((q.2.2.1 : ℝ) * δ) • scZ δ B +
      (((-q.2.2.2 : ℤ) : ℝ) * δ) • scZ δ B := by
  obtain ⟨hw1, hw2⟩ := Finset.mem_product.1 hw
  have m1 : ((q.1 : ℝ) * δ - q.2.1 * δ) * (w.1 * δ) ∈ ((q.1 : ℝ) * δ - q.2.1 * δ) • scZ δ C' :=
    Set.smul_mem_smul_set ⟨w.1, hw1, rfl⟩
  have m2 : ((q.2.2.1 : ℝ) * δ) * (w.2 * δ) ∈ ((q.2.2.1 : ℝ) * δ) • scZ δ B :=
    Set.smul_mem_smul_set ⟨w.2, hw2, rfl⟩
  have m3 : (((-q.2.2.2 : ℤ) : ℝ) * δ) * (w.2 * δ) ∈ (((-q.2.2.2 : ℤ) : ℝ) * δ) • scZ δ B :=
    Set.smul_mem_smul_set ⟨w.2, hw2, rfl⟩
  have := Set.add_mem_add (Set.add_mem_add m1 m2) m3
  convert this using 1
  simp only [os37Form]; push_cast; ring

/-- Averaging exceptional quadruples selects a coefficient pair whose exceptional
pin-pair fibre has size at most p times the number of pin pairs. -/
private theorem os314_exceptional_fibre {B C Cn : Finset ℤ}
    (hCne : (C ×ˢ Cn).Nonempty) (hCncard : Cn.card = C.card)
    (G : Finset (ℤ × ℤ × ℤ × ℤ)) (p : ℝ)
    (hGcard : ((((B ×ˢ B ×ˢ C ×ˢ Cn) \ G).card : ℝ) ≤
      p * (B.card * B.card * C.card * Cn.card))) :
    ∃ c ∈ C ×ˢ Cn,
      (((B ×ˢ B).filter fun b => (b.1, b.2, c.1, c.2) ∉ G).card : ℝ) ≤
        p * B.card ^ 2 := by
  classical
  set F : ℤ × ℤ → Finset (ℤ × ℤ) := fun c => (B ×ˢ B).filter fun b => (b.1, b.2, c.1, c.2) ∉ G with hF
  have hsum : ∑ c ∈ C ×ˢ Cn, ((F c).card : ℝ) ≤ p * (B.card * B.card * C.card * Cn.card) := by
    refine le_trans ?_ hGcard
    have : ∑ c ∈ C ×ˢ Cn, (F c).card ≤ ((B ×ˢ B ×ˢ C ×ˢ Cn) \ G).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_le_card_of_injOn (fun x => (x.2.1, x.2.2, x.1.1, x.1.2)) ?_ ?_
      · intro x hx
        simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, hF, Finset.mem_filter,
          Finset.mem_product] at hx
        simp only [Finset.coe_sdiff, Finset.mem_coe, Set.mem_sdiff, Finset.mem_product]
        exact ⟨⟨hx.2.1.1, hx.2.1.2, hx.1.1, hx.1.2⟩, hx.2.2⟩
      · rintro ⟨⟨c₁, c₂⟩, ⟨b₁, b₂⟩⟩ _ ⟨⟨c₁', c₂'⟩, ⟨b₁', b₂'⟩⟩ _ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        rfl
    exact_mod_cast this
  obtain ⟨c, hcmem, hcF⟩ : ∃ c ∈ C ×ˢ Cn, ((F c).card : ℝ) ≤ p * B.card ^ 2 := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_lt_sum_of_nonempty hCne hcon
    rw [Finset.sum_const, Finset.card_product, hCncard, nsmul_eq_mul] at this
    push_cast at this
    have : p * (B.card * B.card * C.card * C.card : ℝ) < p * (B.card * B.card * C.card * C.card) := by
      calc _ = (C.card * C.card : ℝ) * (p * B.card ^ 2) := by ring
        _ < _ := this
        _ ≤ _ := by rw [hCncard] at hsum; exact hsum
    exact lt_irrefl _ this
  exact ⟨c, hcmem, hcF⟩

/-- A product-density lower bound gives both marginal density bounds. -/
private theorem os314_marginal_density {A A' C C' : Finset ℤ} {p : ℝ}
    (hA0 : (0 : ℝ) < A.card) (hCpos : (0 : ℝ) < C.card)
    (hA' : A' ⊆ A) (hC' : C' ⊆ C)
    (hcard : p * (A.card * C.card : ℝ) ≤ A'.card * C'.card) :
    p * A.card ≤ (A'.card : ℝ) ∧ p * C.card ≤ (C'.card : ℝ) := by
  have hA'C : (A'.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card hA'
  have hC'C : (C'.card : ℝ) ≤ C.card := by exact_mod_cast Finset.card_le_card hC'
  have hA'big : p * A.card ≤ A'.card := by
    have : p * A.card * C.card ≤ A'.card * C.card := by
      calc _ = p * (A.card * C.card) := by ring
        _ ≤ A'.card * C'.card := hcard
        _ ≤ A'.card * C.card := by gcongr
    exact le_of_mul_le_mul_right this hCpos
  have hC'big : p * C.card ≤ C'.card := by
    have : p * C.card * A.card ≤ C'.card * A.card := by
      calc _ = p * (A.card * C.card) := by ring
        _ ≤ A'.card * C'.card := hcard
        _ ≤ A.card * C'.card := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hA0
  exact ⟨hA'big, hC'big⟩

/-- The uniform Plünnecke bound for the three summands in Lemma 3.14. -/
private theorem os314_three_summand_bound {δ : ℝ} (hδ : 0 < δ)
    {A' B C' : Finset ℤ} (hA'ne : A'.Nonempty)
    (b c : ℤ × ℤ) {K : ℝ} (hK : 0 ≤ K)
    (h0 : (deltaCount δ (scZ δ A' + ((b.1 : ℝ) * δ - b.2 * δ) • scZ δ C') : ℝ) ≤ K * A'.card)
    (h1 : (deltaCount δ (scZ δ A' + ((c.1 : ℝ) * δ) • scZ δ B) : ℝ) ≤ K * A'.card)
    (h2 : (deltaCount δ (scZ δ A' + (((-c.2 : ℤ) : ℝ) * δ) • scZ δ B) : ℝ) ≤ K * A'.card) :
    (deltaCount δ (os37Form δ (b.1, b.2, c.1, c.2) '' ↑(C' ×ˢ B)) : ℝ) ≤
      (3 + 1) * (2 * 3 * K) ^ 3 * A'.card := by
  classical
  obtain ⟨X, hX⟩ : ∃ X, X = scZ δ A' := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Fin 3 → Set ℝ, Y = ![((b.1 : ℝ) * δ - b.2 * δ) • scZ δ C', ((c.1 : ℝ) * δ) • scZ δ B,
      (((-c.2 : ℤ) : ℝ) * δ) • scZ δ B] := ⟨_, rfl⟩
  have hY0 : Y 0 = ((b.1 : ℝ) * δ - b.2 * δ) • scZ δ C' := by rw [hY]; rfl
  have hY1 : Y 1 = ((c.1 : ℝ) * δ) • scZ δ B := by rw [hY]; rfl
  have hY2 : Y 2 = (((-c.2 : ℤ) : ℝ) * δ) • scZ δ B := by rw [hY]; rfl
  have hYb : ∀ i, Bornology.IsBounded (Y i) := by
    intro i; fin_cases i
    · show Bornology.IsBounded (Y 0); rw [hY0]; exact (isBounded_scZ δ _).smul₀ _
    · show Bornology.IsBounded (Y 1); rw [hY1]; exact (isBounded_scZ δ _).smul₀ _
    · show Bornology.IsBounded (Y 2); rw [hY2]; exact (isBounded_scZ δ _).smul₀ _
  have hsumY : (∑ i, Y i) = ((b.1 : ℝ) * δ - b.2 * δ) • scZ δ C' + ((c.1 : ℝ) * δ) • scZ δ B +
      (((-c.2 : ℤ) : ℝ) * δ) • scZ δ B := by
    rw [Fin.sum_univ_three, hY0, hY1, hY2]
  have hsumYb : Bornology.IsBounded (∑ i, Y i) := by
    rw [hsumY]
    exact (((isBounded_scZ δ _).smul₀ _).add ((isBounded_scZ δ _).smul₀ _)).add ((isBounded_scZ δ _).smul₀ _)
  have hsub : os37Form δ (b.1, b.2, c.1, c.2) '' ↑(C' ×ˢ B) ⊆ ∑ i, Y i := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hsumY]
    exact os314_mem_sum (q := (b.1, b.2, c.1, c.2)) hw
  have hXcount : (deltaCount δ X : ℝ) = A'.card := by rw [hX, deltaCount_scZ hδ]
  have hexp : ∀ i, (deltaCount δ (X + Y i) : ℝ) ≤ K * deltaCount δ X := by
    intro i
    fin_cases i
    · show (deltaCount δ (X + Y 0) : ℝ) ≤ _
      rw [hXcount, hY0, hX]
      exact h0
    · show (deltaCount δ (X + Y 1) : ℝ) ≤ _
      rw [hXcount, hY1, hX]
      exact h1
    · show (deltaCount δ (X + Y 2) : ℝ) ≤ _
      rw [hXcount, hY2, hX]
      exact h2
  have hXne : X.Nonempty := by
    obtain ⟨a, ha⟩ := hA'ne; exact ⟨(a : ℝ) * δ, hX ▸ ⟨a, ha, rfl⟩⟩
  have hpl := deltaCount_sum_le hδ (hX ▸ isBounded_scZ δ A') hXne Y hYb hK hexp
  rw [← hXcount]
  exact (show (deltaCount δ (os37Form δ (b.1, b.2, c.1, c.2) '' ↑(C' ×ˢ B)) : ℝ) ≤
      (deltaCount δ (∑ i, Y i) : ℝ) from by
        exact_mod_cast deltaCount_mono hδ hsub hsumYb).trans hpl

/-- The exponent gap absorbs the cubic Plünnecke loss at sufficiently
small mesh size. -/
private theorem os314_exponent_contradiction {δ α σ χ e N : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 < e)
    (hgap : e ≤ σ - α - 6 * χ)
    (hδ865 : δ ≤ (865 : ℝ) ^ (-1 / e))
    (hN : N ≤ δ ^ (-α))
    (hbig : δ ^ (-σ) ≤ (3 + 1) * (2 * 3 * δ ^ (-(2 * χ))) ^ 3 * N) :
    False := by
  have hpow : (δ ^ (-(2 * χ))) ^ 3 = δ ^ (-(6 * χ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num; ring_nf
  have h864 : δ ^ (-σ) ≤ 864 * (δ ^ (-(6 * χ)) * δ ^ (-α)) := by
    calc δ ^ (-σ) ≤ (3 + 1) * (2 * 3 * δ ^ (-(2 * χ))) ^ 3 * N := hbig
      _ = 864 * (δ ^ (-(2 * χ))) ^ 3 * N := by ring
      _ ≤ 864 * (δ ^ (-(2 * χ))) ^ 3 * δ ^ (-α) := by gcongr
      _ = _ := by rw [hpow]; ring
  have hcomb : δ ^ (-σ) = δ ^ (-(σ - α - 6 * χ)) * (δ ^ (-(6 * χ)) * δ ^ (-α)) := by
    rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]; ring_nf
  have hpos6 : 0 < δ ^ (-(6 * χ)) * δ ^ (-α) := by positivity
  have hle864 : δ ^ (-(σ - α - 6 * χ)) ≤ 864 := by
    rw [hcomb] at h864
    exact le_of_mul_le_mul_right (by linarith) hpos6
  have hee : δ ^ (-e) ≤ δ ^ (-(σ - α - 6 * χ)) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hgap])
  have hge : 865 ≤ δ ^ (-e) := by
    have h3 : δ ^ e ≤ ((865 : ℝ) ^ (-1 / e)) ^ e := Real.rpow_le_rpow hδ.le hδ865 he.le
    rw [← Real.rpow_mul (by norm_num), show -1 / e * e = -1 by field_simp, Real.rpow_neg_one] at h3
    rw [Real.rpow_neg hδ.le]
    calc (865 : ℝ) = (865⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ (δ ^ e)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hδ _) h3
  linarith only [hge, hee, hle864]

/-- A good quadruple forces expansion for each pair of sufficiently dense
subsets, by the three-summand estimate and the exponent gap. -/
private theorem os314_good_quadruple_expansion {δ α σ χ ε e : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 < e)
    (hgap : e ≤ σ - α - 6 * χ) (hχε : χ ≤ ε)
    (hδ865 : δ ≤ (865 : ℝ) ^ (-1 / e))
    {A B C A' C' : Finset ℤ} (hA : (A.card : ℝ) ≤ δ ^ (-α))
    (hCpos : (0 : ℝ) < C.card)
    (hAB : ∀ c ∈ C, (deltaCount δ (scZ δ A + ((c : ℝ) * δ) • scZ δ B) : ℝ) ≤ δ ^ (-χ) * A.card)
    (b c : ℤ × ℤ) (hc₁ : c.1 ∈ C) (hc₂' : -c.2 ∈ C)
    (hA' : A' ⊆ A) (hC' : C' ⊆ C)
    (hcard : δ ^ χ * (A.card * C.card) ≤ A'.card * C'.card)
    (hproj : ∀ Q ⊆ C ×ˢ B, δ ^ ε * (C ×ˢ B).card ≤ Q.card →
      δ ^ (-σ) ≤ deltaCount δ (os37Form δ (b.1, b.2, c.1, c.2) '' ↑Q)) :
    δ ^ (-χ) * A.card ≤ deltaCount δ (scZ δ A' + ((b.1 : ℝ) * δ - b.2 * δ) • scZ δ C') := by
  classical
  rcases (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card).eq_or_lt with hA0 | hA0
  · rw [← hA0, mul_zero]; exact Nat.cast_nonneg _
  have hδχ : 0 < δ ^ χ := Real.rpow_pos_of_pos hδ _
  have hinv : δ ^ (-χ) * δ ^ χ = 1 := by rw [← Real.rpow_add hδ]; simp
  obtain ⟨hA'big, hC'big⟩ := os314_marginal_density hA0 hCpos hA' hC' hcard
  have hA'pos : (0 : ℝ) < A'.card := lt_of_lt_of_le (mul_pos hδχ hA0) hA'big
  have hA'ne : A'.Nonempty := Finset.card_pos.1 (by exact_mod_cast hA'pos)
  have hQ : C' ×ˢ B ⊆ C ×ˢ B := Finset.product_subset_product hC' le_rfl
  have hQcard : δ ^ ε * (C ×ˢ B).card ≤ (C' ×ˢ B).card := by
    rw [Finset.card_product, Finset.card_product]; push_cast
    have : δ ^ ε ≤ δ ^ χ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (hχε)
    calc δ ^ ε * (C.card * B.card : ℝ) ≤ δ ^ χ * C.card * B.card := by rw [← mul_assoc]; gcongr
      _ ≤ C'.card * B.card := by gcongr
  have hσle := hproj _ hQ hQcard
  by_contra hlt
  push Not at hlt
  have key : δ ^ (-χ) * A.card ≤ δ ^ (-(2 * χ)) * A'.card := by
    have h2 : δ ^ (-(2 * χ)) = δ ^ (-χ) * δ ^ (-χ) := by rw [← Real.rpow_add hδ]; ring_nf
    rw [h2]
    calc δ ^ (-χ) * A.card = δ ^ (-χ) * (δ ^ (-χ) * (δ ^ χ * A.card)) := by
          rw [← mul_assoc (δ ^ (-χ)) (δ ^ χ), hinv, one_mul]
      _ ≤ δ ^ (-χ) * (δ ^ (-χ) * A'.card) := by gcongr
      _ = _ := by ring
  have hstep : ∀ c' ∈ C,
      (deltaCount δ (scZ δ A' + ((c' : ℝ) * δ) • scZ δ B) : ℝ) ≤
        δ ^ (-(2 * χ)) * A'.card := by
    intro c' hc'
    refine le_trans ?_ ((hAB c' hc').trans key)
    have hm := deltaCount_mono hδ (Set.add_subset_add_right (t := ((c' : ℝ) * δ) • scZ δ B)
      (scZ_mono hA' : scZ δ A' ⊆ scZ δ A)) ((isBounded_scZ δ A).add ((isBounded_scZ δ B).smul₀ _))
    exact_mod_cast hm
  have hbig := hσle.trans (os314_three_summand_bound hδ hA'ne b c
    (Real.rpow_nonneg hδ.le _) (hlt.le.trans key) (hstep _ hc₁) (hstep _ hc₂'))
  exact os314_exponent_contradiction hδ hδ1 he hgap hδ865
    ((show (A'.card : ℝ) ≤ A.card by exact_mod_cast Finset.card_le_card hA').trans hA) hbig

/-- **Orponen–Shmerkin, Lemma 3.14 (weaker-exponent form).** For `0 < β ≤ α < 1` and
`α - β < γ ≤ 1`, there exist `χ > 0` and `δ₀ > 0` depending only on
`α, β, γ`. For every real mesh `0 < δ ≤ δ₀`, write `A, B, C` in this
prose for the scaled finite lattice sets. Assume `|A| ≤ δ^{-α}`, that
`B, C ⊆ δℤ ∩ [-2, 2]` are nonempty and satisfy the normalized bounds
`|B ∩ ball(x,r)| ≤ δ^{-χ} r^β |B|` and
`|C ∩ ball(x,r)| ≤ δ^{-χ} r^γ |C|` for every center `x` and `δ ≤ r ≤ 1`,
and, crucially, that `deltaCount δ (A + cB) ≤ δ^{-χ}|A|` for every `c ∈ C`.
Then one exceptional set `E ⊆ B × B` with `|E| ≤ δ^χ |B|²` can be chosen
before the pin pair and the dense subsets: for every `(b₁,b₂) ∈ (B × B) \ E`
and all `A' ⊆ A`, `C' ⊆ C` with `|A'||C'| ≥ δ^χ |A||C|`,
`deltaCount δ (A' + (b₁-b₂)C') ≥ δ^{-χ}|A|`.
This is the weaker exponent needed by Theorem 3.1, not the full printed
lower bound `δ^{-(β+γ−α)/4}|A|`; the count is the occupied half-open grid-cell
count, and the hypotheses use the formal Proposition 3.7 conventions. -/
theorem os_lemma_314 {α β γ : ℝ} (hβ : 0 < β) (hβα : β ≤ α) (hα1 : α < 1) (hγ : α - β < γ) (hγ1 : γ ≤ 1) :
    ∃ χ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ → ∀ {A B C : Finset ℤ},
      (A.card : ℝ) ≤ δ ^ (-α) → IsDeltaSetZ δ β (δ ^ (-χ)) B → IsDeltaSetZ δ γ (δ ^ (-χ)) C →
      (∀ k ∈ B, |(k : ℝ) * δ| ≤ 2) → (∀ k ∈ C, |(k : ℝ) * δ| ≤ 2) →
      (∀ c ∈ C, (deltaCount δ (scZ δ A + ((c : ℝ) * δ) • scZ δ B) : ℝ) ≤ δ ^ (-χ) * A.card) →
      ∃ E ⊆ B ×ˢ B, (E.card : ℝ) ≤ δ ^ χ * B.card ^ 2 ∧
        ∀ b ∈ B ×ˢ B, b ∉ E → ∀ A' ⊆ A, ∀ C' ⊆ C, δ ^ χ * (A.card * C.card) ≤ A'.card * C'.card →
          δ ^ (-χ) * A.card ≤ deltaCount δ (scZ δ A' + ((b.1 : ℝ) * δ - b.2 * δ) • scZ δ C') := by
  set σ := min ((α + β + γ) / 2) ((1 + α) / 2) with hσdef
  have hσα : 0 < σ - α := by
    rw [hσdef]; rcases min_cases ((α + β + γ) / 2) ((1 + α) / 2) with h | h <;> rw [h.1] <;> linarith
  have hσst : σ < min (β + γ) 1 := by
    rw [hσdef]
    refine lt_min ((min_le_left _ _).trans_lt (by linarith)) ((min_le_right _ _).trans_lt (by linarith))
  have hσ0 : 0 ≤ σ := by linarith
  have hγ0 : 0 < γ := by linarith
  obtain ⟨ε, hε, δ₁, hδ₁, h37⟩ := os_prop_37 hβ (by linarith) hγ0 hγ1 hσ0 hσst
  set e := (σ - α) / 2 with hedef
  have he : 0 < e := by linarith
  set χ := min (ε / 2) ((σ - α) / 12) with hχdef
  have hχ : 0 < χ := lt_min (by linarith) (by linarith)
  have hχε2 : χ ≤ ε / 2 := min_le_left _ _
  have hχσ : χ ≤ (σ - α) / 12 := min_le_right _ _
  refine ⟨χ, hχ, min δ₁ (min (1 / 2) ((865 : ℝ) ^ (-1 / e))),
    lt_min hδ₁ (lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)), ?_⟩
  intro δ hδ hδ0 A B C hA hB hC hBb hCb hAB
  classical
  have hδδ₁ : δ ≤ δ₁ := hδ0.trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := by
    have := hδ0.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hδ865 : δ ≤ (865 : ℝ) ^ (-1 / e) := hδ0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hχε : δ ^ (-χ) ≤ δ ^ (-ε) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hχ1 : 1 ≤ δ ^ (-χ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hχpos : 0 < δ ^ (-χ) := by linarith
  set Cn := C.image Neg.neg with hCn
  have hCnb : ∀ k ∈ Cn, |(k : ℝ) * δ| ≤ 2 := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    rw [show ((-j : ℤ) : ℝ) * δ = -((j : ℝ) * δ) by push_cast; ring, abs_neg]; exact hCb j hj
  have hP : IsDeltaSetZ2 δ (β + γ) (δ ^ (-ε)) (C ×ˢ B) := by
    have := (hC.prod hδ hB (by linarith)).mono_const hδ (C' := δ ^ (-ε)) (by
      rw [← Real.rpow_add hδ]
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
    rwa [add_comm γ β] at this
  have hPb : ∀ a ∈ C ×ˢ B, |(a.1 : ℝ) * δ| ≤ 2 ∧ |(a.2 : ℝ) * δ| ≤ 2 := fun a ha =>
    ⟨hCb _ (Finset.mem_product.1 ha).1, hBb _ (Finset.mem_product.1 ha).2⟩
  obtain ⟨G, -, hGcard, hG⟩ := h37 hδ hδδ₁ (hB.mono_const hδ hχε) (hB.mono_const hδ hχε)
    (hC.mono_const hδ hχε) (hC.neg.mono_const hδ hχε) hP hBb hBb hCb hCnb hPb
  have hCncard : Cn.card = C.card := Finset.card_image_of_injective _ neg_injective
  have hCne : (C ×ˢ Cn).Nonempty := hC.1.product (hC.1.image _)
  obtain ⟨c, hcmem, hcF⟩ := os314_exceptional_fibre hCne hCncard G (δ ^ ε) hGcard
  obtain ⟨hc₁, hc₂⟩ := Finset.mem_product.1 hcmem
  have hc₂' : -c.2 ∈ C := by
    obtain ⟨j, hj, hjc⟩ := Finset.mem_image.1 hc₂
    rw [← hjc, neg_neg]
    exact hj
  let F := (B ×ˢ B).filter fun b => (b.1, b.2, c.1, c.2) ∉ G
  have hχε' : χ ≤ ε := by linarith only [hχε2, hε]
  refine ⟨F, Finset.filter_subset _ _, hcF.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hχε') (by positivity)
  intro b hb hbE A' hA' C' hC' hcard
  have hq : (b.1, b.2, c.1, c.2) ∈ G := by
    by_contra hnot
    exact hbE (Finset.mem_filter.2 ⟨hb, hnot⟩)
  have hgap : e ≤ σ - α - 6 * χ := by
    rw [hedef]
    linarith only [hχσ]
  exact os314_good_quadruple_expansion hδ hδ1 he hgap hχε' hδ865 hA
    (by exact_mod_cast hC.1.card_pos) hAB b c hc₁ hc₂' hA' hC' hcard
    (hG _ hq)

end Kolmogorov.PointToSet
