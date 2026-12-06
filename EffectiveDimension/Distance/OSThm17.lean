/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSABCCount
import EffectiveDimension.Distance.OSLemma314

/-!
# Orponen–Shmerkin, Theorem 1.7: the discretised ABC sum-product theorem

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, Theorem 1.7 (text l. 142–153).
The paper proves the weak form as Theorem 3.1 (l. 687–699) in §3.3 (l. 927–1084),
and deduces the strong form using [31, §5.1].

`os_thm_17`: let `0 < β ≤ α < 1` and `γ ∈ (α − β, 1]`. There are `χ > 0` and `δ₀ > 0` such that for
`δ ∈ (0, δ₀]`, finite `A ⊆ δℤ` with `|A| ≤ δ^{-α}`, a `(δ, β, δ^{-χ})`-set `B` and a `(δ, γ, δ^{-χ})`-set `C`
in `δℤ ∩ [−2, 2]`, some `c ∈ C` satisfies

  `|{a + cb : (a, b) ∈ G}|_δ ≥ δ^{-χ} |A|`   for every `G ⊆ A × B` with `|G| ≥ δ^χ |A||B|`.

This is the strong form (1.8) of Theorem 1.7, which already assumes the relative
non-concentration bound `|C ∩ B(x, r)| ≤ δ^{-χ} r^γ |C|` (for `δ ≤ r ≤ 1`).
It is the printed weak Theorem 3.1, not Theorem 1.7, that assumes the absolute
bound without the factor `|C|`. The formal statement retains the relative bound.
Compared with the paper's Theorem 1.7, the support of `A` is enlarged from
`δℤ ∩ [0, 1]` to `δℤ`, that of `B` from `δℤ ∩ [0, 1]` to `δℤ ∩ [−2, 2]`,
and that of `C` from `δℤ ∩ [1, 2]` to `δℤ ∩ [−2, 2]`.
For a finite set `E ⊆ ℝ`, the formal count `deltaCount δ E` is the number of
occupied half-open mesh cells `[kδ, (k+1)δ)`, `k ∈ ℤ`, equivalently the number
of distinct indices `⌊x / δ⌋` for `x ∈ E`. The displayed `|·|_δ` in this module
uses this convention, not an arbitrary interval covering number.

The proof is not the paper's. The paper proves the weak form (`G = A × B`, Theorem 3.1) from
Lemma 3.14, additive energies (Remark 3.17) and the asymmetric Balog–Szemerédi–Gowers theorem (Theorem 3.21),
and quotes [31, §5.1] for weak ⇒ strong. Here the strong form follows from Proposition 3.7 (`os_prop_37`, with
`A₁ = A₂ = B`, `B₁ = B₂ = C`, `P = C × B`) by counting alone. Suppose every `c` has a bad `G_c`, meeting at
most `L = δ^{-χ}|A|` cells. Cauchy–Schwarz (`abc_card_Z_ge`) gives `δ^{5χ}|A||B|³|C|³` tuples
`((c, b), ((a, b₁), (a', b₂)), (c₁, c₂))` with `(a, b₁), (a', b₂) ∈ G_c` in the same cell for `c`,
`(a, b) ∈ G_{c₂}` and `(a', b) ∈ G_{c₁}`. Pigeonholing a configuration `q = (b₁, b₂, c₁, c₂)` that is good for
Proposition 3.7 and then the cell `m` of `a + c₂b` leaves `≳ δ^{6χ}|B||C|` pairs `(c, b)`, and for each

  `(b₁ − b₂)c + (c₁ − c₂)b = (a' + c₁b) − (a + c₂b) + O(δ) = (a' + c₁b) − mδ + O(δ)`,

so these values lie within `2δ` of a translate of `{a' + c₁b : (a', b) ∈ G_{c₁}}`, which meets fewer than `L`
cells. Proposition 3.7 says they meet at least `δ^{-σ}` cells with `σ > α`, a contradiction.
-/

namespace Kolmogorov.PointToSet

open Finset

variable {δ : ℝ}

/-- For Orponen–Shmerkin, Theorem 1.7, `{a + cb : (a, b) ∈ G}` for `G ⊆ ℤ²` standing for `δG`, with the dilation `c` standing for `cδ`. -/
def abcProj (δ : ℝ) (c : ℤ) (G : Finset (ℤ × ℤ)) : Set ℝ :=
  (fun p : ℤ × ℤ => (p.1 : ℝ) * δ + ((c : ℝ) * δ) * ((p.2 : ℝ) * δ)) '' ↑G

/-- The cell offset `⌊cbδ⌋` for the projection in Orponen–Shmerkin, Theorem 1.7. -/
noncomputable def abcOff (δ : ℝ) (c b : ℤ) : ℤ := ⌊(c : ℝ) * b * δ⌋

/-- The mesh-cell index of an ABC projection (Orponen–Shmerkin, Theorem 1.7). -/
theorem floor_abc (hδ : 0 < δ) (a c b : ℤ) :
    ⌊((a : ℝ) * δ + ((c : ℝ) * δ) * ((b : ℝ) * δ)) / δ⌋ = a + abcOff δ c b := by
  rw [abcOff, ← Int.floor_intCast_add]
  congr 1
  field_simp

/-- The occupied cells of an ABC projection are the image of its integer cell-index map
(Orponen–Shmerkin, Theorem 1.7). -/
theorem deltaCells_abcProj (hδ : 0 < δ) (c : ℤ) (G : Finset (ℤ × ℤ)) :
    deltaCells δ (abcProj δ c G) = ↑(G.image (abcCellIdx (abcOff δ) c)) := by
  ext k
  simp only [deltaCells, abcProj, Set.mem_image, mem_coe, mem_image, abcCellIdx]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, (floor_abc hδ _ _ _).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, floor_abc hδ _ _ _⟩

/-- The occupied half-open mesh-cell count of an ABC projection equals its number
of distinct cell indices (Orponen–Shmerkin, Theorem 1.7). -/
theorem deltaCount_abcProj (hδ : 0 < δ) (c : ℤ) (G : Finset (ℤ × ℤ)) :
    deltaCount δ (abcProj δ c G) = (G.image (abcCellIdx (abcOff δ) c)).card := by
  rw [deltaCount, deltaCells_abcProj hδ, Set.ncard_coe_finset]

/-- The shifted set `{(a − m)δ + cδ · bδ : (a, b) ∈ G}` has cell indices obtained by subtracting `m` from those of `G` (Orponen–Shmerkin, Theorem 1.7). -/
theorem deltaCells_abcShift (hδ : 0 < δ) (c m : ℤ) (G : Finset (ℤ × ℤ)) :
    deltaCells δ ((fun p : ℤ × ℤ => (((p.1 - m : ℤ) : ℝ) * δ + ((c : ℝ) * δ) * ((p.2 : ℝ) * δ))) '' ↑G)
      = ↑((G.image (abcCellIdx (abcOff δ) c)).image fun k => k - m) := by
  ext k
  simp only [deltaCells, Set.mem_image, mem_coe, mem_image, abcCellIdx]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
    rw [floor_abc hδ]; ring
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
    rw [floor_abc hδ]; ring

/-- A sufficiently small positive mesh has power at most the reciprocal of the prescribed constant;
used to absorb fixed losses in Orponen–Shmerkin, Theorem 1.7. -/
theorem rpow_le_inv_of_le_rpow {e K : ℝ} (hδ : 0 < δ) (he : 0 < e) (hK : 0 < K) (h : δ ≤ K ^ (-1 / e)) :
    δ ^ e ≤ K⁻¹ := by
  have h3 : δ ^ e ≤ (K ^ (-1 / e)) ^ e := Real.rpow_le_rpow hδ.le h he.le
  rwa [← Real.rpow_mul hK.le, show -1 / e * e = -1 by field_simp, Real.rpow_neg_one] at h3


/-! ### Counting configurations and their fibres -/

private theorem abc_configuration_count_lower {δ χ : ℝ} {A B C : Finset ℤ}
    {G : ℤ → Finset (ℤ × ℤ)} (hδ : 0 < δ)
    (hGsub : ∀ c ∈ C, G c ⊆ A ×ˢ B)
    (hGcard : ∀ c ∈ C, δ ^ χ * (A.card * B.card) ≤ (G c).card)
    (hcellL : ∀ c ∈ C, (((G c).image (abcCellIdx (abcOff δ) c)).card : ℝ) <
      δ ^ (-χ) * A.card)
    (hApos : (0 : ℝ) < A.card) (hBpos : (0 : ℝ) < B.card) (hCpos : (0 : ℝ) < C.card) :
    δ ^ (5 * χ) * ((A.card : ℝ) * B.card ^ 3 * C.card ^ 3) ≤
      (abcZ B C G (abcOff δ)).card := by
  classical
  set L : ℝ := δ ^ (-χ) * A.card with hLdef
  have hLpos : 0 < L := mul_pos (Real.rpow_pos_of_pos hδ _) hApos
  set Z := abcZ B C G (abcOff δ)
  set X : ℝ := A.card * B.card ^ 3 * C.card ^ 3 with hXdef
  have hZ : δ ^ (5 * χ) * X ≤ Z.card := by
    have hcs := abc_card_Z_ge (g := abcOff δ) hGsub (L := L) fun c hc => (hcellL c hc).le
    have hS : C.card * (δ ^ χ * (A.card * B.card)) ≤ ∑ c ∈ C, ((G c).card : ℝ) := by
      have := sum_le_sum hGcard
      rwa [sum_const, nsmul_eq_mul] at this
    have hS4 : (C.card * (δ ^ χ * (A.card * B.card))) ^ 4 ≤ (∑ c ∈ C, ((G c).card : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hS 4
    have hk : (C.card * (δ ^ χ * (A.card * B.card))) ^ 4
        = (A.card ^ 2 * C.card * B.card * L) * (δ ^ (5 * χ) * X) := by
      rw [hLdef, hXdef]
      have e1 : δ ^ (5 * χ) * δ ^ (-χ) = (δ ^ χ) ^ 4 := by
        rw [← Real.rpow_add hδ, ← Real.rpow_natCast (δ ^ χ), ← Real.rpow_mul hδ.le]
        congr 1; push_cast; ring
      linear_combination (-(A.card ^ 4 * C.card ^ 4 * B.card ^ 4) : ℝ) * e1
    have hK : 0 < A.card ^ 2 * C.card * B.card * L := by positivity
    rw [hk] at hS4
    exact le_of_mul_le_mul_left (hS4.trans hcs) hK
  exact hZ

private theorem abc_exceptional_configuration_count {δ ε : ℝ} {A B C : Finset ℤ}
    {G : ℤ → Finset (ℤ × ℤ)} {Good : Finset (ℤ × ℤ × ℤ × ℤ)}
    (hGsub : ∀ c ∈ C, G c ⊆ A ×ˢ B)
    (hGoodcard : ((((B ×ˢ B ×ˢ C ×ˢ C) \ Good).card : ℝ) ≤
      δ ^ ε * (B.card * B.card * C.card * C.card))) :
    (((abcZ B C G (abcOff δ)).filter fun z => abcQ z ∉ Good).card : ℝ) ≤
      δ ^ ε * ((A.card : ℝ) * B.card ^ 3 * C.card ^ 3) := by
  classical
  set Z := abcZ B C G (abcOff δ) with hZdef
  set X : ℝ := A.card * B.card ^ 3 * C.card ^ 3 with hXdef
  have hQmaps : ∀ z ∈ Z, abcQ z ∈ B ×ˢ B ×ˢ C ×ˢ C := by
    intro z hz
    rw [hZdef, mem_abcZ] at hz
    obtain ⟨⟨hc, -⟩, ⟨⟨hp, hp'⟩, -⟩, ⟨hc₁, -⟩, ⟨hc₂, -⟩⟩ := hz
    simp only [abcQ, mem_product]
    exact ⟨(mem_product.1 (hGsub _ hc hp)).2, (mem_product.1 (hGsub _ hc hp')).2, hc₁, hc₂⟩
  have hZbad : ((Z.filter fun z => abcQ z ∉ Good).card : ℝ) ≤ δ ^ ε * X := by
    have hmap : ∀ z ∈ Z.filter (fun z => abcQ z ∉ Good), abcQ z ∈ (B ×ˢ B ×ˢ C ×ˢ C) \ Good := by
      intro z hz
      rw [mem_filter] at hz
      exact mem_sdiff.2 ⟨hQmaps z hz.1, hz.2⟩
    rw [card_eq_sum_card_fiberwise hmap]
    have hfib : ∀ q ∈ (B ×ˢ B ×ˢ C ×ˢ C) \ Good,
        ((Z.filter fun z => abcQ z ∉ Good).filter fun z => abcQ z = q).card ≤ C.card * A.card * B.card :=
      fun q _ => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
        (abc_fiber_card_le hGsub q)
    have h1 := sum_le_sum hfib
    rw [sum_const, smul_eq_mul] at h1
    have h2 : ((∑ q ∈ (B ×ˢ B ×ˢ C ×ˢ C) \ Good,
        ((Z.filter fun z => abcQ z ∉ Good).filter fun z => abcQ z = q).card : ℕ) : ℝ)
        ≤ ((B ×ˢ B ×ˢ C ×ˢ C) \ Good).card * (C.card * A.card * B.card) := by exact_mod_cast h1
    refine h2.trans ?_
    calc _ ≤ δ ^ ε * (B.card * B.card * C.card * C.card) * (C.card * A.card * B.card : ℝ) := by
          gcongr
      _ = δ ^ ε * X := by rw [hXdef]; ring
  exact hZbad

private theorem abc_good_tuple_count {δ χ ε : ℝ} {A B C : Finset ℤ}
    {G : ℤ → Finset (ℤ × ℤ)} {Good : Finset (ℤ × ℤ × ℤ × ℤ)}
    (hε5 : δ ^ ε ≤ δ ^ (5 * χ) / 2)
    (hGsub : ∀ c ∈ C, G c ⊆ A ×ˢ B)
    (hGoodcard : ((((B ×ˢ B ×ˢ C ×ˢ C) \ Good).card : ℝ) ≤
      δ ^ ε * (B.card * B.card * C.card * C.card)))
    (hZ : δ ^ (5 * χ) * ((A.card : ℝ) * B.card ^ 3 * C.card ^ 3) ≤
      (abcZ B C G (abcOff δ)).card) :
    δ ^ (5 * χ) / 2 * ((A.card : ℝ) * B.card ^ 3 * C.card ^ 3) ≤
      ((abcZ B C G (abcOff δ)).filter fun z => abcQ z ∈ Good).card := by
  classical
  set Z := abcZ B C G (abcOff δ)
  set X : ℝ := A.card * B.card ^ 3 * C.card ^ 3
  set Zg := Z.filter fun z => abcQ z ∈ Good with hZgdef
  have hZbad : ((Z.filter fun z => abcQ z ∉ Good).card : ℝ) ≤ δ ^ ε * X :=
    abc_exceptional_configuration_count hGsub hGoodcard
  have hsplit := card_filter_add_card_filter_not (s := Z) (fun z => abcQ z ∈ Good)
  have hsplit' : (Zg.card : ℝ) + (Z.filter fun z => abcQ z ∉ Good).card = Z.card := by
    rw [hZgdef]
    exact_mod_cast hsplit
  have hmul : δ ^ ε * X ≤ (δ ^ (5 * χ) / 2) * X :=
    mul_le_mul_of_nonneg_right hε5 (by dsimp [X]; positivity)
  change δ ^ (5 * χ) * X ≤ (Z.card : ℝ) at hZ
  change δ ^ (5 * χ) / 2 * X ≤ (Zg.card : ℝ)
  linarith only [hZ, hZbad, hsplit', hmul]

private theorem abc_choose_configuration {δ χ : ℝ} {A B C : Finset ℤ}
    {G : ℤ → Finset (ℤ × ℤ)} {Good : Finset (ℤ × ℤ × ℤ × ℤ)}
    (hδ : 0 < δ) (hApos : (0 : ℝ) < A.card) (hBpos : (0 : ℝ) < B.card)
    (hCpos : (0 : ℝ) < C.card)
    (hGoodsub : Good ⊆ B ×ˢ B ×ˢ C ×ˢ C)
    (hZg : δ ^ (5 * χ) / 2 * ((A.card : ℝ) * B.card ^ 3 * C.card ^ 3) ≤
      ((abcZ B C G (abcOff δ)).filter fun z => abcQ z ∈ Good).card) :
    ∃ q ∈ Good, δ ^ (5 * χ) / 2 * ((A.card : ℝ) * B.card * C.card) ≤
      (((abcZ B C G (abcOff δ)).filter fun z => abcQ z ∈ Good).filter
        fun z => abcQ z = q).card := by
  classical
  set Z := abcZ B C G (abcOff δ)
  set X : ℝ := A.card * B.card ^ 3 * C.card ^ 3 with hXdef
  have hXpos : 0 < X := by positivity
  set Zg := Z.filter fun z => abcQ z ∈ Good
  change δ ^ (5 * χ) / 2 * X ≤ (Zg.card : ℝ) at hZg
  have hZgmaps : ∀ z ∈ Zg, abcQ z ∈ Good := fun z hz => (mem_filter.1 hz).2
  have hGoodne : Good.Nonempty := by
    have : (0 : ℝ) < Zg.card := lt_of_lt_of_le (by positivity) hZg
    obtain ⟨z, hz⟩ := card_pos.1 (by exact_mod_cast this)
    exact ⟨_, hZgmaps z hz⟩
  have hGoodpos : (0 : ℝ) < Good.card := by exact_mod_cast hGoodne.card_pos
  obtain ⟨q, hq, hqF⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hZgmaps hGoodne
    (b := (Zg.card : ℝ) / Good.card) (by rw [nsmul_eq_mul]; field_simp; exact le_rfl)
  set F := Zg.filter fun z => abcQ z = q with hFdef
  have hGoodle : (Good.card : ℝ) ≤ B.card * B.card * C.card * C.card := by
    have := card_le_card hGoodsub
    simp only [card_product] at this
    exact_mod_cast (by simpa [mul_assoc] using this)
  have hF : δ ^ (5 * χ) / 2 * (A.card * B.card * C.card) ≤ F.card := by
    refine le_trans ?_ hqF
    rw [le_div_iff₀ hGoodpos]
    calc δ ^ (5 * χ) / 2 * (A.card * B.card * C.card) * Good.card
        ≤ δ ^ (5 * χ) / 2 * (A.card * B.card * C.card) * (B.card * B.card * C.card * C.card) := by
          gcongr
      _ = δ ^ (5 * χ) / 2 * X := by rw [hXdef]; ring
      _ ≤ Zg.card := hZg
  exact ⟨q, hq, hF⟩

private theorem abc_choose_cell {δ χ : ℝ} {A B C : Finset ℤ}
    {G : ℤ → Finset (ℤ × ℤ)} {Good : Finset (ℤ × ℤ × ℤ × ℤ)}
    {q : ℤ × ℤ × ℤ × ℤ}
    (hδ : 0 < δ) (hApos : (0 : ℝ) < A.card) (hBpos : (0 : ℝ) < B.card)
    (hCpos : (0 : ℝ) < C.card)
    (hcellL : ∀ c ∈ C, (((G c).image (abcCellIdx (abcOff δ) c)).card : ℝ) <
      δ ^ (-χ) * A.card)
    (hqC₂ : q.2.2.2 ∈ C)
    (hF : δ ^ (5 * χ) / 2 * ((A.card : ℝ) * B.card * C.card) ≤
      (((abcZ B C G (abcOff δ)).filter fun z => abcQ z ∈ Good).filter
        fun z => abcQ z = q).card) :
    ∃ m : ℤ, δ ^ (6 * χ) / 2 * ((B.card : ℝ) * C.card) ≤
      ((abcZ B C G (abcOff δ)).filter fun z => abcQ z = q ∧ abcM (abcOff δ) z = m).card := by
  classical
  set L : ℝ := δ ^ (-χ) * A.card with hLdef
  set Z := abcZ B C G (abcOff δ) with hZdef
  set Zg := Z.filter fun z => abcQ z ∈ Good with hZgdef
  set F := Zg.filter fun z => abcQ z = q with hFdef
  change δ ^ (5 * χ) / 2 * ((A.card : ℝ) * B.card * C.card) ≤ (F.card : ℝ) at hF
  set T := (G q.2.2.2).image (abcCellIdx (abcOff δ) q.2.2.2) with hTdef
  have hFmaps : ∀ z ∈ F, abcM (abcOff δ) z ∈ T := by
    intro z hz
    rw [hFdef, mem_filter, hZgdef, mem_filter, hZdef, mem_abcZ] at hz
    obtain ⟨⟨⟨-, -, -, ⟨-, hm⟩⟩, -⟩, hzq⟩ := hz
    have h22 : z.2.2.2 = q.2.2.2 := by rw [← hzq]; rfl
    rw [h22] at hm
    rw [hTdef, mem_image]
    exact ⟨_, hm, by simp only [abcCellIdx, abcM]; rw [h22]⟩
  have hFne : F.Nonempty := by
    have : (0 : ℝ) < F.card := lt_of_lt_of_le (by positivity) hF
    exact card_pos.1 (by exact_mod_cast this)
  have hTne : T.Nonempty := by
    obtain ⟨z, hz⟩ := hFne; exact ⟨_, hFmaps z hz⟩
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hTne.card_pos
  obtain ⟨m, -, hmF⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hFmaps hTne
    (b := (F.card : ℝ) / T.card) (by rw [nsmul_eq_mul]; field_simp; exact le_rfl)
  set F' := F.filter fun z => abcM (abcOff δ) z = m with hF'def
  have hF' : δ ^ (6 * χ) / 2 * (B.card * C.card) ≤ F'.card := by
    refine le_trans ?_ hmF
    rw [le_div_iff₀ hTpos]
    have hTL : (T.card : ℝ) ≤ L := (hcellL _ hqC₂).le
    have e6 : δ ^ (6 * χ) * L = δ ^ (5 * χ) * A.card := by
      rw [hLdef, ← mul_assoc, ← Real.rpow_add hδ]; ring_nf
    calc δ ^ (6 * χ) / 2 * (B.card * C.card) * T.card ≤ δ ^ (6 * χ) / 2 * (B.card * C.card) * L := by
          gcongr
      _ = δ ^ (5 * χ) / 2 * (A.card * B.card * C.card) := by
          rw [show δ ^ (6 * χ) / 2 * (B.card * C.card) * L = (δ ^ (6 * χ) * L) / 2 * (B.card * C.card) by ring,
            e6]; ring
      _ ≤ F.card := hF
  have hF'sub : F' ⊆ Z.filter fun z => abcQ z = q ∧ abcM (abcOff δ) z = m := by
    intro z hz
    rw [hF'def, mem_filter, hFdef, mem_filter, hZgdef, mem_filter] at hz
    exact mem_filter.2 ⟨hz.1.1.1, hz.1.2, hz.2⟩
  refine ⟨m, hF'.trans ?_⟩
  exact_mod_cast card_le_card hF'sub

private theorem abc_projection_subset {δ : ℝ} {B C : Finset ℤ}
    {G : ℤ → Finset (ℤ × ℤ)} (q : ℤ × ℤ × ℤ × ℤ) (m : ℤ) :
    ((abcZ B C G (abcOff δ)).filter
      fun z => abcQ z = q ∧ abcM (abcOff δ) z = m).image (fun z => z.1) ⊆ C ×ˢ B := by
  classical
  intro w hw
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
  exact mem_product.2 (mem_abcZ.1 (mem_filter.1 hz).1).1

private theorem abc_projection_density {δ χ ε : ℝ} {B C : Finset ℤ}
    {G : ℤ → Finset (ℤ × ℤ)} {q : ℤ × ℤ × ℤ × ℤ} {m : ℤ}
    (hε6 : δ ^ ε ≤ δ ^ (6 * χ) / 2)
    (hF : δ ^ (6 * χ) / 2 * ((B.card : ℝ) * C.card) ≤
      ((abcZ B C G (abcOff δ)).filter fun z => abcQ z = q ∧ abcM (abcOff δ) z = m).card) :
    δ ^ ε * ((C ×ˢ B).card : ℝ) ≤
      (((abcZ B C G (abcOff δ)).filter
        fun z => abcQ z = q ∧ abcM (abcOff δ) z = m).image (fun z => z.1)).card := by
  classical
  rw [card_image_of_injOn (abc_fiber_injOn (B := B) (C := C) (G := G) (g := abcOff δ) q m),
    card_product, Nat.cast_mul]
  calc δ ^ ε * ((C.card : ℝ) * B.card) ≤
      δ ^ (6 * χ) / 2 * (C.card * B.card) :=
        mul_le_mul_of_nonneg_right hε6 (by positivity)
    _ = δ ^ (6 * χ) / 2 * (B.card * C.card) := by ring
    _ ≤ _ := hF

/-! ### Cell control for a fixed configuration -/

private theorem abc_floor_error_le {δ : ℝ} (hδ : 0 < δ)
    {a a' b b₁ b₂ c c₁ c₂ m : ℤ}
    (hcell : a + abcOff δ c b₁ = a' + abcOff δ c b₂)
    (hzm : a + abcOff δ c₂ b = m) :
    |((b₁ : ℝ) - b₂) * δ * ((c : ℝ) * δ) + ((c₁ : ℝ) - c₂) * δ * ((b : ℝ) * δ)
      - ((((a' - m : ℤ) : ℝ)) * δ + ((c₁ : ℝ) * δ) * ((b : ℝ) * δ))| ≤
      ((2 : ℕ) : ℝ) * δ := by
  have hcell' : (a : ℝ) + (abcOff δ c b₁ : ℝ) = a' + (abcOff δ c b₂ : ℝ) := by exact_mod_cast hcell
  have hm' : (m : ℝ) = a + (abcOff δ c₂ b : ℝ) := by exact_mod_cast hzm.symm
  simp only [abcOff] at hcell' hm'
  have f1 := Int.floor_le ((c : ℝ) * b₁ * δ)
  have f1' := Int.lt_floor_add_one ((c : ℝ) * b₁ * δ)
  have f2 := Int.floor_le ((c : ℝ) * b₂ * δ)
  have f2' := Int.lt_floor_add_one ((c : ℝ) * b₂ * δ)
  have f3 := Int.floor_le ((c₂ : ℝ) * b * δ)
  have f3' := Int.lt_floor_add_one ((c₂ : ℝ) * b * δ)
  have key : ((b₁ : ℝ) - b₂) * δ * ((c : ℝ) * δ) + ((c₁ : ℝ) - c₂) * δ * ((b : ℝ) * δ)
      - ((((a' - m : ℤ) : ℝ)) * δ + ((c₁ : ℝ) * δ) * ((b : ℝ) * δ))
      = δ * (((c : ℝ) * b₁ * δ - ⌊(c : ℝ) * b₁ * δ⌋) - ((c : ℝ) * b₂ * δ - ⌊(c : ℝ) * b₂ * δ⌋)
        - ((c₂ : ℝ) * b * δ - ⌊(c₂ : ℝ) * b * δ⌋)) := by
    push_cast
    linear_combination δ * hcell' + δ * hm'
  rw [key, abs_mul, abs_of_pos hδ]
  have : |((c : ℝ) * b₁ * δ - ⌊(c : ℝ) * b₁ * δ⌋) - ((c : ℝ) * b₂ * δ - ⌊(c : ℝ) * b₂ * δ⌋)
        - ((c₂ : ℝ) * b * δ - ⌊(c₂ : ℝ) * b * δ⌋)| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith
  push_cast
  calc _ ≤ δ * 2 := mul_le_mul_of_nonneg_left this hδ.le
    _ = _ := by ring

private theorem abc_projection_upper {δ L : ℝ} {B C : Finset ℤ}
    {G : ℤ → Finset (ℤ × ℤ)} (hδ : 0 < δ) {q : ℤ × ℤ × ℤ × ℤ} (m : ℤ)
    (hsmall : (((G q.2.2.1).image (abcCellIdx (abcOff δ) q.2.2.1)).card : ℝ) < L) :
    (deltaCount δ (os37Form δ q ''
      ↑(((abcZ B C G (abcOff δ)).filter
        fun z => abcQ z = q ∧ abcM (abcOff δ) z = m).image (fun z => z.1))) : ℝ) <
      5 * L := by
  classical
  set F' := (abcZ B C G (abcOff δ)).filter
    fun z => abcQ z = q ∧ abcM (abcOff δ) z = m
  set Q := F'.image fun z => z.1
  set Y := (fun p : ℤ × ℤ => (((p.1 - m : ℤ) : ℝ) * δ + ((q.2.2.1 : ℝ) * δ) * ((p.2 : ℝ) * δ))) ''
    ↑(G q.2.2.1) with hYdef
  have hYcells := deltaCells_abcShift hδ q.2.2.1 m (G q.2.2.1)
  have hYfin : (deltaCells δ Y).Finite := by rw [hYcells]; exact finite_toSet _
  have hYcount : (deltaCount δ Y : ℝ) < L := by
    rw [deltaCount, hYcells, Set.ncard_coe_finset]
    exact lt_of_le_of_lt (by exact_mod_cast card_image_le) hsmall
  have hnear : ∀ y' ∈ os37Form δ q '' ↑Q, ∃ y ∈ Y, |y' - y| ≤ ((2 : ℕ) : ℝ) * δ := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := mem_image.1 (mem_coe.1 hw)
    have hz' := mem_filter.1 (show z ∈ (abcZ B C G (abcOff δ)).filter
      (fun z => abcQ z = q ∧ abcM (abcOff δ) z = m) from hz)
    obtain ⟨hzZ, hzq, hzm⟩ := And.intro hz'.1 hz'.2
    rw [mem_abcZ] at hzZ
    obtain ⟨-, ⟨-, hcell⟩, ⟨-, hp'⟩, -⟩ := hzZ
    rcases z with ⟨⟨c, b⟩, ⟨⟨⟨a, b₁⟩, ⟨a', b₂⟩⟩, ⟨c₁, c₂⟩⟩⟩
    simp only [abcQ] at hzq
    subst hzq
    simp only [abcM] at hzm
    simp only [abcCellIdx] at hcell
    refine ⟨_, ⟨(a', b), hp', rfl⟩, ?_⟩
    simp only [os37Form]
    exact abc_floor_error_le hδ hcell hzm
  have hup := deltaCount_le_of_near hδ hYfin hnear
  calc (deltaCount δ (os37Form δ q '' ↑Q) : ℝ) ≤
      (2 * ((2 : ℕ) : ℝ) + 1) * deltaCount δ Y := hup
    _ < (2 * ((2 : ℕ) : ℝ) + 1) * L := by gcongr
    _ = 5 * L := by norm_num

/-! ### Expansion from the good configurations of Proposition 3.7 -/

private theorem abc_expansion_from_configurations {δ χ ε σ : ℝ} {A B C : Finset ℤ}
    {Good : Finset (ℤ × ℤ × ℤ × ℤ)} (hδ : 0 < δ)
    (hBne : B.Nonempty) (hCne : C.Nonempty)
    (hε5 : δ ^ ε ≤ δ ^ (5 * χ) / 2)
    (hε6 : δ ^ ε ≤ δ ^ (6 * χ) / 2)
    (hgap : 5 * (δ ^ (-χ) * A.card) ≤ δ ^ (-σ))
    (hGoodsub : Good ⊆ B ×ˢ B ×ˢ C ×ˢ C)
    (hGoodcard : ((((B ×ˢ B ×ˢ C ×ˢ C) \ Good).card : ℝ) ≤
      δ ^ ε * (B.card * B.card * C.card * C.card)))
    (hGood : ∀ q ∈ Good, ∀ Q ⊆ C ×ˢ B, δ ^ ε * ((C ×ˢ B).card : ℝ) ≤ Q.card →
      δ ^ (-σ) ≤ deltaCount δ (os37Form δ q '' ↑Q)) :
    ∃ c ∈ C, ∀ G ⊆ A ×ˢ B, δ ^ χ * (A.card * B.card) ≤ G.card →
      δ ^ (-χ) * A.card ≤ deltaCount δ (abcProj δ c G) := by
  classical
  by_contra hcon
  push Not at hcon
  choose! G hGsub hGcard hGcnt using hcon
  have hcellL : ∀ c ∈ C, (((G c).image (abcCellIdx (abcOff δ) c)).card : ℝ) <
      δ ^ (-χ) * A.card := fun c hc => by
    rw [← deltaCount_abcProj hδ]
    exact hGcnt c hc
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hCne.card_pos
  obtain ⟨c₀, hc₀⟩ := hCne
  have hApos : (0 : ℝ) < A.card := by
    have h0 : 0 < δ ^ (-χ) * (A.card : ℝ) :=
      (Nat.cast_nonneg _).trans_lt (hcellL c₀ hc₀)
    exact pos_of_mul_pos_right h0 (Real.rpow_pos_of_pos hδ _).le
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hBne.card_pos
  have hZ := abc_configuration_count_lower hδ hGsub hGcard hcellL hApos hBpos hCpos
  have hZg := abc_good_tuple_count hε5 hGsub hGoodcard hZ
  obtain ⟨q, hq, hqF⟩ :=
    abc_choose_configuration hδ hApos hBpos hCpos hGoodsub hZg
  obtain ⟨-, -, hqC₁, hqC₂⟩ :
      q.1 ∈ B ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ C ∧ q.2.2.2 ∈ C := by
    simpa only [mem_product] using hGoodsub hq
  obtain ⟨m, hm⟩ := abc_choose_cell hδ hApos hBpos hCpos hcellL hqC₂ hqF
  let Q := ((abcZ B C G (abcOff δ)).filter
    fun z => abcQ z = q ∧ abcM (abcOff δ) z = m).image (fun z => z.1)
  have hQsub : Q ⊆ C ×ˢ B := abc_projection_subset (δ := δ) (G := G) q m
  have hQbig : δ ^ ε * ((C ×ˢ B).card : ℝ) ≤ Q.card :=
    abc_projection_density hε6 hm
  have hlow := hGood q hq Q hQsub hQbig
  have hup : (deltaCount δ (os37Form δ q '' ↑Q) : ℝ) <
      5 * (δ ^ (-χ) * A.card) :=
    abc_projection_upper (B := B) (C := C) hδ m (hcellL _ hqC₁)
  exact (not_lt_of_ge hlow) (hup.trans_le hgap)

private theorem abc_rpow_half_le {δ ε t : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ2 : δ ^ (ε / 2) ≤ (2 : ℝ)⁻¹)
    (ht : t ≤ ε / 2) :
    δ ^ ε ≤ δ ^ t / 2 := by
  have hm : δ ^ (ε / 2) ≤ δ ^ t :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 ht
  have hpow : δ ^ ε = δ ^ (ε / 2) * δ ^ (ε / 2) := by
    rw [← Real.rpow_add hδ, show ε / 2 + ε / 2 = ε by ring]
  calc
    δ ^ ε = δ ^ (ε / 2) * δ ^ (ε / 2) := hpow
    _ ≤ (2 : ℝ)⁻¹ * δ ^ t :=
      mul_le_mul hδ2 hm (Real.rpow_nonneg hδ.le _) (by norm_num)
    _ = δ ^ t / 2 := by ring

private theorem abc_five_cell_bound {δ α σ χ a : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hχσ : χ ≤ (σ - α) / 2) (hδ5 : δ ^ ((σ - α) / 2) ≤ (5 : ℝ)⁻¹)
    (ha : a ≤ δ ^ (-α)) :
    5 * (δ ^ (-χ) * a) ≤ δ ^ (-σ) := by
  have he : δ ^ (-χ) * δ ^ (-α) = δ ^ (σ - α - χ) * δ ^ (-σ) := by
    rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
    congr 1
    ring
  have hm : δ ^ (σ - α - χ) ≤ δ ^ ((σ - α) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  calc 5 * (δ ^ (-χ) * a) ≤ 5 * (δ ^ (-χ) * δ ^ (-α)) := by gcongr
    _ = 5 * (δ ^ (σ - α - χ) * δ ^ (-σ)) := by rw [he]
    _ ≤ 5 * (δ ^ ((σ - α) / 2) * δ ^ (-σ)) := by gcongr
    _ ≤ 5 * ((5 : ℝ)⁻¹ * δ ^ (-σ)) := by gcongr
    _ = δ ^ (-σ) := by ring

/-! ### The theorem -/

/-- **Orponen–Shmerkin, Theorem 1.7**, strong form (1.8): under the stated size
and relative non-concentration bounds, there exists a single dilation `c ∈ C`
for which every sufficiently dense `G ⊆ A × B` has at least `δ^{-χ} |A|`
occupied half-open mesh cells in its ABC projection. The support of `A` is
unrestricted on the mesh, and the supports of `B` and `C` are enlarged to
`δℤ ∩ [−2, 2]`. The proof uses Proposition 3.7 and configuration counting. -/
theorem os_thm_17 {α β γ : ℝ} (hβ : 0 < β) (hβα : β ≤ α) (hα1 : α < 1) (hγ : α - β < γ) (hγ1 : γ ≤ 1) :
    ∃ χ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ → ∀ {A B C : Finset ℤ},
      (A.card : ℝ) ≤ δ ^ (-α) → IsDeltaSetZ δ β (δ ^ (-χ)) B → IsDeltaSetZ δ γ (δ ^ (-χ)) C →
      (∀ k ∈ B, |(k : ℝ) * δ| ≤ 2) → (∀ k ∈ C, |(k : ℝ) * δ| ≤ 2) →
      ∃ c ∈ C, ∀ G ⊆ A ×ˢ B, δ ^ χ * (A.card * B.card) ≤ G.card →
        δ ^ (-χ) * A.card ≤ deltaCount δ (abcProj δ c G) := by
  set σ := (α + min (β + γ) 1) / 2 with hσdef
  have hmα : α < min (β + γ) 1 := lt_min (by linarith) hα1
  have hσα : 0 < σ - α := by rw [hσdef]; linarith
  have hσst : σ < min (β + γ) 1 := by rw [hσdef]; linarith
  have hσ0 : 0 ≤ σ := by linarith
  have hγ0 : 0 < γ := by linarith
  obtain ⟨ε, hε, δ₁, hδ₁, h37⟩ := os_prop_37 hβ (by linarith) hγ0 hγ1 hσ0 hσst
  set χ := min (ε / 12) ((σ - α) / 2) with hχdef
  have hχ : 0 < χ := lt_min (by linarith) (by linarith)
  have hχε : χ ≤ ε / 12 := min_le_left _ _
  have hχσ : χ ≤ (σ - α) / 2 := min_le_right _ _
  refine ⟨χ, hχ, min δ₁ (min ((2 : ℝ) ^ (-1 / (ε / 2))) ((5 : ℝ) ^ (-1 / ((σ - α) / 2)))),
    lt_min hδ₁ (lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)), ?_⟩
  intro δ hδ hδ0 A B C hA hB hC hBb hCb
  classical
  have hδδ₁ : δ ≤ δ₁ := hδ0.trans (min_le_left _ _)
  have hδ2 : δ ^ (ε / 2) ≤ 2⁻¹ :=
    rpow_le_inv_of_le_rpow hδ (by linarith) (by norm_num) (hδ0.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ5 : δ ^ ((σ - α) / 2) ≤ 5⁻¹ :=
    rpow_le_inv_of_le_rpow hδ (by linarith) (by norm_num) (hδ0.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ1 : δ ≤ 1 := by
    by_contra h
    push Not at h
    have : 1 < δ ^ (ε / 2) := Real.one_lt_rpow h (by linarith)
    linarith
  -- powers of `δ`
  have hpos : ∀ x : ℝ, 0 < δ ^ x := fun x => Real.rpow_pos_of_pos hδ x
  have hmono : ∀ x y : ℝ, x ≤ y → δ ^ y ≤ δ ^ x := fun x y h => Real.rpow_le_rpow_of_exponent_ge hδ hδ1 h
  have hχε' : δ ^ (-χ) ≤ δ ^ (-ε) := hmono _ _ (by linarith)
  have hP : IsDeltaSetZ2 δ (β + γ) (δ ^ (-ε)) (C ×ˢ B) := by
    have := (hC.prod hδ hB (hpos _).le).mono_const hδ (C' := δ ^ (-ε)) (by
      rw [← Real.rpow_add hδ]; exact hmono _ _ (by linarith))
    rwa [add_comm γ β] at this
  have hPb : ∀ a ∈ C ×ˢ B, |(a.1 : ℝ) * δ| ≤ 2 ∧ |(a.2 : ℝ) * δ| ≤ 2 := fun a ha =>
    ⟨hCb _ (mem_product.1 ha).1, hBb _ (mem_product.1 ha).2⟩
  obtain ⟨Good, hGoodsub, hGoodcard, hGood⟩ := h37 hδ hδδ₁ (hB.mono_const hδ hχε') (hB.mono_const hδ hχε')
    (hC.mono_const hδ hχε') (hC.mono_const hδ hχε') hP hBb hBb hCb hCb hPb
  have hε5 : δ ^ ε ≤ δ ^ (5 * χ) / 2 :=
    abc_rpow_half_le hδ hδ1 hδ2 (by linarith only [hχε, hε])
  have hε6 : δ ^ ε ≤ δ ^ (6 * χ) / 2 :=
    abc_rpow_half_le hδ hδ1 hδ2 (by linarith only [hχε])
  have hgap : 5 * (δ ^ (-χ) * A.card) ≤ δ ^ (-σ) :=
    abc_five_cell_bound hδ hδ1 hχσ hδ5 hA
  exact abc_expansion_from_configurations hδ hB.1 hC.1 hε5 hε6 hgap
    hGoodsub hGoodcard hGood

end Kolmogorov.PointToSet
