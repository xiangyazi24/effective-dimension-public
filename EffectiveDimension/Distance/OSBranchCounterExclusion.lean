/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSKBounds
import EffectiveDimension.Distance.OSKNumeric
import EffectiveDimension.Distance.OSProp434Push

/-!
# Orponen–Shmerkin 2301.10199, §4.5–4.10: exclusion of a branch counter-configuration

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, the contradiction following
Proposition 4.34 (§4.5–4.10, text l. 1500–2187, including (4.90)–(4.94)
and the final application of the ABC theorem).

`os_branch_counter_false` conditionally rules out `OSBranchCounter` (Notation 4.49)
at all sufficiently large scales `δ = 2^{-2h}`. The projection hypothesis `hP` at
width `ωL + 1` supplies `ε` from Theorem 4.21; with the widths and parameters fixed,
`κ` is chosen using this `ε` and the strict exponent gaps. The ABC sum-product
estimate enters through `hABC` (the conclusion of `os_thm_17`), so its exponents
`α, β, γ, χ` precede the choices of `κ` and `h₀`. The large-scale threshold `h₀`
also uses the Theorem 4.21 cutoff, the ABC cutoff `δ₀`, and `ω'`.

The proof follows the paper:
* the Theorem 4.21 refinement in §4.6, (4.51)–(4.52): fewer than half of the slopes
  carry weight `> δ^ε` of local high multiplicity;
* using the coarse-branch condition from Proposition 4.34(a) in §4.5, select the
  good part of a branch in which more than half of its slopes are good. After
  rescaling and translation this is a `(Δ, s - ζ, 2C)`-set at `Δ = 2^{-h}`;
* the retained sets `K_θ = oskK` of §4.6, (4.53)–(4.54), their geometric bounds
  (`OSKBounds`), and the contradiction `osk_contra` in §4.8–4.10 using the
  numerical inequalities of `osk_numeric`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- **Proposition 4.34(a), §4.5, and the good-slope refinement of §4.6**:
Assume each occupied coarse branch satisfies the stated delta-set bound, and
`Eg ⊆ E` is a strict majority (that is, `E.card < 2 * Eg.card`). Specifically,
the renormalized original branches are `(Δ, s, C₀)`-sets at `Δ = 2^{-h}`.
Then there is a coarse branch whose nonempty good part, translated and rescaled
at `Δ`, is a `(Δ, s, 2C₀)`-set. The conclusion concerns the good subset of
that branch. -/
theorem osk_good_branch {E Eg : Finset ℤ} {h : ℕ} {s C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hbr : ∀ R ∈ E.image (· / 2 ^ h), IsDeltaSetZ ((2 : ℝ) ^ (-(h : ℝ))) s C₀
      ((E.filter (· / 2 ^ h = R)).image (· - R * 2 ^ h)))
    (hEg : Eg ⊆ E) (hcard : (E.card : ℝ) < 2 * Eg.card) :
    ∃ R : ℤ, (Eg.filter (· / 2 ^ h = R)).Nonempty ∧
      IsDeltaSetZ ((2 : ℝ) ^ (-(h : ℝ))) s (C₀ * 2)
        ((Eg.filter (· / 2 ^ h = R)).image (· - R * 2 ^ h)) := by
  classical
  set T := E.image (· / (2 : ℤ) ^ h)
  have hE : (E.card : ℝ) = ∑ R ∈ T, ((E.filter (· / 2 ^ h = R)).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := (· / (2 : ℤ) ^ h)) (t := T) fun k hk =>
      mem_image_of_mem _ hk]
    push_cast; rfl
  have hEg' : (Eg.card : ℝ) = ∑ R ∈ T, ((Eg.filter (· / 2 ^ h = R)).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := (· / (2 : ℤ) ^ h)) (t := T) fun k hk =>
      mem_image_of_mem _ (hEg hk)]
    push_cast; rfl
  obtain ⟨R, hRT, hR⟩ : ∃ R ∈ T, ((E.filter (· / 2 ^ h = R)).card : ℝ) <
      2 * (Eg.filter (· / 2 ^ h = R)).card := by
    by_contra hc
    push Not at hc
    have : 2 * (Eg.card : ℝ) ≤ E.card := by
      rw [hE, hEg', mul_sum]; exact sum_le_sum hc
    linarith
  have hsub : Eg.filter (· / 2 ^ h = R) ⊆ E.filter (· / 2 ^ h = R) :=
    filter_subset_filter _ hEg
  have hne : (Eg.filter (· / 2 ^ h = R)).Nonempty := by
    rw [← card_pos]; by_contra h0; push Not at h0
    have : (Eg.filter (· / 2 ^ h = R)).card = 0 := by omega
    rw [this] at hR; push_cast at hR
    linarith [(Nat.cast_nonneg (E.filter (· / 2 ^ h = R)).card : (0 : ℝ) ≤ _)]
  refine ⟨R, hne, (hbr R hRT).subset_dense (by positivity) hC₀ (image_subset_image hsub)
    (hne.image _) ?_⟩
  rw [card_image_of_injective _ (sub_left_injective (b := R * 2 ^ h)),
    card_image_of_injective _ (sub_left_injective (b := R * 2 ^ h))]
  linarith

/-- **§4.6, (4.53)–(4.54), using (4.50) and (4.52)**:
for nonnegative weights, the mass of `K_θ` is at least the unit-square
high-multiplicity mass minus the unit-square local-high-multiplicity mass. -/
theorem osk_K_weight {ω' ωL : ℝ} {N : ℕ} {σ M : ℝ} {j₀ : ℕ} {l : ℝ} {P : Finset (ℤ × ℤ)}
    {w : ℤ × ℤ → ℝ} (hw : ∀ p, 0 ≤ w p) :
    osUnitMass N (osHigh ω' N N N l M P) w ≤
      ∑ p ∈ oskK ω' ωL N σ M j₀ l P, w p + osUnitMass N (osLocHigh ωL N σ j₀ l P) w := by
  classical
  unfold osUnitMass
  set A := oskK ω' ωL N σ M j₀ l P
  set B := (osLocHigh ωL N σ j₀ l P).filter fun p => osAnc 0 N p = (0, 0)
  have hsub : (osHigh ω' N N N l M P).filter (fun p => osAnc 0 N p = (0, 0)) ⊆ A ∪ B := by
    intro p hp
    obtain ⟨hpH, hp0⟩ := mem_filter.1 hp
    by_cases hL : p ∈ osLocHigh ωL N σ j₀ l P
    · exact mem_union_right _ (mem_filter.2 ⟨hL, hp0⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_sdiff.2 ⟨hpH, hL⟩, hp0⟩)
  refine (sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hw p).trans ?_
  have := sum_union_inter (s₁ := A) (s₂ := B) (f := w)
  have h0 : 0 ≤ ∑ p ∈ A ∩ B, w p := sum_nonneg fun p _ => hw p
  linarith

/-- A dense-subset hitting property forces a strict majority of good slopes.
This is the local-high-multiplicity refinement using Theorem 4.21 in
Orponen–Shmerkin, 2301.10199, §4.6, (4.51)–(4.52), after Notation 4.49. -/
private theorem osk_majority_of_dense_hit {δ s C C' : ℝ} {E : Finset ℤ}
    (good : ℤ → Prop) [DecidablePred good]
    (hδ : 0 < δ) (hC : 0 ≤ C) (hE : IsDeltaSetZ δ s C E)
    (hCC' : C * 2 ≤ C')
    (hhit : ∀ Eb : Finset ℤ, Eb ⊆ E → IsDeltaSetZ δ s C' Eb →
      ∃ k ∈ Eb, good k) :
    (E.card : ℝ) < 2 * (E.filter good).card := by
  by_contra hc
  push Not at hc
  set Eb := E.filter fun k => ¬ good k with hEb
  have hsum := card_filter_add_card_filter_not (s := E) good
  rw [← hEb] at hsum
  have hsum' : ((E.filter good).card : ℝ) + Eb.card = E.card := by
    exact_mod_cast hsum
  have hEpos : (0 : ℝ) < E.card := by exact_mod_cast card_pos.2 hE.1
  have hEb2 : (E.card : ℝ) ≤ 2 * Eb.card := by linarith only [hc, hsum']
  have hEbne : Eb.Nonempty := card_pos.1
    (by exact_mod_cast (by linarith only [hEb2, hEpos] : (0 : ℝ) < Eb.card))
  have hsub : Eb ⊆ E := filter_subset _ _
  have hEbδ := (hE.subset_dense hδ hC hsub hEbne hEb2).mono_const hδ hCC'
  obtain ⟨k, hk, hg⟩ := hhit Eb hsub hEbδ
  exact (mem_filter.1 hk).2 hg

/-- Orponen–Shmerkin, 2301.10199, Proposition 4.34(a), §4.5, and the
good-slope refinement of §4.6: using the stated coarse-branch bound and
strict good-slope majority, the proof constructs `F` as the good part of a
single quotient fibre, not necessarily the whole original branch. The
existential statement certifies only that `F ⊆ Eg`, that `F` is nonempty,
that its pairwise integer distances are strictly less than `2^h`, and that
every integer translate is a `(Δ, γ, 2C₀)`-set at `Δ = 2^{-h}`. It does not
certify containment in one fixed dyadic branch. -/
private theorem osk_select_good_branch {E Eg : Finset ℤ} {h : ℕ} {s' γ C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hγ : γ ≤ s')
    (hbr : ∀ R ∈ E.image (· / 2 ^ h), IsDeltaSetZ ((2 : ℝ) ^ (-(h : ℝ))) s' C₀
      ((E.filter (· / 2 ^ h = R)).image (· - R * 2 ^ h)))
    (hEg : Eg ⊆ E) (hcard : (E.card : ℝ) < 2 * Eg.card) :
    ∃ F ⊆ Eg, F.Nonempty ∧
      (∀ k ∈ F, ∀ k' ∈ F, |k - k'| < 2 ^ h) ∧
      ∀ d : ℤ, IsDeltaSetZ ((2 : ℝ) ^ (-(h : ℝ))) γ (C₀ * 2) (F.image (· + d)) := by
  classical
  obtain ⟨R, hFne, hFδ0⟩ := osk_good_branch hC₀ hbr hEg hcard
  let F := Eg.filter (· / 2 ^ h = R)
  refine ⟨F, filter_subset _ _, hFne, ?_, ?_⟩
  · intro k hk k' hk'
    exact osk_abs_sub_lt_of_ediv_eq (by positivity)
      ((mem_filter.1 hk).2.trans (mem_filter.1 hk').2.symm)
  · intro d
    have e : (F.image (· - R * 2 ^ h)).image (· + (d + R * 2 ^ h)) =
        F.image (· + d) := by
      rw [image_image]; congr 1; funext x; simp only [Function.comp]; ring
    rw [← e]
    exact (hFδ0.translate _).mono_exp (by positivity) (by positivity) hγ

/-- The tube estimate of Lemma 4.61 and (4.79) with the named upper
bound on the number of occupied fine bins. The factor M is divided out
and the two summands are bounded by a common power of two. -/
private theorem osk_tube_bins_card_bound
    {ω' ωL σ M δ t C₀ NA : ℝ} {h j₀ : ℕ} {P Bc : Finset (ℤ × ℤ)}
    {k k' m : ℤ}
    (hω' : 0 ≤ ω') (hωL : 8 ≤ ωL) (hσ0 : 0 ≤ σ)
    (hlarge : ω' + 15 ≤ (2 : ℝ) ^ h) (hC₀0 : 0 ≤ C₀)
    (hR : OSRegW (2 * h) t C₀ P) (hj₀h : j₀ ≤ h)
    (hδ0 : 0 < δ) (hδN : δ * 2 ^ (2 * h) = 1) (hM0 : 0 < M)
    (hNA : NA = (2 * ω' + 2) * (8 + 2 * (2 : ℝ) ^ (t * 5)) *
      (2 : ℝ) ^ (σ * (h : ℝ)) * (C₀ * (2 : ℝ) ^ (t * (h : ℝ))) / M)
    (hk : 0 ≤ k ∧ k < 2 ^ (2 * h)) (hk' : 0 ≤ k' ∧ k' < 2 ^ (2 * h))
    (hkk : |k' - k| ≤ 2 ^ h)
    (hBm : ∀ B ∈ Bc, ⌊osPi ((k : ℝ) * δ) B⌋ = m) :
    ((osBins ((k' : ℝ) * δ)
      ((oskK ω' ωL (2 * h) σ M j₀ ((k' : ℝ) * δ) P).filter
        fun p => osAnc h (2 * h) p ∈ Bc)).card : ℝ) ≤ NA := by
  classical
  have hNh : h + h = 2 * h := by omega
  have h1 := osk_tube_bins (N := 2 * h) (t := t) (P := P) (ω' := ω') (ωL := ωL)
    (σ := σ) (M := M) (j₀ := j₀) hNh hω' (by linarith only [hlarge]) hωL
    (by exact_mod_cast (show (15 : ℝ) ≤ 2 ^ h by linarith only [hlarge, hω']))
    hC₀0 hR hj₀h hδ0 hδN hk hk' hkk hBm
  have e5 : (2 : ℝ) ^ (t * ((5 : ℕ) : ℝ)) = 2 ^ (t * 5) := by norm_num
  rw [e5] at h1
  rw [hNA, le_div_iff₀ hM0]
  refine h1.trans ?_
  have hσh : (1 : ℝ) ≤ 2 ^ (σ * (h : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have ht5 : (0 : ℝ) ≤ 2 ^ (t * 5) := by positivity
  have hprod := mul_nonneg (sub_nonneg.mpr hσh) ht5
  have h2 : (8 * (2 : ℝ) ^ (σ * h) + 2 * 2 ^ (t * 5)) ≤
      (8 + 2 * 2 ^ (t * 5)) * 2 ^ (σ * h) := by
    nlinarith only [hprod]
  have h3 : (0 : ℝ) ≤ C₀ * 2 ^ (t * (h : ℝ)) := by positivity
  have h4 : (0 : ℝ) ≤ 2 * ω' + 2 := by linarith only [hω']
  calc (2 * ω' + 2) * ((8 * (2 : ℝ) ^ (σ * h) + 2 * 2 ^ (t * 5)) *
        (C₀ * 2 ^ (t * h)))
      ≤ (2 * ω' + 2) * (((8 + 2 * 2 ^ (t * 5)) * 2 ^ (σ * h)) *
        (C₀ * 2 ^ (t * h))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h3) h4
    _ = _ := by ring

/-- Fine and coarse dyadic scale identities used in §4.5–4.10 of
Orponen–Shmerkin, 2301.10199. -/
private theorem osk_dyadic_scale_relations (h : ℕ) {δ Δ : ℝ}
    (hδ : δ = (2 : ℝ) ^ (-((2 * h : ℕ) : ℝ)))
    (hΔ : Δ = (2 : ℝ) ^ (-(h : ℝ))) :
    δ * 2 ^ (2 * h) = 1 ∧ Δ * 2 ^ h = 1 ∧ Δ = δ * 2 ^ (2 * h - h) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hδ]
    simpa [Int.cast_pow] using
      (two_rpow_neg_mul_two_pow (m := 0) (n := 2 * h) (Nat.zero_le _))
  · rw [hΔ]
    simp
  · rw [hδ, hΔ]
    simpa [Int.cast_pow] using
      (two_rpow_neg_mul_two_pow (m := h) (n := 2 * h) (by omega)).symm

/-- The retained mass after subtracting local high multiplicity is at
least `lam` if the original high-multiplicity mass exceeds twice `lam` and
the local high-multiplicity mass is at most `lam`, as in §4.6, (4.53)–(4.54). -/
private theorem osk_retained_mass {ω' ωL : ℝ} {N : ℕ} {σ M lam : ℝ}
    {j₀ : ℕ} {l : ℝ} {P : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ}
    (hw : ∀ p, 0 ≤ w p)
    (hh : 2 * lam < osUnitMass N (osHigh ω' N N N l M P) w)
    (hl : osUnitMass N (osLocHigh ωL N σ j₀ l P) w ≤ lam) :
    lam ≤ ∑ p ∈ oskK ω' ωL N σ M j₀ l P, w p := by
  have h := osk_K_weight (ω' := ω') (ωL := ωL) (N := N) (σ := σ)
    (M := M) (j₀ := j₀) (l := l) (P := P) hw
  linarith only [h, hh, hl]

/-- The geometric part of the branch contradiction in Orponen–Shmerkin,
2301.10199, §4.6–4.10: given the stated branch geometry (nonemptiness,
diameter, slope range, and delta-set bounds for translates) and the dyadic
scale identities, derive the remaining cell and bin estimates from the
regularity hypotheses and the retained sets with their mass lower bounds.
Together these supply the geometric inputs to `osk_contra`. The ABC estimate
and the five numerical bounds are separate hypotheses. -/
private theorem osk_contra_of_good_branch
    {h j₀ : ℕ} {ω' ωL σ t C₀ M δ Δ lam D Q Wc Mc Nb NA G α β γ χ : ℝ}
    {P : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ} {F : Finset ℤ}
    (hω' : 0 ≤ ω') (hωL : 8 ≤ ωL) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hβσ : β ≤ σ) (h2h₃ : ω' + 15 ≤ (2 : ℝ) ^ h)
    (hC₀pos : 0 < C₀) (hM0 : 0 < M) (hlam0 : 0 < lam)
    (hj₀h : j₀ ≤ h) (hδ0 : 0 < δ)
    (hδN : δ * 2 ^ (2 * h) = 1) (hΔh : Δ * 2 ^ h = 1)
    (hΔδ : Δ = δ * 2 ^ (2 * h - h))
    (hF : OSFrostW (2 * h) t C₀ P w) (hR : OSRegW (2 * h) t C₀ P)
    (hFne : F.Nonempty)
    (hFc : ∀ k ∈ F, ∀ k' ∈ F, |k - k'| < 2 ^ h)
    (hEr : ∀ k ∈ F, 0 ≤ k ∧ k < 2 ^ (2 * h))
    (hKmass : ∀ k ∈ F, lam ≤
      ∑ p ∈ oskK ω' ωL (2 * h) σ M j₀ ((k : ℝ) * δ) P, w p)
    (hFδ : ∀ d : ℤ, IsDeltaSetZ Δ γ (C₀ * 2) (F.image (· + d)))
    (hD : D = C₀ * (2 : ℝ) ^ (t * (h : ℝ)))
    (hQ : Q = 4 * (2 : ℝ) ^ (σ * (h : ℝ)) *
      (C₀ * (2 : ℝ) ^ (-(t * ((2 * h : ℕ) : ℝ)))))
    (hWc : Wc = C₀ * (2 : ℝ) ^ (-(t * (h : ℝ))))
    (hMc : Mc = 4 * (2 : ℝ) ^ (σ * (h : ℝ)))
    (hNb : Nb = (2 * ω' + 2) * (C₀ * (2 : ℝ) ^ (t * ((2 * h + 1 : ℕ) : ℝ))) / M)
    (hNA : NA = (2 * ω' + 2) * (8 + 2 * (2 : ℝ) ^ (t * 5)) *
      (2 : ℝ) ^ (σ * (h : ℝ)) * (C₀ * (2 : ℝ) ^ (t * (h : ℝ))) / M)
    (hG : G = lam ^ 2 / (4 * C₀) * (lam ^ 2 / (4 * C₀) / (2 * D * Q)) / (6 * Nb))
    (hABC : ∀ {A B C : Finset ℤ}, (A.card : ℝ) ≤ Δ ^ (-α) → IsDeltaSetZ Δ β (Δ ^ (-χ)) B →
      IsDeltaSetZ Δ γ (Δ ^ (-χ)) C → (∀ k ∈ B, |(k : ℝ) * Δ| ≤ 2) →
      (∀ k ∈ C, |(k : ℝ) * Δ| ≤ 2) → ∃ c ∈ C, ∀ G ⊆ A ×ˢ B, Δ ^ χ * (A.card * B.card) ≤ G.card →
        Δ ^ (-χ) * A.card ≤ deltaCount Δ (abcProj Δ c G))
    (hbA : NA ≤ Δ ^ (-α))
    (hbB : 24 * 2 ^ j₀ * 2 ^ (σ * h) / (G / 2 / Wc) ≤ Δ ^ (-χ))
    (hbC : (C₀ * 2) * (2 * (Mc * Wc) / G) ≤ Δ ^ (-χ))
    (hbG : Δ ^ χ * (NA * Mc) ≤ G / 2 / (2 * Mc * Q) * (G / 2 / (2 * NA * Q)))
    (hbF : 4 * NA < Δ ^ (-χ) * (G / 2 / (2 * Mc * Q))) : False := by
  classical
  have hC₀0 : 0 ≤ C₀ := hC₀pos.le
  have hkr : ∀ k ∈ F, 0 ≤ (k : ℝ) * δ ∧ (k : ℝ) * δ < 1 := by
    intro k hk
    obtain ⟨h0, h1⟩ := hEr k hk
    have h0' : (0 : ℝ) ≤ k := by exact_mod_cast h0
    have h1' : (k : ℝ) < (2 : ℝ) ^ (2 * h) := by exact_mod_cast h1
    refine ⟨mul_nonneg h0' hδ0.le, ?_⟩
    calc (k : ℝ) * δ < (2 : ℝ) ^ (2 * h) * δ := mul_lt_mul_of_pos_right h1' hδ0
      _ = 1 := by rw [mul_comm ((2 : ℝ) ^ (2 * h)) δ, hδN]
  let K : ℤ → Finset (ℤ × ℤ) := fun k => oskK ω' ωL (2 * h) σ M j₀ ((k : ℝ) * δ) P
  have hw : ∀ p, 0 ≤ w p := hF.1
  have hωL1 : (1 : ℝ) ≤ ωL := by linarith only [hωL]
  have hhN : h ≤ 2 * h := by omega
  have hNh : h + h = 2 * h := by omega
  have hKP : ∀ k ∈ F, K k ⊆ P := fun k _ => oskK_subset
  have hKX : ∀ k ∈ F, K k ⊆ P.filter fun p => osAnc 0 (2 * h) p = (0, 0) := fun k _ p hp =>
    mem_filter.2 ⟨oskK_subset hp, (mem_filter.1 hp).2⟩
  have hU : ∀ k ∈ F, ∀ p ∈ K k, (0 ≤ p.1 ∧ p.1 < 2 ^ (2 * h)) ∧ (0 ≤ p.2 ∧ p.2 < 2 ^ (2 * h)) :=
    fun k _ p hp => oskK_unit hp
  have hK : ∀ k ∈ F, lam ≤ ∑ p ∈ K k, w p := hKmass
  have hDc : ∀ k ∈ F, (((K k).image (osAnc h (2 * h))).card : ℝ) ≤ D := fun k _ => by
    rw [hD]; exact osk_card_cells hR hhN oskK_subset fun p hp => oskK_unit hp
  have hQc : ∀ k ∈ F, ∀ B, ∑ p ∈ (K k).filter (fun p => osAnc h (2 * h) p = B), w p ≤
      (osBins ((k : ℝ) * δ) ((K k).filter fun p => osAnc h (2 * h) p = B)).card * Q :=
    fun k _ B => by
      rw [hQ]
      exact sum_cell_le_bins hωL1 hNh hC₀0 hF oskK_subset
        (fun p hp => oskK_loc hp le_rfl hj₀h hhN) B
  have hNbc : ∀ k ∈ F, ((osBins ((k : ℝ) * δ) (K k)).card : ℝ) ≤ Nb := fun k _ => by
    rw [hNb, le_div_iff₀ hM0]
    exact card_bins_mul_le hω' hR (fun p hp => oskK_unit hp) fun p hp => oskK_high hp
  have hWcc : ∀ B, ∑ p ∈ P.filter (fun p => osAnc h (2 * h) p = B), w p ≤ Wc := fun B => by
    rw [hWc]; exact osk_cell_weight hF hhN B
  have hloc : ∀ k ∈ F, ∀ p ∈ K k, ∀ j : ℕ, j₀ ≤ j → j ≤ h →
      (osMult ωL (2 * h) h j ((k : ℝ) * δ) P p : ℝ) < 4 * 2 ^ (σ * j) :=
    fun k _ p hp j hj hjh => oskK_loc hp hhN hj hjh
  have hMcc : ∀ k ∈ F, ∀ p ∈ K k, (osMult ωL (2 * h) h h ((k : ℝ) * δ) P p : ℝ) ≤ Mc :=
    fun k _ p hp => by rw [hMc]; exact (oskK_loc hp hhN hj₀h le_rfl).le
  have hQbc : ∀ k ∈ F, ∀ k' ∈ F, ∀ B b, ∑ p ∈ ((K k ∩ K k').filter
      fun p => osAnc h (2 * h) p = B).filter (fun p => ⌊osPi ((k : ℝ) * δ) p⌋ = b), w p ≤ Q :=
    fun k _ k' _ B b => by
      rw [hQ]
      exact osk_bin_cell_weight hωL1 hC₀0 hF hNh (inter_subset_left.trans oskK_subset)
        (fun p hp => oskK_loc (mem_inter.1 hp).1 le_rfl hj₀h hhN) B b
  have hNAc : ∀ k ∈ F, ∀ k' ∈ F, ∀ Bc ⊆ (K k).image (osAnc h (2 * h)), ∀ m : ℤ,
      (∀ B ∈ Bc, ⌊osPi ((k : ℝ) * δ) B⌋ = m) →
      ((osBins ((k' : ℝ) * δ) ((K k').filter fun p => osAnc h (2 * h) p ∈ Bc)).card : ℝ) ≤ NA :=
    fun k hk k' hk' Bc _ m hBm =>
      osk_tube_bins_card_bound hω' hωL hσ0 h2h₃ hC₀0 hR hj₀h hδ0 hδN hM0 hNA
        (hEr k hk) (hEr k' hk') (hFc k' hk' k hk).le hBm
  exact osk_contra (N := 2 * h) (K := K) (P := P)
    (X := P.filter fun p => osAnc 0 (2 * h) p = (0, 0))
    (CU := C₀) (Qb := Q) (Cf := C₀ * 2)
    hhN hj₀h hδ0 hΔh hΔδ hFne hFc hkr hw hωL1 hσ0 hσ1 hlam0
    (by rw [hD]; positivity) (by rw [hQ]; positivity) (by rw [hNb]; positivity)
    (by rw [hWc]; positivity) (by rw [hMc]; positivity) (by rw [hNA]; positivity)
    (by rw [hQ]; positivity) (by positivity) hβσ hKP hKX hU (osk_unit_weight hF) hK hDc hQc hNbc
    hWcc hloc hMcc hQbc hNAc hFδ hABC hG hbA hbB hbC hbG hbF

/-- Orponen–Shmerkin, 2301.10199, §4.6–4.10: given the stated exponent gaps,
the sparse-slice estimate of Theorem 4.21 (`h421`), and the separate ABC
sum-product estimate (`hABC`), the branch counter-configuration is impossible
at all sufficiently large scales under the other stated hypotheses. The
threshold is independent of the finite configuration. -/
private theorem osk_counter_exclusion_of_exponent_bounds
    {ω' ωL s ζ σ σ' t κ ε η α β γ χ δ₀ : ℝ} {m₁ : ℕ}
    (hωL : 8 ≤ ωL) (hω' : 0 ≤ ω') (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hβσ : β ≤ σ) (hγ : γ ≤ s - ζ) (hδ₀ : 0 < δ₀)
    (hη0 : 0 < η) (hη2 : η ≤ 1 / 4)
    (hA : t - σ + 2 * (σ - σ') + 2 * κ < α)
    (hB : 2 * η + 2 * (σ - σ') + 20 * κ < χ)
    (hC : 2 * (σ - σ') + 22 * κ < χ)
    (hGgap : 8 * (σ - σ') + 44 * κ < χ)
    (hFgap : 4 * (σ - σ') + 22 * κ < χ)
    (hεgap : κ < ε)
    (h421 : ∀ n : ℕ, m₁ ≤ n → ∀ (P : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ)
      (E : Finset ℤ), OSFrostW n t ((2 : ℝ) ^ (ε * n)) P w →
      OSRegW n t ((2 : ℝ) ^ (ε * n)) P →
      (∀ k ∈ E, 0 ≤ k ∧ k < 2 ^ n) →
      IsDeltaSetZ ((2 : ℝ) ^ (-(n : ℝ))) s ((2 : ℝ) ^ (ε * n)) E →
      ∀ j₀ : ℕ, η * n ≤ j₀ →
      ∃ k ∈ E, osUnitMass n (osLocHigh ωL n σ j₀ (k * (2 : ℝ) ^ (-(n : ℝ))) P) w ≤
        (2 : ℝ) ^ (-(ε * n)))
    (hABC : ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ → ∀ {A B C : Finset ℤ}, (A.card : ℝ) ≤ δ ^ (-α) →
      IsDeltaSetZ δ β (δ ^ (-χ)) B → IsDeltaSetZ δ γ (δ ^ (-χ)) C →
      (∀ k ∈ B, |(k : ℝ) * δ| ≤ 2) → (∀ k ∈ C, |(k : ℝ) * δ| ≤ 2) →
      ∃ c ∈ C, ∀ G ⊆ A ×ˢ B, δ ^ χ * (A.card * B.card) ≤ G.card →
        δ ^ (-χ) * A.card ≤ deltaCount δ (abcProj δ c G)) :
    ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → ∀ (P : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ)
      (E : Finset ℤ), ¬ OSBranchCounter ω' s ζ σ' t κ h P w E := by
  classical
  obtain ⟨h₁, hnum⟩ := osk_numeric (κ := κ) (σ := σ) (σ' := σ') (t := t)
    (α := α) (χ := χ) (η := η) (ε := ε) hω' hA hB hC hGgap hFgap hεgap
  -- the scale
  obtain ⟨h₂, hh₂⟩ := exists_pow_lt_of_lt_one hδ₀ (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨h₃, hh₃⟩ := pow_unbounded_of_one_lt (ω' + 15) (by norm_num : (1 : ℝ) < 2)
  refine ⟨max (max h₁ h₂) (max h₃ m₁), fun h hh P w E hbc => ?_⟩
  simp only [max_le_iff] at hh
  obtain ⟨⟨hh₁, hh₂'⟩, hh₃', hm₁⟩ := hh
  obtain ⟨hF, hR, hEr, hEδ, hbr, hhigh⟩ := hbc
  have hNr : ((2 * h : ℕ) : ℝ) = 2 * h := by push_cast; ring
  set C₀ := (2 : ℝ) ^ (κ * ((2 * h : ℕ) : ℝ)) with hC₀
  set δ := (2 : ℝ) ^ (-((2 * h : ℕ) : ℝ)) with hδ
  set M := (2 : ℝ) ^ (σ' * ((2 * h : ℕ) : ℝ)) with hM
  set Δ := (2 : ℝ) ^ (-(h : ℝ)) with hΔ
  have hC₀pos : 0 < C₀ := by positivity
  have hC₀0 : 0 ≤ C₀ := hC₀pos.le
  have hδ0 : 0 < δ := by positivity
  have hM0 : 0 < M := by positivity
  have hΔ0 : 0 < Δ := by positivity
  obtain ⟨hδN, hΔh, hΔδ⟩ := osk_dyadic_scale_relations h hδ hΔ
  have hΔδ₀ : Δ ≤ δ₀ := by
    rw [hΔ, two_rpow_neg_natCast_eq]
    exact le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hh₂') hh₂.le
  have h2h₃ : ω' + 15 ≤ 2 ^ h :=
    hh₃.le.trans (pow_le_pow_right₀ (by norm_num) hh₃')
  set j₀ := ⌈η * ((2 * h : ℕ) : ℝ)⌉₊ with hj₀
  have hj₀h : j₀ ≤ h := Nat.ceil_le.2 (by
    rw [hNr]
    calc η * (2 * (h : ℝ)) ≤ (1 / 4) * (2 * (h : ℝ)) :=
          mul_le_mul_of_nonneg_right hη2 (by positivity)
      _ ≤ (h : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) h])
  have hj₀1 : (j₀ : ℝ) ≤ η * (2 * h) + 1 := by
    rw [← hNr]; exact (Nat.ceil_lt_add_one (by positivity)).le
  -- the constants
  obtain ⟨lam, hlam⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ (-(κ * ((2 * h : ℕ) : ℝ))) / 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ x : ℝ, x = C₀ * (2 : ℝ) ^ (t * (h : ℝ)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ x : ℝ, x = 4 * (2 : ℝ) ^ (σ * (h : ℝ)) *
      (C₀ * (2 : ℝ) ^ (-(t * ((2 * h : ℕ) : ℝ)))) := ⟨_, rfl⟩
  obtain ⟨Wc, hWc⟩ : ∃ x : ℝ, x = C₀ * (2 : ℝ) ^ (-(t * (h : ℝ))) := ⟨_, rfl⟩
  obtain ⟨Mc, hMc⟩ : ∃ x : ℝ, x = 4 * (2 : ℝ) ^ (σ * (h : ℝ)) := ⟨_, rfl⟩
  obtain ⟨Nb, hNb⟩ : ∃ x : ℝ, x = (2 * ω' + 2) * (C₀ * (2 : ℝ) ^ (t * ((2 * h + 1 : ℕ) : ℝ))) / M :=
    ⟨_, rfl⟩
  obtain ⟨NA, hNA⟩ : ∃ x : ℝ, x = (2 * ω' + 2) * (8 + 2 * (2 : ℝ) ^ (t * 5)) *
      (2 : ℝ) ^ (σ * (h : ℝ)) * (C₀ * (2 : ℝ) ^ (t * (h : ℝ))) / M := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ x : ℝ, x = lam ^ 2 / (4 * C₀) * (lam ^ 2 / (4 * C₀) / (2 * D * Q)) / (6 * Nb) :=
    ⟨_, rfl⟩
  obtain ⟨bA, bB, bC, bG, bF, b6, b7⟩ := hnum h hh₁ (C := C₀) (lam := lam) (D := D) (Q := Q)
    (Wc := Wc) (Mc := Mc) (M := M) (Nb := Nb) (NA := NA) (Cf := C₀ * 2) (G := G) (Δ := Δ)
    (j₀ := j₀) (by rw [hC₀, hNr]) (by rw [hlam, hNr]) hD (by rw [hQ, hNr]) hWc hMc
    (by rw [hM, hNr]) (by rw [hNb]; push_cast; rfl) hNA rfl hG rfl hj₀1
  rw [← hNr] at b6 b7
  have hCε : C₀ ≤ (2 : ℝ) ^ (ε * ((2 * h : ℕ) : ℝ)) := (show C₀ ≤ C₀ * 2 by linarith only [hC₀0]).trans b7
  -- Section 4.6, (4.51)–(4.52): apply Theorem 4.21 to a dense bad-slope subset.
  let good : ℤ → Prop := fun k =>
    osUnitMass (2 * h) (osLocHigh ωL (2 * h) σ j₀ (k * δ) P) w ≤
      (2 : ℝ) ^ (-(ε * ((2 * h : ℕ) : ℝ)))
  let Eg := E.filter good
  have hcard : (E.card : ℝ) < 2 * Eg.card := by
    change (E.card : ℝ) < 2 * (E.filter good).card
    refine osk_majority_of_dense_hit good hδ0 hC₀0 hEδ b7 ?_
    intro Eb hEb hEbδ
    obtain ⟨k, hk, hkm⟩ := h421 (2 * h) (by omega) P w Eb
      (hF.mono_const hCε) (hR.mono_const hCε)
      (fun k hk => hEr k (hEb hk)) hEbδ j₀ (Nat.le_ceil _)
    exact ⟨k, hk, hkm⟩
  obtain ⟨F, hFEg, hFne, hFc, hFδ⟩ :=
    osk_select_good_branch hC₀0 hγ hbr (show Eg ⊆ E from filter_subset _ _) hcard
  have hFE : ∀ k ∈ F, k ∈ E := fun k hk => (mem_filter.1 (hFEg hk)).1
  have hFg : ∀ k ∈ F, good k := fun k hk => (mem_filter.1 (hFEg hk)).2
  have hKmass : ∀ k ∈ F, lam ≤
      ∑ p ∈ oskK ω' ωL (2 * h) σ M j₀ ((k : ℝ) * δ) P, w p := by
    intro k hk
    have hhigh' : (2 : ℝ) ^ (-(κ * ((2 * h : ℕ) : ℝ))) <
        osUnitMass (2 * h) (osHigh ω' (2 * h) (2 * h) (2 * h) ((k : ℝ) * δ) M P) w :=
      hhigh k (hFE k hk)
    have h2 : 2 * lam <
        osUnitMass (2 * h) (osHigh ω' (2 * h) (2 * h) (2 * h) ((k : ℝ) * δ) M P) w := by
      rw [hlam]
      linarith only [hhigh']
    have hlocal : osUnitMass (2 * h) (osLocHigh ωL (2 * h) σ j₀ ((k : ℝ) * δ) P) w ≤
        (2 : ℝ) ^ (-(ε * ((2 * h : ℕ) : ℝ))) := hFg k hk
    exact osk_retained_mass hF.1 h2 (hlocal.trans b6)
  exact osk_contra_of_good_branch (h := h) (j₀ := j₀) (δ := δ) (Δ := Δ)
    (σ := σ) (M := M) (lam := lam) (D := D) (Q := Q) (Wc := Wc) (Mc := Mc)
    (Nb := Nb) (NA := NA) (G := G) hω' hωL hσ0 hσ1 hβσ h2h₃ hC₀pos hM0
    (by rw [hlam]; positivity) hj₀h hδ0 hδN hΔh hΔδ hF hR hFne hFc
    (fun k hk => hEr k (hFE k hk)) hKmass hFδ hD hQ hWc hMc hNb hNA hG
    (hABC hΔ0 hΔδ₀) bA bB bC bG bF

/-- **Orponen–Shmerkin, 2301.10199, §4.6–4.10, the contradiction after Proposition 4.34**:
assuming the projection estimate `hP` and the ABC estimate `hABC`, with the stated
exponent comparisons and strict gaps `t - σ + 2ξ₀ < α` and `8ξ₀ < χ`, one can
choose `κ > 0` using the fixed-width projection estimate's `ε` from Theorem 4.21
and these gaps. Then `OSBranchCounter`, at threshold `δ^{-(σ - ξ₀ - κ)}`, is
impossible for every sufficiently large `h` at `δ = 2^{-2h}`. The cutoff also
uses the ABC scale cutoff and `ω'`; it is independent of the finite configuration.
This is conditional exclusion, not the construction of the counter-configuration
in Proposition 4.34 itself. -/
theorem os_branch_counter_false {ω' ωL s ζ σ ξ₀ t α β γ χ δ₀ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hP : OSProjection (ωL + 1) s σ t) (hωL : 8 ≤ ωL) (hω' : 0 ≤ ω') (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hβσ : β ≤ σ) (hγ : γ ≤ s - ζ) (hχ : 0 < χ) (hδ₀ : 0 < δ₀)
    (hABC : ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ → ∀ {A B C : Finset ℤ}, (A.card : ℝ) ≤ δ ^ (-α) →
      IsDeltaSetZ δ β (δ ^ (-χ)) B → IsDeltaSetZ δ γ (δ ^ (-χ)) C →
      (∀ k ∈ B, |(k : ℝ) * δ| ≤ 2) → (∀ k ∈ C, |(k : ℝ) * δ| ≤ 2) →
      ∃ c ∈ C, ∀ G ⊆ A ×ˢ B, δ ^ χ * (A.card * B.card) ≤ G.card →
        δ ^ (-χ) * A.card ≤ deltaCount δ (abcProj δ c G))
    (hα : t - σ + 2 * ξ₀ < α) (hξ : 8 * ξ₀ < χ) :
    ∃ κ > (0 : ℝ), ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → ∀ (P : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ)
      (E : Finset ℤ), ¬ OSBranchCounter ω' s ζ (σ - ξ₀ - κ) t κ h P w E := by
  classical
  -- the exponents
  set a := max ξ₀ 0 with ha
  have haξ : ξ₀ ≤ a := le_max_left _ _
  have ha0 : 0 ≤ a := le_max_right _ _
  have hgχ : 0 < χ - 8 * a := by
    rcases le_total ξ₀ 0 with h | h
    · rw [ha, max_eq_right h]; linarith only [hχ]
    · rw [ha, max_eq_left h]; linarith only [hξ]
  set η := min ((χ - 8 * a) / 8) (1 / 4) with hηdef
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η ≤ (χ - 8 * a) / 8 := min_le_left _ _
  have hη2 : η ≤ 1 / 4 := min_le_right _ _
  obtain ⟨ε, hε, m₁, h421⟩ := os_thm_421 hs0 hs1 hP hη0
  have hgα : 0 < α - (t - σ + 2 * ξ₀) := sub_pos.2 hα
  set κ := min (ε / 2) (min ((α - (t - σ + 2 * ξ₀)) / 8) ((χ - 8 * a) / 100)) with hκdef
  have hκ0 : 0 < κ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hκ1 : κ ≤ ε / 2 := min_le_left _ _
  have hκ2 : κ ≤ (α - (t - σ + 2 * ξ₀)) / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hκ3 : κ ≤ (χ - 8 * a) / 100 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨κ, hκ0, ?_⟩
  exact osk_counter_exclusion_of_exponent_bounds (σ' := σ - ξ₀ - κ)
    (κ := κ) (ε := ε) (η := η) hωL hω' hσ0 hσ1 hβσ hγ hδ₀ hη0 hη2
    (by linarith only [hα, hκ2])
    (by linarith only [hη1, hκ3, haξ, ha0, hgχ, hχ])
    (by linarith only [hκ3, haξ, ha0, hgχ])
    (by linarith only [hκ3, haξ, hgχ])
    (by linarith only [hκ3, haξ, ha0, hgχ])
    (by linarith only [hε, hκ1]) h421 hABC

end

end Kolmogorov.PointToSet
