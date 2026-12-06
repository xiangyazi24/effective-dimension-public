/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.MeasureGaleHausdorff

/-!
# Lutz–Mayordomo, Theorem 3.6, packing part (3.5)

Packing dimension with respect to a metric, as defined by Lutz–Mayordomo
(Section 3): a `δ`-packing of `X` is a countable family of pairwise disjoint
balls (open or closed) centred in `X`, each of diameter at most `δ`;
`P^s_δ(X) = sup Σ diam(B)^s`, `P^s_0 = lim_{δ → 0} P^s_δ`,
`P^s(X) = inf {Σ_i P^s_0(X_i) | X ⊆ ⋃ X_i}` and
`Dim_P(X) = inf {s ≥ 0 | P^s(X) = 0}`.  The weight is the actual diameter.

For a strongly positive `ν` (`|Σ| ≥ 2`) we prove
`Dim^ν_P(X) = inf G^{ν,str}(X) = inf Ĝ^{ν,str}(X)`.
-/

open scoped ENNReal BigOperators
open MeasureTheory Filter Topology

namespace Kolmogorov
namespace LutzMayordomo

section Packing

variable {E : Type*} [EMetricSpace E]

/-- `B` is a ball centred at `x`: `B(x, r)` or `B°(x, r)` with `r ≥ 0`. -/
def IsLMBall (B : Set E) (x : E) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧
    (B = Metric.closedEBall x (ENNReal.ofReal r) ∨ B = Metric.eball x (ENNReal.ofReal r))

/-- `F` is a `δ`-packing of `X`. -/
def IsLMPacking (X : Set E) (δ : ℝ) (F : Set (Set E)) : Prop :=
  F.Countable ∧ F.PairwiseDisjoint id ∧
    ∀ B ∈ F, (∃ x ∈ X, IsLMBall B x) ∧ Metric.ediam B ≤ ENNReal.ofReal δ

/-- `P^s_δ(X)`. -/
noncomputable def lmPackingContent (X : Set E) (s δ : ℝ) : ℝ≥0∞ :=
  ⨆ F : Set (Set E), ⨆ (_ : IsLMPacking X δ F), ∑' B : F, Metric.ediam (B : Set E) ^ s

/-- `P^s_0(X) = lim_{δ → 0} P^s_δ(X)` (the limit is an infimum, by monotonicity). -/
noncomputable def lmPackingPre (X : Set E) (s : ℝ) : ℝ≥0∞ :=
  ⨅ δ : ℝ, ⨅ (_ : 0 < δ), lmPackingContent X s δ

/-- `P^s(X)`. -/
noncomputable def lmPackingMeasure (X : Set E) (s : ℝ) : ℝ≥0∞ :=
  ⨅ Y : ℕ → Set E, ⨅ (_ : X ⊆ ⋃ j, Y j), ∑' j, lmPackingPre (Y j) s

/-- `Dim_P(X) = inf {s ∈ [0, ∞) | P^s(X) = 0}`. -/
noncomputable def lmPackingDimension (X : Set E) : ℝ≥0∞ :=
  ⨅ s : ℝ, ⨅ (_ : 0 ≤ s), ⨅ (_ : lmPackingMeasure X s = 0), ENNReal.ofReal s

theorem IsLMBall.self_mem {B : Set E} {x : E} (h : IsLMBall B x) (hne : B.Nonempty) :
    x ∈ B := by
  obtain ⟨r, -, hB | hB⟩ := h
  · rw [hB]; exact Metric.mem_closedEBall_self
  · obtain ⟨y, hy⟩ := hne
    rw [hB] at hy ⊢
    exact Metric.mem_eball_self (lt_of_le_of_lt zero_le (Metric.mem_eball.mp hy))

end Packing

variable {α : Type*} [Fintype α]

/-- `G^{ν,str}(X)`. -/
def nuStrongGaleSet (ν : List α → ℝ) (X : Set (ℕ → α)) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ d, IsMeasureGale ν s d ∧ ∀ S ∈ X, NuStronglySucceeds d S}

/-- `Ĝ^{ν,str}(X)`. -/
def nuStrongSupergaleSet (ν : List α → ℝ) (X : Set (ℕ → α)) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ d, IsMeasureSupergale ν s d ∧ ∀ S ∈ X, NuStronglySucceeds d S}

/-- `inf G^{ν,str}(X)`. -/
noncomputable def nuStrongGaleDim (ν : List α → ℝ) (X : Set (ℕ → α)) : ℝ≥0∞ :=
  ⨅ s ∈ nuStrongGaleSet ν X, ENNReal.ofReal s

/-- `inf Ĝ^{ν,str}(X)`. -/
noncomputable def nuStrongSupergaleDim (ν : List α → ℝ) (X : Set (ℕ → α)) : ℝ≥0∞ :=
  ⨅ s ∈ nuStrongSupergaleSet ν X, ENNReal.ofReal s

theorem nuStrongSupergaleDim_le_nuStrongGaleDim (ν : List α → ℝ) (X : Set (ℕ → α)) :
    nuStrongSupergaleDim ν X ≤ nuStrongGaleDim ν X := by
  refine le_iInf₂ fun s hs => iInf₂_le s ?_
  obtain ⟨h0, d, hd, hX⟩ := hs
  exact ⟨h0, d, hd.isSupergale, hX⟩

theorem le_ofReal_of_forall_gt' {a : ℝ≥0∞} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ t : ℝ, s < t → a ≤ ENNReal.ofReal t) : a ≤ ENNReal.ofReal s := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  rcases eq_top_or_lt_top b with rfl | hlt
  · exact le_top
  rw [← ENNReal.ofReal_toReal hlt.ne] at hb ⊢
  obtain ⟨t, hst, htb⟩ :=
    exists_between ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs).mp hb)
  exact (h t hst).trans (ENNReal.ofReal_le_ofReal htb.le)

namespace StronglyPositiveMeasure

variable (μ : StronglyPositiveMeasure α)

theorem child_lt [Nontrivial α] (w : List α) (a : α) : μ.ν (w ++ [a]) < μ.ν w := by
  obtain ⟨δ, hδ, h⟩ := μ.strong
  obtain ⟨b, hb⟩ := exists_ne a
  classical
  have hsum : μ.ν (w ++ [a]) + μ.ν (w ++ [b]) ≤ μ.ν w := by
    rw [μ.isProb.2.2 w, ← Finset.sum_pair (f := fun c => μ.ν (w ++ [c])) hb.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun c _ _ => μ.nonneg _)
  have := μ.pos (w ++ [b])
  linarith

theorem lt_of_proper_prefix [Nontrivial α] {u v : List α} (h : u <+: v) (hne : u ≠ v) :
    μ.ν v < μ.ν u := by
  obtain ⟨t, rfl⟩ := h
  have ht : t ≠ [] := by rintro rfl; simp at hne
  obtain ⟨t', a, rfl⟩ := List.eq_nil_or_concat t |>.resolve_left ht
  rw [List.concat_eq_append, ← List.append_assoc]
  exact lt_of_lt_of_le (μ.child_lt _ a) (μ.append_le u t')

omit [Fintype α] in
theorem seqPrefix_extend' (w : List α) (a : α) :
    seqPrefix (fun i => (w ++ [a]).getD i a) w.length = w := by
  apply List.ext_getElem
  · simp
  · intro i h _
    have hi : i < w.length := by simpa using h
    simp [seqPrefix, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

theorem nuCyl_nonempty (w : List α) [Nonempty α] : (μ.nuCyl w).Nonempty := by
  obtain ⟨a⟩ := (inferInstance : Nonempty α)
  exact ⟨fun i => (w ++ [a]).getD i a, seqPrefix_extend' w a⟩

/-- The diameter of a cylinder equals its weight. -/
theorem ediam_nuCyl [Nontrivial α] (w : List α) :
    Metric.ediam (μ.nuCyl w) = nuE μ.ν w := by
  refine le_antisymm (μ.ediam_cyl_le w) ?_
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let Sa : NuSpace μ := fun i => (w ++ [a]).getD i a
  let Sb : NuSpace μ := fun i => (w ++ [b]).getD i b
  have hSa : Sa ∈ μ.nuCyl w := seqPrefix_extend' w a
  have hSb : Sb ∈ μ.nuCyl w := seqPrefix_extend' w b
  have hagree : ∀ i < w.length, (Sa : ℕ → α) i = (Sb : ℕ → α) i := by
    intro i hi
    simp [Sa, Sb, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have hdiff : (Sa : ℕ → α) w.length ≠ (Sb : ℕ → α) w.length := by
    simpa [Sa, Sb] using hab
  obtain ⟨k, hk, hkne, heq⟩ := μ.nuDist_eq (S := Sa) (T := Sb) ⟨_, hdiff⟩
  have hkw : k = w.length := by
    apply le_antisymm
    · by_contra h; push Not at h; exact hdiff (hk _ h)
    · by_contra h; push Not at h; exact hkne (hagree k h)
  calc nuE μ.ν w = edist Sa Sb := by
        rw [edist_def, heq, hkw]
        exact congrArg (nuE μ.ν) hSa.symm
    _ ≤ Metric.ediam (μ.nuCyl w) := Metric.edist_le_ediam_of_mem hSa hSb

/-- A closed ball is a singleton or a cylinder at its centre. -/
theorem closedEBall_cases (S : NuSpace μ) (ε : ℝ≥0∞) :
    Metric.closedEBall S ε ⊆ {S} ∨
      ∃ m, Metric.closedEBall S ε = μ.nuCyl (seqPrefix (S : ℕ → α) m) := by
  classical
  by_cases h : ∃ m, nuE μ.ν (seqPrefix (S : ℕ → α) m) ≤ ε
  · right
    refine ⟨Nat.find h, Set.ext fun T => ?_⟩
    have hl : (seqPrefix (S : ℕ → α) (Nat.find h)).length = Nat.find h := seqPrefix_length _ _
    rw [Metric.mem_closedEBall, mem_nuCyl, hl]
    constructor
    · intro hT
      apply seqPrefix_eq_iff.mpr
      intro i hi
      by_contra hc
      have hd : ∃ n, (T : ℕ → α) n ≠ (S : ℕ → α) n := ⟨i, hc⟩
      obtain ⟨k, hk, hkne, heq⟩ := μ.nuDist_eq hd
      have hki : k ≤ i := by
        by_contra hlt; push Not at hlt; exact hc (hk i hlt)
      rw [edist_def, heq] at hT
      have hpre : seqPrefix (T : ℕ → α) k = seqPrefix (S : ℕ → α) k :=
        seqPrefix_eq_iff.mpr hk
      rw [hpre] at hT
      exact Nat.find_min h (lt_of_le_of_lt hki hi) hT
    · intro hT
      rw [edist_def]
      have := μ.nuDist_le_of_agree (S := T) (T := S) (seqPrefix_eq_iff.mp hT)
      rw [hT] at this
      exact this.trans (Nat.find_spec h)
  · left
    intro T hT
    by_contra hne
    have hd : ∃ n, (T : ℕ → α) n ≠ (S : ℕ → α) n := by
      by_contra hc; push Not at hc; exact hne (funext hc)
    obtain ⟨k, hk, -, heq⟩ := μ.nuDist_eq hd
    rw [Metric.mem_closedEBall, edist_def, heq,
      (seqPrefix_eq_iff.mpr hk : seqPrefix (T : ℕ → α) k = seqPrefix (S : ℕ → α) k)] at hT
    exact h ⟨k, hT⟩

/-- An open ball is empty or a cylinder at its centre. -/
theorem eball_cases [Nontrivial α] (S : NuSpace μ) (ε : ℝ≥0∞) :
    Metric.eball S ε = ∅ ∨
      ∃ m, Metric.eball S ε = μ.nuCyl (seqPrefix (S : ℕ → α) m) := by
  classical
  by_cases h : ∃ m, nuE μ.ν (seqPrefix (S : ℕ → α) m) < ε
  · right
    refine ⟨Nat.find h, Set.ext fun T => ?_⟩
    have hl : (seqPrefix (S : ℕ → α) (Nat.find h)).length = Nat.find h := seqPrefix_length _ _
    rw [Metric.mem_eball, mem_nuCyl, hl]
    constructor
    · intro hT
      apply seqPrefix_eq_iff.mpr
      intro i hi
      by_contra hc
      have hd : ∃ n, (T : ℕ → α) n ≠ (S : ℕ → α) n := ⟨i, hc⟩
      obtain ⟨k, hk, hkne, heq⟩ := μ.nuDist_eq hd
      have hki : k ≤ i := by
        by_contra hlt; push Not at hlt; exact hc (hk i hlt)
      rw [edist_def, heq] at hT
      have hpre : seqPrefix (T : ℕ → α) k = seqPrefix (S : ℕ → α) k :=
        seqPrefix_eq_iff.mpr hk
      rw [hpre] at hT
      exact Nat.find_min h (lt_of_le_of_lt hki hi) hT
    · intro hT
      rw [edist_def]
      have := μ.nuDist_le_of_agree (S := T) (T := S) (seqPrefix_eq_iff.mp hT)
      rw [hT] at this
      exact lt_of_le_of_lt this (Nat.find_spec h)
  · left
    apply Set.eq_empty_of_forall_notMem
    intro T hT
    rw [Metric.mem_eball] at hT
    by_cases hTS : T = S
    · subst hTS
      rw [edist_self] at hT
      obtain ⟨δ, hδ, hδ1, hdecay⟩ := μ.exists_decay
      have htend : Tendsto (fun m : ℕ => ENNReal.ofReal ((1 - δ) ^ m)) atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith))
      obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hT)).exists
      have h1 := (hdecay (seqPrefix (T : ℕ → α) m)).2
      have hl : (seqPrefix (T : ℕ → α) m).length = m := seqPrefix_length _ _
      rw [hl] at h1
      exact h ⟨m, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h1) hm⟩
    · have hd : ∃ n, (T : ℕ → α) n ≠ (S : ℕ → α) n := by
        by_contra hc; push Not at hc; exact hTS (funext hc)
      obtain ⟨k, hk, -, heq⟩ := μ.nuDist_eq hd
      rw [edist_def, heq,
        (seqPrefix_eq_iff.mpr hk : seqPrefix (T : ℕ → α) k = seqPrefix (S : ℕ → α) k)] at hT
      exact h ⟨k, hT⟩

/-- A ball centred at `x` has diameter zero or is a cylinder at `x`. -/
theorem lmBall_cases [Nontrivial α] {B : Set (NuSpace μ)} {x : NuSpace μ}
    (h : IsLMBall B x) :
    Metric.ediam B = 0 ∨ ∃ m, B = μ.nuCyl (seqPrefix (x : ℕ → α) m) := by
  obtain ⟨r, -, hB | hB⟩ := h
  · rcases μ.closedEBall_cases x (ENNReal.ofReal r) with h1 | h1
    · left; rw [hB]
      exact Metric.ediam_eq_zero_iff.mpr (Set.subsingleton_singleton.anti h1)
    · right; rw [hB]; exact h1
  · rcases μ.eball_cases x (ENNReal.ofReal r) with h1 | h1
    · left; rw [hB, h1]; simp
    · right; rw [hB]; exact h1

/-- Kraft bound for words where the capital is at least `1`. -/
theorem tsum_nuE_rpow_le {s : ℝ} (hs : 0 ≤ s) {d : List α → ℝ}
    (hd : IsMeasureSupergale μ.ν s d) (W : Set (List α)) (hW : IsPrefixSet W)
    (h1 : ∀ w ∈ W, 1 ≤ d w) :
    ∑' w : W, nuE μ.ν w ^ s ≤ ENNReal.ofReal (d []) := by
  classical
  obtain ⟨hsum, hle⟩ := lutzMayordomo_lemma3_5 μ.ν μ.isProb s hs d hd [] W hW
  simp only [List.nil_append, μ.root, Real.one_rpow, mul_one] at hsum hle
  have hnn : ∀ w : W, 0 ≤ μ.ν (w : List α) ^ s := fun w => Real.rpow_nonneg (μ.nonneg _) s
  have hterm : ∀ w : W, μ.ν (w : List α) ^ s ≤ d (w : List α) * μ.ν (w : List α) ^ s :=
    fun w => le_mul_of_one_le_left (hnn w) (h1 w w.2)
  have hsum2 : Summable fun w : W => μ.ν (w : List α) ^ s :=
    Summable.of_nonneg_of_le hnn hterm hsum
  calc ∑' w : W, nuE μ.ν w ^ s = ∑' w : W, ENNReal.ofReal (μ.ν (w : List α) ^ s) := by
        refine tsum_congr fun w => ?_
        rw [nuE, ENNReal.ofReal_rpow_of_nonneg (μ.nonneg _) hs]
    _ = ENNReal.ofReal (∑' w : W, μ.ν (w : List α) ^ s) :=
        (ENNReal.ofReal_tsum_of_nonneg hnn hsum2).symm
    _ ≤ ENNReal.ofReal (d []) :=
        ENNReal.ofReal_le_ofReal ((hsum2.tsum_le_tsum hterm hsum).trans hle)

/-- Packing content of a set on which the capital stays at least `1` beyond
length `N`, at a scale `δ < δ₀^N`. -/
theorem lmPackingContent_le [Nontrivial α] {s s' : ℝ} (hs : 0 ≤ s) (hss' : s < s')
    {d : List α → ℝ} (hd : IsMeasureSupergale μ.ν s d) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hδ₀1 : δ₀ < 1) (hlow : ∀ w, δ₀ ^ w.length ≤ μ.ν w) (N : ℕ) (Y : Set (NuSpace μ))
    (hY : ∀ S ∈ Y, ∀ t, N ≤ t → 1 ≤ d (seqPrefix (S : ℕ → α) t))
    {δ : ℝ} (hδ : 0 < δ) (hδN : δ < δ₀ ^ N) :
    lmPackingContent Y s' δ ≤ ENNReal.ofReal (δ ^ (s' - s) * d []) := by
  classical
  refine iSup₂_le fun F hF => ?_
  have hs'0 : 0 < s' := lt_of_le_of_lt hs hss'
  -- the cylinders in `F`
  let F' : Set F := {B | ∃ w, (B : Set (NuSpace μ)) = μ.nuCyl w}
  have hsupp : Function.support (fun B : F => Metric.ediam (B : Set (NuSpace μ)) ^ s') ⊆ F' := by
    intro B hB
    obtain ⟨⟨x, -, hx⟩, -⟩ := hF.2.2 B B.2
    rcases μ.lmBall_cases hx with h0 | ⟨m, hm⟩
    · exact absurd (show Metric.ediam ((B : Set (NuSpace μ))) ^ s' = 0 by
        rw [h0, ENNReal.zero_rpow_of_pos hs'0]) hB
    · exact ⟨_, hm⟩
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  let φ : F' → List α := fun B => Classical.choose B.2
  have hφ : ∀ B : F', ((B : F) : Set (NuSpace μ)) = μ.nuCyl (φ B) :=
    fun B => Classical.choose_spec B.2
  have hφinj : Function.Injective φ := by
    intro B C h
    apply Subtype.ext; apply Subtype.ext
    rw [hφ B, hφ C, h]
  let W : Set (List α) := Set.range φ
  -- properties of the words
  have hword : ∀ B : F', 1 ≤ d (φ B) ∧ μ.ν (φ B) ≤ δ := by
    intro B
    obtain ⟨⟨x, hxY, hx⟩, hdiam⟩ := hF.2.2 _ (B : F).2
    have hne : ((B : F) : Set (NuSpace μ)).Nonempty := by
      rw [hφ B]; exact μ.nuCyl_nonempty _
    have hxB := hx.self_mem hne
    rw [hφ B] at hxB hdiam
    rw [μ.ediam_nuCyl, nuE, ENNReal.ofReal_le_ofReal_iff hδ.le] at hdiam
    refine ⟨?_, hdiam⟩
    have hlen : N ≤ (φ B).length := by
      by_contra hlt
      push Not at hlt
      have := (pow_le_pow_of_le_one hδ₀.le hδ₀1.le hlt.le).trans (hlow (φ B))
      linarith
    have := hY x hxY _ hlen
    rwa [show seqPrefix (x : ℕ → α) (φ B).length = φ B from hxB] at this
  have hWpre : IsPrefixSet W := by
    rintro _ ⟨B, rfl⟩ _ ⟨C, rfl⟩ hBC
    by_cases hEq : (B : F) = (C : F)
    · rw [Subtype.ext hEq]
    · exfalso
      have hdisj := hF.2.1 (B : F).2 (C : F).2 (fun h => hEq (Subtype.ext h))
      have hsub : μ.nuCyl (φ C) ⊆ μ.nuCyl (φ B) := by
        intro T hT
        change seqPrefix (T : ℕ → α) (φ B).length = φ B
        have hl : (φ B).length ≤ (φ C).length := hBC.length_le
        have h1 : seqPrefix (T : ℕ → α) (φ C).length = φ C := hT
        have h2 := seqPrefix_take (T : ℕ → α) hl
        rw [h1] at h2
        exact h2.symm.trans (List.prefix_iff_eq_take.mp hBC).symm
      obtain ⟨T, hT⟩ := μ.nuCyl_nonempty (φ C)
      have hTB := hsub hT
      rw [← hφ B] at hTB
      rw [← hφ C] at hT
      exact Set.disjoint_left.mp hdisj hTB hT
  -- the estimate
  have hpt : ∀ B : F', Metric.ediam ((B : F) : Set (NuSpace μ)) ^ s' ≤
      ENNReal.ofReal δ ^ (s' - s) * nuE μ.ν (φ B) ^ s := by
    intro B
    rw [hφ B, μ.ediam_nuCyl]
    have hne0 : nuE μ.ν (φ B) ≠ 0 := by
      rw [nuE]; exact (ENNReal.ofReal_pos.mpr (μ.pos _)).ne'
    rw [show s' = (s' - s) + s by ring, ENNReal.rpow_add _ _ hne0 ENNReal.ofReal_ne_top,
      show s' - s + s - s = s' - s by ring]
    exact mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hword B).2)
      (by linarith)) le_rfl
  let φ' : F' → W := fun B => ⟨φ B, B, rfl⟩
  have hφ'inj : Function.Injective φ' := fun B C h => hφinj (congrArg Subtype.val h)
  calc ∑' B : F', Metric.ediam ((B : F) : Set (NuSpace μ)) ^ s'
      ≤ ∑' B : F', ENNReal.ofReal δ ^ (s' - s) * nuE μ.ν ((φ' B : W) : List α) ^ s :=
        ENNReal.tsum_le_tsum hpt
    _ ≤ ∑' w : W, ENNReal.ofReal δ ^ (s' - s) * nuE μ.ν (w : List α) ^ s :=
        ENNReal.tsum_comp_le_tsum_of_injective hφ'inj
          (fun w : W => ENNReal.ofReal δ ^ (s' - s) * nuE μ.ν (w : List α) ^ s)
    _ = ENNReal.ofReal δ ^ (s' - s) * ∑' w : W, nuE μ.ν (w : List α) ^ s :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal δ ^ (s' - s) * ENNReal.ofReal (d []) := by
        refine mul_le_mul' le_rfl (μ.tsum_nuE_rpow_le hs hd W hWpre ?_)
        rintro _ ⟨B, rfl⟩; exact (hword B).1
    _ = ENNReal.ofReal (δ ^ (s' - s) * d []) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hδ.le (by linarith),
          ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _)]

/-- A supergale strongly succeeding on `X` with exponent `s` makes
`P^{s'}(X) = 0` for every `s' > s`. -/
theorem lmPackingMeasure_eq_zero [Nontrivial α] {s s' : ℝ} (hs : 0 ≤ s) (hss' : s < s')
    {d : List α → ℝ} (hd : IsMeasureSupergale μ.ν s d) (X : Set (NuSpace μ))
    (hX : ∀ S ∈ X, NuStronglySucceeds d S) :
    lmPackingMeasure X s' = 0 := by
  obtain ⟨δ₀, hδ₀, hδ₀1, hdecay⟩ := μ.exists_decay
  let Y : ℕ → Set (NuSpace μ) :=
    fun N => {S | ∀ t, N ≤ t → 1 ≤ d (seqPrefix (S : ℕ → α) t)}
  have hcov : X ⊆ ⋃ N, Y N := by
    intro S hS
    obtain ⟨N, hN⟩ := hX S hS 1
    exact Set.mem_iUnion.mpr ⟨N, hN⟩
  have hpre : ∀ N, lmPackingPre (Y N) s' = 0 := by
    intro N
    have hpos : 0 < δ₀ ^ N := pow_pos hδ₀ N
    let δn : ℕ → ℝ := fun n => δ₀ ^ N / ((n : ℝ) + 2)
    have hδn : ∀ n, 0 < δn n := fun n => div_pos hpos (by positivity)
    have hδnlt : ∀ n, δn n < δ₀ ^ N := fun n =>
      div_lt_self hpos (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    have htend : Tendsto (fun n => ENNReal.ofReal (δn n ^ (s' - s) * d [])) atTop (𝓝 0) := by
      have h1 : Tendsto δn atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (δ₀ ^ N)
        rw [mul_zero] at this
        refine (this.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
        simp only [Function.comp, δn]; push_cast; ring
      have h2 := (h1.rpow_const (Or.inr (by linarith : (0 : ℝ) ≤ s' - s))).mul_const (d [])
      rw [Real.zero_rpow (by linarith), zero_mul] at h2
      simpa using ENNReal.tendsto_ofReal h2
    refine le_antisymm (ge_of_tendsto' htend fun n => ?_) zero_le
    exact (iInf₂_le (δn n) (hδn n)).trans
      (μ.lmPackingContent_le hs hss' hd hδ₀ hδ₀1 (fun w => (hdecay w).1) N (Y N)
        (fun S hS t ht => hS t ht) (hδn n) (hδnlt n))
  refine le_antisymm ?_ zero_le
  calc lmPackingMeasure X s' ≤ ∑' N, lmPackingPre (Y N) s' := iInf₂_le Y hcov
    _ = 0 := by simp [hpre]

/-- `Dim^ν_P(X) ≤ inf Ĝ^{ν,str}(X)`. -/
theorem lmPackingDimension_le_nuStrongSupergaleDim [Nontrivial α] (X : Set (NuSpace μ)) :
    lmPackingDimension X ≤ nuStrongSupergaleDim μ.ν X := by
  refine le_iInf₂ fun s hs => ?_
  obtain ⟨h0, d, hd, hX⟩ := hs
  refine le_ofReal_of_forall_gt' h0 fun t ht => ?_
  exact iInf_le_of_le t (iInf_le_of_le (by linarith)
    (iInf_le_of_le (μ.lmPackingMeasure_eq_zero h0 ht hd X hX) le_rfl))

/-- A cylinder at `S` is the closed ball of radius its weight around `S`. -/
theorem nuCyl_eq_closedEBall [Nontrivial α] (S : NuSpace μ) (m : ℕ) :
    Metric.closedEBall S (nuE μ.ν (seqPrefix (S : ℕ → α) m)) =
      μ.nuCyl (seqPrefix (S : ℕ → α) m) := by
  ext T
  have hl : (seqPrefix (S : ℕ → α) m).length = m := seqPrefix_length _ _
  rw [Metric.mem_closedEBall, mem_nuCyl, hl]
  constructor
  · intro hT
    apply seqPrefix_eq_iff.mpr
    intro i hi
    by_contra hc
    have hd : ∃ n, (T : ℕ → α) n ≠ (S : ℕ → α) n := ⟨i, hc⟩
    obtain ⟨k, hk, -, heq⟩ := μ.nuDist_eq hd
    have hki : k ≤ i := by
      by_contra hlt; push Not at hlt; exact hc (hk i hlt)
    rw [edist_def, heq] at hT
    have hpre : seqPrefix (T : ℕ → α) k = seqPrefix (S : ℕ → α) k :=
      seqPrefix_eq_iff.mpr hk
    rw [hpre, nuE, nuE, ENNReal.ofReal_le_ofReal_iff (μ.nonneg _)] at hT
    have hkm : k < m := lt_of_le_of_lt hki hi
    have hlt := μ.lt_of_proper_prefix (seqPrefix_prefix (S : ℕ → α) hkm.le)
      (fun h => by
        have := congrArg List.length h
        have h1 : (seqPrefix (S : ℕ → α) k).length = k := seqPrefix_length _ _
        have h2 : (seqPrefix (S : ℕ → α) m).length = m := seqPrefix_length _ _
        rw [h1, h2] at this
        omega)
    linarith
  · intro hT
    rw [edist_def]
    have := μ.nuDist_le_of_agree (S := T) (T := S) (seqPrefix_eq_iff.mp hT)
    rw [hT] at this
    exact this

theorem prefix_or_prefix_of_mem_nuCyl {w v : List α} {T : NuSpace μ}
    (hw : T ∈ μ.nuCyl w) (hv : T ∈ μ.nuCyl v) : w <+: v ∨ v <+: w := by
  have hw' : seqPrefix (T : ℕ → α) w.length = w := hw
  have hv' : seqPrefix (T : ℕ → α) v.length = v := hv
  rcases le_total w.length v.length with h | h
  · left; have := seqPrefix_prefix (T : ℕ → α) h; rwa [hw', hv'] at this
  · right; have := seqPrefix_prefix (T : ℕ → α) h; rwa [hw', hv'] at this

/-- Every exponent above `Dim^ν_P(X)` lies in `G^{ν,str}(X)`. -/
theorem mem_nuStrongGaleSet_of_lt [Nontrivial α] (X : Set (NuSpace μ)) {s : ℝ}
    (h : lmPackingDimension X < ENNReal.ofReal s) : s ∈ nuStrongGaleSet μ.ν X := by
  classical
  -- an exponent with null packing measure
  obtain ⟨s0, hs0, hP, hlt⟩ : ∃ s0 : ℝ, 0 ≤ s0 ∧ lmPackingMeasure X s0 = 0 ∧ s0 < s := by
    simp only [lmPackingDimension, iInf_lt_iff] at h
    obtain ⟨s0, hs0, hP, hlt⟩ := h
    exact ⟨s0, hs0, hP, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0).mp hlt⟩
  have hs : 0 ≤ s := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (s - s0) / 2 := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; linarith
  -- a cover by sets of small pre-measure
  obtain ⟨Y, hcov, hY⟩ : ∃ Y : ℕ → Set (NuSpace μ), X ⊆ ⋃ j, Y j ∧
      ∑' j, lmPackingPre (Y j) s0 < 1 := by
    have : lmPackingMeasure X s0 < 1 := by rw [hP]; exact one_pos
    simp only [lmPackingMeasure, iInf_lt_iff] at this
    obtain ⟨Y, hcov, hY⟩ := this
    exact ⟨Y, hcov, hY⟩
  have hδex : ∀ j, ∃ δ : ℝ, 0 < δ ∧ lmPackingContent (Y j) s0 δ < 1 := by
    intro j
    have : lmPackingPre (Y j) s0 < 1 :=
      lt_of_le_of_lt (ENNReal.le_tsum (f := fun j => lmPackingPre (Y j) s0) j) hY
    simp only [lmPackingPre, iInf_lt_iff] at this
    obtain ⟨δ, hδ, h⟩ := this
    exact ⟨δ, hδ, h⟩
  choose δ hδ hcont using hδex
  obtain ⟨δ0, hδ0, hstrong⟩ := μ.strong
  obtain ⟨θ, hθ, hθ1, hdecay⟩ := μ.exists_decay
  obtain ⟨ρ, hρpos, hρδ, hρ1⟩ : ∃ ρ : ℕ → ℝ, (∀ j, 0 < ρ j) ∧ (∀ j, ρ j ≤ δ j) ∧
      ∀ j, ρ j < 1 :=
    ⟨fun j => min (δ j) (1 / 2), fun j => lt_min (hδ j) (by norm_num),
      fun j => min_le_left _ _, fun j => lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ → ℝ, ∀ j k, r j k = ρ j * (1 / 2) ^ k := ⟨_, fun _ _ => rfl⟩
  have hrpos : ∀ j k, 0 < r j k := fun j k => by rw [hr]; exact mul_pos (hρpos j) (by positivity)
  have hrρ : ∀ j k, r j k ≤ ρ j := fun j k => by
    rw [hr]; exact mul_le_of_le_one_right (hρpos j).le (pow_le_one₀ (by norm_num) (by norm_num))
  have hrhalf : ∀ j k, r j k ≤ (1 / 2) ^ k := fun j k => by
    rw [hr]; exact mul_le_of_le_one_left (by positivity) (hρ1 j).le
  have hr1 : ∀ j k, r j k < 1 := fun j k => lt_of_le_of_lt (hrρ j k) (hρ1 j)
  -- the first-crossing words of `Y j` at scale `r j k`
  let P : ℕ → ℕ → Set (List α) := fun j k =>
    {w | (∃ S ∈ Y j, seqPrefix (S : ℕ → α) w.length = w) ∧ μ.ν w ≤ r j k ∧
      ∀ v, v <+: w → v ≠ w → r j k < μ.ν v}
  have hPpre : ∀ j k, IsPrefixSet (P j k) := by
    intro j k u hu v hv huv
    by_contra hne
    exact absurd hu.2.1 (not_le.mpr (hv.2.2 u huv hne))
  have hPlow : ∀ j k, ∀ w ∈ P j k, δ0 * r j k < μ.ν w := by
    intro j k w hw
    have hwne : w ≠ [] := by
      rintro rfl
      have := hw.2.1; rw [μ.root] at this; linarith [hr1 j k]
    obtain ⟨v, a, rfl⟩ := (List.eq_nil_or_concat w).resolve_left hwne
    rw [List.concat_eq_append] at hw ⊢
    have hv := hw.2.2 v (List.prefix_append _ _) (by simp)
    calc δ0 * r j k ≤ δ0 * μ.ν v := mul_le_mul_of_nonneg_left hv.le hδ0.le
      _ < μ.ν (v ++ [a]) := hstrong v a
  -- each level is a packing, so its weights sum to at most `1`
  have hPsum : ∀ j k, ∑' w : P j k, nuE μ.ν (w : List α) ^ s0 ≤ 1 := by
    intro j k
    let F : Set (Set (NuSpace μ)) := μ.nuCyl '' P j k
    have hinter : ∀ u ∈ P j k, ∀ v ∈ P j k, (μ.nuCyl u ∩ μ.nuCyl v).Nonempty → u = v := by
      rintro u hu v hv ⟨T, hTu, hTv⟩
      rcases μ.prefix_or_prefix_of_mem_nuCyl hTu hTv with h | h
      · exact hPpre j k hu hv h
      · exact (hPpre j k hv hu h).symm
    have hF : IsLMPacking (Y j) (δ j) F := by
      refine ⟨(Set.to_countable _).image _, ?_, ?_⟩
      · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
        rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
        by_contra hc
        exact hne (congrArg μ.nuCyl
          (hinter u hu v hv (Set.nonempty_iff_ne_empty.mpr hc)))
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨⟨S, hS, hSw⟩, hwr, -⟩ := hw
        refine ⟨⟨S, hS, μ.ν w, μ.nonneg w, Or.inl ?_⟩, ?_⟩
        · have := μ.nuCyl_eq_closedEBall S w.length
          rw [hSw] at this
          exact this.symm
        · rw [μ.ediam_nuCyl]
          exact ENNReal.ofReal_le_ofReal (hwr.trans ((hrρ j k).trans (hρδ j)))
    have hinj : Set.InjOn μ.nuCyl (P j k) := fun u hu v hv h =>
      hinter u hu v hv (by rw [h, Set.inter_self]; exact μ.nuCyl_nonempty v)
    let g : P j k → F := fun w => ⟨μ.nuCyl w, w, w.2, rfl⟩
    have hg : Function.Injective g := fun u v h =>
      Subtype.ext (hinj u.2 v.2 (congrArg Subtype.val h))
    calc ∑' w : P j k, nuE μ.ν (w : List α) ^ s0
        = ∑' w : P j k, Metric.ediam ((g w : F) : Set (NuSpace μ)) ^ s0 := by
          refine tsum_congr fun w => ?_
          simp only [g]
          rw [μ.ediam_nuCyl]
      _ ≤ ∑' B : F, Metric.ediam (B : Set (NuSpace μ)) ^ s0 :=
          ENNReal.tsum_comp_le_tsum_of_injective hg
            (fun B : F => Metric.ediam (B : Set (NuSpace μ)) ^ s0)
      _ ≤ lmPackingContent (Y j) s0 (δ j) :=
          le_iSup₂_of_le (f := fun (F : Set (Set (NuSpace μ)))
            (_ : IsLMPacking (Y j) (δ j) F) => ∑' B : F, Metric.ediam (B : Set (NuSpace μ)) ^ s0)
            F hF le_rfl
      _ ≤ 1 := (hcont j).le
  -- level weights
  obtain ⟨q, hq⟩ : ∃ q : ℝ≥0∞, q = ENNReal.ofReal ((1 / 2 : ℝ) ^ ε) := ⟨_, rfl⟩
  have hq1 : q < 1 := by
    rw [hq, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr
      (Real.rpow_lt_one (by norm_num) (by norm_num) hεpos)
  let Wt : ℕ → ℕ → ℝ≥0∞ := fun j k => (2⁻¹ : ℝ≥0∞) ^ j * ENNReal.ofReal (r j k ^ ε)
  have hWt : ∀ j k, Wt j k ≤ (2⁻¹ : ℝ≥0∞) ^ j * q ^ k := by
    intro j k
    refine mul_le_mul' le_rfl ?_
    rw [hq, ← ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _)]
    apply ENNReal.ofReal_le_ofReal
    have e : ((1 / 2 : ℝ) ^ ε) ^ k = ((1 / 2 : ℝ) ^ k) ^ ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [e]
    exact Real.rpow_le_rpow (hrpos j k).le (hrhalf j k) hεpos.le
  have hWsum : ∑' p : ℕ × ℕ, Wt p.1 p.2 < ⊤ := by
    rw [ENNReal.tsum_prod (f := fun j k => Wt j k)]
    calc ∑' j, ∑' k, Wt j k ≤ ∑' j, ∑' k, (2⁻¹ : ℝ≥0∞) ^ j * q ^ k :=
          ENNReal.tsum_le_tsum fun j => ENNReal.tsum_le_tsum fun k => hWt j k
      _ < ⊤ := by
          simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
            ENNReal.one_sub_inv_two, inv_inv]
          exact ENNReal.mul_lt_top (by norm_num) (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq1))
  -- the mixture of branch masses
  obtain ⟨a0⟩ := (inferInstance : Nonempty α)
  let term : ℕ × ℕ → List α → ℝ≥0∞ := fun p u =>
    Wt p.1 p.2 * ∑' w : P p.1 p.2,
      nuE μ.ν (w : List α) ^ s0 * branchInd (fun i => (w : List α).getD i a0) u
  let M : List α → ℝ≥0∞ := fun u => ∑' p, term p u
  have hMchild : ∀ u, ∑ b, M (u ++ [b]) = M u := by
    intro u
    simp only [M, term]
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine tsum_congr fun p => ?_
    rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    congr 1
    refine tsum_congr fun w => ?_
    rw [← Finset.mul_sum, branchInd_children]
  have hMle : ∀ u, M u ≤ ∑' p : ℕ × ℕ, Wt p.1 p.2 := by
    intro u
    refine ENNReal.tsum_le_tsum fun p => ?_
    calc term p u ≤ Wt p.1 p.2 * 1 := by
          refine mul_le_mul' le_rfl ((ENNReal.tsum_le_tsum fun w => ?_).trans (hPsum p.1 p.2))
          exact (mul_le_mul' le_rfl (branchInd_le_one _ _)).trans (mul_one _).le
      _ = Wt p.1 p.2 := mul_one _
  have hMtop : ∀ u, M u ≠ ⊤ := fun u => ne_top_of_le_ne_top hWsum.ne (hMle u)
  let d : List α → ℝ := fun u => (M u).toReal / μ.ν u ^ s
  have hνs : ∀ u, 0 < μ.ν u ^ s := fun u => Real.rpow_pos_of_pos (μ.pos u) s
  refine ⟨hs, d, ⟨fun u => div_nonneg ENNReal.toReal_nonneg (hνs u).le, fun u => ?_⟩, ?_⟩
  · simp only [d, div_mul_cancel₀ _ (hνs _).ne']
    rw [← ENNReal.toReal_sum (fun b _ => hMtop _), hMchild]
  -- strong success
  intro S hS B
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hS)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (1 / 2 : ℝ) ^ j * ((δ0 / 2) ^ s0 / 2 ^ ε) := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hK]; positivity
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, B' = max B 1 := ⟨_, rfl⟩
  have hB'pos : 0 < B' := by rw [hB']; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hBB' : B ≤ B' := by rw [hB']; exact le_max_left _ _
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = min (ρ j) ((K / B') ^ ε⁻¹) := ⟨_, rfl⟩
  have hTpos : 0 < T := by
    rw [hT]; exact lt_min (hρpos j) (Real.rpow_pos_of_pos (div_pos hKpos hB'pos) _)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 - θ) ^ N < T :=
    exists_pow_lt_of_lt_one hTpos (by linarith)
  refine ⟨N, fun t ht => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, u = seqPrefix (S : ℕ → α) t := ⟨_, rfl⟩
  rw [← hu]
  have hul : u.length = t := by rw [hu]; exact seqPrefix_length _ _
  have hx := μ.pos u
  have hνu : μ.ν u ≤ T := by
    have h1 := (hdecay u).2
    rw [hul] at h1
    exact h1.trans ((pow_le_pow_of_le_one (by linarith) (by linarith) ht).trans hN.le)
  -- the level `k` with `r j k < ν u ≤ 2 r j k`
  have hex : ∃ k, r j k < μ.ν u := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hx (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨k, lt_of_le_of_lt (hrhalf j k) hk⟩
  obtain ⟨k, hk, hkmin⟩ : ∃ k, r j k < μ.ν u ∧ ∀ m < k, ¬ r j m < μ.ν u :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    have h0 : r j 0 = ρ j := by rw [hr, pow_zero, mul_one]
    have : μ.ν u ≤ ρ j := hνu.trans (by rw [hT]; exact min_le_left _ _)
    linarith
  have hkprev : μ.ν u ≤ 2 * r j k := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have h1 := hkmin k' (Nat.lt_succ_self _)
    push Not at h1
    have : r j k' = 2 * r j (k' + 1) := by rw [hr, hr, pow_succ]; ring
    linarith
  -- the crossing word of `S` at scale `r j k`
  have hexm : ∃ m, μ.ν (seqPrefix (S : ℕ → α) m) ≤ r j k := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (hrpos j k) (by linarith : 1 - θ < 1)
    refine ⟨m, ?_⟩
    have h1 := (hdecay (seqPrefix (S : ℕ → α) m)).2
    have hl : (seqPrefix (S : ℕ → α) m).length = m := seqPrefix_length _ _
    rw [hl] at h1
    linarith
  obtain ⟨m, hm, hmmin⟩ : ∃ m, μ.ν (seqPrefix (S : ℕ → α) m) ≤ r j k ∧
      ∀ i < m, ¬ μ.ν (seqPrefix (S : ℕ → α) i) ≤ r j k :=
    ⟨Nat.find hexm, Nat.find_spec hexm, fun i hi => Nat.find_min hexm hi⟩
  obtain ⟨w, hw⟩ : ∃ w, w = seqPrefix (S : ℕ → α) m := ⟨_, rfl⟩
  have hwl : w.length = m := by rw [hw]; exact seqPrefix_length _ _
  have hwP : w ∈ P j k := by
    refine ⟨⟨S, hj, by rw [hwl, hw]⟩, by rw [hw]; exact hm, fun v hv hne => ?_⟩
    rw [hw] at hv hne
    have hv' := eq_seqPrefix_of_prefix hv
    have hvl : v.length < m := by
      have := hv.length_le
      rw [seqPrefix_length] at this
      rcases this.lt_or_eq with h | h
      · exact h
      · exfalso; apply hne; rw [hv', h]
    rw [hv']
    exact not_le.mp (hmmin _ hvl)
  have htm : t ≤ m := by
    by_contra hc
    push Not at hc
    have := μ.seqPrefix_anti (S : ℕ → α) hc.le
    rw [← hu] at this
    linarith
  have hbr : branchInd (fun i => w.getD i a0) u = 1 := by
    have h1 : seqPrefix (fun i => w.getD i a0) u.length = u := by
      rw [hul]
      have h2 := seqPrefix_take (fun i => w.getD i a0) (show t ≤ w.length by rw [hwl]; exact htm)
      rw [seqPrefix_extend a0 w] at h2
      rw [← h2, hw, seqPrefix_take _ htm, hu]
    unfold branchInd
    exact ite_eq_left_of_eq_true _ _ (eq_true h1)
  -- lower bound on the capital
  have hMu : ENNReal.ofReal ((1 / 2 : ℝ) ^ j * r j k ^ ε * μ.ν w ^ s0) ≤ M u := by
    have h1 : Wt j k * (nuE μ.ν w ^ s0 * branchInd (fun i => w.getD i a0) u) ≤ term (j, k) u :=
      mul_le_mul' le_rfl (ENNReal.le_tsum (f := fun v : P j k =>
        nuE μ.ν (v : List α) ^ s0 * branchInd (fun i => (v : List α).getD i a0) u) ⟨w, hwP⟩)
    refine le_trans ?_ (h1.trans (ENNReal.le_tsum (f := fun p => term p u) (j, k)))
    rw [hbr, mul_one]
    have h2 : ENNReal.ofReal ((1 / 2 : ℝ) ^ j) = (2⁻¹ : ℝ≥0∞) ^ j := by
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    simp only [Wt, nuE]
    rw [ENNReal.ofReal_rpow_of_nonneg (μ.nonneg _) hs0,
      ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg (hrpos j k).le _)),
      ENNReal.ofReal_mul (by positivity), h2]
  have hd1 : (1 / 2 : ℝ) ^ j * r j k ^ ε * μ.ν w ^ s0 / μ.ν u ^ s ≤ d u :=
    div_le_div_of_nonneg_right ((ENNReal.ofReal_le_iff_le_toReal (hMtop u)).mp hMu)
      (hνs u).le
  -- the real estimate
  have hrx : μ.ν u / 2 ≤ r j k := by linarith
  have hyx : δ0 / 2 * μ.ν u ≤ μ.ν w := by
    have h1 := mul_le_mul_of_nonneg_left hkprev hδ0.le
    have h2 := hPlow j k w hwP
    nlinarith
  have hxε0 : 0 < μ.ν u ^ ε := Real.rpow_pos_of_pos hx ε
  have hxs0 : 0 < μ.ν u ^ s0 := Real.rpow_pos_of_pos hx s0
  have h2ε : 0 < (2 : ℝ) ^ ε := Real.rpow_pos_of_pos (by norm_num) ε
  have hest : K / μ.ν u ^ ε ≤ (1 / 2 : ℝ) ^ j * r j k ^ ε * μ.ν w ^ s0 / μ.ν u ^ s := by
    have e1 : (μ.ν u / 2) ^ ε ≤ r j k ^ ε := Real.rpow_le_rpow (by positivity) hrx hεpos.le
    have e2 : (δ0 / 2 * μ.ν u) ^ s0 ≤ μ.ν w ^ s0 := Real.rpow_le_rpow (by positivity) hyx hs0
    have e3 : μ.ν u ^ s = μ.ν u ^ s0 * μ.ν u ^ ε * μ.ν u ^ ε := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; rw [hε]; ring
    calc K / μ.ν u ^ ε
        = (1 / 2 : ℝ) ^ j * (μ.ν u / 2) ^ ε * (δ0 / 2 * μ.ν u) ^ s0 / μ.ν u ^ s := by
          rw [Real.div_rpow hx.le (by norm_num), Real.mul_rpow (by positivity) hx.le, e3, hK]
          field_simp
      _ ≤ (1 / 2 : ℝ) ^ j * r j k ^ ε * μ.ν w ^ s0 / μ.ν u ^ s := by
          apply div_le_div_of_nonneg_right _ (hνs u).le
          apply mul_le_mul _ e2 (by positivity)
            (mul_nonneg (by positivity) (Real.rpow_nonneg (hrpos j k).le _))
          exact mul_le_mul_of_nonneg_left e1 (by positivity)
  have hxε : μ.ν u ^ ε ≤ K / B' := by
    calc μ.ν u ^ ε ≤ ((K / B') ^ ε⁻¹) ^ ε :=
          Real.rpow_le_rpow hx.le (hνu.trans (by rw [hT]; exact min_le_right _ _)) hεpos.le
      _ = K / B' := Real.rpow_inv_rpow (div_pos hKpos hB'pos).le hεpos.ne'
  have hB : B ≤ K / μ.ν u ^ ε := by
    rw [le_div_iff₀ hxε0]
    calc B * μ.ν u ^ ε ≤ B' * μ.ν u ^ ε := mul_le_mul_of_nonneg_right hBB' hxε0.le
      _ ≤ B' * (K / B') := mul_le_mul_of_nonneg_left hxε hB'pos.le
      _ = K := by field_simp
  exact hB.trans (hest.trans hd1)

/-- `inf G^{ν,str}(X) ≤ Dim^ν_P(X)`. -/
theorem nuStrongGaleDim_le_lmPackingDimension [Nontrivial α] (X : Set (NuSpace μ)) :
    nuStrongGaleDim μ.ν X ≤ lmPackingDimension X := by
  refine le_of_forall_gt_imp_ge_of_dense fun q hq => ?_
  rcases eq_top_or_lt_top q with rfl | hlt
  · exact le_top
  have hq' : lmPackingDimension X < ENNReal.ofReal q.toReal := by
    rwa [ENNReal.ofReal_toReal hlt.ne]
  calc nuStrongGaleDim μ.ν X ≤ ENNReal.ofReal q.toReal :=
        iInf₂_le _ (μ.mem_nuStrongGaleSet_of_lt X hq')
    _ = q := ENNReal.ofReal_toReal hlt.ne

/-- **Lutz–Mayordomo, Theorem 3.6, (3.5).** For a strongly positive
probability measure `ν` on `Σ^∞` (`|Σ| ≥ 2`) and every `X ⊆ Σ^∞`,
`Dim^ν_P(X) = inf G^{ν,str}(X) = inf Ĝ^{ν,str}(X)`, where `Dim^ν_P` is the
packing dimension in the metric `ρ_ν` (Section 3 definition). -/
theorem lutzMayordomo_theorem3_6_packing [Nontrivial α] (X : Set (NuSpace μ)) :
    lmPackingDimension X = nuStrongGaleDim μ.ν X ∧
      lmPackingDimension X = nuStrongSupergaleDim μ.ν X := by
  have h1 := μ.lmPackingDimension_le_nuStrongSupergaleDim X
  have h2 := nuStrongSupergaleDim_le_nuStrongGaleDim μ.ν X
  have h3 := μ.nuStrongGaleDim_le_lmPackingDimension X
  exact ⟨le_antisymm (h1.trans h2) h3, le_antisymm h1 (h2.trans h3)⟩

/-- **Lutz–Mayordomo, Theorem 3.6** (both parts). -/
theorem lutzMayordomo_theorem3_6 [Nontrivial α] (X : Set (NuSpace μ)) :
    (dimH X = nuGaleDim μ.ν X ∧ dimH X = nuSupergaleDim μ.ν X) ∧
      (lmPackingDimension X = nuStrongGaleDim μ.ν X ∧
        lmPackingDimension X = nuStrongSupergaleDim μ.ν X) :=
  ⟨μ.lutzMayordomo_theorem3_6_hausdorff X, μ.lutzMayordomo_theorem3_6_packing X⟩

end StronglyPositiveMeasure

end LutzMayordomo
end Kolmogorov
