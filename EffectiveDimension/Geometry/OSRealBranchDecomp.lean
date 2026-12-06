/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSRealRademacher

/-!
# The real branching decomposition

Orponen–Shmerkin, arXiv:2106.03338, Lemma 8.5. Starting with the
quantitative Rademacher partition, process its cells from right to left.
A cell of insufficient slope is extended leftwards to the last crossing
of a line of slope `s`. The only losses are the initial bad cells,
short truncated cells, and an initial segment controlled by the lower
bound on `f`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Set Finset MeasureTheory
open scoped BigOperators

/-- The superlinear alternative in Orponen–Shmerkin, Definition 8.2. -/
def OSRealEpsSuperlinear (f : ℝ → ℝ) (ε a b : ℝ) : Prop :=
  ∀ x ∈ Set.Icc a b,
    f a + (f b - f a) / (b - a) * (x - a) - ε * (b - a) ≤ f x

private theorem os_real_truncate_left {f : ℝ → ℝ} {η ε δ a b d : ℝ}
    (hab : a < b) (hbd : b ≤ d)
    (hrel : δ * (d - a) ≤ b - a) (herr : 2 * η = ε * δ) (hε : 0 ≤ ε)
    (hlin : OSRealEpsLinear f η a d) :
    OSRealEpsLinear f ε a b := by
  intro x hx
  let k := (f d - f a) / (d - a)
  have hrx : |f x - f a - k * (x - a)| ≤ η * (d - a) :=
    hlin x ⟨hx.1, hx.2.trans hbd⟩
  have hrb : |f b - f a - k * (b - a)| ≤ η * (d - a) :=
    hlin b ⟨hab.le, hbd⟩
  have hden : 0 < b - a := sub_pos.mpr hab
  have hratio₀ : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) hden.le
  have hratio₁ : (x - a) / (b - a) ≤ 1 := by
    rw [div_le_iff₀ hden]
    linarith [hx.2]
  have heq : f x - f a - (f b - f a) / (b - a) * (x - a) =
      (f x - f a - k * (x - a)) -
        (f b - f a - k * (b - a)) * ((x - a) / (b - a)) := by
    field_simp [hden.ne']; ring
  rw [heq]
  have hterm : |(f b - f a - k * (b - a)) * ((x - a) / (b - a))| ≤ η * (d - a) := by
    rw [abs_mul, abs_of_nonneg hratio₀]
    calc
      _ ≤ |f b - f a - k * (b - a)| * 1 :=
        mul_le_mul_of_nonneg_left hratio₁ (abs_nonneg _)
      _ = _ := mul_one _
      _ ≤ _ := hrb
  calc
    _ ≤ |f x - f a - k * (x - a)| +
        |(f b - f a - k * (b - a)) * ((x - a) / (b - a))| := abs_sub _ _
    _ ≤ 2 * η * (d - a) := by linarith
    _ = ε * (δ * (d - a)) := by rw [herr]; ring
    _ ≤ ε * (b - a) := mul_le_mul_of_nonneg_left hrel hε

private theorem os_real_last_crossing {g : ℝ → ℝ} {a y : ℝ}
    (ha : 0 ≤ a) (hg : ContinuousOn g (Set.Icc 0 a))
    (h0 : g 0 < y) (h1 : y < g a) :
    ∃ c, 0 ≤ c ∧ c < a ∧ g c = y ∧
      ∀ x ∈ Set.Icc c a, y ≤ g x := by
  let Z : Set ℝ := Set.Icc 0 a ∩ g ⁻¹' ({y} : Set ℝ)
  have hclosed : IsClosed Z :=
    hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcomp : IsCompact Z := isCompact_Icc.of_isClosed_subset hclosed fun _ hx => hx.1
  obtain ⟨z, hz, hzy⟩ := intermediate_value_Icc ha hg
    (show y ∈ Set.Icc (g 0) (g a) from ⟨h0.le, h1.le⟩)
  have hnon : Z.Nonempty := ⟨z, hz, by change g z = y; exact hzy⟩
  obtain ⟨c, hc⟩ := hcomp.exists_isGreatest hnon
  have hcZ : c ∈ Set.Icc 0 a ∩ g ⁻¹' ({y} : Set ℝ) := hc.1
  have hcI : c ∈ Set.Icc 0 a := hcZ.1
  have hcy : g c = y := hcZ.2
  have hca : c < a := lt_of_le_of_ne hcI.2 (fun he => h1.ne' (he ▸ hcy))
  refine ⟨c, hcI.1, hca, hcy, ?_⟩
  intro x hx
  apply le_of_not_gt
  intro hxy
  have hxc : c < x := lt_of_le_of_ne hx.1 (fun he => hxy.ne (he ▸ hcy))
  obtain ⟨w, hw, hwy⟩ := intermediate_value_Icc hx.2
    (hg.mono (fun z hz => ⟨hcI.1.trans (hx.1.trans hz.1), hz.2⟩))
    (show y ∈ Set.Icc (g x) (g a) from ⟨hxy.le, h1.le⟩)
  have hwZ : w ∈ Z := ⟨⟨hcI.1.trans (hx.1.trans hw.1), hw.2⟩, hwy⟩
  exact (not_lt_of_ge (hc.2 hwZ)) (hxc.trans_le hw.1)

private theorem os_real_low_slope_extension {f : ℝ → ℝ} {ε s a b : ℝ}
    (hε : 0 ≤ ε) (ha : 0 ≤ a) (hab : a < b)
    (hf : ContinuousOn f (Set.Icc 0 a))
    (h0 : f 0 < f b - s * b) (hlow : f b - f a < s * (b - a))
    (hlin : OSRealEpsLinear f ε a b) :
    ∃ c, 0 ≤ c ∧ c < a ∧ (f b - f c) / (b - c) = s ∧
      OSRealEpsSuperlinear f ε c b := by
  let g : ℝ → ℝ := fun x => f x - s * x
  have hlinear : Continuous (fun x : ℝ => s * x) := continuous_const.mul continuous_id
  have hg : ContinuousOn g (Set.Icc 0 a) := hf.sub hlinear.continuousOn
  obtain ⟨c, hc, hca, heq, hleft⟩ :=
    os_real_last_crossing (g := g) (y := g b) ha hg (by simpa [g] using h0)
      (by dsimp [g]; linarith)
  have hcb : c < b := hca.trans hab
  have hs : (f b - f c) / (b - c) = s := by
    apply (div_eq_iff (sub_ne_zero.mpr hcb.ne')).2
    dsimp [g] at heq
    nlinarith
  refine ⟨c, hc, hca, hs, ?_⟩
  intro x hx
  rw [hs]
  have hlen : ε * (b - a) ≤ ε * (b - c) :=
    mul_le_mul_of_nonneg_left (by linarith) hε
  have hnon : 0 ≤ ε * (b - c) := mul_nonneg hε (sub_nonneg.mpr hcb.le)
  by_cases hxa : x ≤ a
  · have h := hleft x ⟨hx.1, hxa⟩
    dsimp [g] at h heq
    nlinarith
  · have hxI : x ∈ Set.Icc a b := ⟨le_of_not_ge hxa, hx.2⟩
    have hlinx := (abs_le.mp (hlin x hxI)).1
    have hab₀ : 0 < b - a := sub_pos.mpr hab
    let k := (f b - f a) / (b - a)
    have hk : k * (b - a) = f b - f a := by
      dsimp [k]
      exact div_mul_cancel₀ _ hab₀.ne'
    have hks : k ≤ s := (div_le_iff₀ hab₀).2 hlow.le
    have hmul := mul_le_mul_of_nonneg_right hks (sub_nonneg.mpr hx.2)
    change -(ε * (b - a)) ≤ f x - f a - k * (x - a) at hlinx
    dsimp [g] at heq
    calc
      f c + s * (x - c) - ε * (b - c) =
          f b - s * (b - x) - ε * (b - c) := by nlinarith
      _ ≤ f b - k * (b - x) - ε * (b - a) := by nlinarith
      _ ≤ f x := by nlinarith only [hk, hlinx]

/-- Families of long good intervals for the two alternatives of
Orponen–Shmerkin, Lemma 8.5, with an upper bound on the right endpoints. -/
private def OSRealBranchFamily (f : ℝ → ℝ) (ε s R b : ℝ)
    (A : Finset (ℝ × ℝ)) : Prop :=
  (∀ u ∈ A, 0 ≤ u.1 ∧ u.2 ≤ b ∧ R ≤ u.2 - u.1 ∧
    ((OSRealEpsLinear f ε u.1 u.2 ∧ s ≤ (f u.2 - f u.1) / (u.2 - u.1)) ∨
      (OSRealEpsSuperlinear f ε u.1 u.2 ∧ (f u.2 - f u.1) / (u.2 - u.1) = s))) ∧
    (∀ u ∈ A, ∀ v ∈ A, u ≠ v → u.2 ≤ v.1 ∨ v.2 ≤ u.1)

private theorem os_real_branch_mono {f : ℝ → ℝ} {ε s R b d : ℝ}
    {A : Finset (ℝ × ℝ)} (hA : OSRealBranchFamily f ε s R b A) (hbd : b ≤ d) :
    OSRealBranchFamily f ε s R d A := by
  refine ⟨?_, hA.2⟩
  intro u hu
  obtain ⟨hu₀, hub, huR, huG⟩ := hA.1 u hu
  exact ⟨hu₀, hub.trans hbd, huR, huG⟩

private theorem os_real_branch_insert {f : ℝ → ℝ} {ε s R c b : ℝ}
    {A : Finset (ℝ × ℝ)} (hA : OSRealBranchFamily f ε s R c A)
    (hc : 0 ≤ c) (hcb : c < b) (hR : R ≤ b - c)
    (hG : (OSRealEpsLinear f ε c b ∧ s ≤ (f b - f c) / (b - c)) ∨
      (OSRealEpsSuperlinear f ε c b ∧ (f b - f c) / (b - c) = s)) :
    OSRealBranchFamily f ε s R b (insert (c,b) A) ∧
      ∑ u ∈ insert (c,b) A, (u.2 - u.1) = (b-c) + ∑ u ∈ A, (u.2-u.1) := by
  classical
  have hnot : (c,b) ∉ A := by
    intro h
    exact (not_le_of_gt hcb) (hA.1 (c,b) h).2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact ⟨hc, le_rfl, hR, hG⟩
    · exact (os_real_branch_mono hA hcb.le).1 u hu
  · intro u hu v hv huv
    rcases mem_insert.mp hu with rfl | hu
    · rcases mem_insert.mp hv with rfl | hv
      · exact (huv rfl).elim
      · exact Or.inr (hA.1 v hv).2.1
    · rcases mem_insert.mp hv with rfl | hv
      · exact Or.inl (hA.1 u hu).2.1
      · exact hA.2 u hu v hv huv
  · rw [sum_insert hnot]

private theorem os_real_branch_prefix {f : ℝ → ℝ} {ε s t m τ δ η : ℝ}
    {Q : ℕ} {p : ℕ → ℝ} {S : Finset ℕ}
    (hm : 0 < m) (hgap : 0 < t - s) (hε : 0 < ε) (hδ : 0 < δ)
    (herr : 2 * η = ε * δ)
    (hf : ContinuousOn f (Set.Icc 0 m)) (hf0 : f 0 = 0)
    (hlow : ∀ x ∈ Set.Icc 0 m, t*x - ε*m ≤ f x)
    (hp : Monotone p) (hp0 : p 0 = 0) (hpQ : p Q = m)
    (hplen : ∀ i < Q, τ*m ≤ p (i+1) - p i)
    (hlin : ∀ i ∈ S, OSRealEpsLinear f η (p i) (p (i+1))) :
    ∃ A : Finset (ℝ × ℝ), OSRealBranchFamily f ε s (δ*τ*m) m A ∧
      m ≤ (∑ u ∈ A, (u.2-u.1)) + ε*m/(t-s) +
        δ*m + ∑ i ∈ range Q \ S, (p (i+1)-p i) := by
  classical
  let w : ℕ → ℝ := fun i =>
    δ * (p (i+1)-p i) + if i ∈ S then 0 else p (i+1)-p i
  let cost : ℕ → ℝ := fun n => ∑ i ∈ range n, w i
  have hcost (n : ℕ) : cost (n+1) = cost n + w n := sum_range_succ _ _
  have hwn (n : ℕ) : 0 ≤ w n := by
    have hn : 0 ≤ p (n+1) - p n := sub_nonneg.mpr (hp (by omega))
    dsimp [w]
    split_ifs <;> positivity
  have hcost₀ (n : ℕ) : 0 ≤ cost n := sum_nonneg fun i _ => hwn i
  have hcharge (n : ℕ) : δ * (p (n+1)-p n) ≤ w n := by
    dsimp [w]
    have hn : 0 ≤ p (n+1) - p n := sub_nonneg.mpr (hp (by omega))
    split_ifs <;> linarith
  have hcharge_bad (n : ℕ) (hn : n ∉ S) : p (n+1)-p n ≤ w n := by
    have hp' : 0 ≤ p (n+1)-p n := sub_nonneg.mpr (hp (by omega))
    dsimp [w]
    rw [ite_eq_right hn]
    linarith [mul_nonneg hδ.le hp']
  have hp_nonneg (n : ℕ) : 0 ≤ p n := by
    rw [← hp0]
    exact hp (Nat.zero_le n)
  have hcore : ∀ n ≤ Q, ∀ b : ℝ, 0 ≤ b → b ≤ p n →
      ∃ A : Finset (ℝ × ℝ), OSRealBranchFamily f ε s (δ*τ*m) b A ∧
        b ≤ (∑ u ∈ A, (u.2-u.1)) + ε*m/(t-s) + cost n := by
    intro n
    induction n with
    | zero =>
      intro _ b hb hbtop
      refine ⟨∅, by simp [OSRealBranchFamily], ?_⟩
      rw [hp0] at hbtop
      simp only [sum_empty, zero_add, cost, range_zero, add_zero]
      exact hbtop.trans (div_nonneg (mul_nonneg hε.le hm.le) hgap.le)
    | succ n ih =>
      intro hn b hb hbtop
      have hnQ : n < Q := by omega
      have hbM : b ≤ m := by
        rw [← hpQ]
        exact hbtop.trans (hp hn)
      have ha0 : 0 ≤ p n := hp_nonneg n
      have haM : p n ≤ m := by
        rw [← hpQ]
        exact hp hnQ.le
      by_cases hba : b ≤ p n
      · obtain ⟨A, hA, hA'⟩ := ih hnQ.le b hb hba
        refine ⟨A, hA, ?_⟩
        rw [hcost]
        linarith only [hA', hwn n]
      · have hab : p n < b := lt_of_not_ge hba
        by_cases hearly : b ≤ ε*m/(t-s)
        · refine ⟨∅, by simp [OSRealBranchFamily], ?_⟩
          simp only [sum_empty, zero_add]
          linarith only [hearly, hcost₀ (n+1)]
        have hg0 : f 0 < f b - s*b := by
          have he := (div_lt_iff₀ hgap).1 (lt_of_not_ge hearly)
          rw [hf0]
          nlinarith only [he, hlow b ⟨hb, hbM⟩]
        by_cases hsN : n ∈ S
        · by_cases hshort : b - p n ≤ δ * (p (n+1)-p n)
          · obtain ⟨A, hA, hB⟩ := ih hnQ.le (p n) ha0 le_rfl
            refine ⟨A, os_real_branch_mono hA hab.le, ?_⟩
            rw [hcost]
            linarith only [hB, hshort, hcharge n]
          · have hlen : δ * (p (n+1)-p n) ≤ b - p n := le_of_lt (lt_of_not_ge hshort)
            have hR : δ*τ*m ≤ b - p n := by
              calc
                δ*τ*m = δ*(τ*m) := by ring
                _ ≤ δ*(p (n+1)-p n) := mul_le_mul_of_nonneg_left (hplen n hnQ) hδ.le
                _ ≤ b-p n := hlen
            have hlin' : OSRealEpsLinear f ε (p n) b :=
              os_real_truncate_left hab hbtop hlen herr hε.le (hlin n hsN)
            have hex : ∃ c, 0 ≤ c ∧ c ≤ p n ∧ δ*τ*m ≤ b-c ∧
                ((OSRealEpsLinear f ε c b ∧ s ≤ (f b-f c)/(b-c)) ∨
                  (OSRealEpsSuperlinear f ε c b ∧ (f b-f c)/(b-c) = s)) := by
              by_cases hslope : s ≤ (f b-f (p n))/(b-p n)
              · exact ⟨p n, ha0, le_rfl, hR, Or.inl ⟨hlin', hslope⟩⟩
              · have hlo := (div_lt_iff₀ (sub_pos.mpr hab)).1 (lt_of_not_ge hslope)
                obtain ⟨c, hc0, hca, hs, hsup⟩ := os_real_low_slope_extension hε.le ha0 hab
                  (hf.mono (fun x hx => ⟨hx.1, hx.2.trans haM⟩)) hg0 hlo hlin'
                exact ⟨c, hc0, hca.le, by linarith, Or.inr ⟨hsup, hs⟩⟩
            obtain ⟨c, hc, hca, hcR, hG⟩ := hex
            obtain ⟨A, hA, hB⟩ := ih hnQ.le c hc hca
            obtain ⟨hA', hsum⟩ := os_real_branch_insert hA hc (hca.trans_lt hab) hcR hG
            refine ⟨insert (c,b) A, hA', ?_⟩
            rw [hsum, hcost]
            linarith only [hB, hwn n]
        · obtain ⟨A, hA, hB⟩ := ih hnQ.le (p n) ha0 le_rfl
          refine ⟨A, os_real_branch_mono hA hab.le, ?_⟩
          rw [hcost]
          linarith only [hB, hbtop, hcharge_bad n hsN]
  obtain ⟨A, hA, hB⟩ := hcore Q le_rfl m hm.le hpQ.ge
  have hsum : ∑ i ∈ range Q, (p (i+1)-p i) = m := by
    rw [sum_range_sub p, hpQ, hp0, sub_zero]
  have htotal : cost Q = δ*m + ∑ i ∈ range Q \ S, (p (i+1)-p i) := by
    dsimp [cost, w]
    rw [sum_add_distrib, ← mul_sum, hsum, sdiff_eq_filter, sum_filter]
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [hi]
  exact ⟨A, hA, by rw [htotal] at hB; linarith⟩

/-- Orponen–Shmerkin, Lemma 8.5 (real form, total length formulation).
The intervals are pairwise non-overlapping and cover length at least
`m-(1+1/(t-s))*ε*m`. Both endpoint slopes in the two alternatives
are the actual chord slopes. -/
theorem os_real_branch_decomp_lengths {s t : ℝ} (_hs : 0 < s) (_hs' : s < 1)
    (hst : s < t) (_ht : t ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧
      ∀ (m : ℝ), 0 ≤ m → ∀ f : ℝ → ℝ,
        (∀ x ∈ Set.Icc 0 m, ∀ y ∈ Set.Icc 0 m, |f x - f y| ≤ 2 * |x-y|) →
        f 0 = 0 → (∀ x ∈ Set.Icc 0 m, t*x - ε*m ≤ f x) →
        ∃ A : Finset (ℝ × ℝ),
          (∀ u ∈ A, 0 ≤ u.1 ∧ u.2 ≤ m ∧ u.1 < u.2 ∧ τ*m ≤ u.2-u.1 ∧
            ((OSRealEpsLinear f ε u.1 u.2 ∧ s ≤ (f u.2-f u.1)/(u.2-u.1)) ∨
              (OSRealEpsSuperlinear f ε u.1 u.2 ∧ (f u.2-f u.1)/(u.2-u.1) = s))) ∧
          (∀ u ∈ A, ∀ v ∈ A, u ≠ v → u.2 ≤ v.1 ∨ v.2 ≤ u.1) ∧
          m - (∑ u ∈ A, (u.2-u.1)) ≤ C*ε*m := by
  classical
  have hgap : 0 < t-s := sub_pos.mpr hst
  refine ⟨1 + 1/(t-s), by positivity, ?_⟩
  intro ε hε
  let δ : ℝ := min (ε/2) 1
  let η : ℝ := δ*ε/2
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε/2 := min_le_left _ _
  have hη : 0 < η := by dsimp [η]; positivity
  have hηε : η ≤ ε/2 := by dsimp [η]; nlinarith only [hδ₁, hε, mul_nonneg (sub_nonneg.mpr hδ₁) hε.le]
  have herr : 2*η = ε*δ := by dsimp [η]; ring
  obtain ⟨q, hq, hpart⟩ := os_real_rademacher_partition hη (show 0 ≤ (2:ℝ) by norm_num)
  refine ⟨δ*q, mul_pos hδ hq, ?_⟩
  intro m hm f hLip hf0 hlow
  rcases hm.eq_or_lt with rfl | hm
  · refine ⟨∅, by simp, by simp, by simp⟩
  obtain ⟨Q, p, S, hp, hp0, hpQ, hplen, _, hlin, hbad⟩ := hpart 0 m hm f hLip
  simp only [sub_zero] at hplen hbad
  have hf : ContinuousOn f (Set.Icc 0 m) := by
    have hLip' : LipschitzOnWith 2 f (Set.Icc 0 m) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      simpa [Real.dist_eq] using hLip x hx y hy
    exact hLip'.continuousOn
  obtain ⟨A, hA, hB⟩ :=
    os_real_branch_prefix hm hgap hε hδ herr hf hf0 hlow hp hp0 hpQ hplen hlin
  refine ⟨A, ?_, hA.2, ?_⟩
  · intro u hu
    obtain ⟨hu₀, huM, huR, huG⟩ := hA.1 u hu
    exact ⟨hu₀, huM, by linarith [mul_pos (mul_pos hδ hq) hm], huR, huG⟩
  have hloss : δ*m + ∑ i ∈ range Q \ S, (p (i+1)-p i) ≤ ε*m := by
    have hδεm := mul_le_mul_of_nonneg_right hδε hm.le
    have hηεm := mul_le_mul_of_nonneg_right hηε hm.le
    linarith
  have heq : (1+1/(t-s))*ε*m = ε*m + ε*m/(t-s) := by ring
  rw [heq]
  linarith

/-- Orponen–Shmerkin, Lemma 8.5 as printed, with the uncovered set
measured by Lebesgue measure. -/
theorem os_real_branch_decomp {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hst : s < t) (ht : t ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧
      ∀ (m : ℝ), 0 ≤ m → ∀ f : ℝ → ℝ,
        (∀ x ∈ Set.Icc 0 m, ∀ y ∈ Set.Icc 0 m, |f x - f y| ≤ 2 * |x-y|) →
        f 0 = 0 → (∀ x ∈ Set.Icc 0 m, t*x - ε*m ≤ f x) →
        ∃ A : Finset (ℝ × ℝ),
          (∀ u ∈ A, 0 ≤ u.1 ∧ u.2 ≤ m ∧ u.1 < u.2 ∧ τ*m ≤ u.2-u.1 ∧
            ((OSRealEpsLinear f ε u.1 u.2 ∧ s ≤ (f u.2-f u.1)/(u.2-u.1)) ∨
              (OSRealEpsSuperlinear f ε u.1 u.2 ∧ (f u.2-f u.1)/(u.2-u.1) = s))) ∧
          (∀ u ∈ A, ∀ v ∈ A, u ≠ v → u.2 ≤ v.1 ∨ v.2 ≤ u.1) ∧
          volume (Set.Icc 0 m \ ⋃ u ∈ A, Set.Icc u.1 u.2) ≤ ENNReal.ofReal (C*ε*m) := by
  obtain ⟨C, hC, h⟩ := os_real_branch_decomp_lengths hs hs' hst ht
  refine ⟨C, hC, ?_⟩
  intro ε hε
  obtain ⟨τ, hτ, h⟩ := h ε hε
  refine ⟨τ, hτ, ?_⟩
  intro m hm f hLip hf0 hlow
  obtain ⟨A, hA, hdisj, hsum⟩ := h m hm f hLip hf0 hlow
  have hD : (A : Set (ℝ × ℝ)).PairwiseDisjoint (fun u => Set.Ico u.1 u.2) := by
    intro u hu v hv huv
    have horder := hdisj u hu v hv huv
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    rcases horder with h | h
    · exact (not_lt_of_ge (h.trans hx'.1)) hx.2
    · exact (not_lt_of_ge (h.trans hx.1)) hx'.2
  have hbounds : ∀ u ∈ A, 0 ≤ u.1 ∧ u.1 ≤ u.2 ∧ u.2 ≤ m := by
    intro u hu
    obtain ⟨hu₀, huM, hult, _⟩ := hA u hu
    exact ⟨hu₀, hult.le, huM⟩
  refine ⟨A, hA, hdisj, ?_⟩
  apply (os_real_interval_family_measure (a := 0) (b := m) A hbounds hD).trans
  apply ENNReal.ofReal_le_ofReal
  simpa only [sub_zero] using hsum

end

end Kolmogorov.PointToSet
