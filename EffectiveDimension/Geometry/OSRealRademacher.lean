/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSRademacher

/-!
# Orponen–Shmerkin, Lemma 8.4 on real intervals

Sampling sufficiently finely transfers the discrete quantitative Rademacher
theorem to arbitrary Lipschitz functions on real intervals, with slack in the
approximation tolerance.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset Set MeasureTheory
open scoped ENNReal

/-- Orponen–Shmerkin Definition 8.2, used in Lemmas 8.4 and 8.5:
uniform approximation by the chord on a real interval. -/
def OSRealEpsLinear (f : ℝ → ℝ) (ε a b : ℝ) : Prop :=
  ∀ x ∈ Set.Icc a b,
    |f x - f a - (f b - f a) / (b - a) * (x - a)| ≤ ε * (b - a)

private theorem os_grid_mem {a b h : ℝ} {N : ℕ}
    (hh : 0 < h) (hN : h * N = b - a) {i : ℕ} (hi : i ≤ N) :
    a + h * i ∈ Set.Icc a b := by
  have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi
  exact ⟨by nlinarith [mul_nonneg hh.le (Nat.cast_nonneg (α := ℝ) i)], by nlinarith [mul_le_mul_of_nonneg_left hi' hh.le]⟩

private theorem os_grid_linear {a b h L η : ℝ} {N u v : ℕ}
    (hh : 0 < h) (hN : h * N = b - a) (huv : u < v) (hv : v ≤ N)
    {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ L * |x-y|)
    (hlin : OSEpsLinear (fun i => f (a + h * i) / h) η u v)
    (herr : 2 * L ≤ η * ((v : ℝ) - u)) :
    OSRealEpsLinear f (2 * η) (a + h * u) (a + h * v) := by
  let A := a + h * u
  let B := a + h * v
  have hAB : A < B := by
    have h' : (u : ℝ) < v := by exact_mod_cast huv
    dsimp [A, B]
    nlinarith [mul_pos hh (sub_pos.mpr h')]
  have hAm : A ∈ Set.Icc a b := os_grid_mem hh hN (huv.le.trans hv)
  have hBm : B ∈ Set.Icc a b := os_grid_mem hh hN hv
  let σ := (f B - f A) / (B - A)
  have hσ : |σ| ≤ L := by
    have hb := hf B hBm A hAm
    rw [abs_of_pos (sub_pos.mpr hAB)] at hb
    dsimp [σ]
    rw [abs_div, abs_of_pos (sub_pos.mpr hAB), div_le_iff₀ (sub_pos.mpr hAB)]
    exact hb
  intro x hx
  change x ∈ Set.Icc A B at hx
  change |f x - f A - σ * (x-A)| ≤ 2 * η * (B-A)
  have hxa : 0 ≤ x - a := sub_nonneg.mpr (hAm.1.trans hx.1)
  let r := (x-a)/h
  have hr : 0 ≤ r := div_nonneg hxa hh.le
  have hur : (u : ℝ) ≤ r := by
    dsimp [r]
    rw [le_div_iff₀ hh]
    dsimp [A] at hx
    nlinarith [hx.1]
  have hrv : r ≤ v := by
    dsimp [r]
    rw [div_le_iff₀ hh]
    dsimp [B] at hx
    nlinarith [hx.2]
  let k := ⌊r⌋₊
  have huk : u ≤ k := by
    have hm := Nat.floor_mono hur
    simpa [k] using hm
  have hkv : k ≤ v := by
    have hm := Nat.floor_mono hrv
    simpa [k] using hm
  have hk1 : (k : ℝ) ≤ r := Nat.floor_le hr
  have hk2 : r < (k : ℝ) + 1 := Nat.lt_floor_add_one r
  let y := a+h*k
  have hy : y ∈ Set.Icc a b := os_grid_mem hh hN (hkv.trans hv)
  have hxm : x ∈ Set.Icc a b := ⟨hAm.1.trans hx.1, hx.2.trans hBm.2⟩
  have hry : r*h=x-a := by dsimp [r]; field_simp [hh.ne']
  have hyd : 0 ≤ x-y := by
    dsimp [y]; nlinarith [mul_le_mul_of_nonneg_right hk1 hh.le]
  have hyd' : x-y ≤ h := by
    dsimp [y]; nlinarith [mul_le_mul_of_nonneg_right hk2.le hh.le]
  have hL : 0 ≤ L := (abs_nonneg σ).trans hσ
  have hfy : |f x - f y| ≤ L*h := by
    refine (hf x hxm y hy).trans ?_
    rw [abs_of_nonneg hyd]
    exact mul_le_mul_of_nonneg_left hyd' hL
  have hsy : |σ * (x-y)| ≤ L*h := by
    rw [abs_mul, abs_of_nonneg hyd]
    exact mul_le_mul hσ hyd' hyd hL
  have hdiff : (v : ℝ) - u = (B-A)/h := by
    dsimp [A,B]
    field_simp [hh.ne']; ring
  have hkdiff : (k : ℝ) - u = (y-A)/h := by
    dsimp [y,A]
    field_simp [hh.ne']; ring
  have hl := hlin k huk hkv
  dsimp only at hl
  change |f y / h - f A / h - (f B / h - f A / h) /
    ((v : ℝ) - u) * ((k : ℝ)-u)| ≤ η*((v : ℝ)-u) at hl
  rw [hdiff, hkdiff] at hl
  have heq : f y / h - f A / h - (f B / h - f A / h) /
    ((B-A)/h) * ((y-A)/h) = (f y - f A - σ*(y-A))/h := by
    dsimp [σ]
    field_simp [ne_of_gt hh, ne_of_gt (sub_pos.mpr hAB)]
  rw [heq, abs_div, abs_of_pos hh, div_le_iff₀ hh] at hl
  have hl' : |f y - f A - σ*(y-A)| ≤ η*(B-A) := by
    convert hl using 1
    field_simp [hh.ne']
  have hscale : B-A=h*((v : ℝ)-u) := by dsimp [A,B]; ring
  have hcost : 2*L*h ≤ η*(B-A) := by
    rw [hscale]
    nlinarith [mul_le_mul_of_nonneg_right herr hh.le]
  calc
    _ = |(f y - f A - σ*(y-A)) + ((f x - f y) - σ*(x-y))| := by ring_nf
    _ ≤ |f y - f A - σ*(y-A)| + |(f x-f y)-σ*(x-y)| := abs_add_le _ _
    _ ≤ η*(B-A) + (L*h+L*h) := add_le_add hl'
      ((abs_sub _ _).trans (add_le_add hfy hsy))
    _ ≤ _ := by linarith

/-- Orponen–Shmerkin Lemma 8.4, in partition form, for any fixed Lipschitz
constant. The good cells are selected by a finite set of indices. -/
theorem os_real_rademacher_partition {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (a b : ℝ), a < b → ∀ f : ℝ → ℝ,
      (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ L * |x-y|) →
      ∃ (Q : ℕ) (p : ℕ → ℝ) (S : Finset ℕ), Monotone p ∧ p 0 = a ∧ p Q = b ∧
        (∀ i < Q, τ * (b-a) ≤ p (i+1)-p i) ∧ S ⊆ Finset.range Q ∧
        (∀ i ∈ S, OSRealEpsLinear f ε (p i) (p (i+1))) ∧
        ∑ i ∈ Finset.range Q \ S, (p (i+1)-p i) ≤ ε*(b-a) := by
  let η := ε/2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨τ, hτ, N₀, hdisc⟩ := os_rademacher hη hL
  obtain ⟨K, hK⟩ := exists_nat_gt (2*L/(η*τ))
  let N := max N₀ (K+1)
  have hNN : N₀ ≤ N := le_max_left _ _
  have hN0 : 0 < N := by dsimp [N]; omega
  have hNK : (K : ℝ) ≤ N := by
    exact_mod_cast (show K ≤ N by dsimp [N]; omega)
  have hNsize : 2*L ≤ η*(τ*N) := by
    have h := (div_lt_iff₀ (mul_pos hη hτ)).mp hK
    nlinarith [mul_le_mul_of_nonneg_right hNK (mul_pos hη hτ).le]
  refine ⟨τ,hτ,?_⟩
  intro a b hab f hf
  let h := (b-a)/(N:ℝ)
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN0
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hNpos
  have hN : h*N=b-a := by dsimp [h]; field_simp [hNpos.ne']
  let F : ℕ → ℝ := fun i => f (a+h*i)/h
  have hF (i : ℕ) (hi : i < N) : |F (i+1)-F i| ≤ L := by
    have hb := hf _ (os_grid_mem hh hN (show i + 1 ≤ N by omega))
      _ (os_grid_mem hh hN hi.le)
    push_cast at hb
    rw [show a+h*((i:ℝ)+1)-(a+h*i)=h by ring, abs_of_pos hh] at hb
    dsimp [F]
    push_cast
    rw [← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    exact hb
  obtain ⟨Q,p,S,hp,hp0,hpQ,hlen,hS,hlin,hbad⟩ := hdisc N hNN F hF
  let P : ℕ → ℝ := fun i => a+h*p i
  have hlen' (i : ℕ) : P (i+1)-P i = h*((p (i+1):ℝ)-p i) := by dsimp [P]; ring
  refine ⟨Q,P,S,?_,by simp [P,hp0],by simp [P,hpQ,hN],?_,hS,?_,?_⟩
  · intro i j hij
    have hj : (p i : ℝ) ≤ p j := by exact_mod_cast hp hij
    dsimp [P]; linarith [mul_le_mul_of_nonneg_left hj hh.le]
  · intro i hi
    rw [hlen', ← hN]
    nlinarith [mul_le_mul_of_nonneg_left (hlen i hi) hh.le]
  · intro i hi
    have hiQ := Finset.mem_range.mp (hS hi)
    have hstep := hlen i hiQ
    have hlt : p i < p (i+1) := by
      have h' : (p i : ℝ) < p (i+1) := by linarith [mul_pos hτ hNpos]
      exact_mod_cast h'
    have hv : p (i+1) ≤ N := hpQ ▸ hp (show i + 1 ≤ Q by omega)
    have herror : 2*L ≤ η*((p (i+1):ℝ)-p i) :=
      hNsize.trans (mul_le_mul_of_nonneg_left hstep hη.le)
    have he := os_grid_linear hh hN hlt hv hf (hlin i hi) herror
    rw [show 2 * η = ε by dsimp [η]; ring] at he
    exact he
  · simp_rw [hlen']
    rw [← Finset.mul_sum]
    rw [← hN]
    have hb := mul_le_mul_of_nonneg_left hbad hh.le
    have hηε : η ≤ ε := by dsimp [η]; linarith
    nlinarith [mul_le_mul_of_nonneg_right hηε (mul_nonneg hh.le hNpos.le)]

/-- A finite non-overlapping interval family has complement length at most
the domain length minus the sum of its lengths (Orponen–Shmerkin Lemmas 8.4
and 8.5). Half-open intervals express non-overlap, allowing common endpoints. -/
theorem os_real_interval_family_measure {a b : ℝ} (A : Finset (ℝ × ℝ))
    (hA : ∀ u ∈ A, a ≤ u.1 ∧ u.1 ≤ u.2 ∧ u.2 ≤ b)
    (hd : (A : Set (ℝ × ℝ)).PairwiseDisjoint (fun u => Set.Ico u.1 u.2)) :
    volume (Set.Icc a b \ ⋃ u ∈ A, Set.Icc u.1 u.2) ≤
      ENNReal.ofReal ((b-a) - ∑ u ∈ A, (u.2-u.1)) := by
  let U := ⋃ u ∈ A, Set.Ico u.1 u.2
  have hU : U ⊆ Set.Icc a b := by
    intro x hx
    simp only [U, Set.mem_iUnion] at hx
    obtain ⟨u, hu, hx⟩ := hx
    exact ⟨(hA u hu).1.trans hx.1, hx.2.le.trans (hA u hu).2.2⟩
  have hUC : U ⊆ ⋃ u ∈ A, Set.Icc u.1 u.2 := by
    intro x hx
    simp only [U, Set.mem_iUnion] at hx ⊢
    obtain ⟨u, hu, hx⟩ := hx
    exact ⟨u,hu,hx.1,hx.2.le⟩
  have hm : MeasurableSet U := Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico
  have hsum0 : 0 ≤ ∑ u ∈ A, (u.2-u.1) :=
    Finset.sum_nonneg fun u hu => sub_nonneg.mpr (hA u hu).2.1
  have hv : volume U = ENNReal.ofReal (∑ u ∈ A, (u.2-u.1)) := by
    dsimp only [U]
    rw [measure_biUnion_finset hd fun _ _ => measurableSet_Ico]
    simp only [Real.volume_Ico]
    rw [ENNReal.ofReal_sum_of_nonneg (fun u hu => sub_nonneg.mpr (hA u hu).2.1)]
  have hn : volume U ≠ ⊤ := by rw [hv]; exact ENNReal.ofReal_ne_top
  have he : volume (Set.Icc a b \ U) = volume (Set.Icc a b) - volume U := by
    exact measure_sdiff hU hm.nullMeasurableSet hn
  calc
    _ ≤ volume (Set.Icc a b \ U) := measure_mono (fun _ hx => ⟨hx.1, fun hu => hx.2 (hUC hu)⟩)
    _ = _ := by rw [he, hv, Real.volume_Icc, ENNReal.ofReal_sub _ hsum0]

/-- Orponen–Shmerkin Lemma 8.4, for all real intervals and the prescribed
Lipschitz constant (in particular 1 and 2). The uncovered set is measured
by Lebesgue measure. -/
theorem os_real_rademacher {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (a b : ℝ), a ≤ b → ∀ f : ℝ → ℝ,
      (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ L * |x-y|) →
      ∃ A : Finset (ℝ × ℝ), (∀ u ∈ A, a ≤ u.1 ∧ u.2 ≤ b ∧
        τ*(b-a) ≤ u.2-u.1 ∧ OSRealEpsLinear f ε u.1 u.2) ∧
        (A : Set (ℝ × ℝ)).PairwiseDisjoint (fun u => Set.Ico u.1 u.2) ∧
        volume (Set.Icc a b \ ⋃ u ∈ A, Set.Icc u.1 u.2) ≤ ENNReal.ofReal (ε*(b-a)) := by
  obtain ⟨τ,hτ,hp⟩ := os_real_rademacher_partition hε hL
  refine ⟨τ,hτ,?_⟩
  intro a b hab f hf
  rcases hab.lt_or_eq with hab | rfl
  · obtain ⟨Q,p,S,hm,h0,hQ,hlen,hS,hlin,hbad⟩ := hp a b hab f hf
    let A := S.image fun i => (p i,p (i+1))
    have hpos (i : ℕ) (hi : i < Q) : p i < p (i+1) := by
      linarith [hlen i hi, mul_pos hτ (sub_pos.mpr hab)]
    have hinj : Set.InjOn (fun i => (p i,p (i+1))) (S : Set ℕ) := by
      intro i hi j hj he
      have hiQ := Finset.mem_range.mp (hS hi)
      have hjQ := Finset.mem_range.mp (hS hj)
      have he' := congrArg Prod.fst he
      change p i = p j at he'
      rcases lt_trichotomy i j with h | h | h
      · exact False.elim ((hpos i hiQ).not_ge ((hm (show i + 1 ≤ j by omega)).trans he'.ge))
      · exact h
      · exact False.elim ((hpos j hjQ).not_ge ((hm (show j + 1 ≤ i by omega)).trans he'.le))
    have hAm : ∀ u ∈ A, a ≤ u.1 ∧ u.2 ≤ b ∧
        τ*(b-a) ≤ u.2-u.1 ∧ OSRealEpsLinear f ε u.1 u.2 := by
      intro u hu
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
      have hiQ := Finset.mem_range.mp (hS hi)
      exact ⟨h0 ▸ hm (Nat.zero_le i), hQ ▸ hm (show i + 1 ≤ Q by omega), hlen i hiQ,hlin i hi⟩
    have hd : (A : Set (ℝ × ℝ)).PairwiseDisjoint (fun u => Set.Ico u.1 u.2) := by
      intro u hu v hv hne
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
      have hij : i ≠ j := fun h => hne (by rw [h])
      rw [Function.onFun, Set.disjoint_left]
      intro x hx hy
      rcases lt_or_gt_of_ne hij with h | h
      · exact (lt_irrefl x) (hx.2.trans_le ((hm (show i + 1 ≤ j by omega)).trans hy.1))
      · exact (lt_irrefl x) (hy.2.trans_le ((hm (show j + 1 ≤ i by omega)).trans hx.1))
    refine ⟨A,hAm,hd,(os_real_interval_family_measure A (fun u hu => ?_) hd).trans ?_⟩
    · obtain ⟨ha,hb,hl,-⟩ := hAm u hu
      exact ⟨ha,by linarith [mul_pos hτ (sub_pos.mpr hab)],hb⟩
    · apply ENNReal.ofReal_le_ofReal
      have hsum : ∑ i ∈ Finset.range Q, (p (i+1)-p i) = b-a := by
        rw [Finset.sum_range_sub, h0,hQ]
      have hsplit := Finset.sum_sdiff (f := fun i => p (i+1)-p i) hS
      have he : ∑ u ∈ A, (u.2-u.1) = ∑ i ∈ S, (p (i+1)-p i) := by
        unfold A
        rw [Finset.sum_image]
        exact hinj
      rw [hsum] at hsplit
      linarith
  · refine ⟨∅,by simp,by simp,?_⟩
    simp


end

end Kolmogorov.PointToSet
