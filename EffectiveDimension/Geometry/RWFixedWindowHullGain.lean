/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RWFixedWindowHull
import EffectiveDimension.Projections.CsornyeiStullEndpoints

/-!
# Gains and mesh blocks of a finite lower hull

The branching-profile estimate for Csörnyei–Stull, Theorem 3.7,
equation (14), uses the incidence exponent of Ren–Wang, Theorem 4.1.
The three slope ranges telescope at their contact vertices. Rounding
each slope down and merging equal mesh indices preserves a supporting
lower bound on each combined block and costs at most one mesh step
times the total precision length.
-/

namespace Kolmogorov.PointToSet
noncomputable section
open Finset
open scoped BigOperators

/-- For `0 < J` and `j ≤ J`, the rate at the `j`-th point of the equal
mesh of `[0,2]` with `J` subintervals, used in the branching decomposition
for Csörnyei–Stull, Theorem 3.7 (14). The formula extends to all natural
`J` and `j`: it is zero when `J = 0` by total real division in Lean,
and exceeds 2 when `0 < J` and `J < j`. -/
def fwMeshRate (J j : ℕ) : ℝ := 2 * (j : ℝ) / (J : ℝ)

private theorem fw_gain_length_cast (k e : ℕ → ℕ)
    (hk : Monotone k) (he : Monotone e) (i : ℕ) :
    (fwBlockLength k e i : ℝ) = (k (e (i+1)) : ℝ) - k (e i) := by
  unfold fwBlockLength
  exact Nat.cast_sub (hk (he (show i ≤ i+1 by omega)))

private theorem fw_gain_secant_product (k e : ℕ → ℕ) (f : ℕ → ℝ)
    (i : ℕ) (h : 0 < fwBlockLength k e i) :
    (fwBlockLength k e i : ℝ) * fwBlockSlope k e f i =
      f (e (i+1)) - f (e i) := by
  have hd : (fwBlockLength k e i : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt h)
  rw [mul_comm]
  unfold fwBlockSlope
  exact div_mul_cancel₀ _ hd

-- Telescoping on an arbitrary finite interval, including an empty interval.
private theorem fw_interval_sum (g F : ℕ → ℝ) (a b : ℕ)
    (hab : a ≤ b)
    (hdiff : ∀ i, a ≤ i → i < b → g i = F (i+1) - F i) :
    (∑ i ∈ range b, g i) - (∑ i ∈ range a, g i) = F b - F a := by
  revert hab hdiff
  induction b with
  | zero =>
    intro hab _
    have ha : a = 0 := by omega
    subst a
    simp
  | succ b ih =>
    intro hab hdiff
    by_cases heq : a = b+1
    · rw [heq]
      simp
    · have hprev := ih (show a ≤ b by omega)
        (fun i hai hib => hdiff i hai (by omega))
      rw [Finset.sum_range_succ, hdiff b (by omega) (by omega)]
      linarith only [hprev]

-- An initial segment of a finite ordered family is determined by its first
-- missing index; the endpoint itself serves as the sentinel.
private theorem fw_initial_cut (N : ℕ) (P : ℕ → Prop)
    (hdown : ∀ i j, i ≤ j → j < N → P j → P i) :
    ∃ a : ℕ, a ≤ N ∧ (∀ i < a, P i) ∧
      (∀ i, a ≤ i → i < N → ¬ P i) := by
  classical
  have hex : ∃ i, i = N ∨ ¬ P i := ⟨N, Or.inl rfl⟩
  let a := Nat.find hex
  have ha : a ≤ N := Nat.find_min' hex (Or.inl rfl)
  have hspec : a = N ∨ ¬ P a := Nat.find_spec hex
  refine ⟨a, ha, ?_, ?_⟩
  · intro i hi
    by_contra hn
    exact (Nat.find_min hex hi) (Or.inr hn)
  · intro i hai hi hp
    rcases hspec with heq | hn
    · omega
    · exact hn (hdown a i hai hi hp)

private theorem fw_exponent_le_average (s u : ℝ) :
    renWangExponent s u ≤ (s+u)/2 := by
  unfold renWangExponent
  exact (min_le_right _ _).trans (min_le_left _ _)

private theorem fw_exponent_debit (s u v h : ℝ)
    (hh : 0 ≤ h) (huv : u ≤ v+h) :
    renWangExponent s u - h ≤ renWangExponent s v := by
  have ha := renWangExponent_le_left s u
  have hb := fw_exponent_le_average s u
  have hc := renWangExponent_le_one s u
  change renWangExponent s u - h ≤ min v (min ((s+v)/2) 1)
  exact le_min (by linarith only [ha, huv])
    (le_min (by linarith only [hb, huv, hh]) (by linarith only [hc, hh]))

/-- The weighted incidence gain of a finite convex lower hull is at
least the Ren–Wang exponent at the global lower rate, times the total
precision, minus the single lower-profile defect. This includes both
endpoint regimes of Ren–Wang, Theorem 4.1, and supplies the gain
inequality for Csörnyei–Stull, Theorem 3.7 (14). -/
theorem fw_hull_gain
    {m B : ℕ} (k e : ℕ → ℕ) (f : ℕ → ℝ)
    (hk : Monotone k) (he : Monotone e)
    (hk0 : k 0 = 0) (he0 : e 0 = 0) (heB : e B = m)
    (hstep : ∀ i < m, k i < k (i+1))
    (heinc : ∀ i < B, e i < e (i+1))
    (hf0 : f 0 = 0)
    {s t D : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (ht : 0 ≤ t) (ht2 : t ≤ 2) (hD : 0 ≤ D)
    (hlow : ∀ j ≤ m, t * (k j : ℝ) - D ≤ f j)
    (hmono : ∀ i j, i ≤ j → j < B →
      fwBlockSlope k e f i ≤ fwBlockSlope k e f j)
    (hsl : ∀ i < B, 0 ≤ fwBlockSlope k e f i ∧
      fwBlockSlope k e f i ≤ 2) :
    renWangExponent s t * (k m : ℝ) - D ≤
      ∑ i ∈ range B, (fwBlockLength k e i : ℝ) *
        renWangExponent s (fwBlockSlope k e f i) := by
  by_cases ht0 : t ≤ 0
  · have htz : t = 0 := le_antisymm ht0 ht
    have hphi : renWangExponent s 0 = 0 := by
      unfold renWangExponent
      exact min_eq_left (le_min (by linarith only [hs]) (by norm_num))
    rw [htz, hphi, zero_mul, zero_sub]
    apply (neg_nonpos.mpr hD).trans
    apply Finset.sum_nonneg
    intro i hi
    have hv := (hsl i (mem_range.mp hi)).1
    apply mul_nonneg (by positivity)
    unfold renWangExponent
    exact le_min hv (le_min (by linarith only [hs, hv]) (by norm_num))
  let L : ℕ → ℝ := fun i => (k (e i) : ℝ)
  let F : ℕ → ℝ := fun i => f (e i)
  let v : ℕ → ℝ := fwBlockSlope k e f
  let w : ℕ → ℝ := fun i => (L (i+1) - L i) * renWangExponent s (v i)
  have hL0 : L 0 = 0 := by simp [L, he0, hk0]
  have hLB : L B = (k m : ℝ) := by simp [L, heB]
  have hF0 : F 0 = 0 := by simp [F, he0, hf0]
  have hlevel (i : ℕ) (hi : i ≤ B) : e i ≤ m := by
    rw [← heB]
    exact he hi
  have hcast (i : ℕ) :
      (fwBlockLength k e i : ℝ) = L (i+1)-L i :=
    fw_gain_length_cast k e hk he i
  have hproduct (i : ℕ) (hi : i < B) :
      (L (i+1)-L i) * v i = F (i+1)-F i := by
    have hei := heinc i hi
    have htop := hlevel (i+1) (by omega)
    have hlt : k (e i) < k (e (i+1)) :=
      (hstep (e i) (hei.trans_le htop)).trans_le
        (hk (show e i+1 ≤ e (i+1) by omega))
    have hlen : 0 < fwBlockLength k e i := by
      unfold fwBlockLength
      omega
    rw [← hcast i]
    exact fw_gain_secant_product k e f i hlen
  obtain ⟨a, ha, halo, hahi⟩ := fw_initial_cut B (fun i => v i < s)
    (fun i j hij hj hp => lt_of_le_of_lt (hmono i j hij hj) hp)
  obtain ⟨b, hb, hblo, hbhi⟩ := fw_initial_cut B (fun i => v i ≤ 2-s)
    (fun i j hij hj hp => le_trans (hmono i j hij hj) hp)
  have hab : a ≤ b := by
    by_contra hn
    have hba : b < a := by omega
    have hp := halo b hba
    have hn' := hbhi b le_rfl (show b < B by omega)
    apply hn'
    linarith only [hp, hs1]
  have hloSum := fw_interval_sum w F 0 a (Nat.zero_le a) (by
    intro i _ hi
    have hv := halo i hi
    have hp : renWangExponent s (v i) = v i := by
      unfold renWangExponent
      exact min_eq_left (le_min (by linarith only [hv]) (by linarith only [hv, hs1]))
    change (L (i+1)-L i) * renWangExponent s (v i) = F (i+1)-F i
    rw [hp]
    exact hproduct i (hi.trans_le ha))
  have hmidSum := fw_interval_sum w (fun i => (s*L i+F i)/2) a b hab (by
    intro i hai hib
    have hiB : i < B := hib.trans_le hb
    have hvs : s ≤ v i := le_of_not_gt (hahi i hai hiB)
    have hvu := hblo i hib
    have hp : renWangExponent s (v i) = (s+v i)/2 := by
      unfold renWangExponent
      rw [min_eq_left (show (s+v i)/2 ≤ 1 by linarith only [hvu])]
      exact min_eq_right (by linarith only [hvs])
    change (L (i+1)-L i) * renWangExponent s (v i) =
      (s*L (i+1)+F (i+1))/2-(s*L i+F i)/2
    rw [hp]
    calc
      (L (i+1)-L i) * ((s+v i)/2) =
          (s*(L (i+1)-L i)+(L (i+1)-L i)*v i)/2 := by ring
      _ = _ := by rw [hproduct i hiB]; ring)
  have hhiSum := fw_interval_sum w L b B hb (by
    intro i hbi hi
    have hv : 2-s < v i := lt_of_not_ge (hbhi i hbi hi)
    have hp : renWangExponent s (v i) = 1 := by
      unfold renWangExponent
      rw [min_eq_right (show (1 : ℝ) ≤ (s+v i)/2 by linarith only [hv])]
      exact min_eq_right (by linarith only [hv, hs1])
    change (L (i+1)-L i) * renWangExponent s (v i) = L (i+1)-L i
    rw [hp, mul_one])
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at hloSum
  have htotal : (∑ i ∈ range B, w i) =
      (s*L b+F b)/2-(s*L a-F a)/2+L B-L b := by
    linarith only [hloSum, hmidSum, hhiSum, hF0]
  have hla : t*L a-D ≤ F a := hlow (e a) (hlevel a ha)
  have hlb : t*L b-D ≤ F b := hlow (e b) (hlevel b hb)
  have hbudget : t*L a + ((s+t)/2)*(L b-L a)+(L B-L b)-D ≤
      ∑ i ∈ range B, w i := by
    rw [htotal]
    nlinarith only [hla, hlb]
  have hA : 0 ≤ L a := by
    rw [← hL0]
    change (k (e 0) : ℝ) ≤ (k (e a) : ℝ)
    exact_mod_cast (hk (he (Nat.zero_le a)))
  have hAB : 0 ≤ L b-L a := by
    apply sub_nonneg.mpr
    change (k (e a) : ℝ) ≤ (k (e b) : ℝ)
    exact_mod_cast (hk (he hab))
  have hBN : 0 ≤ L B-L b := by
    apply sub_nonneg.mpr
    change (k (e b) : ℝ) ≤ (k (e B) : ℝ)
    exact_mod_cast (hk (he hb))
  have hphi₁ := renWangExponent_le_left s t
  have hphi₂ := fw_exponent_le_average s t
  have hphi₃ : renWangExponent s t ≤ 1 :=
    (renWangExponent_mono (le_refl s) ht2).trans (renWangExponent_le_one s 2)
  have hfirst := mul_le_mul_of_nonneg_right hphi₁ hA
  have hmiddle := mul_le_mul_of_nonneg_right hphi₂ hAB
  have hlast := mul_le_mul_of_nonneg_right hphi₃ hBN
  calc
    renWangExponent s t * (k m : ℝ)-D ≤
        t*L a+((s+t)/2)*(L b-L a)+(L B-L b)-D := by
      rw [← hLB]
      nlinarith only [hfirst, hmiddle, hlast]
    _ ≤ ∑ i ∈ range B, w i := hbudget
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      change (L (i+1)-L i)*renWangExponent s (v i) =
        (fwBlockLength k e i : ℝ)*renWangExponent s (v i)
      rw [hcast i]

-- Downward rounding changes a slope by at most one mesh step.
private theorem fw_floor_rate (J : ℕ) (hJ : 0 < J) (v : ℝ)
    (hv : 0 ≤ v) (hv2 : v ≤ 2) :
    let c := ⌊(J : ℝ)*v/2⌋₊
    fwMeshRate J c ≤ v ∧ v ≤ fwMeshRate J c+2/(J : ℝ) ∧ c ≤ J := by
  dsimp only
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hx : 0 ≤ (J : ℝ)*v/2 := by positivity
  have hlo := Nat.floor_le hx
  have hhi := Nat.lt_floor_add_one ((J : ℝ)*v/2)
  have hbound : (J : ℝ)*v/2 ≤ (J : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hv2 hJr.le
    linarith only [h]
  refine ⟨?_, ?_, ?_⟩
  · unfold fwMeshRate
    apply (div_le_iff₀ hJr).mpr
    nlinarith only [hlo]
  · unfold fwMeshRate
    rw [← add_div]
    apply (le_div_iff₀ hJr).mpr
    nlinarith only [hhi]
  · exact_mod_cast (hlo.trans hbound)

-- The end of a maximal constant run of a monotone label sequence.
private theorem fw_run_end (N : ℕ) (c : ℕ → ℕ)
    (hc : ∀ i j, i ≤ j → j < N → c i ≤ c j)
    {a : ℕ} (ha : a < N) :
    ∃ b : ℕ, a < b ∧ b ≤ N ∧
      (∀ j, a ≤ j → j < b → c j = c a) ∧
      (b < N → c a < c b) := by
  classical
  have hex : ∃ i, a ≤ i ∧ (i = N ∨ c a < c i) :=
    ⟨N, ha.le, Or.inl rfl⟩
  let b := Nat.find hex
  have hb : b ≤ N := Nat.find_min' hex ⟨ha.le, Or.inl rfl⟩
  have hspec : a ≤ b ∧ (b = N ∨ c a < c b) := Nat.find_spec hex
  have hab : a < b := by
    by_contra h
    have heq : b = a := by omega
    rcases hspec.2 with hN | hlt
    · omega
    · rw [heq] at hlt
      exact (lt_irrefl _ hlt)
  refine ⟨b, hab, hb, ?_, ?_⟩
  · intro j haj hjb
    have hnot : ¬ c a < c j := by
      intro hlt
      exact (Nat.find_min hex hjb) ⟨haj, Or.inr hlt⟩
    exact le_antisymm (le_of_not_gt hnot) (hc a j haj (hjb.trans_le hb))
  · intro hlt
    exact hspec.2.resolve_left (ne_of_lt hlt)

-- Partition a finite tail into maximal constant runs, with terminal padding.
private theorem fw_run_partition (N : ℕ) (c : ℕ → ℕ)
    (hc : ∀ i j, i ≤ j → j < N → c i ≤ c j) :
    ∀ n a : ℕ, a ≤ N → N-a ≤ n →
      ∃ B : ℕ, ∃ p : ℕ → ℕ,
        Monotone p ∧ p 0 = a ∧ p B = N ∧
        (∀ i < B, p i < p (i+1)) ∧
        (∀ i < B, ∀ j, p i ≤ j → j < p (i+1) → c j = c (p i)) ∧
        (∀ i, i+1 < B → c (p i) < c (p (i+1))) := by
  intro n
  induction n with
  | zero =>
    intro a ha hn
    have h : a = N := by omega
    subst a
    refine ⟨0, fun _ => N, ?_, rfl, rfl, ?_, ?_, ?_⟩
    · intro i j _
      exact le_rfl
    · intro i hi
      omega
    · intro i hi
      omega
    · intro i hi
      omega
  | succ n ih =>
    intro a ha hn
    by_cases haN : a = N
    · subst a
      refine ⟨0, fun _ => N, ?_, rfl, rfl, ?_, ?_, ?_⟩
      · intro i j _
        exact le_rfl
      · intro i hi
        omega
      · intro i hi
        omega
      · intro i hi
        omega
    · have halt : a < N := by omega
      obtain ⟨b, hab, hb, hrun, hnext⟩ := fw_run_end N c hc halt
      obtain ⟨B, p, hp, hp0, hpB, hinc, hconst, hlabels⟩ :=
        ih b hb (by omega)
      let d : ℕ → ℕ := fun
        | 0 => a
        | i+1 => p i
      refine ⟨B+1, d, ?_, rfl, hpB, ?_, ?_, ?_⟩
      · intro i j hij
        cases i with
        | zero =>
          cases j with
          | zero => exact le_rfl
          | succ j =>
            change a ≤ p j
            have h := hp (Nat.zero_le j)
            rw [hp0] at h
            exact hab.le.trans h
        | succ i =>
          cases j with
          | zero => omega
          | succ j =>
            change p i ≤ p j
            exact hp (by omega)
      · intro i hi
        cases i with
        | zero =>
          change a < p 0
          rw [hp0]
          exact hab
        | succ i =>
          change p i < p (i+1)
          exact hinc i (by omega)
      · intro i hi j hji hj
        cases i with
        | zero =>
          change c j = c a
          change a ≤ j at hji
          change j < p 0 at hj
          rw [hp0] at hj
          exact hrun j hji hj
        | succ i =>
          change c j = c (p i)
          exact hconst i (by omega) j hji hj
      · intro i hi
        cases i with
        | zero =>
          have hB : 0 < B := by omega
          have h := (hinc 0 hB).trans_le (hp (show 1 ≤ B by omega))
          rw [hp0, hpB] at h
          change c a < c (p 0)
          rw [hp0]
          exact hnext h
        | succ i =>
          change c (p i) < c (p (i+1))
          exact hlabels i (by omega)

private theorem fw_run_count (N J B : ℕ) (c p : ℕ → ℕ)
    (hc : ∀ i < N, c i ≤ J)
    (hp : Monotone p) (hpB : p B = N)
    (hinc : ∀ i < B, p i < p (i+1))
    (hlabels : ∀ i, i+1 < B → c (p i) < c (p (i+1))) :
    B ≤ J+1 := by
  have hind : ∀ i < B, i ≤ c (p i) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have h := ih (by omega)
      have hlt := hlabels i hi
      omega
  by_cases hB : B = 0
  · omega
  · have hi : B-1 < B := by omega
    have heq : B-1+1 = B := by omega
    have h := hinc (B-1) hi
    rw [heq, hpB] at h
    have hcap := hc (p (B-1)) h
    have hlow := hind (B-1) hi
    have hle := hp (show B-1 ≤ B by omega)
    rw [hpB] at hle
    omega

-- A constant lower slope on a run supports all samples in the combined
-- block, not just the old contact vertices.
private theorem fw_merge_support (k e : ℕ → ℕ) (f : ℕ → ℝ)
    (hk : Monotone k) (he : Monotone e) (N : ℕ)
    (hsupp : ∀ i < N, ∀ j, e i ≤ j → j ≤ e (i+1) →
      f (e i)+fwBlockSlope k e f i*((k j : ℝ)-k (e i)) ≤ f j)
    (r : ℝ) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N)
    (hr : ∀ i, a ≤ i → i < b → r ≤ fwBlockSlope k e f i) :
    ∀ j, e a ≤ j → j ≤ e b →
      f (e a)+r*((k j : ℝ)-k (e a)) ≤ f j := by
  revert hab hb hr
  induction b with
  | zero =>
    intro hab _ _ j hja hjb
    have ha : a = 0 := by omega
    subst a
    have hj : j = e 0 := by omega
    simp [hj]
  | succ b ih =>
    intro hab hb hr j hja hjb
    by_cases heq : a = b+1
    · subst a
      have hj : j = e (b+1) := by omega
      simp [hj]
    · have hab' : a ≤ b := by omega
      have hprev := ih hab' (show b ≤ N by omega)
        (fun i hai hib => hr i hai (by omega))
      by_cases hj : j ≤ e b
      · exact hprev j hja hj
      · have hbj : e b ≤ j := by omega
        have hfirst := hprev (e b) (he hab') le_rfl
        have hsecond := hsupp b (by omega) j hbj hjb
        have hnonneg : 0 ≤ (k j : ℝ)-k (e b) := by
          apply sub_nonneg.mpr
          exact_mod_cast (hk hbj)
        have hmul := mul_le_mul_of_nonneg_right
          (hr b hab' (by omega)) hnonneg
        calc
          f (e a)+r*((k j : ℝ)-k (e a)) =
              f (e a)+r*((k (e b) : ℝ)-k (e a))+
                r*((k j : ℝ)-k (e b)) := by ring
          _ ≤ f (e b)+r*((k j : ℝ)-k (e b)) := by
            linarith only [hfirst]
          _ ≤ f (e b)+fwBlockSlope k e f b*((k j : ℝ)-k (e b)) := by
            linarith only [hmul]
          _ ≤ f j := hsecond

/-- The sampled profile admits a partition from `0` to `m` into a
positive number of blocks, at most `J+1`, with strictly increasing
active endpoints in a monotone endpoint sequence and mesh indices at
most `J`. The affine function anchored at the left sample with the
assigned mesh rate lies below every sample of its block. The total
length-weighted Ren–Wang exponent is at least the exponent at the global
lower rate times the terminal precision, minus `D` and the mesh debit
`2 / J` times that precision. This supplies the bounded branching
decomposition for Csörnyei–Stull, Theorem 3.7 (14), via Ren–Wang,
Theorem 4.1.

The proof constructs the partition from lower-hull contact vertices by
rounding the hull slopes down and merging consecutive equal mesh labels.
The contact-vertex relation, ordered labels on the active blocks, and
comparisons with the original hull slopes are construction properties,
not additional guarantees in the exported existential statement. -/
theorem fw_rounded_hull_blocks
    {m J : ℕ} (hm : 0 < m) (hJ : 0 < J)
    (k : ℕ → ℕ) (f : ℕ → ℝ) (hk : Monotone k)
    (hk0 : k 0 = 0) (hf0 : f 0 = 0)
    (hstep : ∀ i < m, k i < k (i+1))
    (hf : ∀ i < m, 0 ≤ f (i+1) - f i ∧
      f (i+1) - f i ≤ 2 * ((k (i+1) : ℝ) - k i))
    {s t D : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (ht : 0 ≤ t) (ht2 : t ≤ 2) (hD : 0 ≤ D)
    (hlow : ∀ j ≤ m, t * (k j : ℝ) - D ≤ f j) :
    ∃ B : ℕ, ∃ e q : ℕ → ℕ,
      0 < B ∧ B ≤ J+1 ∧ Monotone e ∧
      e 0 = 0 ∧ e B = m ∧
      (∀ i < B, e i < e (i+1) ∧ q i ≤ J) ∧
      (∀ i < B, ∀ j, e i ≤ j → j ≤ e (i+1) →
        f (e i) + fwMeshRate J (q i) *
          ((k j : ℝ) - k (e i)) ≤ f j) ∧
      (renWangExponent s t - 2/(J : ℝ)) * (k m : ℝ) - D ≤
        ∑ i ∈ range B, (fwBlockLength k e i : ℝ) *
          renWangExponent s (fwMeshRate J (q i)) := by
  obtain ⟨N, e, hN, -, he, he0, heN, heinc, hsl, hmono, hsupp⟩ :=
    fw_lower_hull m hm k f hk hstep hf
  have hgain := fw_hull_gain k e f hk he hk0 he0 heN hstep heinc hf0
    hs hs1 ht ht2 hD hlow hmono hsl
  let c : ℕ → ℕ := fun i => ⌊(J : ℝ)*fwBlockSlope k e f i/2⌋₊
  have hc (i : ℕ) (hi : i < N) :
      fwMeshRate J (c i) ≤ fwBlockSlope k e f i ∧
      fwBlockSlope k e f i ≤ fwMeshRate J (c i)+2/(J : ℝ) ∧ c i ≤ J :=
    fw_floor_rate J hJ (fwBlockSlope k e f i) (hsl i hi).1 (hsl i hi).2
  have hcmono : ∀ i j, i ≤ j → j < N → c i ≤ c j := by
    intro i j hij hj
    change ⌊(J : ℝ)*fwBlockSlope k e f i/2⌋₊ ≤
      ⌊(J : ℝ)*fwBlockSlope k e f j/2⌋₊
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hmono i j hij hj) (by positivity)) (by norm_num)
  obtain ⟨B, p, hp, hp0, hpB, hpinc, hconst, hlabels⟩ :=
    fw_run_partition N c hcmono N 0 (Nat.zero_le N) (by omega)
  have hB : 0 < B := by
    by_contra hn
    have hz : B = 0 := by omega
    rw [hz, hp0] at hpB
    omega
  have hBJ := fw_run_count N J B c p (fun i hi => (hc i hi).2.2)
    hp hpB hpinc hlabels
  have hpbound (i : ℕ) (hi : i ≤ B) : p i ≤ N := by
    rw [← hpB]
    exact hp hi
  have hpbefore (i : ℕ) (hi : i < B) : p i < N :=
    (hpinc i hi).trans_le (hpbound (i+1) (by omega))
  let d : ℕ → ℕ := fun i => e (p i)
  let q : ℕ → ℕ := fun i => c (p i)
  have hd : Monotone d := he.comp hp
  have hd0 : d 0 = 0 := by simp [d, hp0, he0]
  have hdB : d B = m := by simp [d, hpB, heN]
  have hdinc (i : ℕ) (hi : i < B) : d i < d (i+1) ∧ q i ≤ J := by
    have hlt := heinc (p i) (hpbefore i hi)
    have hle := he (show p i+1 ≤ p (i+1) by have := hpinc i hi; omega)
    exact ⟨hlt.trans_le hle, (hc (p i) (hpbefore i hi)).2.2⟩
  have hdsupp (i : ℕ) (hi : i < B) (j : ℕ)
      (hja : d i ≤ j) (hjb : j ≤ d (i+1)) :
      f (d i)+fwMeshRate J (q i)*((k j : ℝ)-k (d i)) ≤ f j := by
    apply fw_merge_support k e f hk he N hsupp (fwMeshRate J (q i))
      (p i) (p (i+1)) (hpinc i hi).le (hpbound (i+1) (by omega))
      _ j hja hjb
    intro z haz hzb
    have hzN : z < N := hzb.trans_le (hpbound (i+1) (by omega))
    have heq : c z = q i := hconst i hi z haz hzb
    rw [← heq]
    exact (hc z hzN).1
  let w : ℕ → ℝ := fun i => (fwBlockLength k e i : ℝ) *
    renWangExponent s (fwMeshRate J (c i))
  let W : ℕ → ℝ := fun i => ∑ z ∈ range i, w z
  have hlength : (∑ i ∈ range N, (fwBlockLength k e i : ℝ)) = (k m : ℝ) := by
    calc
      _ = ∑ i ∈ range N, ((k (e (i+1)) : ℝ)-k (e i)) := by
        exact Finset.sum_congr rfl (fun i _ => fw_gain_length_cast k e hk he i)
      _ = _ := by
        exact rw_sum_pieces (p := k ∘ e) (Q := N) (m := k m)
          (by change k (e 0) = 0; rw [he0, hk0])
          (by change k (e N) = k m; rw [heN])
  have hround : (∑ i ∈ range N, (fwBlockLength k e i : ℝ) *
      renWangExponent s (fwBlockSlope k e f i)) ≤
      W N + (2/(J : ℝ))*(k m : ℝ) := by
    have hwidth : 0 ≤ 2/(J : ℝ) := by positivity
    calc
      _ ≤ ∑ i ∈ range N, (w i+(2/(J : ℝ))*(fwBlockLength k e i : ℝ)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hdebit := fw_exponent_debit s (fwBlockSlope k e f i)
          (fwMeshRate J (c i)) (2/(J : ℝ)) hwidth (hc i (mem_range.mp hi)).2.1
        have hle : renWangExponent s (fwBlockSlope k e f i) ≤
            renWangExponent s (fwMeshRate J (c i))+2/(J : ℝ) := by
          linarith only [hdebit]
        calc
          _ ≤ (fwBlockLength k e i : ℝ) *
              (renWangExponent s (fwMeshRate J (c i))+2/(J : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
          _ = _ := by dsimp only [w]; ring
      _ = W N+(2/(J : ℝ))*(k m : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hlength]
  have hweighted (i : ℕ) (hi : i < B) :
      (fwBlockLength k d i : ℝ)*renWangExponent s (fwMeshRate J (q i)) =
        W (p (i+1))-W (p i) := by
    let R : ℝ := renWangExponent s (fwMeshRate J (q i))
    have htelescope := fw_interval_sum w (fun z => (k (e z) : ℝ)*R)
      (p i) (p (i+1)) (hpinc i hi).le (by
        intro z hz hzb
        have heq : c z = q i := hconst i hi z hz hzb
        change (fwBlockLength k e z : ℝ) *
            renWangExponent s (fwMeshRate J (c z)) =
          (k (e (z+1)) : ℝ)*R-(k (e z) : ℝ)*R
        rw [heq, fw_gain_length_cast k e hk he z]
        change ((k (e (z+1)) : ℝ)-k (e z))*R =
          (k (e (z+1)) : ℝ)*R-(k (e z) : ℝ)*R
        ring)
    change W (p (i+1))-W (p i) =
      (k (e (p (i+1))) : ℝ)*R-(k (e (p i)) : ℝ)*R at htelescope
    rw [htelescope, fw_gain_length_cast k d hk hd i]
    change ((k (e (p (i+1))) : ℝ)-k (e (p i)))*R =
      (k (e (p (i+1))) : ℝ)*R-(k (e (p i)) : ℝ)*R
    ring
  have hsum : (∑ i ∈ range B, (fwBlockLength k d i : ℝ) *
      renWangExponent s (fwMeshRate J (q i))) = W N := by
    calc
      _ = ∑ i ∈ range B, (W (p (i+1))-W (p i)) := by
        exact Finset.sum_congr rfl (fun i hi => hweighted i (mem_range.mp hi))
      _ = W (p B)-W (p 0) := Finset.sum_range_sub (fun i => W (p i)) B
      _ = W N := by rw [hpB, hp0]; simp [W]
  refine ⟨B, d, q, hB, hBJ, hd, hd0, hdB, hdinc, hdsupp, ?_⟩
  rw [hsum]
  nlinarith only [hgain, hround]

end
end Kolmogorov.PointToSet
