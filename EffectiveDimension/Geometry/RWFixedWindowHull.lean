/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RenWangProp64IntervalCounting

namespace Kolmogorov.PointToSet
noncomputable section
open Finset
open scoped BigOperators

/-- The length in bit levels of a contact block in the finite lower hull,
used in the branching-profile argument for Csörnyei–Stull, Theorem 3.7,
equation (14). -/
def fwBlockLength (k e : ℕ → ℕ) (i : ℕ) : ℕ :=
  k (e (i+1)) - k (e i)

/-- The secant slope of a contact block, measured in actual bit levels,
for the lower-hull argument toward Csörnyei–Stull, Theorem 3.7, (14). -/
def fwBlockSlope (k e : ℕ → ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  (f (e (i+1)) - f (e i)) / (fwBlockLength k e i : ℝ)

private theorem fw_level_lt (m : ℕ) (k : ℕ → ℕ)
    (hk : Monotone k) (hstep : ∀ i < m, k i < k (i+1))
    {a b : ℕ} (hab : a < b) (hbm : b ≤ m) :
    k a < k b := by
  exact (hstep a (hab.trans_le hbm)).trans_le
    (hk (show a + 1 ≤ b by omega))

private theorem fw_profile_increment (m : ℕ) (k : ℕ → ℕ) (f : ℕ → ℝ)
    (hf : ∀ i < m, 0 ≤ f (i+1) - f i ∧
      f (i+1) - f i ≤ 2 * ((k (i+1) : ℝ) - k i))
    {a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) :
    0 ≤ f b - f a ∧ f b - f a ≤ 2 * ((k b : ℝ) - k a) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    simp
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst a
      simp
    · obtain ⟨hl, hu⟩ := ih (show a ≤ b by omega) (show b ≤ m by omega)
      obtain ⟨hl', hu'⟩ := hf b (by omega)
      constructor
      · linarith only [hl, hl']
      · linarith only [hu, hu']

private theorem fw_block_slope_real (k e : ℕ → ℕ) (f : ℕ → ℝ)
    (hk : Monotone k) {i : ℕ} (hi : e i ≤ e (i+1)) :
    fwBlockSlope k e f i =
      (f (e (i+1)) - f (e i)) /
        ((k (e (i+1)) : ℝ) - k (e i)) := by
  unfold fwBlockSlope fwBlockLength
  rw [Nat.cast_sub (hk hi)]

/-- The last minimum secant from a sample point is a supporting chord
for every sample from that point to the right endpoint. -/
private theorem fw_supporting_endpoint (m : ℕ) (k : ℕ → ℕ) (f : ℕ → ℝ)
    (hk : Monotone k) (hstep : ∀ i < m, k i < k (i+1))
    {a : ℕ} (ha : a < m) :
    ∃ b : ℕ, a < b ∧ b ≤ m ∧
      (∀ j, a ≤ j → j ≤ m →
        f a + ((f b - f a) / ((k b : ℝ) - k a)) *
          ((k j : ℝ) - k a) ≤ f j) := by
  let g : ℕ → ℝ := fun j => (f j - f a) / ((k j : ℝ) - k a)
  obtain ⟨b, hab, hbm, hmin, -⟩ :=
    rw_right_min g (a := a+1) (b := m) (by omega)
  refine ⟨b, by omega, hbm, ?_⟩
  intro j haj hjm
  by_cases heq : j = a
  · subst j
    simp
  · have hj : a < j := by omega
    have hpos : 0 < (k j : ℝ) - k a := by
      apply sub_pos.mpr
      exact_mod_cast (fw_level_lt m k hk hstep hj hjm)
    have h := hmin j (show a+1 ≤ j by omega) hjm
    change (f b - f a) / ((k b : ℝ) - k a) ≤
      (f j - f a) / ((k j : ℝ) - k a) at h
    have hmul := (le_div_iff₀ hpos).mp h
    linarith only [hmul]

/-- Greedy hull on a tail of the sample interval. Each block supports
all later samples. The natural induction bound is the number of
remaining sample intervals; the vertex map is padded by the endpoint. -/
private theorem fw_hull_tail (m : ℕ) (k : ℕ → ℕ) (f : ℕ → ℝ)
    (hk : Monotone k) (hstep : ∀ i < m, k i < k (i+1)) :
    ∀ n a : ℕ, a ≤ m → m-a ≤ n →
      ∃ B : ℕ, ∃ e : ℕ → ℕ,
        B ≤ m-a ∧ Monotone e ∧ e 0 = a ∧ e B = m ∧
        (∀ i, B ≤ i → e i = m) ∧
        (∀ i < B, e i < e (i+1)) ∧
        (∀ i < B, ∀ j, e i ≤ j → j ≤ m →
          f (e i) + fwBlockSlope k e f i *
            ((k j : ℝ) - k (e i)) ≤ f j) := by
  intro n
  induction n with
  | zero =>
    intro a ha hn
    have ham : a = m := by omega
    subst a
    refine ⟨0, fun _ => m, by omega, ?_, rfl, rfl, ?_, ?_, ?_⟩
    · intro i j _
      exact le_rfl
    · intro i _
      rfl
    · intro i hi
      omega
    · intro i hi
      omega
  | succ n ih =>
    intro a ha hn
    by_cases ham : a = m
    · subst a
      refine ⟨0, fun _ => m, by omega, ?_, rfl, rfl, ?_, ?_, ?_⟩
      · intro i j _
        exact le_rfl
      · intro i _
        rfl
      · intro i hi
        omega
      · intro i hi
        omega
    · have ha' : a < m := by omega
      obtain ⟨b, hab, hbm, hfirst⟩ :=
        fw_supporting_endpoint m k f hk hstep ha'
      obtain ⟨B, e, hB, hmono, he0, heB, hpad, hstrict, hsupp⟩ :=
        ih b hbm (by omega)
      let d : ℕ → ℕ := fun
        | 0 => a
        | i+1 => e i
      refine ⟨B+1, d, by omega, ?_, rfl, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        cases i with
        | zero =>
          cases j with
          | zero => exact le_rfl
          | succ j =>
            change a ≤ e j
            have h := hmono (Nat.zero_le j)
            rw [he0] at h
            exact hab.le.trans h
        | succ i =>
          cases j with
          | zero => omega
          | succ j =>
            change e i ≤ e j
            exact hmono (by omega)
      · exact heB
      · intro i hi
        cases i with
        | zero => omega
        | succ i =>
          change e i = m
          exact hpad i (by omega)
      · intro i hi
        cases i with
        | zero =>
          change a < e 0
          rw [he0]
          exact hab
        | succ i =>
          change e i < e (i+1)
          exact hstrict i (by omega)
      · intro i hi j hij hjm
        cases i with
        | zero =>
          have h01 : d 0 ≤ d (0+1) := by
            change a ≤ e 0
            rw [he0]
            exact hab.le
          have hsl : fwBlockSlope k d f 0 =
              (f b - f a) / ((k b : ℝ) - k a) := by
            rw [fw_block_slope_real k d f hk (i := 0) h01]
            change (f (e 0) - f a) /
              ((k (e 0) : ℝ) - k a) = _
            rw [he0]
          have haj : a ≤ j := hij
          change f a + fwBlockSlope k d f 0 *
            ((k j : ℝ) - k a) ≤ f j
          rw [hsl]
          exact hfirst j haj hjm
        | succ i =>
          change f (e i) + fwBlockSlope k e f i *
            ((k j : ℝ) - k (e i)) ≤ f j
          exact hsupp i (by omega) j hij hjm

/-- Finite lower convex hull of a sampled nondecreasing 2-Lipschitz
branching profile: contact indices increase from zero to the last
sample, the block slopes lie in [0,2] and are nondecreasing, and
every block chord lies below the sampled profile. This is the hull
arithmetic for the point-robust branching decomposition used to
establish Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7, (14),
via Ren–Wang, Theorem 4.1 and Proposition 6.7. -/
theorem fw_lower_hull
    (m : ℕ) (hm : 0 < m) (k : ℕ → ℕ) (f : ℕ → ℝ)
    (hk : Monotone k)
    (hstep : ∀ i < m, k i < k (i+1))
    (hf : ∀ i < m, 0 ≤ f (i+1) - f i ∧
      f (i+1) - f i ≤ 2 * ((k (i+1) : ℝ) - k i)) :
    ∃ B : ℕ, ∃ e : ℕ → ℕ,
      0 < B ∧ B ≤ m ∧ Monotone e ∧ e 0 = 0 ∧ e B = m ∧
      (∀ i < B, e i < e (i+1)) ∧
      (∀ i < B, 0 ≤ fwBlockSlope k e f i ∧
        fwBlockSlope k e f i ≤ 2) ∧
      (∀ i j, i ≤ j → j < B →
        fwBlockSlope k e f i ≤ fwBlockSlope k e f j) ∧
      (∀ i < B, ∀ j, e i ≤ j → j ≤ e (i+1) →
        f (e i) + fwBlockSlope k e f i *
          ((k j : ℝ) - k (e i)) ≤ f j) := by
  obtain ⟨B, e, hB, hmono, he0, heB, -, hstrict, hsupp⟩ :=
    fw_hull_tail m k f hk hstep m 0 (Nat.zero_le m) (by omega)
  have hBpos : 0 < B := by
    by_contra h
    have hz : B = 0 := by omega
    rw [hz, he0] at heB
    omega
  have hBm : B ≤ m := by omega
  have hlevel : ∀ i ≤ B, e i ≤ m := by
    intro i hi
    rw [← heB]
    exact hmono hi
  have hden : ∀ i < B, 0 < (k (e (i+1)) : ℝ) - k (e i) := by
    intro i hi
    apply sub_pos.mpr
    exact_mod_cast (fw_level_lt m k hk hstep (hstrict i hi)
      (hlevel (i+1) (by omega)))
  have hmul : ∀ i < B, fwBlockSlope k e f i *
      ((k (e (i+1)) : ℝ) - k (e i)) = f (e (i+1)) - f (e i) := by
    intro i hi
    rw [fw_block_slope_real k e f hk (hstrict i hi).le]
    exact div_mul_cancel₀ _ (ne_of_gt (hden i hi))
  have hbounds : ∀ i < B, 0 ≤ fwBlockSlope k e f i ∧
      fwBlockSlope k e f i ≤ 2 := by
    intro i hi
    obtain ⟨hl, hu⟩ := fw_profile_increment m k f hf
      (hstrict i hi).le (hlevel (i+1) (by omega))
    rw [fw_block_slope_real k e f hk (hstrict i hi).le]
    exact ⟨div_nonneg hl (hden i hi).le, (div_le_iff₀ (hden i hi)).2 hu⟩
  have hadj : ∀ i, i+1 < B →
      fwBlockSlope k e f i ≤ fwBlockSlope k e f (i+1) := by
    intro i hi
    have hi' : i < B := by omega
    have hs := hsupp i hi' (e (i+1+1))
      (hmono (show i ≤ i+1+1 by omega)) (hlevel (i+1+1) (by omega))
    have hsplit : (k (e (i+1+1)) : ℝ) - k (e i) =
        ((k (e (i+1)) : ℝ) - k (e i)) +
          ((k (e (i+1+1)) : ℝ) - k (e (i+1))) := by ring
    rw [hsplit, mul_add, hmul i hi'] at hs
    have hle : fwBlockSlope k e f i *
        ((k (e (i+1+1)) : ℝ) - k (e (i+1))) ≤
        f (e (i+1+1)) - f (e (i+1)) := by
      linarith only [hs]
    rw [fw_block_slope_real k e f hk (hstrict (i+1) hi).le]
    exact (le_div_iff₀ (hden (i+1) hi)).2 hle
  have hordered : ∀ i j, i ≤ j → j < B →
      fwBlockSlope k e f i ≤ fwBlockSlope k e f j := by
    intro i j hij hj
    induction j with
    | zero =>
      have heq : i = 0 := by omega
      subst i
      exact le_rfl
    | succ j ih =>
      by_cases heq : i = j+1
      · subst i
        exact le_rfl
      · exact (ih (show i ≤ j by omega) (show j < B by omega)).trans
          (hadj j hj)
  refine ⟨B, e, hBpos, hBm, hmono, he0, heB, hstrict,
    hbounds, hordered, ?_⟩
  intro i hi j hij hj
  exact hsupp i hi j hij (hj.trans (hlevel (i+1) (by omega)))

end
end Kolmogorov.PointToSet
