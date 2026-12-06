/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullFullDimensionPairs
import EffectiveDimension.Distance.FiedlerStullLemma35Oracle
import EffectiveDimension.Distance.ProfilePartitionShort

/-!
# Unbounded absolute deficit and all-yellow intervals

For Fiedler–Stull (2309.11701), Lemma 35 (33), a full-dimensional
profile supplies arbitrarily long good all-yellow partitions starting
at a fixed sufficiently large precision. The estimate with an error
budget at that fixed precision would bound the absolute distance
complexity deficit along these partitions.
-/

namespace Kolmogorov.PointToSet

open Set Filter
open scoped ENNReal Topology
open EffectiveDimension.Distance.ProfilePartitionInteger

noncomputable section

/-- A good all-yellow interval in Fiedler–Stull (2309.11701), §4.5,
with the two-piece strict doubling condition of §4.1 included. -/
def FS2309GoodAllYellow (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ p : ℕ → ℝ, p 0 = a ∧ p k = b ∧
    (∀ i < k, p i < p (i+1) ∧ p (i+1) ≤ 2*p i ∧ Yellow f (p i) (p (i+1))) ∧
    (∀ i, i+2 ≤ k → 2*p i < p (i+2))

/-- A full-dimensional complexity profile yields a chain of suffix minima of
the tilted interpolated profile. The chain satisfies both doubling conditions
in Fiedler–Stull (2309.11701), Lemma 35 (33). -/
private theorem full_profile_tail_minima (F : ℕ → ℝ) (N : ℕ)
    (hstrip : ∀ n ≥ N, (19/20 : ℝ)*n ≤ F n - n ∧ F n - n ≤ (21/20 : ℝ)*n)
    (T : ℕ) :
    ∃ p : ℕ → ℕ, T ≤ p 0 ∧ 1 ≤ p 0 ∧
      (∀ i, (3/2 : ℝ)*p i ≤ p (i+1) ∧ (p (i+1) : ℝ) ≤ (7/4 : ℝ)*p i) ∧
      (∀ i, ∀ s : ℝ, (p i : ℝ) ≤ s →
        rinterpolate F (p i : ℝ) - p i ≤ rinterpolate F s - s) := by
  have hmin (n : ℕ) (hn : N ≤ n) (hn₀ : 0 < n) :
      ∃ m : ℕ, n ≤ m ∧ (m : ℝ) ≤ (21/19 : ℝ)*n ∧
        ∀ s : ℝ, (m : ℝ) ≤ s →
          rinterpolate F (m : ℝ) - m ≤ rinterpolate F s - s := by
    let g (k : ℕ) : ℝ := F k - k
    obtain ⟨m, hm, hmin⟩ := (Finset.Icc n (2*n)).exists_min_image g
      ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hnm := (Finset.mem_Icc.mp hm).1
    have hmn := hmin n (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    change F m - m ≤ F n - n at hmn
    have hms := hstrip m (hn.trans hnm)
    have hns := hstrip n hn
    have hmupper : (m : ℝ) ≤ (21/19 : ℝ)*n := by linarith only [hms.1, hns.2, hmn]
    have htail (k : ℕ) (hk : n ≤ k) : F m - m ≤ F k - k := by
      by_cases hkn : k ≤ 2*n
      · exact hmin k (Finset.mem_Icc.mpr ⟨hk,hkn⟩)
      · have hk' : (2 : ℝ)*n < k := by exact_mod_cast Nat.lt_of_not_ge hkn
        have hks := (hstrip k (hn.trans hk)).1
        have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith only [hmn,hns.2,hks,hk',hn']
    refine ⟨m,hnm,hmupper,fun s hs => ?_⟩
    have hs0 : 0 ≤ s := (Nat.cast_nonneg m).trans hs
    let k := ⌊s⌋₊
    have hmk : m ≤ k := Nat.le_floor hs
    have hklo : (k : ℝ) ≤ s := Nat.floor_le hs0
    have hkhi : s ≤ (k : ℝ)+1 := (Nat.lt_floor_add_one s).le
    have h₁ := htail k (hnm.trans hmk)
    have h₂ := htail (k+1) (hnm.trans (hmk.trans (Nat.le_succ _)))
    rw [rinterpolate_natCast, rinterpolate_cell_nat F k ⟨hklo,hkhi⟩]
    push_cast at h₂
    have hcomb1 := mul_nonneg (show 0 ≤ (k : ℝ)+1-s by linarith) (sub_nonneg.mpr h₁)
    have hcomb2 := mul_nonneg (sub_nonneg.mpr hklo) (sub_nonneg.mpr h₂)
    nlinarith only [hcomb1,hcomb2]
  let L := max 20 (max N T)
  obtain ⟨a,ha,_,hy⟩ := hmin L (by dsimp [L]; omega) (by dsimp [L]; omega)
  have hnext (m : ℕ) (hm : L ≤ m) :
      ∃ q : ℕ, L ≤ q ∧ (3/2 : ℝ)*m ≤ q ∧ (q : ℝ) ≤ (7/4 : ℝ)*m ∧
        ∀ s : ℝ, (q : ℝ) ≤ s →
          rinterpolate F (q : ℝ) - q ≤ rinterpolate F s - s := by
    let n := ⌈(3/2 : ℝ)*m⌉₊
    have hml : 20 ≤ m := (le_max_left _ _).trans hm
    have hmn : (3/2 : ℝ)*m ≤ n := Nat.le_ceil _
    have hmn' : (n : ℝ) < (3/2 : ℝ)*m+1 := Nat.ceil_lt_add_one (by positivity)
    have hm₀ : (20 : ℝ) ≤ m := by exact_mod_cast hml
    have hmnN : m ≤ n := by exact_mod_cast (show (m : ℝ) ≤ n by linarith)
    obtain ⟨q,hq,hqu,hyq⟩ := hmin n
      ((show N ≤ L by dsimp [L]; omega).trans (hm.trans hmnN)) (by omega)
    have hnq : (n : ℝ) ≤ q := by exact_mod_cast hq
    exact ⟨q, hm.trans (hmnN.trans hq), by linarith, by linarith, hyq⟩
  let S := {m : ℕ // L ≤ m ∧ ∀ s : ℝ, (m : ℝ) ≤ s →
    rinterpolate F (m : ℝ) - m ≤ rinterpolate F s - s}
  let step (m : S) : S := ⟨(hnext m.val m.property.1).choose,
    (hnext m.val m.property.1).choose_spec.1,
    (hnext m.val m.property.1).choose_spec.2.2.2⟩
  let q : ℕ → S := Nat.rec ⟨a,ha,hy⟩ (fun _ m => step m)
  let p (i : ℕ) := (q i).val
  refine ⟨p, ?_, ?_, ?_, fun i => (q i).property.2⟩
  · exact (show T ≤ L by dsimp [L]; omega).trans (q 0).property.1
  · exact (show 1 ≤ L by dsimp [L]; omega).trans (q 0).property.1
  · intro i
    change (3/2 : ℝ)*(q i).val ≤ (step (q i)).val ∧
      ((step (q i)).val : ℝ) ≤ (7/4 : ℝ)*(q i).val
    exact ⟨(hnext (q i).val (q i).property.1).choose_spec.2.1,
      (hnext (q i).val (q i).property.1).choose_spec.2.2.1⟩

/-- For a fixed full-dimensional pair in Fiedler–Stull (2309.11701),
Lemma 35 (33), an eventual unbounded absolute distance deficit is
sufficient to violate the conclusion at natural, hence also real,
endpoints of a good all-yellow interval. The existence of a pair
with that deficit is a separate hypothesis. -/
theorem fs2309_lemma35_deficit_obstruction
    (A B : Set ℕ) (x y : PlanePoint)
    (hy : staticPointDimensions (euclideanPresentation 2) A y = (2,2))
    (hmax : ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r ≥ R,
      (2-ε)*r ≤ (precisionComplexityNat (euclideanPresentation 2)
        (oracleJoin A (pointOracle x)) y (dyadicRadius r) : ℝ))
    (hdef : ∀ M : ℝ, ∃ N : ℕ, ∀ r ≥ N,
      (precisionComplexityNat (euclideanPresentation 1)
        (oracleJoin (oracleJoin A (pointOracle x)) B)
          (euclideanOne (dist x y)) (dyadicRadius r) : ℝ) < (r : ℝ) - M) :
    ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∃ r r₂ : ℕ,
      R ≤ r ∧ r ≤ r₂ ∧
      FS2309GoodAllYellow (rinterpolate (pinnedDistancePrecisionProfile A y)) r r₂ ∧
      (2-ε)*r ≤ (precisionComplexityNat (euclideanPresentation 2)
        (oracleJoin A (pointOracle x)) y (dyadicRadius r) : ℝ) ∧
      (precisionComplexityNat (euclideanPresentation 1)
        (oracleJoin (oracleJoin A (pointOracle x)) B)
          (euclideanOne (dist x y)) (dyadicRadius r₂) : ℝ) < (r₂ : ℝ) - ε*r := by
  intro ε hε R
  let F := pinnedDistancePrecisionProfile A y
  obtain ⟨c,hc,hstrip⟩ := fiedlerStull_profile_strips A y
    (d := 2) (D := 2) (γ := 1/40) (by norm_num) (by norm_num) le_rfl
      (by rw [hy]; norm_num) (by rw [hy]; norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (40*c)
  have hstrip' (n : ℕ) (hn : N ≤ n) :
      (19/20 : ℝ)*n ≤ F n - n ∧ F n - n ≤ (21/20 : ℝ)*n := by
    have hnr : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hs := hstrip n
    change (2-1/40 : ℝ)*n-c ≤ F n ∧ F n ≤ (2+1/40 : ℝ)*n+c at hs
    constructor <;> linarith only [hs.1,hs.2,hN,hnr]
  obtain ⟨R',hR'⟩ := hmax ε hε
  obtain ⟨p,hpR,hp1,hstep,hmin⟩ := full_profile_tail_minima F N hstrip' (max R R')
  have hp_pos (i : ℕ) : 1 ≤ p i := by
    induction i with
    | zero => exact hp1
    | succ i ih =>
      have h := (hstep i).1
      have hi : (1 : ℝ) ≤ p i := by exact_mod_cast ih
      exact_mod_cast (show (1 : ℝ) ≤ p (i+1) by linarith)
  have hp_inc (i : ℕ) : p i < p (i+1) := by
    have h := (hstep i).1
    have hi : (1 : ℝ) ≤ p i := by exact_mod_cast hp_pos i
    exact_mod_cast (show (p i : ℝ) < p (i+1) by linarith)
  have hp_mono : Monotone p := monotone_nat_of_le_succ (fun i => (hp_inc i).le)
  have hp_unbounded (i : ℕ) : i ≤ p i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => have := hp_inc i; omega
  obtain ⟨M,hM⟩ := hdef (ε*(p 0 : ℝ))
  refine ⟨p 0,p (M+1),(le_max_left _ _).trans hpR,hp_mono (Nat.zero_le (M+1)),
    ⟨M+1,Nat.succ_pos M,fun i => p i,rfl,rfl,?_,?_⟩,
    hR' _ ((le_max_right _ _).trans hpR),hM _ ((Nat.le_succ M).trans (hp_unbounded (M+1)))⟩
  · intro i _
    refine ⟨?_, ?_, fun s hs => hmin i s hs.1⟩
    · change (p i : ℝ) < p (i+1)
      exact_mod_cast hp_inc i
    · have h := (hstep i).2
      have hi : (0 : ℝ) ≤ p i := Nat.cast_nonneg _
      change (p (i+1) : ℝ) ≤ 2*(p i : ℝ)
      linarith only [h,hi]
  · intro i _
    have h₁ := (hstep i).1
    have h₂ := (hstep (i+1)).1
    have hi : (1 : ℝ) ≤ p i := by exact_mod_cast hp_pos i
    linarith only [h₁,h₂,hi]


end

end Kolmogorov.PointToSet
