/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullSparseExistence
import EffectiveDimension.Projections.FiedlerStullWeakFamilies

/-!
# Direction sets of positive lower box dimension

Fiedler--Stull, Universal Sets for Projections, Lemma 19 and
Theorem 21. Erasing the binary digits in the blocks
`[a n, K * a n)` for all large `n` gives a direction set whose
dyadic covers at scale `K * a n` use only `2 ^ (a n)` balls, hence a
lower box dimension of at most `1 / K`. Against every oracle the set
contains a direction with the sparse information profile.
-/

namespace Kolmogorov.PointToSet

open Classical
open MeasureTheory
open scoped ENNReal Computability Topology

noncomputable section

/-- The dyadic open-ball formulation of lower box dimension at most `ε`. -/
def HasLowerBoxDimensionAtMost (D : Set PlanePoint) (ε : ℝ) : Prop :=
  ∀ δ : ℝ, ε < δ → ∀ N : ℕ, ∃ n ≥ N, ∃ S : Finset PlanePoint,
    (S.card : ℝ) ≤ (2 : ℝ) ^ (δ * (n : ℝ)) ∧
    D ⊆ ⋃ x ∈ S, Metric.ball x ((2 : ℝ) ^ (-(n : ℤ)))

theorem HasLowerBoxDimensionAtMost.mono {D : Set PlanePoint} {ε ε' : ℝ}
    (h : HasLowerBoxDimensionAtMost D ε) (hle : ε ≤ ε') :
    HasLowerBoxDimensionAtMost D ε' :=
  fun δ hδ N => h δ (lt_of_le_of_lt hle hδ) N

/-- The erased digit blocks `[a n, K * a n)` for `n ≥ N₀`. -/
def fiedlerStullBlockMask (K N₀ : ℕ) : Set ℕ :=
  {i | ∃ n : ℕ, N₀ ≤ n ∧ fiedlerStullSparsePrecision n ≤ i ∧
    i < K * fiedlerStullSparsePrecision n}

/-- Directions in the short arc whose fractional parameter bits are
supported outside the erased blocks. -/
def fiedlerStullBlockDirections (K N₀ : ℕ) : Set PlanePoint :=
  stullProjectionAngle '' binaryImage (fiedlerStullBlockMask K N₀)ᶜ

private theorem fswErased_zero (K N₀ m u : ℕ) (hm : m ≤ N₀)
    (hu : u ≤ fiedlerStullSparsePrecision m) :
    fiedlerStullErasedCount (fiedlerStullBlockMask K N₀) u = 0 := by
  unfold fiedlerStullErasedCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hir,him⟩ := Finset.mem_filter.mp hi
  have hiu := Finset.mem_range.mp hir
  obtain ⟨k,hk,hka,_⟩ := him
  have h := fiedlerStullSparsePrecision_strictMono.monotone (hm.trans hk)
  omega

theorem fswErased_before_next (K N₀ n u : ℕ)
    (hu : u ≤ fiedlerStullSparsePrecision (n+1)) :
    fiedlerStullErasedCount (fiedlerStullBlockMask K N₀) u ≤
      K * fiedlerStullSparsePrecision n := by
  unfold fiedlerStullErasedCount
  have hsub : (Finset.range u).filter
      (fun i => i ∈ fiedlerStullBlockMask K N₀) ⊆
      Finset.range (K * fiedlerStullSparsePrecision n) := by
    intro i hi
    obtain ⟨hir,him⟩ := Finset.mem_filter.mp hi
    have hiu := Finset.mem_range.mp hir
    obtain ⟨k,_,hka,hkb⟩ := him
    have hkn : k ≤ n := by
      by_contra! h
      have hle := fiedlerStullSparsePrecision_strictMono.monotone
        (show n+1 ≤ k by omega)
      omega
    exact Finset.mem_range.mpr (hkb.trans_le
      (Nat.mul_le_mul_left K (fiedlerStullSparsePrecision_strictMono.monotone hkn)))
  simpa only [Finset.card_range] using Finset.card_le_card hsub

theorem fswErased_before_log (K N₀ n u : ℕ) (hK : K ≤ N₀) (h2 : 2 ≤ N₀)
    (hu : u ≤ fiedlerStullSparsePrecision n) :
    (fiedlerStullErasedCount (fiedlerStullBlockMask K N₀) u : ℝ) ≤
      finiteFibreAllowance (fiedlerStullSparsePrecision n) := by
  by_cases hn : n ≤ N₀
  · rw [fswErased_zero K N₀ n u hn hu, Nat.cast_zero]
    exact (by norm_num : (0 : ℝ) ≤ 1).trans (fsAllowance_one _)
  · obtain ⟨n',rfl⟩ : ∃ n', n = n'+1 := ⟨n-1, by omega⟩
    have hn' : N₀ ≤ n' := by omega
    have hge := fsPrecision_ge n'
    have hKa : K ≤ fiedlerStullSparsePrecision n' := by omega
    have h4 : 4 ≤ fiedlerStullSparsePrecision n' := by omega
    have hKpow : K * fiedlerStullSparsePrecision n' ≤
        2 ^ fiedlerStullSparsePrecision n' :=
      calc K * fiedlerStullSparsePrecision n'
          ≤ fiedlerStullSparsePrecision n' * fiedlerStullSparsePrecision n' :=
            Nat.mul_le_mul_right _ hKa
        _ = fiedlerStullSparsePrecision n' ^ 2 := (sq _).symm
        _ ≤ 2 ^ fiedlerStullSparsePrecision n' := fsSquare_le_pow _ h4
    have hnat := (fswErased_before_next K N₀ n' u hu).trans hKpow
    have hcast : (fiedlerStullErasedCount (fiedlerStullBlockMask K N₀) u : ℝ) ≤
        (2 : ℝ) ^ fiedlerStullSparsePrecision n' := by exact_mod_cast hnat
    have heq : Real.logb 2 (fiedlerStullSparsePrecision (n'+1) : ℝ) =
        (2 : ℝ) ^ fiedlerStullSparsePrecision n' := by
      change Real.logb 2 ((2 ^ (2 ^ fiedlerStullSparsePrecision n') : ℕ) : ℝ) = _
      push_cast
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
        mul_one]
      norm_num
    have hlog := Real.logb_le_logb_of_le
      (by norm_num : (1 : ℝ) < 2)
      (show 0 < (fiedlerStullSparsePrecision (n'+1) : ℝ) by
        have h := fsPrecision_ge (n'+1)
        exact_mod_cast (show 0 < fiedlerStullSparsePrecision (n'+1) by omega))
      (show (fiedlerStullSparsePrecision (n'+1) : ℝ) ≤
        (fiedlerStullSparsePrecision (n'+1) : ℝ) + 2 by linarith)
    rw [heq] at hlog
    unfold finiteFibreAllowance finiteConditionedLog
    linarith only [hcast,hlog]

/-- All directions of the block family lie on the unit circle. -/
theorem fiedlerStullBlockDirections_unit (K N₀ : ℕ) :
    ∀ e ∈ fiedlerStullBlockDirections K N₀, ‖e‖ = 1 := by
  rintro _ ⟨t,_ht,rfl⟩
  exact fsAngle_norm t

/-- Lemma 19: the block family realizes the all-oracle sparse direction
profile with erased lengths at most `K * a n`. -/
theorem fiedlerStullBlockDirections_profile (K N₀ : ℕ) (hK : K ≤ N₀) (h2 : 2 ≤ N₀) :
    FiedlerStullProfileFamily (fiedlerStullBlockDirections K N₀) 1
      fiedlerStullSparsePrecision (fun n => K * fiedlerStullSparsePrecision n) := by
  intro A
  obtain ⟨t,ht,hK'⟩ := exists_fiedlerStull_maskedDirection
    (fiedlerStullBlockMask K N₀) A
  let e := stullProjectionAngle t
  refine ⟨e, ⟨t,ht,rfl⟩, fsAngle_norm t, 6, by norm_num, ?_⟩
  have hlower (u : ℕ) :
      (u : ℝ) - (fiedlerStullErasedCount (fiedlerStullBlockMask K N₀) u : ℝ) - 5 ≤
        finiteFibrePointCost A e u := by
    have h := hK' u
    have hc := fsErasedCount_le (fiedlerStullBlockMask K N₀) u
    have hcast :
        ((u - fiedlerStullErasedCount (fiedlerStullBlockMask K N₀) u : ℕ) : ℝ) ≤
          (precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius u) : ℝ)+5 := by
      exact_mod_cast h
    rw [Nat.cast_sub hc] at hcast
    change _ ≤ (precisionComplexityNat (euclideanPresentation 2) A e (dyadicRadius u) : ℝ)
    linarith only [hcast]
  intro n
  constructor
  · intro u hu
    have hcount := fswErased_before_log K N₀ n u hK h2 hu
    have hone := fsAllowance_one (fiedlerStullSparsePrecision n)
    linarith only [hlower u,hcount,hone]
  · intro u _hbu hua
    have hcount : (fiedlerStullErasedCount (fiedlerStullBlockMask K N₀) u : ℝ) ≤
        ((K * fiedlerStullSparsePrecision n : ℕ) : ℝ) := by
      exact_mod_cast fswErased_before_next K N₀ n u hua
    have hone := fsAllowance_one u
    show (1 : ℝ) * (u : ℝ) - ((K * fiedlerStullSparsePrecision n : ℕ) : ℝ) -
      6 * finiteFibreAllowance u ≤ finiteFibrePointCost A e u
    linarith only [hlower u,hcount,hone]

private theorem fswRetained_end_le (K N₀ n : ℕ) (hn : N₀ ≤ n) :
    ((Finset.range (K * fiedlerStullSparsePrecision n)).filter
      (fun i => i ∈ (fiedlerStullBlockMask K N₀)ᶜ)).card ≤
        fiedlerStullSparsePrecision n := by
  have hsub : (Finset.range (K * fiedlerStullSparsePrecision n)).filter
      (fun i => i ∈ (fiedlerStullBlockMask K N₀)ᶜ) ⊆
      Finset.range (fiedlerStullSparsePrecision n) := by
    intro i hi
    obtain ⟨hir,him⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_range.mpr
    by_contra! h
    exact him ⟨n,hn,h,Finset.mem_range.mp hir⟩
  simpa only [Finset.card_range] using Finset.card_le_card hsub

/-- The block family has dyadic open-ball covers with `2 ^ (a n)` balls
at scale `K * a n - 1`, so its lower box dimension is at most `1 / K`. -/
theorem fiedlerStullBlockDirections_lowerBox (K N₀ : ℕ) (hK : 1 ≤ K) :
    HasLowerBoxDimensionAtMost (fiedlerStullBlockDirections K N₀) (1 / (K : ℝ)) := by
  intro δ hδ N
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hδK : 1 < δ * (K : ℝ) := (div_lt_iff₀ hKpos).mp hδ
  have hγ : 0 < δ * (K : ℝ) - 1 := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (δ / (δ * (K : ℝ) - 1))
  let n := max (max N N₀) m
  let a := fiedlerStullSparsePrecision n
  obtain ⟨b,hb⟩ : ∃ b : ℕ, b = K * a := ⟨_,rfl⟩
  let r := b - 1
  have ha : n+2 ≤ a := fsPrecision_ge n
  have hab : a ≤ b := by rw [hb]; exact Nat.le_mul_of_pos_left a hK
  have hr : n+1 ≤ r := by omega
  have hNr : N ≤ r := by
    have : N ≤ n := (le_max_left N N₀).trans (le_max_left _ m)
    omega
  have hn0 : N₀ ≤ n := (le_max_right N N₀).trans (le_max_left _ m)
  have hbr : b = r+1 := by omega
  have hrR : (r : ℝ) + 1 = (K : ℝ) * (a : ℝ) := by
    have h : r + 1 = K * a := by omega
    exact_mod_cast h
  have hmn : (m : ℝ) ≤ (a : ℝ) := by
    have h1 : m ≤ n := le_max_right _ _
    have h2 : n ≤ a := by omega
    exact_mod_cast h1.trans h2
  have hδa : δ ≤ (δ * (K : ℝ) - 1) * (a : ℝ) := by
    have h1 := (div_lt_iff₀ hγ).mp hm
    have h2 := mul_le_mul_of_nonneg_right hmn hγ.le
    nlinarith only [h1,h2]
  have hexp : (a : ℝ) ≤ δ * (r : ℝ) := by
    have hδr : δ * (r : ℝ) = (δ * (K : ℝ)) * (a : ℝ) - δ := by
      rw [show (r : ℝ) = (K : ℝ) * (a : ℝ) - 1 by linarith]
      ring
    rw [hδr]
    nlinarith only [hδa]
  obtain ⟨L,hL,W,hW,hcover,_hdiam⟩ :=
    binaryImage_level_cover (fiedlerStullBlockMask K N₀)ᶜ b
  choose d hd using hW
  let S : Finset PlanePoint :=
    Finset.univ.image (fun j : Fin L => stullProjectionAngle (d j))
  have hcard : S.card ≤ L := by
    calc
      S.card ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_image_le
      _ = L := by simp
  have hbound : S.card ≤ 2^a := by
    apply hcard.trans (hL.trans ?_)
    have h := fswRetained_end_le K N₀ n hn0
    rw [← hb] at h
    exact Nat.pow_le_pow_right (by norm_num) (by convert h)
  have hboundR : (S.card : ℝ) ≤ (2 : ℝ)^a := by exact_mod_cast hbound
  have hpow : (2 : ℝ)^a ≤ (2 : ℝ)^(δ * (r : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  refine ⟨r,hNr,S,hboundR.trans hpow,?_⟩
  have hrad : dyadicRadius b < dyadicRadius r := by
    rw [hbr]
    change ((2 : ℝ)⁻¹)^(r+1) < ((2 : ℝ)⁻¹)^r
    rw [pow_succ]
    have hp : 0 < ((2 : ℝ)⁻¹)^r := by positivity
    calc
      _ < ((2 : ℝ)⁻¹)^r*1 :=
        mul_lt_mul_of_pos_left (by norm_num) hp
      _ = _ := mul_one _
  have hzpow : (2 : ℝ)^(-(r : ℤ)) = dyadicRadius r := by
    simp [dyadicRadius, zpow_neg, inv_pow]
  rw [hzpow]
  rintro e ⟨t,ht,rfl⟩
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hcover ht)
  rw [hd j] at hj
  have hdist : dist t (d j) ≤ dyadicRadius b := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj.1)]
    change t-d j ≤ (2 : ℝ)⁻¹ ^ b
    linarith only [hj.2]
  apply Set.mem_iUnion.mpr
  refine ⟨stullProjectionAngle (d j), Set.mem_iUnion.mpr ⟨?_,?_⟩⟩
  · exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  · exact Metric.mem_ball.mpr ((fsAngle_forward t (d j)).trans_lt
      (hdist.trans_lt hrad))

/-- Lemma 19: for every `ε > 0` a set of unit directions of lower box
dimension at most `ε` realizes the sparse profile with erased lengths
at most `K * a n`, for some fixed `K`, against every oracle. -/
theorem exists_fiedlerStull_weakDirections (ε : ℝ) (hε : 0 < ε) :
    ∃ D : Set PlanePoint, HasLowerBoxDimensionAtMost D ε ∧
      (∀ e ∈ D, ‖e‖ = 1) ∧ ∃ K : ℕ,
      FiedlerStullProfileFamily D 1 fiedlerStullSparsePrecision
        (fun n => K * fiedlerStullSparsePrecision n) := by
  let K := ⌈1 / ε⌉₊
  have hKpos : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hK1 : 1 ≤ K := hKpos
  have hKε : 1 / (K : ℝ) ≤ ε := by
    have h : 1 / ε ≤ (K : ℝ) := Nat.le_ceil _
    have hK0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
    rw [div_le_iff₀ hK0]
    have := (div_le_iff₀ hε).mp h
    linarith
  refine ⟨fiedlerStullBlockDirections K (max K 2),
    (fiedlerStullBlockDirections_lowerBox K (max K 2) hK1).mono hKε,
    fiedlerStullBlockDirections_unit K (max K 2), K,
    fiedlerStullBlockDirections_profile K (max K 2) (le_max_left _ _) (le_max_right _ _)⟩

/-- Theorem 21: for every `ε > 0` some set of unit directions of lower
box dimension at most `ε` contains, for every planar set whose Hausdorff
and packing dimensions agree, a direction of maximal projection
dimension. -/
theorem fiedlerStullTheoremTwentyOne_universal (ε : ℝ) (hε : 0 < ε) :
    ∃ D : Set PlanePoint, HasLowerBoxDimensionAtMost D ε ∧
      (∀ e ∈ D, ‖e‖ = 1) ∧
      ∀ E : Set PlanePoint, dimH E = metricPackingDimension E →
        ∃ e ∈ D, ‖e‖ = 1 ∧ dimH (projectionImage e E) = min (dimH E) 1 := by
  obtain ⟨D,hbox,hunit,K,hprof⟩ := exists_fiedlerStull_weakDirections ε hε
  refine ⟨D,hbox,hunit,fun E hE => ?_⟩
  exact fiedlerStullTheoremTwentyOne_of_profile D fiedlerStullSparsePrecision
    (fun n => K * fiedlerStullSparsePrecision n) K
    fiedlerStullSparsePrecision_strictMono (by norm_num [fiedlerStullSparsePrecision])
    (fun n => le_rfl) hprof E hE

end

end Kolmogorov.PointToSet
