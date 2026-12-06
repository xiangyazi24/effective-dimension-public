/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.FiedlerStullSparseExistence
import EffectiveDimension.Projections.RadialLineCharts

/-! # Finite masked slope directions for Fiedler–Stull, Proposition 38 -/

namespace Kolmogorov.PointToSet

open Classical
open MeasureTheory
open scoped ENNReal Computability Topology
open scoped BigOperators

noncomputable section

/-- Pullback of a slope direction ball along the complementary binary
splitting relation in Fiedler–Stull, Proposition 38. -/
def fs38SlopeSplitBall (M : Set ℕ) (q : PlanePoint) (r : ℕ) : Set ℝ :=
  {x | ∃ t ∈ binaryImage Mᶜ, ∃ v ∈ binaryImage M,
    x = t + v ∧ dist (radialSlopeDirection t) q < dyadicRadius r}

private theorem fs38Radius_mul_count (M : Set ℕ) (r : ℕ) :
    (2 : ℝ) ^ fiedlerStullErasedCount M r * (17 * dyadicRadius r) =
      17 * dyadicRadius (fiedlerStullRetainedCount M r) := by
  let c := fiedlerStullErasedCount M r
  have hc : c ≤ r := fsErasedCount_le M r
  have hp : (2 : ℝ) ^ r = (2 : ℝ) ^ c * (2 : ℝ) ^ (r-c) := by
    rw [← pow_add, Nat.add_sub_of_le hc]
  change (2 : ℝ) ^ c * (17 * ((2 : ℝ)⁻¹ ^ r)) =
    17 * ((2 : ℝ)⁻¹ ^ (r-c))
  simp only [inv_pow]
  rw [hp]
  field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Uniform outer-measure bound for a ball pulled back through the
complementary splitting relation, for Fiedler–Stull, Proposition 38. -/
theorem fs38_slopeSplitBall_volume_le
    (M : Set ℕ) (q : PlanePoint) (r : ℕ) :
    (volume : Measure ℝ) (fs38SlopeSplitBall M q r) ≤
      17 * (2 : ℝ≥0∞)⁻¹ ^ fiedlerStullRetainedCount M r := by
  rcases Set.eq_empty_or_nonempty (fs38SlopeSplitBall M q r) with he | ⟨x₀,hx₀⟩
  · rw [he, measure_empty]
    exact bot_le
  obtain ⟨t₀,ht₀,v₀,_hv₀,_hx₀eq,ht₀q⟩ := hx₀
  have ht₀I := binaryImage_subset_Icc Mᶜ ht₀
  let ρ := dyadicRadius r
  obtain ⟨L,hL,W,hW,hcover,_hdiam⟩ := binaryImage_level_cover M r
  choose d hd using hW
  let V : Fin L → Set ℝ := fun j =>
    Set.Icc (d j+t₀-8*ρ) (d j+t₀+9*ρ)
  have hsub : fs38SlopeSplitBall M q r ⊆ ⋃ j, V j := by
    intro x hx
    obtain ⟨t,ht,v,hv,rfl,htq⟩ := hx
    have htI := binaryImage_subset_Icc Mᶜ ht
    have htri := dist_triangle (radialSlopeDirection t) q (radialSlopeDirection t₀)
    rw [dist_comm q (radialSlopeDirection t₀)] at htri
    have hdist : dist t t₀ ≤ 8*ρ := by
      calc
        _ ≤ 4 * dist (radialSlopeDirection t) (radialSlopeDirection t₀) := by
          rw [Real.dist_eq]
          exact radialSlopeDirection_inverse_bound
            (abs_le.mpr ⟨by linarith [htI.1], htI.2⟩)
            (abs_le.mpr ⟨by linarith [ht₀I.1], ht₀I.2⟩)
        _ ≤ 8*ρ := by
          change dist (radialSlopeDirection t) q < ρ at htq
          change dist (radialSlopeDirection t₀) q < ρ at ht₀q
          linarith only [htri,htq,ht₀q]
    rw [Real.dist_eq] at hdist
    obtain ⟨htlo,hthi⟩ := abs_le.mp hdist
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hcover hv)
    rw [hd j] at hj
    change d j ≤ v ∧ v ≤ d j+ρ at hj
    apply Set.mem_iUnion.mpr
    refine ⟨j, ?_⟩
    change d j+t₀-8*ρ ≤ t+v ∧ t+v ≤ d j+t₀+9*ρ
    exact ⟨by linarith only [htlo,hj.1], by linarith only [hthi,hj.2]⟩
  have hV (j : Fin L) :
      (volume : Measure ℝ) (V j) = ENNReal.ofReal (17*ρ) := by
    change (volume : Measure ℝ) (Set.Icc (d j+t₀-8*ρ) (d j+t₀+9*ρ)) = _
    rw [Real.volume_Icc]
    congr 1
    ring
  have hL' : (L : ℝ) ≤ (2 : ℝ) ^ fiedlerStullErasedCount M r := by
    exact_mod_cast hL
  have hρ : 0 ≤ 17*ρ := mul_nonneg (by norm_num) (dyadicRadius_pos r).le
  calc
    (volume : Measure ℝ) (fs38SlopeSplitBall M q r) ≤
        (volume : Measure ℝ) (⋃ j, V j) := measure_mono hsub
    _ ≤ ∑' j, (volume : Measure ℝ) (V j) := measure_iUnion_le _
    _ = ENNReal.ofReal ((L : ℝ)*(17*ρ)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg L)]
      simp [hV, tsum_fintype, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ fiedlerStullErasedCount M r * (17*ρ)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hL' hρ)
    _ = 17 * (2 : ℝ≥0∞)⁻¹ ^ fiedlerStullRetainedCount M r := by
      change ENNReal.ofReal ((2 : ℝ) ^ fiedlerStullErasedCount M r *
        (17*dyadicRadius r)) = _
      rw [fs38Radius_mul_count, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 17),
        dyadicRadius, ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num

/-- The slope-chart version of the arbitrary-mask direction lemma for
Fiedler–Stull, Proposition 38. -/
theorem fs38_exists_maskedSlopeDirection (M : Set ℕ) (A : Set ℕ) :
    ∃ t ∈ binaryImage Mᶜ, ∀ r : ℕ,
      fiedlerStullRetainedCount M r ≤
        precisionComplexityNat (euclideanPresentation 2) A
          (radialSlopeDirection t) (dyadicRadius r) + 5 := by
  let P := euclideanPresentation 2
  let k (i : ℕ) := oracleNatComplexity A i
  let U (i : ℕ) : Set ℝ :=
    if h : ∃ r : ℕ, k i + 5 ≤ fiedlerStullRetainedCount M r then
      fs38SlopeSplitBall M (P.ι i) (Nat.find h)
    else ∅
  let H : ℝ≥0∞ := 17 * (2 : ℝ≥0∞)⁻¹ ^ 5
  have hU (i : ℕ) :
      (volume : Measure ℝ) (U i) ≤ H * (2 : ℝ≥0∞)⁻¹ ^ k i := by
    dsimp only [U]
    split_ifs with hi
    · have hs := Nat.find_spec hi
      have hp : (2 : ℝ≥0∞)⁻¹ ^ fiedlerStullRetainedCount M (Nat.find hi) ≤
          (2 : ℝ≥0∞)⁻¹ ^ (k i+5) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
      calc
        _ ≤ 17 * (2 : ℝ≥0∞)⁻¹ ^ fiedlerStullRetainedCount M (Nat.find hi) :=
          fs38_slopeSplitBall_volume_le M _ _
        _ ≤ 17 * (2 : ℝ≥0∞)⁻¹ ^ (k i+5) := by gcongr
        _ = H * (2 : ℝ≥0∞)⁻¹ ^ k i := by
          dsimp only [H]
          rw [pow_add]
          ac_rfl
    · simp
  have hmeasure : (volume : Measure ℝ) (⋃ i, U i) ≤ H := by
    calc
      _ ≤ ∑' i, (volume : Measure ℝ) (U i) := measure_iUnion_le _
      _ ≤ ∑' i, H * (2 : ℝ≥0∞)⁻¹ ^ k i := ENNReal.tsum_le_tsum hU
      _ = H * ∑' i, (2 : ℝ≥0∞)⁻¹ ^ k i := ENNReal.tsum_mul_left
      _ ≤ H * 1 := by
        gcongr
        exact oracle_kraft A
      _ = H := mul_one _
  have hproper : ¬ Set.Ico (0 : ℝ) 1 ⊆ ⋃ i, U i := by
    intro hsub
    have hmono := (measure_mono (μ := (volume : Measure ℝ)) hsub).trans hmeasure
    rw [Real.volume_Ico] at hmono
    have hbad : (1 : ℝ≥0∞) ≤ H := by simpa using hmono
    dsimp only [H] at hbad
    have hlt : (17 : ℝ≥0∞) * 2⁻¹ ^ 5 < 1 := by
      have h2 : (2 : ℝ≥0∞)⁻¹ ^ 5 = ((32 : ℝ≥0∞))⁻¹ := by
        rw [← ENNReal.inv_pow]; norm_num
      rw [h2, ← div_eq_mul_inv]
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    exact absurd hbad (not_le.mpr hlt)
  obtain ⟨x,hx,havoid⟩ := Set.not_subset.mp hproper
  obtain ⟨t,ht,v,hv,hxsum⟩ := fiedlerStull_binaryImage_split M x hx
  refine ⟨t,ht,?_⟩
  intro r
  obtain ⟨i,hi,hki⟩ := staticPointDimensions_attained P A
    (radialSlopeDirection t) (dyadicRadius r) (dyadicRadius_pos r)
  have hcost : precisionComplexityNat P A (radialSlopeDirection t)
      (dyadicRadius r) = k i := by
    unfold precisionComplexityNat
    rw [hki, ENat.toNat_natCast]
  change fiedlerStullRetainedCount M r ≤
    precisionComplexityNat P A (radialSlopeDirection t) (dyadicRadius r)+5
  rw [hcost]
  by_contra! hbad
  have hr : k i+5 ≤ fiedlerStullRetainedCount M r := hbad.le
  have hex : ∃ s : ℕ, k i+5 ≤ fiedlerStullRetainedCount M s := ⟨r,hr⟩
  have hmin : Nat.find hex ≤ r := Nat.find_le hr
  have hmem : x ∈ U i := by
    dsimp only [U]
    split_ifs
    · exact ⟨t,ht,v,hv,hxsum,by
        rw [dist_comm]
        exact hi.trans_le (dyadicRadius_antitone hmin)⟩
  exact havoid (Set.mem_iUnion.mpr ⟨i,hmem⟩)

/-- The erased slope positions for the half-filled blocks of
Fiedler–Stull, Proposition 38. -/
def fs38DirectionErasure (m w : ℕ) : Set ℕ :=
  {n | m * (2*w) ≤ n ∨ w ≤ n % (2*w)}

/-- Every initial precision through the final block retains at least half its
digits, for Fiedler–Stull, Proposition 38. -/
theorem fs38DirectionErasure_count (m w u : ℕ) (hw : 0 < w)
    (hu : u ≤ m*(2*w)) :
    u ≤ 2 * fiedlerStullRetainedCount (fs38DirectionErasure m w) u := by
  let M := fs38DirectionErasure m w
  let E := (Finset.range u).filter (fun n => n ∈ M)
  let F := (Finset.range u).filter (fun n => n ∉ M)
  have hs : E.card + F.card = u := by
    simpa only [E, F, Finset.card_range] using
      Finset.card_filter_add_card_filter_not (s := Finset.range u) (fun n => n ∈ M)
  have hinj : E.card ≤ F.card := by
    apply Finset.card_le_card_of_injOn (fun n : ℕ => n-w)
    · intro n hn
      obtain ⟨hnrange, hnM⟩ := Finset.mem_filter.mp (show n ∈ E from hn)
      have hnu : n < u := Finset.mem_range.mp hnrange
      have hnt : n < m*(2*w) := hnu.trans_le hu
      have hr : w ≤ n % (2*w) := by
        change m*(2*w) ≤ n ∨ w ≤ n % (2*w) at hnM
        exact hnM.resolve_left (not_le_of_gt hnt)
      have hpos : 0 < 2*w := by omega
      have hmod : n % (2*w) < 2*w := Nat.mod_lt n hpos
      have hdecomp := Nat.mod_add_div n (2*w)
      have hsub : n-w = (2*w)*(n/(2*w))+(n%(2*w)-w) := by omega
      have hsmall : n % (2*w)-w < w := by omega
      have hsmall' : n % (2*w)-w < 2*w := by omega
      have hm : (n-w) % (2*w) = n % (2*w)-w := by
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hsmall']
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le n w) hnu), ?_⟩
      change ¬ (m*(2*w) ≤ n-w ∨ w ≤ (n-w) % (2*w))
      rw [hm]
      exact fun h => h.elim (fun h => (not_le_of_gt hnt) (h.trans (Nat.sub_le n w)))
        (not_le_of_gt hsmall)
    · intro n hn z hz heq
      have hge (a : ℕ) (ha : a ∈ E) : w ≤ a := by
        obtain ⟨h1,h2⟩ := Finset.mem_filter.mp ha
        have hlt : a < m*(2*w) := (Finset.mem_range.mp h1).trans_le hu
        change m*(2*w) ≤ a ∨ w ≤ a % (2*w) at h2
        exact (h2.resolve_left (not_le_of_gt hlt)).trans (Nat.mod_le _ _)
      have hn' := hge n hn
      have hz' := hge z hz
      change n-w = z-w at heq
      omega
  change u ≤ 2 * (u-E.card)
  omega

/-- The finite dyadic slope assembled from its integer digits, for
Fiedler–Stull, Proposition 38. -/
def fiedlerStullAlignedBlockSlope (m w : ℕ) (p : Fin m → ℕ) : ℝ :=
  ∑ i : Fin m, (p i : ℝ) / 2^(i.val*(2*w)+w)

/-- The integer value of a binary digit block in Fiedler–Stull, Proposition 38. -/
def fs38DigitWord (b : ℕ → Bool) (w : ℕ) : ℕ :=
  ∑ j ∈ Finset.range w, if b j then 2^(w-(j+1)) else 0

/-- An integer represented by w binary digits is below two to the w,
for Fiedler–Stull, Proposition 38. -/
theorem fs38DigitWord_lt (b : ℕ → Bool) (w : ℕ) :
    fs38DigitWord b w < 2^w := by
  induction w with
  | zero => simp [fs38DigitWord]
  | succ w ih =>
    unfold fs38DigitWord at *
    rw [Finset.sum_range_succ]
    have hsum :
        (∑ j ∈ Finset.range w, (if b j then 2^((w+1)-(j+1)) else 0 : ℕ)) =
          2 * (∑ j ∈ Finset.range w, if b j then 2^(w-(j+1)) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hp : (w+1)-(j+1) = (w-(j+1))+1 := by omega
      rw [hp, pow_succ']
      cases b j <;> simp
    rw [hsum, pow_succ']
    simp only [Nat.sub_self, pow_zero]
    cases b w <;> simp <;> omega

/-- The contribution of a binary digit block to a shifted binary series,
for Fiedler–Stull, Proposition 38. -/
theorem fs38DigitWord_value (b : ℕ → Bool) (s w : ℕ) :
    (fs38DigitWord b w : ℝ) / 2^(s+w) =
      ∑ j ∈ Finset.range w, (if b j then (1:ℝ) else 0) / 2^(s+j+1) := by
  unfold fs38DigitWord
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  cases b j
  · simp
  · simp
    have he : s+w = (w-(j+1))+(s+j+1) := by omega
    rw [show (2:ℝ)^(s+w) = (2:ℝ)^(w-(j+1))*(2:ℝ)^(s+j+1) by rw [← pow_add, ← he]]
    field_simp

/-- Every point in the finite complemented block mask is a dyadic slope
with exactly the allowed integer-digit widths, for Fiedler–Stull, Proposition 38. -/
theorem fs38DirectionErasure_slope (m w : ℕ) (hw : 0 < w) {a : ℝ}
    (ha : a ∈ binaryImage (fs38DirectionErasure m w)ᶜ) :
    ∃ p : Fin m → ℕ, (∀ i, p i < 2^w) ∧ a = fiedlerStullAlignedBlockSlope m w p := by
  obtain ⟨b,hb⟩ := (mem_binaryImage_iff _ a).mp ha
  let p (i : Fin m) := fs38DigitWord (fun j => b (i.val*(2*w)+j)) w
  refine ⟨p, fun i => fs38DigitWord_lt _ _, ?_⟩
  let F (ij : Fin m × Fin w) : ℕ := ij.1.val*(2*w)+ij.2.val
  have hpos : 0 < 2*w := by omega
  have hfmod (i : Fin m × Fin w) :
      F i % (2*w) = i.2.val := by
    have hj : i.2.val < 2*w := by have := i.2.isLt; omega
    rw [show F i = (2*w)*i.1.val+i.2.val by simp only [F]; ac_rfl]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have hfdiv (i : Fin m × Fin w) :
      F i / (2*w) = i.1.val := by
    have hj : i.2.val < 2*w := by have := i.2.isLt; omega
    rw [show F i = (2*w)*i.1.val+i.2.val by simp only [F]; ac_rfl]
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hj, add_zero]
  have hf_inj : Function.Injective F := by
    intro i j he
    have h₁ : i.1.val = j.1.val := by rw [← hfdiv i, ← hfdiv j, he]
    have h₂ : i.2.val = j.2.val := by rw [← hfmod i, ← hfmod j, he]
    exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)
  have hmem (n : ℕ) :
      n ∈ (Finset.univ : Finset (Fin m × Fin w)).image F ↔
        n ∈ (fs38DirectionErasure m w)ᶜ := by
    constructor
    · intro hn
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
      have hi := i.1.isLt
      have hj := i.2.isLt
      have hlt : F i < m*(2*w) := (Nat.div_lt_iff_lt_mul hpos).mp (by rw [hfdiv]; exact hi)
      change ¬ (m*(2*w) ≤ F i ∨ w ≤ F i % (2*w))
      rw [hfmod]
      exact fun h => h.elim (not_le_of_gt hlt) (not_le_of_gt hj)
    · intro hn
      change ¬ (m*(2*w) ≤ n ∨ w ≤ n % (2*w)) at hn
      have hi : n/(2*w) < m :=
        (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
      have hj : n%(2*w) < w := by omega
      apply Finset.mem_image.mpr
      refine ⟨(⟨n/(2*w),hi⟩,⟨n%(2*w),hj⟩), Finset.mem_univ _, ?_⟩
      dsimp [F]
      calc
        n/(2*w)*(2*w)+n%(2*w) = n%(2*w)+(2*w)*(n/(2*w)) := by ac_rfl
        _ = n := Nat.mod_add_div n (2*w)
  rw [← hb]
  unfold binaryReal
  rw [tsum_eq_sum (s := (Finset.univ : Finset (Fin m × Fin w)).image F) (by
    intro n hn
    have hn' : n ∉ (fs38DirectionErasure m w)ᶜ := fun h => hn ((hmem n).2 h)
    simp [hn'])]
  rw [Finset.sum_image (fun i _ j _ he => hf_inj he)]
  have hkeep (ij : Fin m × Fin w) : F ij ∈ (fs38DirectionErasure m w)ᶜ :=
    (hmem _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  simp only [hkeep, ite_true]
  rw [Fintype.sum_prod_type]
  unfold fiedlerStullAlignedBlockSlope
  apply Finset.sum_congr rfl
  intro i _
  exact (Fin.sum_univ_eq_sum_range (fun j =>
      (if b (i.val*(2*w)+j) then (1:ℝ) else 0)/2^(i.val*(2*w)+j+1)) w).trans
    (fs38DigitWord_value (fun j => b (i.val*(2*w)+j)) (i.val*(2*w)) w).symm

/-- The directions for the aligned blocks of Fiedler–Stull, Proposition 38:
the integer digit descriptions have width w, and the direction complexity
is at least half the precision minus five throughout the cutoff. -/
theorem fiedlerStull_exists_blockMaskDirection (B : Set ℕ) (m w : ℕ) (hw : 0 < w) :
    ∃ p : Fin m → ℕ, (∀ i, p i < 2^w) ∧
      ∀ u ≤ m*(2*w), (u:ℝ)/2 - 5 ≤
        (precisionComplexityNat (euclideanPresentation 2) B
          (radialSlopeDirection (fiedlerStullAlignedBlockSlope m w p)) (dyadicRadius u) : ℝ) := by
  obtain ⟨a,ha,hbound⟩ := fs38_exists_maskedSlopeDirection (fs38DirectionErasure m w) B
  obtain ⟨p,hp,rfl⟩ := fs38DirectionErasure_slope m w hw ha
  refine ⟨p,hp,fun u hu => ?_⟩
  have hc := fs38DirectionErasure_count m w u hw hu
  have hb := hbound u
  have hc' : (u:ℝ) ≤ 2*(fiedlerStullRetainedCount (fs38DirectionErasure m w) u : ℝ) := by
    exact_mod_cast hc
  have hb' : (fiedlerStullRetainedCount (fs38DirectionErasure m w) u : ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 2) B
        (radialSlopeDirection (fiedlerStullAlignedBlockSlope m w p)) (dyadicRadius u) : ℝ)+5 := by
    exact_mod_cast hb
  linarith only [hc',hb']

/-- Indices in the initial width-w portions of m successive length-h
blocks, starting at precision S, for Fiedler–Stull, Proposition 38. -/
def fs38BlockPositions (S m h w : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin m × Fin w)).image fun q => S + q.1.val*h + q.2.val

/-- Membership in the retained initial portion of one block,
for Fiedler–Stull, Proposition 38. -/
theorem fs38BlockPositions_mem (S m h w n : ℕ) :
    n ∈ fs38BlockPositions S m h w ↔
      ∃ i < m, ∃ j < w, n = S+i*h+j := by
  constructor
  · intro hn
    obtain ⟨q,_,hq⟩ := Finset.mem_image.mp hn
    exact ⟨q.1.val,q.1.isLt,q.2.val,q.2.isLt,hq.symm⟩
  · rintro ⟨i,hi,j,hj,rfl⟩
    exact Finset.mem_image.mpr ⟨(⟨i,hi⟩,⟨j,hj⟩),Finset.mem_univ _,rfl⟩

private theorem fs38BlockPositions_inj (S m h w : ℕ) (hw : w ≤ h) :
    Function.Injective (fun q : Fin m × Fin w => S+q.1.val*h+q.2.val) := by
  intro a b hab
  change S+a.1.val*h+a.2.val = S+b.1.val*h+b.2.val at hab
  have ha : a.2.val < h := a.2.isLt.trans_le hw
  have hb : b.2.val < h := b.2.isLt.trans_le hw
  have hh : 0 < h := lt_of_le_of_lt (Nat.zero_le _) ha
  have hab' : h*a.1.val+a.2.val = h*b.1.val+b.2.val := by
    have hcancel : a.1.val*h+a.2.val = b.1.val*h+b.2.val := by omega
    simpa only [Nat.mul_comm h] using hcancel
  have hfirst := congrArg (fun n : ℕ => n/h) hab'
  rw [Nat.mul_add_div hh, Nat.mul_add_div hh,
    Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, add_zero, add_zero] at hfirst
  have hsecond := congrArg (fun n : ℕ => n%h) hab'
  rw [Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hsecond
  exact Prod.ext (Fin.ext hfirst) (Fin.ext hsecond)

/-- Disjoint block portions have cardinality m times their digit width,
for Fiedler–Stull, Proposition 38. -/
theorem fs38BlockPositions_card (S m h w : ℕ) (hw : w ≤ h) :
    (fs38BlockPositions S m h w).card = m*w := by
  unfold fs38BlockPositions
  rw [Finset.card_image_of_injective _ (fs38BlockPositions_inj S m h w hw)]
  simp

/-- All these digit indices lie strictly below the cutoff,
for Fiedler–Stull, Proposition 38. -/
theorem fs38BlockPositions_subset_range (S m h w r : ℕ)
    (hw : w ≤ h) (hr : S+m*h ≤ r) :
    fs38BlockPositions S m h w ⊆ Finset.range r := by
  intro n hn
  obtain ⟨i,hi,j,hj,rfl⟩ := (fs38BlockPositions_mem S m h w n).mp hn
  have hstep : (i+1)*h ≤ m*h :=
    Nat.mul_le_mul_right h (Nat.succ_le_of_lt hi)
  rw [Nat.add_mul, one_mul] at hstep
  apply Finset.mem_range.mpr
  omega

/-- The retained binary-series contribution splits into its successive
integer blocks, for Fiedler–Stull, Proposition 38. -/
theorem fs38BlockPositions_sum (b : ℕ → Bool) (S m h w : ℕ) (hw : w ≤ h) :
    (∑ n ∈ fs38BlockPositions S m h w, (if b n then (1:ℝ) else 0)/2^(n+1)) =
      ∑ i : Fin m, (fs38DigitWord (fun j => b (S+i.val*h+j)) w : ℝ) /
        2^(S+i.val*h+w) := by
  unfold fs38BlockPositions
  rw [Finset.sum_image (fun a _ b _ he => fs38BlockPositions_inj S m h w hw he),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  exact (Fin.sum_univ_eq_sum_range (fun j =>
      (if b (S+i.val*h+j) then (1:ℝ) else 0)/2^(S+i.val*h+j+1)) w).trans
    (fs38DigitWord_value (fun j => b (S+i.val*h+j)) (S+i.val*h) w).symm

end
end Kolmogorov.PointToSet
