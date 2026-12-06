/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSProp440
import EffectiveDimension.Hyperspace.HyperspaceFiniteCovers
import EffectiveDimension.Line.Intersection
import Mathlib.MeasureTheory.Measure.Support

/-!
# Counterexamples to Orponen–Shmerkin Proposition 4.40 and Orponen Proposition 5.1

A short heavy segment is separated from a longer light segment along the
vertical fibre. Both the open-ball and the dyadic-square covering conventions
are treated with the actual open neighbourhood and the exact fibre. The
counterexample is regular at exponent one, with an absolute regularity constant.
-/

namespace Kolmogorov.PointToSet

open Set Metric MeasureTheory
open scoped ENNReal
noncomputable section

/-- The two covering conventions in Orponen Proposition 5.1 and
Orponen–Shmerkin Proposition 4.40: open balls or occupied half-open squares. -/
def os440Cover (dyadic : Bool) (s : ℝ) (A : Set PlanePoint) : ℝ≥0∞ :=
  if dyadic then
    (((fun p : PlanePoint => (⌊p 0 / s⌋, ⌊p 1 / s⌋)) '' A).encard : ℝ≥0∞)
  else openBallCoveringNumber A s

/-- The high multiplicity set of Orponen Proposition 5.1 / Orponen–Shmerkin
Proposition 4.40, specialized to the vertical fibres of the horizontal projection. -/
def os440High (dyadic : Bool) (K : Set PlanePoint) (m r R : ℝ) : Set PlanePoint :=
  {p ∈ K | ENNReal.ofReal m ≤
    os440Cover dyadic r (ball p R ∩ thickening r K ∩ {q | q 0 = p 0})}

/-- The regularity assumptions in Orponen Proposition 5.1 (delta=0) and
Orponen–Shmerkin Proposition 4.40 (positive delta). -/
def os440Regular (dyadic : Bool) (δ t D : ℝ) (μ : Measure PlanePoint) : Prop :=
  (∀ x : PlanePoint, ∀ s > (0 : ℝ), δ ≤ s →
    μ (ball x s) ≤ ENNReal.ofReal (D * s ^ t)) ∧
  ∀ x : PlanePoint, ∀ s > (0 : ℝ), δ ≤ s → ∀ L ≥ s,
    os440Cover dyadic s (μ.support ∩ ball x L) ≤ ENNReal.ofReal (D * (L / s) ^ t)

/-- The printed weighted inequality in Orponen Proposition 5.1 and
Orponen–Shmerkin Proposition 4.40, on vertical fibres. -/
def os440Weighted (dyadic : Bool) (c C D M N r R : ℝ) (μ : Measure PlanePoint) : Prop :=
  μ (ball 0 1 ∩ os440High dyadic μ.support (C * N) r 1) ≤
    μ (ball 0 1 ∩ os440High dyadic μ.support (c * M) (4 * R) 5) +
      ENNReal.ofReal (C * D ^ 2) *
        μ (ball 0 4 ∩ os440High dyadic μ.support (c * N / M) (4 * r) (7 * R))

private def vert (y : ℝ) : PlanePoint := lineParameters 0 y

private theorem vert_zero : vert 0 = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [vert, lineParameters_zero, lineParameters_one]

private theorem vert_dist (x y : ℝ) : dist (vert x) (vert y) = |x-y| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  rw [vert, vert, lineParameters_dist_sq, sq_abs]
  ring

private theorem vertical_eta (p : PlanePoint) (hp : p 0 = 0) : p = vert (p 1) := by
  apply PiLp.ext
  intro i
  fin_cases i
  · simpa [vert, lineParameters_zero] using hp
  · simp [vert, lineParameters_one]

private theorem coord_dist (p q : PlanePoint) (i : Fin 2) :
    |p i - q i| ≤ dist p q := by
  simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
    (PiLp.norm_apply_le (p - q) i)

private theorem cover_vertical_interval (d : Bool) {s : ℝ} (hs : 0 < s)
    (A : Set PlanePoint) (lo hi : ℤ)
    (hA : ∀ p ∈ A, p 0 = 0 ∧ lo ≤ ⌊p 1 / s⌋ ∧ ⌊p 1 / s⌋ ≤ hi) :
    os440Cover d s A ≤ ((Finset.Icc lo hi).card : ℝ≥0∞) := by
  classical
  cases d
  · let F := (Finset.Icc lo hi).image (fun j : ℤ => vert (j * s))
    apply (openBallCoveringNumber_le_finset_card A s F ?_).trans
    · exact_mod_cast Finset.card_image_le
    · intro p hp
      obtain ⟨h0, hlo, hhi⟩ := hA p hp
      let j := ⌊p 1 / s⌋
      refine ⟨vert (j*s), Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hlo,hhi⟩,rfl⟩, ?_⟩
      have h1 := Int.floor_le (p 1 / s)
      have h2 := Int.lt_floor_add_one (p 1 / s)
      have h1' := (le_div_iff₀ hs).mp h1
      have h2' := (div_lt_iff₀ hs).mp h2
      rw [vertical_eta p h0, vert_dist, abs_of_nonneg (by linarith)]
      linarith
  · let F := (Finset.Icc lo hi).image (fun j : ℤ => ((0 : ℤ),j))
    have hsub : (fun p : PlanePoint => (⌊p 0 / s⌋, ⌊p 1 / s⌋)) '' A ⊆ (F : Set (ℤ × ℤ)) := by
      rintro _ ⟨p,hp,rfl⟩
      obtain ⟨h0,hlo,hhi⟩ := hA p hp
      exact Finset.mem_image.mpr ⟨_,Finset.mem_Icc.mpr ⟨hlo,hhi⟩,by simp [h0]⟩
    have h := Set.encard_le_encard hsub
    simp only [Set.encard_coe_eq_coe_finsetCard] at h
    have hcard : F.card ≤ (Finset.Icc lo hi).card := Finset.card_image_le
    change (((fun p : PlanePoint => (⌊p 0 / s⌋, ⌊p 1 / s⌋)) '' A).encard : ℝ≥0∞) ≤
        ((Finset.Icc lo hi).card : ℝ≥0∞)
    exact (ENat.toENNReal_le.mpr h).trans (by exact_mod_cast hcard)

private theorem cover_separated (d : Bool) {s : ℝ} (hs : 0 < s)
    {k : ℕ} (f : Fin k → PlanePoint) (A : Set PlanePoint)
    (hf : ∀ i, f i ∈ A) (hsep : ∀ i j, i ≠ j → 2*s ≤ |f i 1 - f j 1|) :
    (k : ℝ≥0∞) ≤ os440Cover d s A := by
  classical
  cases d
  · change (k : ℝ≥0∞) ≤ openBallCoveringNumber A s
    unfold openBallCoveringNumber
    refine le_iInf fun B => le_iInf fun hB => ?_
    have hb (i : Fin k) : ∃ b ∈ B, dist (f i) b < s := by
      obtain ⟨b,hb,hball⟩ := Set.mem_iUnion₂.mp (hB (hf i))
      exact ⟨b,hb,mem_ball.mp hball⟩
    choose g hg hd using hb
    have hinj : Function.Injective g := by
      intro i j hij
      by_contra hne
      have ht := dist_triangle (f i) (g i) (f j)
      rw [dist_comm (g i) (f j)] at ht
      have hdj : dist (f j) (g i) < s := by rw [hij]; exact hd j
      linarith [hsep i j hne, coord_dist (f i) (f j) 1, hd i, hdj]
    have h := Set.encard_le_encard_of_injOn (f := g) (s := Set.univ) (t := B)
      (fun i _ => hg i) hinj.injOn
    simpa using (show ((Set.univ : Set (Fin k)).encard : ℝ≥0∞) ≤ (B.encard : ℝ≥0∞) by
      exact_mod_cast h)
  · let g := fun p : PlanePoint => (⌊p 0 / s⌋, ⌊p 1 / s⌋)
    have hinj : Function.Injective (g ∘ f) := by
      intro i j hij
      by_contra hne
      have he : ⌊f i 1 / s⌋ = ⌊f j 1 / s⌋ := congrArg Prod.snd hij
      have h1 := (le_div_iff₀ hs).mp (Int.floor_le (f i 1 / s))
      have h2 := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (f i 1 / s))
      have h3 := (le_div_iff₀ hs).mp (Int.floor_le (f j 1 / s))
      have h4 := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (f j 1 / s))
      rw [he] at h1 h2
      have hh : |f i 1-f j 1| < 2*s := abs_lt.mpr ⟨by linarith,by linarith⟩
      linarith [hsep i j hne]
    have h := Set.encard_le_encard_of_injOn (f := g ∘ f) (s := Set.univ) (t := g '' A)
      (fun i _ => ⟨f i,hf i,rfl⟩) hinj.injOn
    simpa [os440Cover,g] using
      (show ((Set.univ : Set (Fin k)).encard : ℝ≥0∞) ≤ ((g '' A).encard : ℝ≥0∞) by
        exact_mod_cast h)

private def cluster (r : ℝ) (k : ℕ) (i : Fin k) : PlanePoint :=
  vert (1/2 + 3*r*i.val)

private theorem vert_isometry : Isometry vert :=
  Isometry.of_dist_eq fun x y => by rw [vert_dist, Real.dist_eq]

private def segMass (a b : ℝ) : Measure PlanePoint :=
  Measure.map vert (volume.restrict (Icc a b))

private theorem segMass_univ (a b : ℝ) : segMass a b univ = ENNReal.ofReal (b-a) := by
  rw [segMass, Measure.map_apply vert_isometry.continuous.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc]

private theorem segMass_support {a b : ℝ} (hab : a < b) :
    (segMass a b).support = vert '' Icc a b := by
  have hcompact : IsCompact (vert '' Icc a b) :=
    isCompact_Icc.image vert_isometry.continuous
  apply le_antisymm
  · apply Measure.support_subset_of_isClosed hcompact.isClosed
    apply ae_iff.mpr
    change segMass a b (vert '' Icc a b)ᶜ = 0
    rw [segMass, Measure.map_apply vert_isometry.continuous.measurable
      hcompact.isClosed.measurableSet.compl,
      Measure.restrict_apply (vert_isometry.continuous.measurable hcompact.isClosed.measurableSet.compl)]
    have he : vert ⁻¹' (vert '' Icc a b)ᶜ ∩ Icc a b = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hn,hy⟩
      exact hn ⟨y,hy,rfl⟩
    rw [he, measure_empty]
  · have hinner : vert '' Ioo a b ⊆ (segMass a b).support := by
      rintro _ ⟨y,hy,rfl⟩
      rw [Metric.nhds_basis_ball.mem_measureSupport]
      intro u hu
      let v := min (u/2) (min ((y-a)/2) ((b-y)/2))
      have hv : 0 < v := lt_min (by positivity) (lt_min (by linarith [hy.1]) (by linarith [hy.2]))
      have hvu : v ≤ u/2 := min_le_left _ _
      have hva : v ≤ (y-a)/2 := (min_le_right _ _).trans (min_le_left _ _)
      have hvb : v ≤ (b-y)/2 := (min_le_right _ _).trans (min_le_right _ _)
      rw [segMass, Measure.map_apply vert_isometry.continuous.measurable measurableSet_ball,
        Measure.restrict_apply (vert_isometry.continuous.measurable measurableSet_ball)]
      have hsub : Ioo (y-v) (y+v) ⊆ vert ⁻¹' ball (vert y) u ∩ Icc a b := by
        intro z hz
        refine ⟨?_,⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
        change dist (vert z) (vert y) < u
        rw [vert_dist, abs_lt]
        exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    rw [← closure_Ioo hab.ne]
    exact (image_closure_subset_closure_image vert_isometry.continuous).trans
      (closure_minimal hinner Measure.isClosed_support)

private theorem segMass_ball (a b : ℝ) (x : PlanePoint) {s : ℝ} :
    segMass a b (ball x s) ≤ ENNReal.ofReal (2*s) := by
  rw [segMass, Measure.map_apply vert_isometry.continuous.measurable measurableSet_ball,
    Measure.restrict_apply (vert_isometry.continuous.measurable measurableSet_ball)]
  have hsub : vert ⁻¹' ball x s ∩ Icc a b ⊆ Icc (x 1-s) (x 1+s) := by
    intro y hy
    have hd := (coord_dist (vert y) x 1).trans_lt (mem_ball.mp hy.1)
    have h := abs_lt.mp hd
    simp only [vert,lineParameters_one] at h
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  refine (measure_mono hsub).trans_eq ?_
  rw [Real.volume_Icc]
  congr 1
  ring

private def segmentMix (r : ℝ) (e : ℝ≥0∞) : Measure PlanePoint :=
  segMass 0 r + e • segMass (1/2) (3/4)

private theorem segmentMix_support {r : ℝ} (hr : 0 < r) {e : ℝ≥0∞} (he : 0 < e) :
    (segmentMix r e).support = vert '' Icc 0 r ∪ vert '' Icc (1/2) (3/4) := by
  have hJ := segMass_support hr
  have hI := segMass_support (by norm_num : (1/2:ℝ) < 3/4)
  have hcompact : IsCompact (vert '' Icc 0 r ∪ vert '' Icc (1/2) (3/4)) :=
    (isCompact_Icc.image vert_isometry.continuous).union (isCompact_Icc.image vert_isometry.continuous)
  apply le_antisymm
  · apply Measure.support_subset_of_isClosed hcompact.isClosed
    apply ae_iff.mpr
    change segmentMix r e (vert '' Icc 0 r ∪ vert '' Icc (1/2) (3/4))ᶜ = 0
    have hzJ : segMass 0 r (vert '' Icc 0 r ∪ vert '' Icc (1/2) (3/4))ᶜ = 0 := by
      rw [← hJ, ← hI]
      exact measure_mono_null (compl_subset_compl.mpr subset_union_left) Measure.measure_compl_support
    have hzI : segMass (1/2) (3/4) (vert '' Icc 0 r ∪ vert '' Icc (1/2) (3/4))ᶜ = 0 := by
      rw [← hJ, ← hI]
      exact measure_mono_null (compl_subset_compl.mpr subset_union_right) Measure.measure_compl_support
    rw [segmentMix, Measure.add_apply, Measure.smul_apply, smul_eq_mul, hzJ,hzI,mul_zero,add_zero]
  · intro p hp
    rw [Metric.nhds_basis_ball.mem_measureSupport]
    intro u hu
    rw [segmentMix, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rcases hp with hp | hp
    · rw [← hJ, Metric.nhds_basis_ball.mem_measureSupport] at hp
      exact (hp u hu).trans_le le_self_add
    · rw [← hI, Metric.nhds_basis_ball.mem_measureSupport] at hp
      exact (ENNReal.mul_pos he.ne' (hp u hu).ne').trans_le le_add_self

private theorem cover_vertical_ball (d : Bool) (K : Set PlanePoint)
    (hK : ∀ p ∈ K, p 0 = 0) (x : PlanePoint) {s L : ℝ} (hs : 0 < s) (hL : s ≤ L) :
    os440Cover d s (K ∩ ball x L) ≤ ENNReal.ofReal (4*(L/s)) := by
  let lo : ℤ := ⌊(x 1-L)/s⌋
  let hi : ℤ := ⌊(x 1+L)/s⌋
  have hlohi : lo ≤ hi := Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hs.le)
  refine (cover_vertical_interval d hs _ lo hi ?_).trans ?_
  · intro p hp
    have h := abs_lt.mp ((coord_dist p x 1).trans_lt (mem_ball.mp hp.2))
    refine ⟨hK p hp.1, Int.floor_mono (div_le_div_of_nonneg_right (by linarith [h.1]) hs.le),
      Int.floor_mono (div_le_div_of_nonneg_right (by linarith [h.2]) hs.le)⟩
  have hcardZ : ((Finset.Icc lo hi).card : ℤ) = hi+1-lo := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
  have hcardR : ((Finset.Icc lo hi).card : ℝ) = (hi:ℝ)+1-(lo:ℝ) := by exact_mod_cast hcardZ
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  rw [hcardR]
  have h1 := Int.floor_le ((x 1+L)/s)
  have h2 := Int.lt_floor_add_one ((x 1-L)/s)
  have h3 : (1:ℝ) ≤ L/s := (le_div_iff₀ hs).mpr (by simpa using hL)
  change ((hi:ℝ)+1-(lo:ℝ)) ≤ 4*(L/s)
  change (hi:ℝ) ≤ (x 1+L)/s at h1
  change (x 1-L)/s < (lo:ℝ)+1 at h2
  rw [add_div] at h1
  rw [sub_div] at h2
  linarith

private theorem segmentMix_regular (d : Bool) {r : ℝ} (hr : 0 < r)
    {e : ℝ≥0∞} (he : 0 < e) (he1 : e ≤ 1) :
    os440Regular d 0 1 4 (segmentMix r e) := by
  constructor
  · intro x s hs _
    rw [Real.rpow_one, segmentMix, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    calc
      _ ≤ ENNReal.ofReal (2*s) + 1 * ENNReal.ofReal (2*s) := by
        gcongr <;> exact segMass_ball _ _ _
      _ = ENNReal.ofReal (4*s) := by
        rw [one_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  · intro x s hs _ L hL
    rw [Real.rpow_one, segmentMix_support hr he]
    exact cover_vertical_ball d _ (by
      rintro p (⟨y,_,rfl⟩ | ⟨y,_,rfl⟩) <;> simp [vert]) x hs hL

private theorem segment_bounds {r : ℝ}
    {p : PlanePoint} (hp : p ∈ vert '' Icc 0 r ∪ vert '' Icc (1/2) (3/4)) :
    p 0 = 0 ∧ (0 ≤ p 1 ∧ p 1 ≤ r ∨ 1/2 ≤ p 1 ∧ p 1 ≤ 3/4) := by
  rcases hp with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
  · exact ⟨by simp [vert],Or.inl (by simpa [vert] using hy)⟩
  · exact ⟨by simp [vert],Or.inr (by simpa [vert] using hy)⟩

private theorem segment_multiplicities (d : Bool) {r : ℝ} {k : ℕ}
    (hr : 0 < r) (hrs : r < 1/32) (hrk : 3*r*k < 1/4)
    {K : Set PlanePoint} (hK : K = vert '' Icc 0 r ∪ vert '' Icc (1/2) (3/4))
    {y : ℝ} (hy : y ∈ Icc 0 r) :
    (k : ℝ≥0∞) ≤ os440Cover d r (ball (vert y) 1 ∩ thickening r K ∩ {q | q 0 = (vert y) 0}) ∧
    os440Cover d (1/8) (ball (vert y) 5 ∩ thickening (1/8) K ∩ {q | q 0 = (vert y) 0}) ≤ 9 ∧
    os440Cover d (4*r) (ball (vert y) (7*(1/32)) ∩ thickening (4*r) K ∩ {q | q 0 = (vert y) 0}) ≤ 3 := by
  constructor
  · apply cover_separated d hr (cluster r k)
    · intro i
      have hi : (i.val : ℝ) < k := by exact_mod_cast i.isLt
      have hlow : 1/2 ≤ 1/2+3*r*(i.val:ℝ) := by
        linarith [show 0 ≤ 3*r*(i.val:ℝ) by positivity]
      have hhi : 1/2+3*r*(i.val:ℝ) < 3/4 := by nlinarith
      have hmem : cluster r k i ∈ K := by rw [hK]; exact Or.inr ⟨_,⟨hlow,hhi.le⟩,rfl⟩
      refine ⟨⟨?_,mem_thickening_iff.mpr ⟨_,hmem,by simpa using hr⟩⟩,by simp [cluster,vert]⟩
      rw [mem_ball, cluster, vert_dist, abs_lt]
      exact ⟨by linarith [hy.2],by linarith [hy.1]⟩
    · intro i j hij
      simp only [cluster,vert,lineParameters_one]
      have hh : (i.val : ℝ) + 1 ≤ j.val ∨ (j.val : ℝ) + 1 ≤ i.val := by
        have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
        rcases lt_or_gt_of_ne hn with h|h
        · left; exact_mod_cast h
        · right; exact_mod_cast h
      rcases hh with h|h
      · rw [abs_of_nonpos (by nlinarith)]
        nlinarith
      · rw [abs_of_nonneg (by nlinarith)]
        nlinarith
  constructor
  · refine (cover_vertical_interval d (by norm_num : 0 < (1/8:ℝ)) _ (-1) 7 ?_).trans (by norm_num)
    intro p hp
    obtain ⟨q,hq,hd⟩ := mem_thickening_iff.mp hp.1.2
    have hq' := segment_bounds (hK ▸ hq)
    have hq1 : 0 ≤ q 1 ∧ q 1 ≤ 3/4 := by rcases hq'.2 with h|h <;> constructor <;> linarith [h.1,h.2]
    have hd' := abs_lt.mp ((coord_dist p q 1).trans_lt (by simpa only [dist_comm] using hd))
    refine ⟨by simpa [vert] using hp.2, Int.le_floor.mpr ?_, ?_⟩
    · push_cast; linarith
    · have h := Int.floor_le (p 1 / (1/8))
      have : (⌊p 1 / (1/8)⌋ : ℝ) < 8 := by linarith
      have hh : ⌊p 1 / (1/8)⌋ < (8 : ℤ) := by exact_mod_cast this
      omega
  · refine (cover_vertical_interval d (by positivity : 0 < 4*r) _ (-1) 1 ?_).trans (by norm_num)
    intro p hp
    obtain ⟨q,hq,hd⟩ := mem_thickening_iff.mp hp.1.2
    have hq' := segment_bounds (hK ▸ hq)
    have hp1 := abs_lt.mp ((coord_dist p (vert y) 1).trans_lt (mem_ball.mp hp.1.1))
    simp only [vert,lineParameters_one] at hp1
    have hpq := abs_lt.mp ((coord_dist p q 1).trans_lt (by simpa only [dist_comm] using hd))
    have hqJ : 0 ≤ q 1 ∧ q 1 ≤ r := by
      rcases hq'.2 with h|h
      · exact h
      · exfalso; linarith [hp1.2,hy.2,h.1,hpq.1]
    refine ⟨by simpa [vert] using hp.2, Int.le_floor.mpr ?_, ?_⟩
    · apply (le_div_iff₀ (by positivity : 0 < 4*r)).mpr
      push_cast; linarith
    · have h := (div_lt_iff₀ (by positivity : 0 < 4*r)).mpr (show p 1 < 2*(4*r) by linarith)
      have hh : ⌊p 1 / (4*r)⌋ < (2 : ℤ) := Int.floor_lt.mpr (by simpa using h)
      omega

/-- The weighted inequalities in Orponen Proposition 5.1 and Orponen–Shmerkin
Proposition 4.40 fail even for all-scale regular measures of exponent one.
The regularity constant is 4; the two components are vertical segments. -/
theorem os440_segment_counterexample (dyadic : Bool) (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ (M N : ℝ) (b : ℕ) (μ : Measure PlanePoint),
      1 ≤ M ∧ M ≤ N ∧ 0 < (1/2 : ℝ)^b ∧ (1/2 : ℝ)^b ≤ 1/32 ∧
      μ ≠ 0 ∧ μ univ < ⊤ ∧ IsCompact μ.support ∧ os440Regular dyadic 0 1 4 μ ∧
      ¬ os440Weighted dyadic c C 4 M N ((1/2 : ℝ)^b) (1/32) μ := by
  classical
  let M := 1 + 100/c
  let N := M*(1+4/c)
  have hM : 1 ≤ M := by dsimp [M]; linarith [div_pos (by norm_num : 0 < (100:ℝ)) hc]
  have hM0 : 0 < M := by linarith
  have hMN : M ≤ N := by dsimp [N]; nlinarith [div_pos (by norm_num : 0 < (4:ℝ)) hc]
  have hcM : 9 < c*M := by dsimp [M]; rw [mul_add,mul_one,mul_div_cancel₀ _ hc.ne']; linarith
  have hcN : 3 < c*N/M := by
    have heq : c*N/M = c+4 := by dsimp [N]; field_simp [hM0.ne',hc.ne']
    rw [heq]; linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (C*N)
  have hk0 : 0 < (k:ℝ) := lt_trans (mul_pos hC (hM0.trans_le hMN)) hk
  obtain ⟨b,hb⟩ := exists_pow_lt_of_lt_one (show 0 < min (1/32:ℝ) (1/(12*k)) from
    lt_min (by norm_num) (by positivity)) (by norm_num : (1/2:ℝ) < 1)
  let r := (1/2:ℝ)^b
  have hr : 0 < r := by positivity
  have hrs : r < 1/32 := (lt_min_iff.mp hb).1
  have hrk : 3*r*k < 1/4 := by
    have h := (lt_div_iff₀ (show 0 < 12*(k:ℝ) by positivity)).mp (lt_min_iff.mp hb).2
    linarith
  let A := C*4^2
  let e : ℝ≥0∞ := ENNReal.ofReal (r/(1+A))
  have hA : 0 < A := by dsimp [A]; positivity
  have he : 0 < e := ENNReal.ofReal_pos.mpr (div_pos hr (by positivity))
  have he1 : e ≤ 1 := ENNReal.ofReal_le_one.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  let μ := segmentMix r e
  let J := vert '' Icc 0 r
  have hK := segmentMix_support hr he
  have hJc : IsCompact J := isCompact_Icc.image vert_isometry.continuous
  have hpre : vert ⁻¹' J = Icc 0 r := by
    ext y
    constructor
    · rintro ⟨z,hz,heq⟩
      exact vert_isometry.injective heq ▸ hz
    · intro hy
      exact ⟨y,hy,rfl⟩
  have hJm : segMass 0 r J = ENNReal.ofReal r := by
    rw [segMass, Measure.map_apply vert_isometry.continuous.measurable hJc.isClosed.measurableSet,
      hpre, Measure.restrict_apply measurableSet_Icc, inter_self, Real.volume_Icc, sub_zero]
  have hmass : μ univ = ENNReal.ofReal r + e * ENNReal.ofReal (1/4) := by
    rw [show μ = segmentMix r e from rfl, segmentMix, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      segMass_univ, segMass_univ]
    norm_num
  have hne : μ ≠ 0 := by
    intro h
    have hz : μ univ = 0 := by rw [h]; simp
    have hh : 0 < μ univ := by rw [hmass]; positivity
    rw [hz] at hh
    exact (lt_irrefl _ hh)
  have hfin : μ univ < ⊤ := by
    rw [hmass]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  refine ⟨M,N,b,μ,hM,hMN,hr,hrs.le,hne,hfin,?_,segmentMix_regular dyadic hr he he1,?_⟩
  · rw [show μ = segmentMix r e from rfl,hK]
    exact hJc.union (isCompact_Icc.image vert_isometry.continuous)
  have hL : J ⊆ ball 0 1 ∩ os440High dyadic μ.support (C*N) r 1 := by
    rintro _ ⟨y,hy,rfl⟩
    have hmul := segment_multiplicities dyadic hr hrs hrk hK hy
    refine ⟨?_,?_,(by exact_mod_cast hk.le : ENNReal.ofReal (C*N) ≤ (k:ℝ≥0∞)).trans hmul.1⟩
    · rw [mem_ball, ← vert_zero, vert_dist,sub_zero,abs_of_nonneg hy.1]
      linarith [hy.2]
    · rw [show μ = segmentMix r e from rfl,hK]
      exact Or.inl ⟨y,hy,rfl⟩
  have hR1 : ball 0 1 ∩ os440High dyadic μ.support (c*M) (4*(1/32)) 5 ⊆ Jᶜ := by
    intro p hp hj
    obtain ⟨y,hy,rfl⟩ := hj
    have hmul := segment_multiplicities dyadic hr hrs hrk hK hy
    have hh := hp.2.2
    norm_num at hh
    have hgt : (9:ℝ≥0∞) < ENNReal.ofReal (c*M) := by
      simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : 0 ≤ (9:ℝ))).mpr hcM
    exact (not_le_of_gt hgt) (hh.trans hmul.2.1)
  have hR2 : ball 0 4 ∩ os440High dyadic μ.support (c*N/M) (4*r) (7*(1/32)) ⊆ Jᶜ := by
    intro p hp hj
    obtain ⟨y,hy,rfl⟩ := hj
    have hmul := segment_multiplicities dyadic hr hrs hrk hK hy
    have hgt : (3:ℝ≥0∞) < ENNReal.ofReal (c*N/M) := by
      simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : 0 ≤ (3:ℝ))).mpr hcN
    exact (not_le_of_gt hgt) (hp.2.2.trans hmul.2.2)
  have hleft : ENNReal.ofReal r ≤ μ (ball 0 1 ∩ os440High dyadic μ.support (C*N) r 1) := by
    refine le_trans ?_ (measure_mono hL)
    rw [show μ = segmentMix r e from rfl,segmentMix,Measure.add_apply,hJm]
    exact le_self_add
  have hsmall : μ Jᶜ ≤ e*ENNReal.ofReal (1/4) := by
    have hz : segMass 0 r Jᶜ = 0 := by
      rw [show J = (segMass 0 r).support from (segMass_support hr).symm]
      exact Measure.measure_compl_support
    rw [show μ = segmentMix r e from rfl,segmentMix,Measure.add_apply,Measure.smul_apply,smul_eq_mul,hz,zero_add]
    gcongr
    exact (measure_mono (subset_univ _)).trans_eq (by rw [segMass_univ]; norm_num)
  have hstrict : e*ENNReal.ofReal (1/4) + ENNReal.ofReal A*(e*ENNReal.ofReal (1/4)) < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hA.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
    calc
      _ = r/4 := by field_simp
      _ < r := by linarith
  intro h
  apply (not_lt_of_ge (hleft.trans h))
  refine (add_le_add ((measure_mono hR1).trans hsmall) ?_).trans_lt hstrict
  change ENNReal.ofReal A * μ (ball 0 4 ∩ os440High dyadic μ.support (c*N/M) (4*r) (7*(1/32))) ≤ _
  gcongr
  exact (measure_mono hR2).trans hsmall

/-- Orponen Proposition 5.1 is false already for the horizontal projection:
no absolute positive constants work for all the printed parameters and regular
measures, even at exponent one. -/
theorem orponen_prop_51_printed_false :
    ¬ ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ (M N r R t D : ℝ) (μ : Measure PlanePoint),
        1 ≤ M → M ≤ N → 0 < r → r ≤ R → R ≤ 1 →
        0 ≤ t → t ≤ 2 → 0 < D →
        μ ≠ 0 → μ univ < ⊤ → IsCompact μ.support →
        os440Regular false 0 t D μ → os440Weighted false c C D M N r R μ := by
  rintro ⟨c,hc,C,hC,h⟩
  obtain ⟨M,N,b,μ,hM,hMN,hr,hrR,hne,hfin,hcmp,hreg,hfail⟩ :=
    os440_segment_counterexample false c C hc hC
  exact hfail (h M N ((1/2)^b) (1/32) 1 4 μ hM hMN hr hrR (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hne hfin hcmp hreg)

/-- Orponen–Shmerkin Proposition 4.40 is false already for the horizontal
projection, dyadic delta,r,R, and the strictly positive exponent one. -/
theorem os_prop_440_printed_false :
    ¬ ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ (M N : ℝ) (n b a : ℕ) (t D : ℝ) (μ : Measure PlanePoint),
        1 ≤ M → M ≤ N → (1/2 : ℝ)^n < (1/2 : ℝ)^b →
        (1/2 : ℝ)^b ≤ (1/2 : ℝ)^a → (1/2 : ℝ)^a ≤ 1 →
        0 < t → t ≤ 2 → 0 < D → μ ≠ 0 → μ univ < ⊤ → IsCompact μ.support →
        os440Regular true ((1/2 : ℝ)^n) t D μ →
        os440Weighted true c C D M N ((1/2 : ℝ)^b) ((1/2 : ℝ)^a) μ := by
  rintro ⟨c,hc,C,hC,h⟩
  obtain ⟨M,N,b,μ,hM,hMN,hr,hrR,hne,hfin,hcmp,hreg,hfail⟩ :=
    os440_segment_counterexample true c C hc hC
  have hδ : (1/2 : ℝ)^(b+1) = (1/2 : ℝ)^b/2 := by rw [pow_succ]; ring
  have hstrict : (1/2 : ℝ)^(b+1) < (1/2 : ℝ)^b := by rw [hδ]; linarith
  have hR : (1/2 : ℝ)^5 = 1/32 := by norm_num
  have hreg' : os440Regular true ((1/2 : ℝ)^(b+1)) 1 4 μ := by
    constructor
    · intro x s hs _
      exact hreg.1 x s hs hs.le
    · intro x s hs _ L hL
      exact hreg.2 x s hs hs.le L hL
  have hRrel : (1/2 : ℝ)^b ≤ (1/2 : ℝ)^5 := by rw [hR]; exact hrR
  have hw := h M N (b+1) b 5 1 4 μ hM hMN hstrict hRrel (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hne hfin hcmp hreg'
  rw [hR] at hw
  exact hfail hw

end
end Kolmogorov.PointToSet
