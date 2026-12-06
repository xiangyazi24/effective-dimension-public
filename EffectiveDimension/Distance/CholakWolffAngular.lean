/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.RadialPolar
import Mathlib.Tactic.LinearCombination

/-!
# Angular width of a two-annulus intersection

The scalar estimate in Wolff's lemma, as stated in Cholak et al.,
arXiv:2509.05211v2, Lemma 2. Subtracting squared radii bounds the
longitudinal change. On one semicircle the transverse change is bounded
by its square near tangency and by division by its size away from tangency.
-/

namespace Kolmogorov.PointToSet.Cholak

/-- The angular width of the arcs in Wolff's lemma. -/
noncomputable def wolffAngularWidth (r R h ε : ℝ) : ℝ :=
  2 * Real.pi * ε / Real.sqrt (max (h + |r - R|) ε * max |h - (|r - R|)| ε)

/-- Positive annulus thickness gives a positive angular width. -/
theorem wolffAngularWidth_pos (r R h : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < wolffAngularWidth r R h ε := by
  unfold wolffAngularWidth
  have h₁ := hε.trans_le (le_max_right (h + |r - R|) ε)
  have h₂ := hε.trans_le (le_max_right |h - (|r - R|)| ε)
  exact div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hε)
    (Real.sqrt_pos.2 (mul_pos h₁ h₂))

/-- The two maxima in Wolff's denominator cap the width at one turn. -/
theorem wolffAngularWidth_le_fullTurn (r R h : ℝ) {ε : ℝ} (hε : 0 < ε) :
    wolffAngularWidth r R h ε ≤ 2 * Real.pi := by
  unfold wolffAngularWidth
  have hp : ε ^ 2 ≤ max (h + |r - R|) ε * max |h - (|r - R|)| ε := by
    rw [pow_two]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) hε.le
      (hε.le.trans (le_max_right _ _))
  have hs : ε ≤ Real.sqrt (max (h + |r - R|) ε * max |h - (|r - R|)| ε) := by
    simpa only [Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt hp
  exact (div_le_iff₀ (hε.trans_le hs)).2
    (mul_le_mul_of_nonneg_left hs (by positivity))

/-- Distances from the first circle to the second center in an angular
coordinate whose positive horizontal axis points toward that center. -/
def WolffAngleAdmissible (r R h ε θ : ℝ) : Prop :=
  ∃ s ∈ Set.Icc (r - h) (r + h), |s - R| ≤ 2 * ε ∧
    s ^ 2 = r ^ 2 + h ^ 2 - 2 * r * h * Real.cos θ

/-- Reflection across the line of centers preserves angular admissibility. -/
theorem wolffAngleAdmissible_neg (r R h ε θ : ℝ) :
    WolffAngleAdmissible r R h ε (-θ) ↔ WolffAngleAdmissible r R h ε θ := by
  simp only [WolffAngleAdmissible, Real.cos_neg]

private theorem angular_chord_squared (a b : ℝ) :
    dist (angularDirection a) (angularDirection b) ^ 2 =
      (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 := by
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
  simp only [angularDirection, PiLp.sub_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]

private theorem angular_chord_le (a b : ℝ) :
    dist (angularDirection a) (angularDirection b) ≤
      |Real.cos a - Real.cos b| + |Real.sin a - Real.sin b| := by
  apply (sq_le_sq₀ dist_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))).1
  rw [angular_chord_squared a b]
  nlinarith only [sq_abs (Real.cos a - Real.cos b), sq_abs (Real.sin a - Real.sin b),
    mul_nonneg (abs_nonneg (Real.cos a - Real.cos b)) (abs_nonneg (Real.sin a - Real.sin b))]

private theorem angular_sin_sq_difference (a b : ℝ) :
    |Real.sin a ^ 2 - Real.sin b ^ 2| ≤ 2 * |Real.cos a - Real.cos b| := by
  have he : Real.sin a ^ 2 - Real.sin b ^ 2 =
      -((Real.cos a - Real.cos b) * (Real.cos a + Real.cos b)) := by
    nlinarith only [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]
  rw [he, abs_neg, abs_mul, mul_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_add_le _ _).trans
    (add_le_add (Real.abs_cos_le_one a) (Real.abs_cos_le_one b) |>.trans_eq (by norm_num))

private theorem angular_chord_sq_le {a b : ℝ} (ha : 0 ≤ Real.sin a) (hb : 0 ≤ Real.sin b) :
    dist (angularDirection a) (angularDirection b) ^ 2 ≤ 4 * |Real.cos a - Real.cos b| := by
  let c := |Real.cos a - Real.cos b|
  let s := |Real.sin a - Real.sin b|
  have hc : c ≤ 2 := by
    dsimp [c]
    apply abs_le.2
    exact ⟨by linarith only [Real.neg_one_le_cos a, Real.cos_le_one b],
      by linarith only [Real.cos_le_one a, Real.neg_one_le_cos b]⟩
  have hs : s ≤ Real.sin a + Real.sin b := by
    dsimp [s]
    exact abs_le.2 ⟨by linarith only [ha], by linarith only [hb]⟩
  have hfactor : (Real.sin a + Real.sin b) * s = |Real.sin a ^ 2 - Real.sin b ^ 2| := by
    dsimp [s]
    rw [← abs_of_nonneg (add_nonneg ha hb), ← abs_mul]
    congr 1
    ring
  have hss := (mul_le_mul_of_nonneg_right hs (abs_nonneg (Real.sin a - Real.sin b))).trans
    (hfactor.le.trans (angular_sin_sq_difference a b))
  have hcc := mul_le_mul_of_nonneg_right hc (abs_nonneg (Real.cos a - Real.cos b))
  rw [angular_chord_squared a b, ← sq_abs (Real.cos a - Real.cos b),
    ← sq_abs (Real.sin a - Real.sin b)]
  change c ^ 2 + s ^ 2 ≤ 4 * c
  change s * s ≤ 2 * c at hss
  change c * c ≤ 2 * c at hcc
  nlinarith only [hss, hcc]

private theorem radius_difference_le {r R h ε θ : ℝ}
    (ha : WolffAngleAdmissible r R h ε θ) : |r - R| ≤ h + 2 * ε := by
  obtain ⟨s, hs, hR, _⟩ := ha
  have hrs : |r - s| ≤ h := abs_le.2 ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
  exact (abs_sub_le r s R).trans (add_le_add hrs hR)

private theorem longitudinal_change_le {r R h ε a b : ℝ}
    (hr : r ∈ Set.Icc (99 / 100 : ℝ) (101 / 100)) (hh : h ∈ Set.Icc (0 : ℝ) (1 / 50))
    (hA : WolffAngleAdmissible r R h ε a) (hB : WolffAngleAdmissible r R h ε b) :
    h * |Real.cos a - Real.cos b| ≤ 5 * ε := by
  obtain ⟨s, hs, hsR, hsEq⟩ := hA
  obtain ⟨t, ht, htR, htEq⟩ := hB
  have hst : |s - t| ≤ 4 * ε := by
    have htri := abs_sub_le s R t
    rw [abs_sub_comm R t] at htri
    linarith only [htri, hsR, htR]
  have hsum : s + t ≤ 21 / 10 := by linarith only [hs.2, ht.2, hr.2, hh.2]
  have hsum₀ : 0 ≤ s + t := by linarith only [hs.1, ht.1, hr.1, hh.2]
  have hfactor : (2 * r) * (h * |Real.cos a - Real.cos b|) = |t ^ 2 - s ^ 2| := by
    rw [← abs_of_nonneg hh.1, ← abs_mul, ← abs_of_nonneg (by linarith only [hr.1] :
      0 ≤ 2 * r), ← abs_mul]
    congr 1
    nlinarith only [hsEq, htEq]
  have hdiff : |t ^ 2 - s ^ 2| = (s + t) * |s - t| := by
    rw [← abs_of_nonneg hsum₀, ← abs_mul]
    rw [← abs_neg ((s + t) * (s - t))]
    congr 1
    ring
  have hlow := mul_le_mul_of_nonneg_right
    (show (99 / 50 : ℝ) ≤ 2 * r by linarith only [hr.1])
    (mul_nonneg hh.1 (abs_nonneg (Real.cos a - Real.cos b)))
  rw [hfactor, hdiff] at hlow
  have hup := mul_le_mul hsum hst (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 21 / 10)
  have hε : 0 ≤ ε := by linarith only [hsR, abs_nonneg (s - R)]
  nlinarith only [hlow, hup, hε]

private theorem tangency_gap_le {r R h ε a : ℝ}
    (hr : r ∈ Set.Icc (99 / 100 : ℝ) (101 / 100)) (hh : h ∈ Set.Icc (0 : ℝ) (1 / 50))
    (hε : 0 < ε) (hgap : 4 * ε < |h - (|r - R|)|)
    (hA : WolffAngleAdmissible r R h ε a) :
    |h - (|r - R|)| ≤ 3 * h * Real.sin a ^ 2 := by
  have hd := radius_difference_le hA
  obtain ⟨s, hs, hsR, hsEq⟩ := hA
  let D := |h - (|r - R|)|
  change 4 * ε < D at hgap
  have hD : D = h - |r - R| := by
    refine abs_of_nonneg (le_of_not_gt fun hneg => ?_)
    have he : D = |r - R| - h := by
      dsimp [D]
      rw [abs_of_neg hneg]
      ring
    linarith only [he, hd, hgap, hε]
  have hl : D / 2 ≤ s - (r - h) := by
    linarith only [hD, hgap, (abs_le.1 hsR).1, le_abs_self (r - R)]
  have hu : D / 2 ≤ r + h - s := by
    linarith only [hD, hgap, (abs_le.1 hsR).2, neg_abs_le (r - R)]
  have hsl : (3 / 2 : ℝ) ≤ s + (r - h) := by linarith only [hs.1, hr.1, hh.2]
  have hsu : (3 / 2 : ℝ) ≤ r + h + s := by linarith only [hs.1, hr.1]
  have hd₀ : 0 ≤ D / 2 := by positivity
  have hl' := mul_le_mul hl hsl (by norm_num : (0 : ℝ) ≤ 3 / 2) (hd₀.trans hl)
  have hu' := mul_le_mul hu hsu (by norm_num : (0 : ℝ) ≤ 3 / 2) (hd₀.trans hu)
  have hel : (s - (r - h)) * (s + (r - h)) = (2 * r) * (h * (1 - Real.cos a)) := by
    nlinarith only [hsEq]
  have heu : (r + h - s) * (r + h + s) = (2 * r) * (h * (1 + Real.cos a)) := by
    nlinarith only [hsEq]
  rw [hel] at hl'
  rw [heu] at hu'
  have hbound (z : ℝ) (hz : 0 ≤ z) (h : D / 2 * (3 / 2) ≤ 2 * r * z) :
      D ≤ 3 * z := by
    have hu := mul_le_mul_of_nonneg_right
      (show 2 * r ≤ (21 / 10 : ℝ) by linarith only [hr.2]) hz
    linarith only [h, hu, hz]
  have hleft := hbound _ (mul_nonneg hh.1 (sub_nonneg.2 (Real.cos_le_one a))) hl'
  have hright := hbound _ (mul_nonneg hh.1 (by linarith only [Real.neg_one_le_cos a])) hu'
  change D ≤ _
  rcases le_total 0 (Real.cos a) with hc | hc
  · have hm := mul_le_mul_of_nonneg_left
      (show 1 ≤ 1 + Real.cos a by linarith only [hc])
      (show 0 ≤ 3 * (h * (1 - Real.cos a)) by
        exact mul_nonneg (by norm_num) (mul_nonneg hh.1 (sub_nonneg.2 (Real.cos_le_one a))))
    have he : 3 * (h * (1 - Real.cos a)) * (1 + Real.cos a) =
        3 * h * Real.sin a ^ 2 := by
      linear_combination -(3 * h) * Real.sin_sq_add_cos_sq a
    exact hleft.trans (by simpa only [mul_one, he] using hm)
  · have hm := mul_le_mul_of_nonneg_left
      (show 1 ≤ 1 - Real.cos a by linarith only [hc])
      (show 0 ≤ 3 * (h * (1 + Real.cos a)) by
        exact mul_nonneg (by norm_num)
          (mul_nonneg hh.1 (by linarith only [Real.neg_one_le_cos a])))
    have he : 3 * (h * (1 + Real.cos a)) * (1 - Real.cos a) =
        3 * h * Real.sin a ^ 2 := by
      linear_combination -(3 * h) * Real.sin_sq_add_cos_sq a
    exact hright.trans (by simpa only [mul_one, he] using hm)

/-- Admissible angles on a single semicircle have a span at most sixteen
times the width specified in Wolff's lemma. -/
theorem wolff_angular_span {r R h ε a b : ℝ}
    (hr : r ∈ Set.Icc (99 / 100 : ℝ) (101 / 100)) (hh : h ∈ Set.Icc (0 : ℝ) (1 / 50))
    (hε : 0 < ε) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi)
    (hA : WolffAngleAdmissible r R h ε a) (hB : WolffAngleAdmissible r R h ε b) :
    b - a ≤ 16 * wolffAngularWidth r R h ε := by
  let D := |h - (|r - R|)|
  let P := max (h + |r - R|) ε * max D ε
  have hfirst := hε.trans_le (le_max_right (h + |r - R|) ε)
  have hsecond := hε.trans_le (le_max_right D ε)
  have hP : 0 < P := mul_pos hfirst hsecond
  have hroot : 0 < Real.sqrt P := Real.sqrt_pos.2 hP
  have hd := radius_difference_le hA
  have hgapMax (E : ℝ) (h₁ : h ≤ E) (h₂ : |r - R| ≤ E) : D ≤ E := by
    apply abs_le.2
    constructor <;> linarith only [h₁, h₂, hh.1, abs_nonneg (r - R)]
  have hspan : (b - a) * Real.sqrt P ≤ 32 * Real.pi * ε := by
    by_cases hsmall : h ≤ ε
    · have hp : P ≤ (4 * ε) ^ 2 := by
        rw [pow_two]
        refine mul_le_mul (max_le ?_ (by linarith only [hε]))
          (max_le ?_ (by linarith only [hε])) hsecond.le (by positivity)
        · linarith only [hsmall, hd]
        · exact hgapMax (4 * ε) (by linarith only [hsmall, hε])
            (by linarith only [hsmall, hd, hε])
      have hs : Real.sqrt P ≤ 4 * ε := by
        simpa only [Real.sqrt_sq (show 0 ≤ 4 * ε by positivity)] using Real.sqrt_le_sqrt hp
      calc
        (b - a) * Real.sqrt P ≤ Real.pi * (4 * ε) :=
          mul_le_mul (by linarith only [ha, hb]) hs hroot.le Real.pi_pos.le
        _ ≤ 32 * Real.pi * ε := by nlinarith only [mul_nonneg Real.pi_pos.le hε.le]
    · have hhpos : 0 < h := hε.trans (lt_of_not_ge hsmall)
      have hpFirst : max (h + |r - R|) ε ≤ 4 * h :=
        max_le (by linarith only [hd, lt_of_not_ge hsmall])
          (by linarith only [lt_of_not_ge hsmall, hhpos])
      let T := dist (angularDirection a) (angularDirection b)
      have hT : 0 ≤ T := dist_nonneg
      have hsa := Real.sin_nonneg_of_nonneg_of_le_pi ha (hab.trans hb)
      have hsb := Real.sin_nonneg_of_nonneg_of_le_pi (ha.trans hab) hb
      have hlong := longitudinal_change_le hr hh hA hB
      have hangle : b - a ≤ (Real.pi / 2) * T := by
        have h : |a - b| ≤ Real.pi := by
          rw [abs_of_nonpos (sub_nonpos.2 hab)]
          linarith only [ha, hb]
        simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hab), neg_sub] using
          (angularDist_lower h)
      suffices hchord : Real.sqrt P * T ≤ 64 * ε by
        calc
          (b - a) * Real.sqrt P ≤ (Real.pi / 2 * T) * Real.sqrt P :=
            mul_le_mul_of_nonneg_right hangle hroot.le
          _ = (Real.pi / 2) * (Real.sqrt P * T) := by ring
          _ ≤ (Real.pi / 2) * (64 * ε) :=
            mul_le_mul_of_nonneg_left hchord (by positivity)
          _ = 32 * Real.pi * ε := by ring
      by_cases hnear : D ≤ 4 * ε
      · have hp : P ≤ (4 * h) * (4 * ε) :=
          mul_le_mul hpFirst (max_le hnear (by linarith only [hε])) hsecond.le (by positivity)
        have htsq : h * T ^ 2 ≤ 20 * ε := by
          have hc := mul_le_mul_of_nonneg_left (angular_chord_sq_le hsa hsb) hh.1
          change h * T ^ 2 ≤ h * (4 * |Real.cos a - Real.cos b|) at hc
          linarith only [hc, hlong]
        apply (sq_le_sq₀ (mul_nonneg hroot.le hT) (show 0 ≤ 64 * ε by positivity)).1
        calc
          (Real.sqrt P * T) ^ 2 = P * T ^ 2 := by rw [mul_pow, Real.sq_sqrt hP.le]
          _ ≤ ((4 * h) * (4 * ε)) * T ^ 2 :=
            mul_le_mul_of_nonneg_right hp (sq_nonneg _)
          _ = (16 * ε) * (h * T ^ 2) := by ring
          _ ≤ (16 * ε) * (20 * ε) := mul_le_mul_of_nonneg_left htsq (by positivity)
          _ ≤ (64 * ε) ^ 2 := by nlinarith only [sq_nonneg ε]
      · have hD : ε ≤ D := by linarith only [lt_of_not_ge hnear, hε]
        have hp : P ≤ 4 * (h * D) := by
          change max (h + |r - R|) ε * max D ε ≤ 4 * (h * D)
          rw [max_eq_left hD, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hpFirst (hε.le.trans hD)
        have hτ : D ≤ 3 * h * Real.sin a ^ 2 :=
          tangency_gap_le hr hh hε (lt_of_not_ge hnear) hA
        have hs : Real.sqrt P ≤ 4 * h * Real.sin a := by
          apply (sq_le_sq₀ hroot.le (mul_nonneg (by positivity) hsa)).1
          rw [Real.sq_sqrt hP.le]
          have hm := mul_le_mul_of_nonneg_left hτ (show 0 ≤ 4 * h by positivity)
          have hsq : 0 ≤ (h * Real.sin a) ^ 2 := sq_nonneg _
          nlinarith only [hp, hm, hsq]
        have hsh : Real.sqrt P ≤ 4 * h := hs.trans
          (mul_le_of_le_one_right (by positivity) (Real.sin_le_one a))
        have hsin : Real.sin a * |Real.sin a - Real.sin b| ≤
            2 * |Real.cos a - Real.cos b| := by
          calc
            _ ≤ (Real.sin a + Real.sin b) * |Real.sin a - Real.sin b| :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hsb) (abs_nonneg _)
            _ = |Real.sin a ^ 2 - Real.sin b ^ 2| := by
              rw [← abs_of_nonneg (add_nonneg hsa hsb), ← abs_mul]
              congr 1
              ring
            _ ≤ _ := angular_sin_sq_difference a b
        have hc := mul_le_mul_of_nonneg_right hsh (abs_nonneg (Real.cos a - Real.cos b))
        have ht := mul_le_mul_of_nonneg_right hs (abs_nonneg (Real.sin a - Real.sin b))
        have hts := mul_le_mul_of_nonneg_left hsin (show 0 ≤ 4 * h by positivity)
        have hch := mul_le_mul_of_nonneg_left (angular_chord_le a b) hroot.le
        change Real.sqrt P * T ≤ _ at hch
        nlinarith only [hch, hc, ht, hts, hlong, hε]
  change b - a ≤ 16 * (2 * Real.pi * ε / Real.sqrt P)
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hroot).2 (hspan.trans_eq (by ring))

end Kolmogorov.PointToSet.Cholak
