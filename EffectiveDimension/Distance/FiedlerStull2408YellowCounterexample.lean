/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStull2408YellowGrowth
import EffectiveDimension.Distance.FiedlerStull2408Lemma34
import EffectiveDimension.Distance.FiedlerStullHausdorffWitness
import EffectiveDimension.Euclidean.AlmostEveryFullDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Pi.Bounds

namespace Kolmogorov.PointToSet

open MeasureTheory Set Filter
open EffectiveDimension.Distance.ProfilePartitionInteger
open scoped ENNReal NNReal Computability Topology

noncomputable section

/-- A union of doubling yellow pieces starting at precision at least one,
as in Fiedler–Stull (2408.00889v2), §4.1 and Lemma 25. -/
def fs2408YellowUnion (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  1 ≤ a ∧ a ≤ b ∧
    ∃ m : ℕ, ∃ p : ℕ → ℝ, p 0 = a ∧ p m = b ∧
      ∀ i < m, a ≤ p i ∧ p i ≤ p (i+1) ∧ p (i+1) ≤ b ∧
        p (i+1) ≤ 2 * p i ∧ Yellow g (p i) (p (i+1))

private theorem yellow_partition_bounded {g : ℝ → ℝ} {a : ℝ} {r : ℕ}
    (h : fs2408YellowUnion g a r) :
    ∃ m ≤ 2*r, ∃ p : ℕ → ℝ, p 0 = a ∧ p m = (r : ℝ) ∧
      ∀ i < m, a ≤ p i ∧ p i ≤ p (i+1) ∧ p (i+1) ≤ (r : ℝ) ∧
        p (i+1) ≤ 2*p i ∧ Yellow g (p i) (p (i+1)) := by
  classical
  obtain ⟨ha, _, N, p, hp₀, hpN, hp⟩ := h
  -- Extend the last piece whenever doubling permits; otherwise append a piece.
  -- At every retained endpoint the piece count is at most twice its precision.
  have hcompress : ∀ n ≤ N, ∃ m : ℕ, ∃ q : ℕ → ℝ,
      q 0 = a ∧ q m = p n ∧
      (∀ i < m, a ≤ q i ∧ q i ≤ q (i+1) ∧ q (i+1) ≤ (r : ℝ) ∧
        q (i+1) ≤ 2*q i ∧ Yellow g (q i) (q (i+1))) ∧
      ∀ i ≤ m, (i : ℝ) ≤ 2*q i := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨0, fun _ => a, rfl, hp₀.symm, ?_, ?_⟩
      · intro i hi
        omega
      · intro i hi
        have he : i = 0 := by omega
        subst i
        norm_num
        linarith only [ha]
    | succ n ih =>
      intro hn
      have hn' : n < N := by omega
      obtain ⟨m,q,hq₀,hqm,hq,hbudget⟩ := ih hn'.le
      obtain ⟨hpn,hord,hend,hd,hy⟩ := hp n hn'
      by_cases hm : 0 < m ∧ p (n+1) ≤ 2*q (m-1)
      · let v (i : ℕ) := if i < m then q i else p (n+1)
        refine ⟨m,v,?_,?_,?_,?_⟩
        · simp only [v, ite_eq_left hm.1, hq₀]
        · simp only [v, ite_eq_right (lt_irrefl m)]
        · intro i hi
          by_cases hi' : i+1 < m
          · simpa only [v, ite_eq_left hi, ite_eq_left hi'] using hq i hi
          · have he : i+1 = m := by omega
            have he' : i = m-1 := by omega
            obtain ⟨h₁,h₂,_,_,hY⟩ := hq i hi
            rw [he,hqm] at h₂ hY
            have hdouble : p (n+1) ≤ 2*q i := by
              rw [he']
              exact hm.2
            simp only [v, ite_eq_left hi, ite_eq_right hi']
            exact ⟨h₁,h₂.trans hord,hend,hdouble,yellow_join h₂ hY hy⟩
        · intro i hi
          by_cases hi' : i < m
          · simpa only [v, ite_eq_left hi'] using hbudget i hi
          · have he : i = m := by omega
            subst i
            simp only [v, ite_eq_right (lt_irrefl m)]
            have hb := hbudget m le_rfl
            rw [hqm] at hb
            linarith only [hb,hord]
      · let v (i : ℕ) := if i ≤ m then q i else p (n+1)
        refine ⟨m+1,v,?_,?_,?_,?_⟩
        · simp only [v, ite_eq_left (Nat.zero_le m), hq₀]
        · simp only [v, ite_eq_right (show ¬ m+1 ≤ m by omega)]
        · intro i hi
          by_cases hi' : i < m
          · simpa only [v, ite_eq_left hi'.le, ite_eq_left (show i+1 ≤ m by omega)]
              using hq i hi'
          · have he : i = m := by omega
            subst i
            simp only [v, ite_eq_left (show m ≤ m from le_rfl),
              ite_eq_right (show ¬ m+1 ≤ m by omega), hqm]
            exact ⟨hpn,hord,hend,hd,hy⟩
        · intro i hi
          by_cases hi' : i ≤ m
          · simpa only [v, ite_eq_left hi'] using hbudget i hi'
          · have he : i = m+1 := by omega
            subst i
            simp only [v, ite_eq_right hi']
            by_cases hz : m = 0
            · rw [hz]
              norm_num
              linarith only [ha,hpn,hord]
            · have hmpos : 0 < m := by omega
              have hgt : 2*q (m-1) < p (n+1) :=
                lt_of_not_ge (fun hle => hm ⟨hmpos,hle⟩)
              have hb := hbudget (m-1) (by omega)
              have hstart := (hq (m-1) (by omega)).1
              rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one] at hb
              push_cast
              linarith only [ha,hstart,hgt,hb]
  obtain ⟨m,q,hq₀,hqm,hq,hbudget⟩ := hcompress N le_rfl
  have hm := hbudget m le_rfl
  rw [hqm,hpN] at hm
  exact ⟨m,by exact_mod_cast hm,q,hq₀,hqm.trans hpN,hq⟩

private def yellowRelation (g : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ≤ q.2 ∧ q.2 ≤ 2*q.1 ∧ Yellow g q.1 q.2}

private theorem yellowRelation_closed {g : ℝ → ℝ} (hg : Continuous g) :
    IsClosed (yellowRelation g) := by
  let clamp (s : ℝ) (q : ℝ × ℝ) := max q.1 (min s q.2)
  let Y (s : ℝ) : Set (ℝ × ℝ) :=
    {q | g q.1 - q.1 ≤ g (clamp s q) - clamp s q}
  have hY (s : ℝ) : IsClosed (Y s) := by
    have harg : Continuous (clamp s) :=
      continuous_fst.max (continuous_const.min continuous_snd)
    exact isClosed_le ((hg.comp continuous_fst).sub continuous_fst)
      ((hg.comp harg).sub harg)
  have heq : yellowRelation g =
      {q : ℝ × ℝ | q.1 ≤ q.2} ∩ {q | q.2 ≤ 2*q.1} ∩
        (⋂ s : ℝ, Y s) := by
    ext q
    simp only [yellowRelation, mem_inter_iff, mem_ofPred_eq, mem_iInter, Y]
    constructor
    · rintro ⟨ho,hd,hy⟩
      refine ⟨⟨ho,hd⟩,fun s => ?_⟩
      exact hy (show clamp s q ∈ Icc q.1 q.2 from
        ⟨le_max_left _ _, max_le ho (min_le_right _ _)⟩)
    · rintro ⟨⟨ho,hd⟩,hy⟩
      refine ⟨ho,hd,?_⟩
      intro s hs
      have he : clamp s q = s := by
        simp only [clamp, min_eq_left hs.2, max_eq_right hs.1]
      simpa only [he] using hy s
  rw [heq]
  exact ((isClosed_le continuous_fst continuous_snd).inter
    (isClosed_le continuous_snd (continuous_const.mul continuous_fst))).inter
      (isClosed_iInter hY)

private def yellowReach (g : ℝ → ℝ) (b : ℝ) : ℕ → Set ℝ
  | 0 => {b}
  | n+1 => {a | ∃ c ∈ yellowReach g b n,
      1 ≤ a ∧ a ≤ c ∧ c ≤ 2*a ∧ Yellow g a c}

private theorem yellowReach_subset {g : ℝ → ℝ} {b : ℝ} (hb : 1 ≤ b)
    (n : ℕ) : yellowReach g b n ⊆ Icc 1 b := by
  induction n with
  | zero =>
    intro a ha
    have he : a = b := by simpa [yellowReach] using ha
    subst a
    exact ⟨hb, le_rfl⟩
  | succ n ih =>
    intro a ha
    obtain ⟨c,hc,ha,hac,_,_⟩ := ha
    exact ⟨ha,hac.trans (ih hc).2⟩

private theorem yellowReach_compact {g : ℝ → ℝ} (hg : Continuous g)
    {b : ℝ} (hb : 1 ≤ b) (n : ℕ) : IsCompact (yellowReach g b n) := by
  induction n with
  | zero => simpa only [yellowReach] using (isCompact_singleton (x := b))
  | succ n ih =>
    let P := (Icc (1 : ℝ) b ×ˢ yellowReach g b n) ∩ yellowRelation g
    have hP : IsCompact P :=
      (isCompact_Icc.prod ih).inter_right (yellowRelation_closed hg)
    have heq : yellowReach g b (n+1) = Prod.fst '' P := by
      ext a
      constructor
      · rintro ⟨c,hc,ha,hac,hd,hy⟩
        exact ⟨(a,c), ⟨⟨⟨ha,hac.trans (yellowReach_subset hb n hc).2⟩,hc⟩,
          ⟨hac,hd,hy⟩⟩, rfl⟩
      · rintro ⟨⟨d,c⟩,⟨⟨hd,hc⟩,hac,hdouble,hy⟩,rfl⟩
        exact ⟨c,hc,hd.1,hac,hdouble,hy⟩
    rw [heq]
    exact hP.image continuous_fst

private theorem yellowReach_mono {g : ℝ → ℝ} {b : ℝ} (hb : 1 ≤ b) :
    Monotone (yellowReach g b) := by
  apply monotone_nat_of_le_succ
  intro n a ha
  have ha₁ := (yellowReach_subset hb n ha).1
  refine ⟨a,ha,ha₁,le_rfl,by linarith,?_⟩
  intro s hs
  have : s = a := le_antisymm hs.2 hs.1
  subst s
  exact le_rfl

private theorem yellowReach_of_partition {g : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    {p : ℕ → ℝ} (ha : 1 ≤ a)
    (h₀ : p 0 = a) (hm : p m = b)
    (hp : ∀ i < m, a ≤ p i ∧ p i ≤ p (i+1) ∧ p (i+1) ≤ b ∧
      p (i+1) ≤ 2*p i ∧ Yellow g (p i) (p (i+1))) :
    a ∈ yellowReach g b m := by
  induction m generalizing a p with
  | zero =>
    have : a = b := h₀.symm.trans hm
    simpa [yellowReach] using this
  | succ m ih =>
    obtain ⟨_,h₁,_,hd,hy⟩ := hp 0 (by omega)
    rw [h₀] at h₁ hd hy
    have htail : p 1 ∈ yellowReach g b m := by
      apply ih (a := p 1) (p := fun i => p (i+1)) (ha.trans h₁) rfl
      · simpa [Nat.succ_eq_add_one] using hm
      · intro i hi
        obtain ⟨_,hord,hb,hd',hy'⟩ := hp (i+1) (by omega)
        have hmono : ∀ j ≤ m, p 1 ≤ p (j+1) := by
          intro j
          induction j with
          | zero => intro _; exact le_rfl
          | succ j ih' =>
            intro hj
            exact (ih' (by omega)).trans (hp (j+1) (by omega)).2.1
        exact ⟨hmono i (by omega),hord,hb,hd',hy'⟩
    exact ⟨p 1,htail,ha,h₁,hd,hy⟩

private theorem yellowUnion_of_reach {g : ℝ → ℝ} {b : ℝ} (hb : 1 ≤ b)
    {n : ℕ} {a : ℝ} (ha : a ∈ yellowReach g b n) :
    fs2408YellowUnion g a b := by
  induction n generalizing a with
  | zero =>
    have he : a = b := by simpa [yellowReach] using ha
    subst a
    exact ⟨hb,le_rfl,0,fun _ => b,rfl,rfl,fun i hi => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨c,hc,ha,hac,hd,hy⟩ := ha
    obtain ⟨_,hcb,m,p,h₀,hm,hp⟩ := ih hc
    let q : ℕ → ℝ
      | 0 => a
      | i+1 => p i
    refine ⟨ha,hac.trans hcb,m+1,q,rfl,hm,?_⟩
    intro i hi
    cases i with
    | zero =>
      change a ≤ a ∧ a ≤ p 0 ∧ p 0 ≤ b ∧ p 0 ≤ 2*a ∧ Yellow g a (p 0)
      rw [h₀]
      exact ⟨le_rfl,hac,hcb,hd,hy⟩
    | succ i =>
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hp i (by omega)
      exact ⟨hac.trans h₁,h₂,h₃,h₄,h₅⟩

private theorem earliest_yellow_union {g : ℝ → ℝ} (hg : Continuous g)
    {r : ℕ} (hr : 1 ≤ r) {m : ℝ} (hm : fs2408YellowUnion g m r) :
    ∃ a, fs2408YellowUnion g a r ∧ a ≤ m ∧
      ∀ a', fs2408YellowUnion g a' r → a ≤ a' := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hmem (a : ℝ) (ha : fs2408YellowUnion g a r) :
      a ∈ yellowReach g r (2*r) := by
    obtain ⟨n,hn,p,h₀,hend,hp⟩ := yellow_partition_bounded ha
    exact yellowReach_mono hr' hn (yellowReach_of_partition ha.1 h₀ hend hp)
  obtain ⟨a,ha,hmin⟩ := (yellowReach_compact hg hr' (2*r)).exists_isMinOn
    ⟨m,hmem m hm⟩ continuous_id.continuousOn
  exact ⟨a,yellowUnion_of_reach hr' ha,hmin (hmem m hm),
    fun a' ha' => hmin (hmem a' ha')⟩

private theorem interpolate_nat (F : ℕ → ℝ) (n : ℕ) :
    rinterpolate F n = F n := by
  simp [rinterpolate]

private theorem interpolate_linear_lower (F : ℕ → ℝ) (c : ℝ)
    {l r : ℕ} (h : ∀ n, l ≤ n → n ≤ r → c*(n : ℝ) ≤ F n)
    {s : ℝ} (hs : s ∈ Icc (l : ℝ) (r : ℝ)) :
    c*s ≤ rinterpolate F s := by
  rcases lt_or_eq_of_le hs.2 with hsr | he
  · let k := ⌊s⌋₊
    have hs0 : 0 ≤ s := (Nat.cast_nonneg l).trans hs.1
    have hk : (k : ℝ) ≤ s := Nat.floor_le hs0
    have hk' : s < (k : ℝ)+1 := Nat.lt_floor_add_one s
    have hlk : l ≤ k := by
      by_contra! hn
      have hn' : (k : ℝ)+1 ≤ l := by exact_mod_cast (show k+1 ≤ l by omega)
      linarith only [hn',hk',hs.1]
    have hkr : k+1 ≤ r := by
      by_contra! hn
      have hn' : (r : ℝ) ≤ k := by exact_mod_cast (show r ≤ k by omega)
      linarith only [hn',hk,hsr]
    have hcell : s ∈ Icc ((k : ℤ) : ℝ) (((k : ℤ) : ℝ)+1) := by
      simpa using (show s ∈ Icc (k : ℝ) ((k : ℝ)+1) from ⟨hk,hk'.le⟩)
    rw [rinterpolate_cell F (k : ℤ) hcell]
    have hkplus : ((k : ℤ)+1).toNat = k+1 := by omega
    simp only [Int.toNat_natCast, hkplus, Int.cast_natCast]
    have h₁ := mul_le_mul_of_nonneg_left (h k hlk (by omega))
      (show 0 ≤ 1-(s-(k : ℝ)) by linarith)
    have h₂ := mul_le_mul_of_nonneg_left (h (k+1) (by omega) hkr)
      (sub_nonneg.mpr hk)
    push_cast at h₂
    nlinarith only [h₁,h₂]
  · rw [he,interpolate_nat]
    exact h r (by exact_mod_cast hs.1.trans hs.2) le_rfl

private def unitVolume : Measure PlanePoint :=
  (volume : Measure PlanePoint).restrict (Metric.closedBall 0 1)

private theorem unitVolume_retention (J : Set ℕ) :
    ∀ᵐ y ∂unitVolume, OracleRetention ∅ J y := by
  classical
  let μ : Measure PlanePoint := (16 : ℝ≥0∞)⁻¹ • unitVolume
  obtain ⟨C,hC,hupper⟩ := euclidean_box_precision_upper 2 (∅ : Set ℕ)
  obtain ⟨D,hgrid⟩ := euclideanPrecisionComplexity_coarseGridCode_equiv (∅ : Set ℕ) 2
  let E : ℝ := C+4+|D|
  let pad (r : ℕ) := ⌈E*(Real.logb 2 ((r : ℝ)+2)+1)⌉₊
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hlog (r : ℕ) : 0 ≤ Real.logb 2 ((r : ℝ)+2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hdom (r : ℕ) (w : BitString) :
      μ {y : PlanePoint | rationalEuclideanVectorCode 2 (realDyadicGrid y r) = w} ≤
        (2 : ℝ≥0∞)⁻¹ ^ (oracleComplexity (∅ : Set ℕ) w - pad r) := by
    let S : Set PlanePoint := {y | rationalEuclideanVectorCode 2 (realDyadicGrid y r) = w}
    change μ S ≤ _
    by_cases hS : (S ∩ Metric.closedBall (0 : PlanePoint) 1).Nonempty
    · obtain ⟨y,hy,hyball⟩ := hS
      have hybox (j : Fin 2) : y j ∈ Icc (-1 : ℝ) 1 := by
        have h := euclidean_coordinate_dist_le y (0 : PlanePoint) j
        have h' := Metric.mem_closedBall.mp hyball
        have habs : |y j| ≤ 1 := by
          simpa [Real.dist_eq] using h.trans h'
        exact abs_le.mp habs
      have hcost := (hgrid y r).2
      have hcode : rationalEuclideanVectorCode 2 (realDyadicGrid y r) = w := hy
      rw [hcode] at hcost
      have hbudget : (oracleComplexity (∅ : Set ℕ) w : ℝ) ≤
          2*(r : ℝ)+(pad r : ℝ) := by
        have hceil := Nat.le_ceil (E*(Real.logb 2 ((r : ℝ)+2)+1))
        change E*(Real.logb 2 ((r : ℝ)+2)+1) ≤ (pad r : ℝ) at hceil
        dsimp only [E] at hceil
        have hbox := hupper y hybox r
        norm_num at hbox
        nlinarith only [hcost,hbox,hceil,le_abs_self D,
          mul_nonneg (abs_nonneg D) (hlog r)]
      have hnat : oracleComplexity (∅ : Set ℕ) w ≤ 2*r+pad r := by exact_mod_cast hbudget
      let z := rationalEuclideanPoint (realDyadicGrid y r)
      have hsub : S ⊆ Metric.ball z (2*dyadicRadius r) := by
        intro v hv
        have hvcode : rationalEuclideanVectorCode 2 (realDyadicGrid v r) = w := hv
        have he : realDyadicGrid v r = realDyadicGrid y r := by
          simpa only [rationalEuclideanVectorDecode_code] using
            congrArg (rationalEuclideanVectorDecode 2) (hvcode.trans hcode.symm)
        rw [Metric.mem_ball, dist_comm, ← show
          rationalEuclideanPoint (realDyadicGrid v r) = z by rw [he]]
        exact (realDyadicGrid_dist_le v r).trans_lt (mul_lt_mul_of_pos_right
          ((Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num))
          (dyadicRadius_pos r))
      have hrad : ENNReal.ofReal (2*dyadicRadius r) = 2*(2 : ℝ≥0∞)⁻¹^r := by
        unfold dyadicRadius
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num
      have hpi : ENNReal.ofReal Real.pi ≤ (4 : ℝ≥0∞) := by
        have hpi' : Real.pi ≤ (4 : ℝ) := Real.pi_lt_four.le
        simpa using ENNReal.ofReal_le_ofReal hpi'
      have hmass : μ S ≤ (2 : ℝ≥0∞)⁻¹^(2*r) := by
        calc
          μ S ≤ μ (Metric.ball z (2*dyadicRadius r)) := measure_mono hsub
          _ ≤ (16 : ℝ≥0∞)⁻¹ * (volume : Measure PlanePoint)
              (Metric.ball z (2*dyadicRadius r)) := by
            rw [show μ = (16 : ℝ≥0∞)⁻¹ • unitVolume from rfl,
              Measure.smul_apply, smul_eq_mul]
            exact mul_le_mul' le_rfl (Measure.restrict_apply_le _ _)
          _ = (16 : ℝ≥0∞)⁻¹ * ((2*(2 : ℝ≥0∞)⁻¹^r)^2 *
              ENNReal.ofReal Real.pi) := by rw [EuclideanSpace.volume_ball_fin_two,hrad]
          _ ≤ (16 : ℝ≥0∞)⁻¹ * ((2*(2 : ℝ≥0∞)⁻¹^r)^2 * 4) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl hpi)
          _ = (2 : ℝ≥0∞)⁻¹^(2*r) := by
            rw [mul_pow, ← pow_mul]
            have hscale : (16 : ℝ≥0∞)⁻¹ * (2^2*4) = 1 := by
              have h16 : (2 : ℝ≥0∞)^2 * 4 = 16 := by norm_num
              rw [h16]
              exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
            calc
              _ = ((16 : ℝ≥0∞)⁻¹ * (2^2*4)) * (2 : ℝ≥0∞)⁻¹^(r*2) := by
                simp only [mul_assoc, mul_left_comm, mul_comm]
              _ = _ := by simp only [hscale, one_mul, Nat.mul_comm r 2]
      exact hmass.trans (pow_le_pow_of_le_one (by positivity)
        (by norm_num : (2 : ℝ≥0∞)⁻¹ ≤ 1) (by omega))
    · have hEmpty : S ∩ Metric.closedBall (0 : PlanePoint) 1 = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hS
      have hm : μ S = 0 := by
        rw [show μ = (16 : ℝ≥0∞)⁻¹ • unitVolume from rfl,
          Measure.smul_apply,smul_eq_mul,unitVolume,
          Measure.restrict_apply (pinnedGridCode_measurableSet_fiber r w),hEmpty]
        simp
      simp [hm]
  have hae : ∀ᵐ y ∂μ, OracleRetention ∅ J y := by
    apply oracleRetention_ae_of_gridWeights μ ∅ J pad pinnedMeasureScale hdom
      pinnedMeasureScale_mass
    refine ⟨E+3,by positivity,fun r => ?_⟩
    have hceil := Nat.ceil_lt_add_one
      (mul_nonneg hE (by linarith only [hlog r] :
        0 ≤ Real.logb 2 ((r : ℝ)+2)+1))
    change (pad r : ℝ) < E*(Real.logb 2 ((r : ℝ)+2)+1)+1 at hceil
    nlinarith only [hceil,pinnedMeasureScale_log r,hlog r]
  have hac : unitVolume ≪ μ :=
    Measure.absolutelyContinuous_smul (by norm_num : (16 : ℝ≥0∞)⁻¹ ≠ 0)
  exact hac.ae_le hae

private def volumeBallWitness (c : PlanePoint) (ρ : ℝ) (hρ : 0 < ρ) :
    FrostmanMeasureWitness (Metric.closedBall c ρ) 2 where
  measure := (volume : Measure PlanePoint).restrict (Metric.closedBall c ρ)
  finite := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top⟩
  nonzero := by
    intro hz
    have hm : (volume : Measure PlanePoint) (Metric.closedBall c ρ) = 0 :=
      Measure.restrict_eq_zero.mp hz
    rw [EuclideanSpace.volume_closedBall_fin_two] at hm
    exact (mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hρ).ne')
      (ENNReal.ofReal_pos.mpr Real.pi_pos).ne') hm
  supported := by
    rw [Measure.restrict_apply' Metric.isClosed_closedBall.measurableSet]
    simp
  constant := Real.pi
  growth := by
    refine ⟨by norm_num,Real.pi_pos,fun x r hr => ?_⟩
    calc
      _ ≤ (volume : Measure PlanePoint) (Metric.ball x r) :=
        Measure.restrict_apply_le _ _
      _ = (ENNReal.ofReal r)^2 * ENNReal.ofReal Real.pi :=
        EuclideanSpace.volume_ball_fin_two x r
      _ = ENNReal.ofReal (Real.pi*r^((2 : ℝ≥0) : ℝ)) := by
        rw [show ((2 : ℝ≥0) : ℝ) = 2 by norm_num,Real.rpow_two,
          ENNReal.ofReal_mul Real.pi_nonneg,ENNReal.ofReal_pow hr.le]
        exact mul_comm _ _

private theorem full_dimensions_of_lower (A : Set ℕ) (x : PlanePoint)
    (h : (2 : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) A x).1) :
    staticPointDimensions (euclideanPresentation 2) A x = (2,2) := by
  have hlu := euclidean_lower_relative_dimension_le_upper 2 A x
  have hu : (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ (2 : ℝ≥0∞) :=
    euclidean_upper_relative_dimension_le_ambient 2 A x
  exact Prod.ext (le_antisymm (hlu.trans hu) h) (le_antisymm hu (h.trans hlu))

private theorem close_full_pairs :
    ∃ x : PlanePoint, staticPointDimensions (euclideanPresentation 2) ∅ x = (2,2) ∧
      ∀ r : ℕ, 2 ≤ r → ∃ y : PlanePoint, x ≠ y ∧ dist x y < dyadicRadius r ∧
        staticPointDimensions (euclideanPresentation 2) ∅ y = (2,2) ∧
        FiedlerStull2408C2 ∅ (1/2) x y ∧
        PinnedConditionC4 ∅ x y ∧ FiedlerStull2408C4 ∅ (1/2) x y := by
  classical
  let c : ℕ → PlanePoint := TopologicalSpace.denseSeq PlanePoint
  let ρ (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hρ (n : ℕ) : 0 < ρ n := by dsimp [ρ]; positivity
  let K (i : ℕ × ℕ) := Metric.closedBall (c i.1) (ρ i.2)
  let I := {i : ℕ × ℕ // K i ⊆ Metric.closedBall (0 : PlanePoint) 1}
  let m (i : I) : FrostmanMeasureWitness (K i.val) 2 :=
    volumeBallWitness (c i.val.1) (ρ i.val.2) (hρ _)
  have hret (i : I) (J : Set ℕ) : ∀ᵐ y ∂(m i).measure, OracleRetention ∅ J y := by
    have hle : (m i).measure ≤ unitVolume := by
      change (volume : Measure PlanePoint).restrict (K i.val) ≤ unitVolume
      exact Measure.restrict_mono i.property le_rfl
    have hac : (m i).measure ≪ unitVolume := by
      exact Measure.absolutelyContinuous_of_le hle
    exact hac.ae_le (unitVolume_retention J)
  have hlocal (i : I) :=
    fiedlerStull2309_lemma39_of_retainingFrostman (Y := K i.val)
      (s := 2) (dx := 3/2) (isCompact_closedBall _ _)
      (by norm_num) (by norm_num) (by norm_num) (m i) ∅ (hret i)
  choose G hG hW using hlocal
  let μ := volumeBallWitness (0 : PlanePoint) (1/4) (by norm_num)
  have hac : μ.measure ≪ (volume : Measure PlanePoint) := Measure.absolutelyContinuous_restrict
  have hstrict : ENNReal.ofReal (3/2 : ℝ) < (2 : ℝ≥0∞) := by
    have h := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).2
      (by norm_num : (3/2 : ℝ) < 2)
    simpa using h
  have hnull (i : I) : μ.measure (G i) = 0 := by
    apply μ.measure_zero_of_dimH_lt
    simpa using (hG i).trans_lt hstrict
  have havoid : ∀ᵐ x ∂μ.measure, ∀ i : I, x ∉ G i :=
    ae_all_iff.mpr fun i => measure_eq_zero_iff_ae_notMem.mp (hnull i)
  have hfull : ∀ᵐ x ∂μ.measure, staticPointDimensions (euclideanPresentation 2) ∅ x = (2,2) := by
    have hvol : ∀ᵐ z ∂(volume : Measure PlanePoint),
        staticPointDimensions (euclideanPresentation 2) ∅ z = (2,2) := by
      filter_upwards [euclidean_ae_full_relative_dimensions 2 (∅ : Set ℕ)] with z hz
      simpa only [Nat.cast_ofNat] using hz
    exact hac.ae_le hvol
  have hpin : ∀ᵐ x ∂μ.measure, x ∈ Metric.closedBall (0 : PlanePoint) (1/4) :=
    mem_ae_iff.mpr μ.supported
  let : NeBot (ae μ.measure) := ae_neBot.mpr μ.nonzero
  obtain ⟨x,hxfull,hxavoid,hxb⟩ := (hfull.and (havoid.and hpin)).exists
  refine ⟨x,hxfull,fun r hr => ?_⟩
  have hrad : 0 < dyadicRadius r := dyadicRadius_pos r
  have hsmall : dyadicRadius r ≤ 1/4 := by
    have h := dyadicRadius_antitone hr
    exact h.trans_eq (by norm_num [dyadicRadius])
  obtain ⟨j,hj⟩ := (TopologicalSpace.denseRange_denseSeq PlanePoint).exists_dist_lt x
    (show 0 < dyadicRadius r/2 by positivity)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < dyadicRadius r/2 by positivity)
  have hj' : dist (c j) x < dyadicRadius r/2 := by rw [dist_comm]; exact hj
  have hn' : ρ n < dyadicRadius r/2 := hn
  have hnear : ∀ z ∈ K (j,n), dist z x < dyadicRadius r := by
    intro z hz
    have hz' := Metric.mem_closedBall.mp hz
    change dist z (c j) ≤ ρ n at hz'
    exact (dist_triangle z (c j) x).trans_lt (by linarith only [hz',hj',hn'])
  have hsub : K (j,n) ⊆ Metric.closedBall (0 : PlanePoint) 1 := by
    intro z hz
    apply Metric.mem_closedBall.mpr
    have hz' := hnear z hz
    have hx' := Metric.mem_closedBall.mp hxb
    exact (dist_triangle z x 0).trans (by linarith only [hz',hx',hsmall])
  let i : I := ⟨(j,n),hsub⟩
  obtain ⟨y,hy,hxy,_,hyd,hc2,hret',_⟩ := hW i x (hxavoid i) ∅
  have hylower : (2 : ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) ∅ y).1 := by
    simpa [PinnedConditionC3] using hyd
  have hc3 : PinnedConditionC4 ∅ x y :=
    OracleRetention.mono_right (oracle_joins (oracleJoin ∅ (pointOracle x)) ∅) hret'
  have hslope (s : ℝ) (hs : s ≤ 1) : FiedlerStull2408C2 ∅ s x y := by
    obtain ⟨L,hL,h⟩ := hc2
    refine ⟨L,hL,fun t => ?_⟩
    have hlow := (abs_le.mp (h t)).1
    have hst := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) t)
    linarith only [hlow,hst]
  have hdim : ENNReal.ofReal (3/4 : ℝ) <
      (staticPointDimensions (euclideanPresentation 2) ∅ x).1 := by
    rw [hxfull]
    have h := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).2
      (by norm_num : (3/4 : ℝ) < 2)
    simpa using h
  have hDim : (staticPointDimensions (euclideanPresentation 2) ∅ x).2 ≤ ENNReal.ofReal 2 := by
    rw [hxfull]
    norm_num
  have hc4 := fiedlerStull2408_lemma34 ∅ x y hxy
    (σ := 1/2) (σ' := 3/4) (D := 2) (by norm_num) (by norm_num) (by norm_num)
      hdim hDim (hslope _ (by norm_num)) hc3
  exact ⟨y,hxy,by rw [dist_comm]; exact hnear y hy,full_dimensions_of_lower ∅ y hylower,
    hslope _ (by norm_num),hc3,hc4⟩

private theorem precision_ball_containment (x y : PlanePoint) (n m : ℕ)
    (h : dist x y + dyadicRadius m ≤ dyadicRadius n) :
    pinnedDistancePrecisionProfile ∅ x n ≤ pinnedDistancePrecisionProfile ∅ y m := by
  obtain ⟨i,hi,hmin⟩ := staticPointDimensions_attained
    (euclideanPresentation 2) (∅ : Set ℕ) y (dyadicRadius m) (dyadicRadius_pos m)
  have hi' : dist ((euclideanPresentation 2).ι i) x < dyadicRadius n := by
    have ht := dist_triangle ((euclideanPresentation 2).ι i) y x
    rw [dist_comm y x] at ht
    linarith only [ht,hi,h]
  have hle : precisionComplexity (euclideanPresentation 2) (∅ : Set ℕ) x (dyadicRadius n) ≤
      (oracleNatComplexity ∅ i : ENat) := by
    unfold precisionComplexity
    exact iInf_le_of_le i (iInf_le_of_le hi' le_rfl)
  have hnat : precisionComplexityNat (euclideanPresentation 2) ∅ x (dyadicRadius n) ≤
      oracleNatComplexity ∅ i := by
    unfold precisionComplexityNat
    exact (ENat.toNat_le_toNat hle (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)
  have hval : precisionComplexityNat (euclideanPresentation 2) ∅ y (dyadicRadius m) =
      oracleNatComplexity ∅ i := by simp [precisionComplexityNat,hmin]
  unfold pinnedDistancePrecisionProfile
  rw [hval]
  exact_mod_cast hnat

private theorem radius_step (n : ℕ) : dyadicRadius n = 2*dyadicRadius (n+1) := by
  unfold dyadicRadius
  rw [pow_succ]
  ring

private theorem close_pair_profile :
    ∃ x : PlanePoint,
      (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) x).1 = 2 ∧
      ∃ R : ℕ, ∀ r : ℕ, R ≤ r → 2 ≤ r →
        ∃ y : PlanePoint, x ≠ y ∧ dist x y < dyadicRadius r ∧
          (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) y).1 = 2 ∧
          (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) x).2 ≤ 2 ∧
          (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) y).2 ≤ 2 ∧
          FiedlerStull2408C2 ∅ (1/2) x y ∧ PinnedConditionC4 ∅ x y ∧
          FiedlerStull2408C4 ∅ (1/2) x y ∧
          (∀ n : ℕ, r ≤ 2*n → n ≤ r →
            (7/4 : ℝ)*n ≤ pinnedDistancePrecisionProfile ∅ y n) ∧
          pinnedDistancePrecisionProfile ∅ y (r/2) ≤ (9/8 : ℝ)*r := by
  obtain ⟨x,hx,hpair⟩ := close_full_pairs
  have hlo : ENNReal.ofReal (15/8 : ℝ) <
      (staticPointDimensions (euclideanPresentation 2) ∅ x).1 := by
    rw [hx]
    have h := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).2
      (by norm_num : (15/8 : ℝ) < 2)
    simpa using h
  have hhi : (staticPointDimensions (euclideanPresentation 2) ∅ x).2 <
      ENNReal.ofReal (17/8 : ℝ) := by
    rw [hx]
    have h := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 17/8)).2
      (by norm_num : (2 : ℝ) < 17/8)
    simpa using h
  obtain ⟨L,hL⟩ := pinnedDyadicEventually_of_dimension_gt (euclideanPresentation 2) ∅ x hlo
  obtain ⟨U,hU⟩ := eventually_atTop.mp
    (precisionDyadic_eventually_le_of_upperDimension_lt (euclideanPresentation 2) ∅ x hhi)
  refine ⟨x,congrArg Prod.fst hx,2*(L+U+40),fun r hr hr₂ => ?_⟩
  obtain ⟨y,hxy,hnear,hy,hc2,hc3,hc4⟩ := hpair r hr₂
  refine ⟨y,hxy,hnear,congrArg Prod.fst hy,(congrArg Prod.snd hx).le,
    (congrArg Prod.snd hy).le,hc2,hc3,hc4,?_,?_⟩
  · intro n hn hnr
    have hn₁ : 1 ≤ n := by omega
    have hstep : dyadicRadius (n-1) = 2*dyadicRadius n := by
      simpa only [show n-1+1 = n by omega] using radius_step (n-1)
    have hcomp := precision_ball_containment x y (n-1) n
      (by rw [hstep]; linarith only [hnear,dyadicRadius_antitone hnr])
    have hlow := hL (n-1) (by omega)
    change (15/8 : ℝ)*((n-1 : ℕ) : ℝ) ≤ pinnedDistancePrecisionProfile ∅ x (n-1) at hlow
    rw [Nat.cast_sub hn₁,Nat.cast_one] at hlow
    have hn' : (15 : ℝ) ≤ n := by exact_mod_cast (show 15 ≤ n by omega)
    linarith only [hcomp,hlow,hn']
  · let n := r/2
    have hnr : n+1 ≤ r := by dsimp [n]; omega
    have hstep := radius_step n
    have hcomp := precision_ball_containment y x n (n+1) (by
      rw [dist_comm y x,hstep]
      linarith only [hnear,dyadicRadius_antitone hnr])
    have hup := hU (n+1) (by dsimp [n]; omega)
    change pinnedDistancePrecisionProfile ∅ x (n+1) ≤ (17/8 : ℝ)*((n+1 : ℕ) : ℝ) at hup
    have hn' : 2*(n : ℝ) ≤ r := by exact_mod_cast (show 2*n ≤ r by dsimp [n]; omega)
    have hr' : (34 : ℝ) ≤ r := by exact_mod_cast (show 34 ≤ r by omega)
    push_cast at hup
    exact hcomp.trans (by linarith only [hup,hn',hr'])

private theorem close_distance_self_bound (x : PlanePoint) :
    ∃ k : ℕ, ∀ (y : PlanePoint) (r t : ℕ), dist x y < dyadicRadius r →
      pinned28DistanceSelf ∅ x y r t ≤ (k : ℝ) := by
  let B := oracleJoin (∅ : Set ℕ) (pointOracle x)
  obtain ⟨c,hc⟩ := oracle_condition_map_le B (fun _ : BitString => ([] : BitString))
    (Computable.const [])
  let i := decodeBits (stullVectorCode 1 (fun _ => (0 : ℚ)))
  let w := natBits (euclideanCanonicalIndex 1 i)
  let k := oracleComplexity B w+c
  refine ⟨k,fun y r t hnear => ?_⟩
  have hi : (euclideanPresentation 1).ι i = euclideanOne 0 := by
    dsimp only [i]
    rw [stullRationalCenter_explicit_ι]
    simp [euclideanOne]
  have hdist : dist (euclideanOne 0) (euclideanOne (dist x y)) = dist x y := by
    rw [EuclideanSpace.dist_eq]
    simp [euclideanOne,Real.dist_eq,abs_of_nonneg (dist_nonneg : 0 ≤ dist x y)]
  have hk : conditionalPrecisionComplexityNat 1 1 (by decide) (by decide) B
      (euclideanOne (dist x y)) (euclideanOne (dist x y)) r t ≤ k := by
    apply conditionalPrecisionComplexityNat_le_of_approximants
    intro j _
    refine ⟨i,by rwa [hi,hdist],?_⟩
    simpa only [oracleConditionalIndexComplexity,k,w,oracleComplexity] using
      hc w (natBits (euclideanCanonicalIndex 1 j))
  unfold pinned28DistanceSelf
  exact_mod_cast hk

private theorem long_yellow_suffix (F : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hlo : ∀ k : ℕ, 4*n ≤ 2*k → k ≤ 4*n → (7/4 : ℝ)*k ≤ F k)
    (hhi : F (2*n) ≤ (9/8 : ℝ)*(4*n : ℕ)) :
    ∃ m : ℝ, m < 3*(n : ℝ) ∧
      fs2408YellowUnion (fun s => rinterpolate F s/(1/2 : ℝ)) m (4*n : ℝ) := by
  let g : ℝ → ℝ := fun s => rinterpolate F s/(1/2 : ℝ)
  have hg : Continuous g := (continuous_rinterpolate F).div_const _
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnonempty : (Icc (2*(n : ℝ)) (4*(n : ℝ))).Nonempty :=
    ⟨2*(n : ℝ),le_rfl,by linarith⟩
  obtain ⟨m,hm,hmin⟩ := isCompact_Icc.exists_isMinOn hnonempty
    (hg.sub continuous_id).continuousOn
  have hmid : g (2*(n : ℝ))-2*(n : ℝ) ≤ 7*(n : ℝ) := by
    have h := hhi
    dsimp only [g]
    rw [← show ((2*n : ℕ) : ℝ) = 2*(n : ℝ) by push_cast; ring,interpolate_nat]
    norm_num [Nat.cast_mul] at h ⊢
    linarith only [h]
  have hm' : m < 3*(n : ℝ) := by
    by_contra! hml
    have hlow := interpolate_linear_lower F (7/4) (l := 3*n) (r := 4*n)
      (fun k hk hk' => hlo k (by omega) hk')
      (s := m) (by constructor
                   · push_cast; exact hml
                   · push_cast; exact hm.2)
    have hmin' := hmin (show 2*(n : ℝ) ∈ Icc (2*(n : ℝ)) (4*(n : ℝ)) from
      ⟨le_rfl,by linarith⟩)
    change g m-m ≤ g (2*(n : ℝ))-2*(n : ℝ) at hmin'
    dsimp only [g] at hmin'
    change rinterpolate F m/(1/2 : ℝ)-m ≤ _ at hmin'
    have hmid' : rinterpolate F (2*(n : ℝ))/(1/2 : ℝ)-2*(n : ℝ) ≤ 7*(n : ℝ) := hmid
    linarith only [hlow,hmin',hmid',hml,hn']
  have hy : Yellow g m (4*(n : ℝ)) := by
    intro s hs
    exact hmin ⟨hm.1.trans hs.1,hs.2⟩
  refine ⟨m,hm',by
    change fs2408YellowUnion g m (4*(n : ℝ))
    refine ⟨by linarith only [hm.1,hn'],hm.2,1,
      (fun i => if i=0 then m else 4*(n : ℝ)),by simp,by simp,?_⟩
    intro i hi
    have he : i = 0 := by omega
    subst i
    simpa using (show m ≤ m ∧ m ≤ 4*(n : ℝ) ∧ 4*(n : ℝ) ≤ 4*(n : ℝ) ∧
      4*(n : ℝ) ≤ 2*m ∧ Yellow g m (4*(n : ℝ)) from
        ⟨le_rfl,hm.2,le_rfl,by linarith only [hm.1],hy⟩)⟩

/-- Fiedler–Stull (2408.00889v2), Lemma 25: a counterexample to the
unqualified finite-scale version, not to the eventual fixed-pair lemma.
At arbitrarily large scales there are full-dimensional pairs satisfying
the stated conditions at slope one half for which the proposed lower bound
fails even at the minimum left endpoint among doubling yellow unions ending
at `r` with endpoints at least one, with conditional lower precision
rounded up by the natural ceiling. The proof in fact chooses one pin
independently of `R`, while the target depends on the scale; the exported
statement only quantifies existentially over the pin after `R`. -/
theorem fiedlerStull2408_lemma25_finite_counterexample :
    ∀ R : ℕ, ∃ (r : ℕ) (x y : PlanePoint) (a : ℝ),
      R ≤ r ∧ 2 ≤ r ∧ x ≠ y ∧
      (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) x).1 = 2 ∧
      (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) y).1 = 2 ∧
      (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) x).2 = 2 ∧
      (staticPointDimensions (euclideanPresentation 2) (∅ : Set ℕ) y).2 = 2 ∧
      FiedlerStull2408C2 ∅ (1/2) x y ∧
      PinnedConditionC4 ∅ x y ∧
      FiedlerStull2408C4 ∅ (1/2) x y ∧
      let g := fun s =>
        rinterpolate (pinnedDistancePrecisionProfile ∅ y) s / (1/2 : ℝ)
      fs2408YellowUnion g a r ∧ a < r ∧
      (∀ a', fs2408YellowUnion g a' r → a ≤ a') ∧
      pinned28DistanceSelf ∅ x y r ⌈a⌉₊ <
        (1/2 : ℝ) * ((r : ℝ) - a) - (1/16 : ℝ) * r := by
  obtain ⟨x,hx,R₀,hpair⟩ := close_pair_profile
  obtain ⟨k,hk⟩ := close_distance_self_bound x
  intro R
  let n := R+R₀+16*k+8
  let r := 4*n
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hr : R ≤ r := by dsimp [r,n]; omega
  have hr₀ : R₀ ≤ r := by dsimp [r,n]; omega
  have hr₂ : 2 ≤ r := by dsimp [r,n]; omega
  have hrk : 16*k < r := by dsimp [r,n]; omega
  obtain ⟨y,hxy,hnear,hy,hDx,hDy,hc2,hc3,hc4,hlo,hhi⟩ :=
    hpair r hr₀ hr₂
  let F := pinnedDistancePrecisionProfile ∅ y
  let g : ℝ → ℝ := fun s => rinterpolate F s/(1/2 : ℝ)
  have hg : Continuous g := (continuous_rinterpolate F).div_const _
  have hhi' : F (2*n) ≤ (9/8 : ℝ)*(4*n : ℕ) := by
    have he : r/2 = 2*n := by dsimp [r]; omega
    rw [he] at hhi
    exact hhi
  obtain ⟨m,hm,hY⟩ := long_yellow_suffix F n hn (by simpa only [r] using hlo) hhi'
  have hYr : fs2408YellowUnion g m r := by simpa only [r,Nat.cast_mul,Nat.cast_ofNat] using hY
  obtain ⟨a,ha,ham,hmin⟩ := earliest_yellow_union hg (by omega : 1 ≤ r) hYr
  have ha' : a < 3*(n : ℝ) := ham.trans_lt hm
  have hr' : (r : ℝ) = 4*(n : ℝ) := by simp [r]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : 16*(k : ℝ) < (r : ℝ) := by exact_mod_cast hrk
  have hxD : (staticPointDimensions (euclideanPresentation 2) ∅ x).2 = 2 := by
    apply le_antisymm hDx
    simpa only [hx] using euclidean_lower_relative_dimension_le_upper 2 ∅ x
  have hyD : (staticPointDimensions (euclideanPresentation 2) ∅ y).2 = 2 := by
    apply le_antisymm hDy
    simpa only [hy] using euclidean_lower_relative_dimension_le_upper 2 ∅ y
  refine ⟨r,x,y,a,hr,hr₂,hxy,hx,hy,hxD,hyD,hc2,hc3,hc4,ha,
    by linarith only [ha',hr',hn'],hmin,?_⟩
  have hbound := hk y r ⌈a⌉₊ hnear
  linarith only [hbound,ha',hr',hk']

end

end Kolmogorov.PointToSet
