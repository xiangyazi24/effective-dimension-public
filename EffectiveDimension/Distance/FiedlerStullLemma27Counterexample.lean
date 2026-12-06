/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FiedlerStullFullDimensionPairs
import EffectiveDimension.Distance.FiedlerStullYellowInformation

/-!
# Finite-scale failure of the selected yellow-suffix bound

Fiedler–Stull, arXiv:2309.11701v1, Lemma 27 and the yellow-suffix
selection of Section 4.3. The base oracle and pin are fixed before
the resolution. A full-dimensional target is selected inside the
pin's fine precision ball. Compactness of bounded yellow chains
gives a genuine least left endpoint, not just an infimum.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Set
open scoped ENNReal Computability Topology
open EffectiveDimension.Distance.ProfilePartitionInteger

noncomputable section

/-- The finite chain of doubling yellow intervals in the suffix
selection for Fiedler–Stull (2309.11701v1), Section 4.3 and Lemma 27,
restricted to left endpoints at least one. Degenerate pieces are
permitted and can be omitted. -/
def FS2309YellowSuffix (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  1 ≤ a ∧ a ≤ b ∧
  ∃ m : ℕ, ∃ p : ℕ → ℝ, p 0 = a ∧ p m = b ∧ ∀ i < m,
    a ≤ p i ∧ p i ≤ p (i+1) ∧ p (i+1) ≤ b ∧
      p (i+1) ≤ 2 * p i ∧ Yellow f (p i) (p (i+1))

private def yellowReach (f : ℝ → ℝ) (b : ℝ) : ℕ → Set ℝ
  | 0 => {b}
  | n + 1 => {a | a ∈ Icc (1 : ℝ) b ∧
      ∃ c ∈ yellowReach f b n, a ≤ c ∧ c ≤ 2 * a ∧ Yellow f a c}

private theorem yellowReach_bounds {f : ℝ → ℝ} {b : ℝ}
    (hb : 1 ≤ b) (n : ℕ) {a : ℝ} (ha : a ∈ yellowReach f b n) :
    a ∈ Icc (1 : ℝ) b := by
  cases n with
  | zero =>
    have he : a = b := ha
    subst a
    exact ⟨hb, le_rfl⟩
  | succ n =>
    change a ∈ Icc (1 : ℝ) b ∧
      ∃ c ∈ yellowReach f b n, a ≤ c ∧ c ≤ 2 * a ∧ Yellow f a c at ha
    exact ha.1

private theorem yellowReach_chain {f : ℝ → ℝ} {b : ℝ}
    (hb : 1 ≤ b) (n : ℕ) (a : ℝ) :
    a ∈ yellowReach f b n ↔
      1 ≤ a ∧ a ≤ b ∧ ∃ p : ℕ → ℝ, p 0 = a ∧ p n = b ∧ ∀ i < n,
        a ≤ p i ∧ p i ≤ p (i+1) ∧ p (i+1) ≤ b ∧
          p (i+1) ≤ 2 * p i ∧ Yellow f (p i) (p (i+1)) := by
  induction n generalizing a with
  | zero =>
    constructor
    · intro ha
      have he : a = b := ha
      subst a
      refine ⟨hb, le_rfl, fun _ => b, rfl, rfl, ?_⟩
      intro i hi
      omega
    · rintro ⟨_, _, p, hp, hpb, _⟩
      exact hp.symm.trans hpb
  | succ n ih =>
    change (a ∈ Icc (1 : ℝ) b ∧ ∃ c ∈ yellowReach f b n,
      a ≤ c ∧ c ≤ 2 * a ∧ Yellow f a c) ↔ _
    constructor
    · rintro ⟨ha, c, hc, hac, hdouble, hy⟩
      obtain ⟨_, hcb, p, hp0, hpn, hp⟩ := (ih c).mp hc
      let q (i : ℕ) := if i = 0 then a else p (i - 1)
      refine ⟨ha.1, ha.2, q, by simp [q], by simp [q, hpn], ?_⟩
      intro i hi
      cases i with
      | zero =>
        have hq0 : q 0 = a := by simp [q]
        have hq1 : q 1 = c := by simp [q, hp0]
        change a ≤ q 0 ∧ q 0 ≤ q 1 ∧ q 1 ≤ b ∧
          q 1 ≤ 2 * q 0 ∧ Yellow f (q 0) (q 1)
        rw [hq0, hq1]
        exact ⟨le_rfl, hac, hcb, hdouble, hy⟩
      | succ i =>
        have hstep := hp i (by omega)
        have hqi : q (i+1) = p i := by simp [q]
        have hqj : q (i+1+1) = p (i+1) := by simp [q]
        change a ≤ q (i+1) ∧ q (i+1) ≤ q (i+1+1) ∧ q (i+1+1) ≤ b ∧
          q (i+1+1) ≤ 2 * q (i+1) ∧ Yellow f (q (i+1)) (q (i+1+1))
        rw [hqi, hqj]
        exact ⟨hac.trans hstep.1, hstep.2⟩
    · rintro ⟨ha, hab, p, hp0, hpn, hp⟩
      have hfirst := hp 0 (by omega)
      rw [hp0] at hfirst
      have hfirst_le (i : ℕ) (hi : i ≤ n) : p 1 ≤ p (i+1) := by
        induction i with
        | zero => exact le_rfl
        | succ i ih' =>
          exact (ih' (by omega)).trans (hp (i+1) (by omega)).2.1
      have htail : p 1 ∈ yellowReach f b n := by
        apply (ih (p 1)).mpr
        refine ⟨ha.trans hfirst.2.1, hfirst.2.2.1, fun i => p (i+1),
          rfl, hpn, ?_⟩
        intro i hi
        exact ⟨hfirst_le i hi.le, (hp (i+1) (by omega)).2⟩
      exact ⟨⟨ha, hab⟩, p 1, htail, hfirst.2.1, hfirst.2.2.2.1,
        hfirst.2.2.2.2⟩

private theorem yellowReach_mono {f : ℝ → ℝ} {b : ℝ} (hb : 1 ≤ b) :
    Monotone (yellowReach f b) := by
  apply monotone_nat_of_le_succ
  intro n a ha
  have hab := yellowReach_bounds hb n ha
  change a ∈ Icc (1 : ℝ) b ∧
    ∃ c ∈ yellowReach f b n, a ≤ c ∧ c ≤ 2 * a ∧ Yellow f a c
  refine ⟨hab, a, ha, le_rfl, by linarith [hab.1], ?_⟩
  intro u hu
  have he : u = a := le_antisymm hu.2 hu.1
  rw [he]

-- Two pieces either merge into one, or advance by more than one
-- unit because the left endpoint is at least one.
private theorem yellowReach_compress {f : ℝ → ℝ} {b : ℝ} (hb : 1 ≤ b)
    (n : ℕ) : ∀ (a : ℝ) (C : ℕ), a ∈ yellowReach f b n →
    b - a ≤ (C : ℝ) → ∃ m ≤ 2 * C, a ∈ yellowReach f b m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a C ha hspan
    have hab := yellowReach_bounds hb n ha
    cases C with
    | zero =>
      have hs : b - a ≤ 0 := by simpa using hspan
      have he : a = b := le_antisymm hab.2 (by linarith only [hs])
      exact ⟨0, by simp, by simp [yellowReach, he]⟩
    | succ C =>
      cases n with
      | zero => exact ⟨0, Nat.zero_le _, ha⟩
      | succ n =>
        cases n with
        | zero => exact ⟨1, by omega, ha⟩
        | succ n =>
          change a ∈ Icc (1 : ℝ) b ∧
            ∃ c ∈ yellowReach f b (n+1),
              a ≤ c ∧ c ≤ 2 * a ∧ Yellow f a c at ha
          obtain ⟨ha', c, hc, hac, hca, hy⟩ := ha
          change c ∈ Icc (1 : ℝ) b ∧
            ∃ d ∈ yellowReach f b n,
              c ≤ d ∧ d ≤ 2 * c ∧ Yellow f c d at hc
          obtain ⟨hc', d, hd, hcd, hdc, hz⟩ := hc
          by_cases hm : d ≤ 2 * a
          · have hmerge : a ∈ yellowReach f b (n+1) :=
              ⟨ha', d, hd, hac.trans hcd, hm, yellow_join hac hy hz⟩
            exact ih (n+1) (by omega) a (C+1) hmerge hspan
          · have htail : b - d ≤ (C : ℝ) := by
              push_cast at hspan
              linarith only [hspan, ha'.1, lt_of_not_ge hm]
            obtain ⟨m, hm', hmd⟩ := ih n (by omega) d C hd htail
            refine ⟨m+2, by omega, ?_⟩
            change a ∈ Icc (1 : ℝ) b ∧
              ∃ c ∈ yellowReach f b (m+1),
                a ≤ c ∧ c ≤ 2 * a ∧ Yellow f a c
            exact ⟨ha', c, ⟨hc', d, hmd, hcd, hdc, hz⟩, hac, hca, hy⟩

-- Clipping an arbitrary real argument to the moving interval
-- expresses yellowness using an intersection of closed inequalities.
private theorem doublingYellow_closed {f : ℝ → ℝ} (hf : Continuous f) :
    IsClosed {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ 2 * p.1 ∧ Yellow f p.1 p.2} := by
  let g (u : ℝ) := f u - u
  have hg : Continuous g := hf.sub continuous_id
  let V (x : ℝ) : Set (ℝ × ℝ) :=
    {p | g p.1 ≤ g (max p.1 (min p.2 x))}
  have hV (x : ℝ) : IsClosed (V x) := by
    have hclip : Continuous (fun p : ℝ × ℝ => max p.1 (min p.2 x)) :=
      continuous_fst.max (continuous_snd.min continuous_const)
    exact isClosed_le (hg.comp continuous_fst) (hg.comp hclip)
  have hset : {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ 2 * p.1 ∧ Yellow f p.1 p.2} =
      ({p : ℝ × ℝ | p.1 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ 2 * p.1}) ∩
        ⋂ x : ℝ, V x := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨ho, hd, hy⟩
      refine ⟨⟨ho, hd⟩, fun x => ?_⟩
      exact hy ⟨le_max_left _ _, max_le ho (min_le_left _ _)⟩
    · rintro ⟨⟨ho, hd⟩, hV'⟩
      refine ⟨ho, hd, ?_⟩
      intro x hx
      have hh := hV' x
      change g p.1 ≤ g (max p.1 (min p.2 x)) at hh
      rw [min_eq_right hx.2, max_eq_right hx.1] at hh
      exact hh
  rw [hset]
  have ho : IsClosed {p : ℝ × ℝ | p.1 ≤ p.2} :=
    isClosed_le continuous_fst continuous_snd
  have hd : IsClosed {p : ℝ × ℝ | p.2 ≤ 2 * p.1} :=
    isClosed_le continuous_snd (continuous_const.mul continuous_fst)
  exact (ho.inter hd).inter (isClosed_iInter hV)

private theorem yellowReach_compact {f : ℝ → ℝ} (hf : Continuous f)
    (b : ℝ) (n : ℕ) : IsCompact (yellowReach f b n) := by
  induction n with
  | zero => exact isCompact_singleton
  | succ n ih =>
    let P : Set (ℝ × ℝ) := (Icc (1 : ℝ) b ×ˢ yellowReach f b n) ∩
      {p | p.1 ≤ p.2 ∧ p.2 ≤ 2 * p.1 ∧ Yellow f p.1 p.2}
    have hc : IsCompact P := by
      apply (isCompact_Icc.prod ih).of_isClosed_subset
        ((isClosed_Icc.prod ih.isClosed).inter (doublingYellow_closed hf))
      exact inter_subset_left
    have heq : yellowReach f b (n+1) = Prod.fst '' P := by
      ext a
      change (a ∈ Icc (1 : ℝ) b ∧ ∃ c ∈ yellowReach f b n,
        a ≤ c ∧ c ≤ 2 * a ∧ Yellow f a c) ↔ a ∈ Prod.fst '' P
      constructor
      · rintro ⟨ha, c, hc', hstep⟩
        exact ⟨(a,c), ⟨⟨ha,hc'⟩,hstep⟩, rfl⟩
      · rintro ⟨⟨u,c⟩, ⟨⟨hu,hc'⟩,hstep⟩, rfl⟩
        exact ⟨hu,c,hc',hstep⟩
    rw [heq]
    exact hc.image continuous_fst

private theorem yellowSuffix_least {f : ℝ → ℝ} (hf : Continuous f)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ a : ℝ, IsLeast {u : ℝ | FS2309YellowSuffix f u r} a := by
  have hb : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have heq : {u : ℝ | FS2309YellowSuffix f u r} =
      yellowReach f (r : ℝ) (2*r) := by
    ext a
    change FS2309YellowSuffix f a r ↔ a ∈ yellowReach f (r : ℝ) (2*r)
    constructor
    · rintro ⟨ha, hab, m, p, hp0, hpm, hp⟩
      have hmem := (yellowReach_chain hb m a).mpr ⟨ha,hab,p,hp0,hpm,hp⟩
      obtain ⟨k,hk,hk'⟩ := yellowReach_compress hb m a r hmem (by linarith)
      exact (yellowReach_mono hb hk) hk'
    · intro ha
      obtain ⟨ha',hab,p,hp0,hpm,hp⟩ := (yellowReach_chain hb (2*r) a).mp ha
      exact ⟨ha',hab,2*r,p,hp0,hpm,hp⟩
  have hc : IsCompact {u : ℝ | FS2309YellowSuffix f u r} := by
    rw [heq]
    exact yellowReach_compact hf r (2*r)
  have hn : ({u : ℝ | FS2309YellowSuffix f u r} : Set ℝ).Nonempty := by
    rw [heq]
    refine ⟨(r : ℝ), (yellowReach_mono hb (Nat.zero_le (2*r))) ?_⟩
    simp [yellowReach]
  obtain ⟨a, ha, hm⟩ := hc.exists_isMinOn hn
    (continuous_id.continuousOn : ContinuousOn (fun u : ℝ => u)
      {u : ℝ | FS2309YellowSuffix f u r})
  exact ⟨a, ha, fun u hu => hm hu⟩

private theorem profile_near_le (A : Set ℕ) (x y : PlanePoint) (n : ℕ)
    (h : dist x y < dyadicRadius (n+1)) :
    pinnedDistancePrecisionProfile A x n ≤ pinnedDistancePrecisionProfile A y (n+1) := by
  obtain ⟨i, hi, hcost⟩ := staticPointDimensions_attained
    (euclideanPresentation 2) A y (dyadicRadius (n+1)) (dyadicRadius_pos _)
  have hrad : dyadicRadius n = 2 * dyadicRadius (n+1) := by
    unfold dyadicRadius
    rw [pow_succ]
    ring
  have hnear : dist ((euclideanPresentation 2).ι i) x < dyadicRadius n := by
    have ht := dist_triangle ((euclideanPresentation 2).ι i) y x
    rw [dist_comm y x] at ht
    linarith only [ht, hi, h, hrad]
  have hle : precisionComplexity (euclideanPresentation 2) A x (dyadicRadius n) ≤
      (oracleNatComplexity A i : ENat) := by
    unfold precisionComplexity
    exact iInf_le_of_le i (iInf_le_of_le hnear le_rfl)
  have hn : precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius n) ≤
      oracleNatComplexity A i := by
    simpa only [precisionComplexityNat, ENat.toNat_natCast] using
      ENat.toNat_le_toNat hle (ENat.natCast_ne_top _)
  have he : precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius (n+1)) =
      oracleNatComplexity A i := by
    simp [precisionComplexityNat, hcost]
  change (precisionComplexityNat (euclideanPresentation 2) A x (dyadicRadius n) : ℝ) ≤
    (precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius (n+1)) : ℝ)
  rw [he]
  exact_mod_cast hn

private theorem small_scalar_conditional_bound (J : Set ℕ) :
    ∃ k : ℕ, ∀ (d : ℝ) (r s : ℕ), |d| < dyadicRadius r →
      conditionalPrecisionComplexityNat 1 1 (by decide) (by decide) J
        (euclideanOne d) (euclideanOne d) r s ≤ k := by
  let i := decodeBits (rationalEuclideanVectorCode 1 (0 : Fin 1 → ℚ))
  have hcenter : (euclideanPresentation 1).ι i = euclideanOne 0 := by
    change (euclideanPresentation 1).ι
      (decodeBits (rationalEuclideanVectorCode 1 (0 : Fin 1 → ℚ))) = _
    rw [euclideanPresentation_rationalVectorCode_center]
    apply PiLp.ext
    intro j
    simp [rationalEuclideanPoint_apply, euclideanOne]
  obtain ⟨c,hc⟩ := oracle_condition_map_le J
    (fun _ : BitString => ([] : BitString)) (Computable.const [])
  refine ⟨oracleNatComplexity J (euclideanCanonicalIndex 1 i) + c,
    fun d r s hd => ?_⟩
  apply conditionalPrecisionComplexityNat_le_of_approximants 1 1
    (by decide) (by decide) J (euclideanOne d) (euclideanOne d) r s
  intro j _
  refine ⟨i, ?_, ?_⟩
  · rw [hcenter, euclideanOne_dist, Real.dist_eq, zero_sub, abs_neg]
    exact hd
  · simpa only [oracleConditionalIndexComplexity, oracleNatComplexity, oracleComplexity] using
      hc (natBits (euclideanCanonicalIndex 1 i)) (natBits (euclideanCanonicalIndex 1 j))

/-- Fiedler–Stull (arXiv:2309.11701v1), Lemma 27, is false
without an eventual scale threshold: actual full-dimensional pairs
with the radial and retention conditions can have bounded conditional
distance information on the least-starting doubling yellow suffix,
violating the asserted gain with tolerance one eighth. The pair may
depend on the resolution; this does not refute the eventual version
for a fixed pair. -/
theorem fs2309_lemma27_counterexample :
    ∃ (A : Set ℕ) (x y : PlanePoint) (r : ℕ) (a : ℝ),
      FS2309FullPair A x y ∧ 2 ≤ r ∧ a < (r : ℝ) ∧
      IsLeast {u : ℝ | FS2309YellowSuffix
        (rinterpolate (pinnedDistancePrecisionProfile A y)) u r} a ∧
      (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
        (oracleJoin A (pointOracle x)) (euclideanOne (dist x y))
        (euclideanOne (dist x y)) r ⌈a⌉₊ : ℝ) <
        (r : ℝ) - a - (1/8 : ℝ)*r := by
  obtain ⟨A,x,hball⟩ := fs2309_fullPair_every_ball
  obtain ⟨y₀, _, hp₀⟩ := hball x 1 zero_lt_one
  have hxfull : staticPointDimensions (euclideanPresentation 2) A x = (2,2) := hp₀.2.1
  obtain ⟨c,hc,hstrip⟩ := fiedlerStull_profile_strips A x
    (d := 2) (D := 2) (γ := 1/8) (by norm_num) (by norm_num) le_rfl
    (by rw [hxfull]; norm_num) (by rw [hxfull]; norm_num)
  obtain ⟨k,hk⟩ := small_scalar_conditional_bound (oracleJoin A (pointOracle x))
  obtain ⟨N,hN⟩ := exists_nat_gt (8 * (c + (k : ℝ) + 10))
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by linarith only [hN,hc,hk0]
  have hNpos : 1 ≤ N := by exact_mod_cast hNreal
  let r : ℕ := 4*N
  have hr : (r : ℝ) = 4 * (N : ℝ) := by simp [r]
  have hr2 : 2 ≤ r := by dsimp [r]; omega
  obtain ⟨y,hy,hpair⟩ := hball x (dyadicRadius r) (dyadicRadius_pos r)
  have hyx : dist y x < dyadicRadius r := Metric.mem_ball.mp hy
  have hxy : dist x y < dyadicRadius r := by rwa [dist_comm]
  let f := rinterpolate (pinnedDistancePrecisionProfile A y)
  have hf : Continuous f := continuous_rinterpolate _
  have hupper := profile_near_le A y x (2*N)
    (hyx.trans_le (dyadicRadius_antitone (show 2*N+1 ≤ r by dsimp [r]; omega)))
  have hleft :
      f (2*(N : ℝ)) - 2*(N : ℝ) ≤ (9/4 : ℝ)*(N : ℝ) + 17/8 + c := by
    have he : f (2*(N : ℝ)) = pinnedDistancePrecisionProfile A y (2*N) := by
      simpa only [f, Nat.cast_mul, Nat.cast_ofNat] using
        rinterpolate_natCast (pinnedDistancePrecisionProfile A y) (2*N)
    have hs := (hstrip (2*N+1)).2
    push_cast at hs
    linarith only [he,hupper,hs]
  have hright (u : ℝ) (hu : u ∈ Icc (3*(N : ℝ)) (r : ℝ)) :
      (9/4 : ℝ)*(N : ℝ) + 17/8 + c < f u - u := by
    let n := ⌊u⌋₊
    have hu0 : 0 ≤ u := by linarith only [hu.1,hNreal]
    have hnlo : 3*N ≤ n := Nat.le_floor (by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hu.1)
    have hn1 : 1 ≤ n := by omega
    have hnreal : (n : ℝ) ≤ u := Nat.floor_le hu0
    have hnr : n ≤ r := by exact_mod_cast hnreal.trans hu.2
    have hfloor : u - 1 ≤ (n : ℝ) := by
      have hh := Nat.lt_floor_add_one u
      change u < (n : ℝ) + 1 at hh
      linarith only [hh]
    have hnear : dist x y < dyadicRadius ((n-1)+1) := by
      rw [Nat.sub_add_cancel hn1]
      exact hxy.trans_le (dyadicRadius_antitone hnr)
    have hlow := profile_near_le A x y (n-1) hnear
    rw [Nat.sub_add_cancel hn1] at hlow
    have hs := (hstrip (n-1)).1
    rw [Nat.cast_sub hn1, Nat.cast_one] at hs
    have hfi : pinnedDistancePrecisionProfile A y n ≤ f u :=
      floor_le_rinterpolate (pinnedDistancePrecisionProfile_monotone A y) hu0
    linarith only [hlow, hs, hfi, hfloor, hu.1, hN, hc, hk0]
  have hmid : (2 : ℝ)*(N : ℝ) ≤ (r : ℝ) := by linarith only [hr,hNreal]
  obtain ⟨m,hm,hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨2*(N : ℝ),le_rfl,hmid⟩ (hf.sub continuous_id).continuousOn
  have hmleft : f m - m ≤ f (2*(N : ℝ)) - 2*(N : ℝ) :=
    hmin ⟨le_rfl,hmid⟩
  have hm3 : m < 3*(N : ℝ) := by
    by_contra! hh
    have hright' := hright m ⟨hh,hm.2⟩
    linarith only [hright',hmleft,hleft]
  have hmY : Yellow f m (r : ℝ) := fun _ hu =>
    hmin ⟨hm.1.trans hu.1,hu.2⟩
  have hmr : (r : ℝ) ≤ 2*m := by linarith only [hr,hm.1]
  have hm1 : 1 ≤ m := by linarith only [hm.1,hNreal]
  have hmSuffix : FS2309YellowSuffix f m r := by
    let p (i : ℕ) := if i = 0 then m else (r : ℝ)
    refine ⟨hm1,hm.2,1,p,by simp [p],by simp [p],?_⟩
    intro i hi
    have he : i = 0 := by omega
    subst i
    change m ≤ p 0 ∧ p 0 ≤ p 1 ∧ p 1 ≤ (r : ℝ) ∧
      p 1 ≤ 2 * p 0 ∧ Yellow f (p 0) (p 1)
    simpa only [p, ite_eq_left rfl, Nat.one_ne_zero, ite_false] using
      (show m ≤ m ∧ m ≤ (r : ℝ) ∧ (r : ℝ) ≤ r ∧
        (r : ℝ) ≤ 2*m ∧ Yellow f m r from ⟨le_rfl,hm.2,le_rfl,hmr,hmY⟩)
  obtain ⟨a,ha⟩ := yellowSuffix_least hf r (by omega)
  have ham : a ≤ m := ha.2 hmSuffix
  have ha3 : a < 3*(N : ℝ) := ham.trans_lt hm3
  have har : a < (r : ℝ) := by linarith only [ha3,hr,hNreal]
  have hsmall : |dist x y| < dyadicRadius r := by
    rw [abs_of_nonneg dist_nonneg]
    exact hxy
  have hcost := hk (dist x y) r ⌈a⌉₊ hsmall
  have hcostR : (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide)
      (oracleJoin A (pointOracle x)) (euclideanOne (dist x y))
      (euclideanOne (dist x y)) r ⌈a⌉₊ : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast hcost
  exact ⟨A,x,y,r,a,hpair,hr2,har,ha,
    by linarith only [hcostR,ha3,hr,hN,hc,hk0]⟩

end

end Kolmogorov.PointToSet
