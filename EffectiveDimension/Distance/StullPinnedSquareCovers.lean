/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.StullPinnedSquareFibres
import EffectiveDimension.Distance.StullPinnedSquareWords
import EffectiveDimension.SelfSimilar.ComputableFiniteApproximation
import KolmogorovMathlib.AlgorithmicRandomness.LSCCharacterizations.DyadicEnumeration
import KolmogorovMathlib.MonotoneComplexity.ComputableListTools
import KolmogorovMathlib.MonotoneComplexity.GacsDayGraftComputable

/-!
# Finite rational covers of square-digit fibres

Stull, arXiv:2207.12501v2, Lemma 30 and the effective compactness
definition before Proposition 7. A decreasing computable rational
cutoff suffices for enumerating the positive finite open-cover predicate.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Filter Set Metric
open scoped Topology Computability BigOperators

noncomputable section

private abbrev SquareWords := BitString × BitString × BitString

private def squareSampleVector (r : ℕ) (z : SquareWords) : Fin 2 → ℚ :=
  fun i => if i = 0 then dyLeft z.2.1 else dyLeft (squareOutputWord z.1 z.2.2 r)

private def squareSampleIndex (r : ℕ) (z : SquareWords) : ℕ :=
  @Encodable.encode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _) (squareSampleVector r z)

private theorem squareSampleIndex_computable :
    Computable₂ squareSampleIndex := by
  change Computable (fun z : ℕ × SquareWords => squareSampleIndex z.1 z.2)
  apply (@Computable.encode (Fin 2 → ℚ) _).comp
  apply computable_rational_coordinates
  intro i
  by_cases hi : i = 0
  · simpa only [squareSampleVector, ite_eq_left hi] using
      (computable_dyLeft.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)) :
        Computable (fun z : ℕ × SquareWords => dyLeft z.2.2.1))
  · have hz : Computable (fun z : ℕ × SquareWords => z.2.1) :=
      Computable.fst.comp Computable.snd
    have hy : Computable (fun z : ℕ × SquareWords => z.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    simpa only [squareSampleVector, ite_eq_right hi] using
      computable_dyLeft.comp (squareOutputWord_computable.comp ((hz.pair hy).pair Computable.fst))

private def squareSamples (q : ℕ → ℚ) (r : ℕ) : List ℕ :=
  let words := bitStringsOfLength (r + 2)
  (words.filter fun p => decide (dyLeft p ≤ q r)).flatMap fun p =>
    words.flatMap fun x => words.map fun y => squareSampleIndex (r + 2) (p,x,y)

private theorem squareSamples_computable (q : ℕ → ℚ) (hq : Computable q) :
    Computable (squareSamples q) := by
  have hwords : Computable (fun r : ℕ => bitStringsOfLength (r + 2)) :=
    computable_bitStringsOfLength.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
  have hp := ComputableReals.primrec_ratLe.decide.to_comp.comp
    (computable_dyLeft.comp (Computable.snd : Computable (fun z : ℕ × BitString => z.2)))
    (hq.comp Computable.fst)
  have hf := computable_list_filter hwords hp.to₂
  have h₁ : Computable (fun z : ((ℕ × BitString) × BitString) × BitString => z.1.1.1 + 2) :=
    Primrec.nat_add.to_comp.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
      (Computable.const 2)
  have h₂ : Computable (fun z : ((ℕ × BitString) × BitString) × BitString => z.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have h₃ : Computable (fun z : ((ℕ × BitString) × BitString) × BitString => z.1.2) :=
    Computable.snd.comp Computable.fst
  have h₄ : Computable (fun z : ((ℕ × BitString) × BitString) × BitString => z.2) :=
    Computable.snd
  have hIndex := squareSampleIndex_computable.comp h₁ (h₂.pair (h₃.pair h₄))
  have hinner := Computable.list_map
    (hwords.comp (Computable.fst.comp (Computable.fst :
      Computable (fun z : (ℕ × BitString) × BitString => z.1)))) hIndex.to₂
  have houter := computable_list_flatMap
    (hwords.comp (Computable.fst : Computable (fun z : ℕ × BitString => z.1))) hinner.to₂
  exact computable_list_flatMap hf houter.to₂

private theorem squareSamples_mem (q : ℕ → ℚ) (r j : ℕ) :
    j ∈ squareSamples q r ↔ ∃ p x y : BitString,
      p.length = r + 2 ∧ x.length = r + 2 ∧ y.length = r + 2 ∧
      dyLeft p ≤ q r ∧ j = squareSampleIndex (r + 2) (p,x,y) := by
  simp only [squareSamples, List.mem_flatMap, List.mem_map, List.mem_filter,
    mem_bitStringsOfLength_iff, decide_eq_true_eq]
  aesop

private theorem squareSample_dist (r : ℕ) (p x y : BitString) :
    dist ((euclideanPresentation 2).ι (squareSampleIndex r (p,x,y)))
      (pinnedSquareFibrePoint (squarePad p) (squarePad x) (squarePad y)) ≤ 2 * dyadicRadius r := by
  let a := (euclideanPresentation 2).ι (squareSampleIndex r (p,x,y))
  let b := pinnedSquareFibrePoint (squarePad p) (squarePad x) (squarePad y)
  have hae : a = rationalEuclideanPoint (squareSampleVector r (p,x,y)) := by
    simp [a, squareSampleIndex, euclideanPresentation, rationalEuclideanPoint]
  have h₀ : dist (a 0) (b 0) ≤ dyadicRadius r := by
    rw [hae, rationalEuclideanPoint_apply]
    simpa [squareSampleVector, b, pinnedSquareFibrePoint, squarePad_real] using (dyadicRadius_pos r).le
  have h₁ : dist (a 1) (b 1) ≤ dyadicRadius r := by
    rw [hae, rationalEuclideanPoint_apply]
    let w := pinnedSquareFibreDigits (squarePad p) (squarePad y)
    have h := squarePrefix_bounds w r
    change dist ((squareSampleVector r (p,x,y) 1 : ℚ) : ℝ) (cantorReal w) ≤ _
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [squareSampleVector, ite_eq_right hne, squareOutputWord_eq]
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h.1)]
    linarith [h.2]
  have h₀' := pow_le_pow_left₀ dist_nonneg h₀ 2
  have h₁' := pow_le_pow_left₀ dist_nonneg h₁ 2
  have h := PiLp.dist_sq_eq_of_L2 a b
  rw [Fin.sum_univ_two] at h
  change dist a b ≤ _
  nlinarith [dyadicRadius_pos r, dist_nonneg (x := a) (y := b)]

private theorem squareRadius_add_two (r : ℕ) :
    4 * dyadicRadius (r + 2) = dyadicRadius r := by
  unfold dyadicRadius
  rw [pow_add]
  norm_num
  ring

private theorem squareSamples_near (q : ℕ → ℚ) (r j : ℕ) (hj : j ∈ squareSamples q r) :
    ∃ z ∈ pinnedSquareFibreSet (q r : ℝ),
      dist ((euclideanPresentation 2).ι j) z ≤ dyadicRadius r := by
  obtain ⟨p, x, y, -, -, -, hp, rfl⟩ := (squareSamples_mem q r j).mp hj
  refine ⟨pinnedSquareFibrePoint (squarePad p) (squarePad x) (squarePad y),
    ⟨(squarePad p, squarePad x, squarePad y), ?_, rfl⟩, ?_⟩
  · change cantorReal (squarePad p) ≤ _
    rw [squarePad_real]
    exact_mod_cast hp
  · have he := squareSample_dist (r + 2) p x y
    linarith [squareRadius_add_two r, dyadicRadius_pos (r + 2)]

private theorem squareSamples_dense {cutoff : ℝ} (q : ℕ → ℚ) (hcut : ∀ r, cutoff ≤ q r)
    (r : ℕ) (z : PlanePoint) (hz : z ∈ pinnedSquareFibreSet cutoff) :
    ∃ j ∈ squareSamples q r, dist ((euclideanPresentation 2).ι j) z ≤ dyadicRadius r := by
  obtain ⟨⟨p,x,y⟩, hp, rfl⟩ := hz
  let depth := r + 2
  let P := cantorPrefix p depth
  let X := cantorPrefix x depth
  let Y := cantorPrefix y depth
  have hp₀ : cantorReal p ≤ cutoff := hp
  have hp' : dyLeft P ≤ q r := by
    have he := (squarePrefix_bounds p depth).1.trans (hp₀.trans (hcut r))
    exact_mod_cast he
  refine ⟨squareSampleIndex depth (P,X,Y),
    (squareSamples_mem q r _).mpr ⟨P,X,Y, by simp [P, depth], by simp [X, depth],
      by simp [Y, depth], hp', rfl⟩, ?_⟩
  have h₁ := squareSample_dist depth P X Y
  have h₂ := pinnedSquareFibrePoint_dist_le_of_prefix depth
    (fun i hi => squarePad_prefix p depth i (hi.trans_le (Nat.sqrt_le_self depth)))
    (squarePad_prefix x depth) (squarePad_prefix y depth)
  have htri := dist_triangle ((euclideanPresentation 2).ι (squareSampleIndex depth (P,X,Y)))
    (pinnedSquareFibrePoint (squarePad P) (squarePad X) (squarePad Y)) (pinnedSquareFibrePoint p x y)
  exact htri.trans (by dsimp [depth] at h₁ h₂ ⊢; linarith [squareRadius_add_two r])

private theorem squareCutoff_le (cutoff : ℝ) (q : ℕ → ℚ) (hq : Antitone q)
    (hlim : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 cutoff)) (r : ℕ) :
    cutoff ≤ q r := by
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop r] with n hn
  exact_mod_cast hq hn

private theorem compact_sublevel_eventually_inside {X Z : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Z]
    {enc : X → Z} (he : Continuous enc) {g : X → ℝ} (hg : Continuous g)
    {c : ℝ} {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 c))
    {O : Set Z} (hO : IsOpen O) (hc : enc '' {p | g p ≤ c} ⊆ O) :
    ∀ᶠ r in atTop, enc '' {p | g p ≤ q r} ⊆ O := by
  let D := enc ⁻¹' Oᶜ
  have hD : IsCompact D := (hO.isClosed_compl.preimage he).isCompact
  by_cases hn : D.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hD.exists_isMinOn hn hg.continuousOn
    have hcg : c < g p := lt_of_not_ge (fun h => hp (hc ⟨p, h, rfl⟩))
    filter_upwards [hq.eventually (Iio_mem_nhds hcg)] with r hr
    rintro _ ⟨x, hx, rfl⟩
    by_contra hbad
    exact (not_lt_of_ge (isMinOn_iff.mp hmin x (show x ∈ D from hbad))) (hx.trans_lt hr)
  · apply Filter.Eventually.of_forall
    intro r y hy
    obtain ⟨x, _, rfl⟩ := hy
    by_contra hbad
    exact hn ⟨x, hbad⟩

private theorem squareFibre_eventually_inside (cutoff : ℝ) (q : ℕ → ℚ)
    (hlim : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 cutoff))
    (O : Set PlanePoint) (hO : IsOpen O) (hcover : pinnedSquareFibreSet cutoff ⊆ O) :
    ∃ N : ℕ, ∀ r ≥ N, pinnedSquareFibreSet (q r : ℝ) ⊆ O := by
  have hc : Continuous cantorReal := by
    simpa only [Set.mem_univ, ite_true, binaryReal_eq_cantorReal] using
      continuous_binaryReal_suppressed (Set.univ : Set ℕ)
  have hp : Continuous (fun p : CantorSeq × CantorSeq × CantorSeq => cantorReal p.1) :=
    hc.comp continuous_fst
  exact eventually_atTop.mp (compact_sublevel_eventually_inside
    continuous_pinnedSquareFibrePoint hp hlim hO hcover)

private theorem squareCoverTest_complete (cutoff : ℝ) (q : ℕ → ℚ)
    (hlim : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 cutoff))
    (bs : List (CompactRationalBall 2))
    (hcover : pinnedSquareFibreSet cutoff ⊆ compactRationalBallUnion 2 bs) :
    ∃ r, finiteNetCoverTest (euclideanMetricName 2) (squareSamples q) (bs,r) = true := by
  obtain ⟨m, hm⟩ := finiteNet_cover_margin (isCompact_pinnedSquareFibreSet cutoff) bs hcover
  have hopen : IsOpen (finiteNetShrunkUnion 2 bs m) :=
    isOpen_iUnion fun b => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hsub : pinnedSquareFibreSet cutoff ⊆ finiteNetShrunkUnion 2 bs m := by
    intro z hz
    obtain ⟨b,hb,hbz⟩ := hm z hz
    exact Set.mem_iUnion₂.mpr ⟨b,hb,Metric.mem_ball.mpr (by linarith)⟩
  obtain ⟨N, hN⟩ := squareFibre_eventually_inside cutoff q hlim _ hopen hsub
  let r := max N m
  refine ⟨r, ?_⟩
  simp only [finiteNetCoverTest, decide_eq_true_eq]
  intro j hj
  obtain ⟨z, hz, hnear⟩ := squareSamples_near q r j hj
  obtain ⟨b,hb,hbz⟩ := Set.mem_iUnion₂.mp
    (hN r (le_max_left _ _) hz : z ∈ finiteNetShrunkUnion 2 bs m)
  refine ⟨b,hb,?_⟩
  simp only [finiteNetBallTest, decide_eq_true_eq]
  let M := euclideanMetricName 2
  let i := @Encodable.encode (Fin 2 → ℚ) (@Primcodable.toEncodable _ _) b.1
  have hd := M.approx_spec (j,i) r
  have hi : (euclideanPresentation 2).ι i = euclideanRationalPoint 2 b.1 := by
    simp [i, euclideanPresentation, euclideanRationalPoint]
  rw [hi] at hd
  have htri := dist_triangle ((euclideanPresentation 2).ι j) z (euclideanRationalPoint 2 b.1)
  have hbz' : dist z (euclideanRationalPoint 2 b.1) < (b.2 : ℝ) - 5 * dyadicRadius m :=
    Metric.mem_ball.mp hbz
  have hρ : dyadicRadius r ≤ dyadicRadius m := dyadicRadius_antitone (le_max_right _ _)
  have hreal : (M.approx ((j,i),r) : ℝ) + (dyadicRadius r + dyadicRadius r) < b.2 := by
    linarith [(abs_lt.mp hd).2, dyadicRadius_pos r]
  have hq' : ((M.approx ((j,i),r) + (halfPowQ r + halfPowQ r) : ℚ) : ℝ) < (b.2 : ℝ) := by
    simpa only [Rat.cast_add, halfPowQ_cast] using hreal
  exact_mod_cast hq'

private def squareCoverStage (q : ℕ → ℚ) (cr : ℕ × ℕ) : Prop :=
  ∃ bs : List (CompactRationalBall 2),
    Encodable.encode bs = cr.1 ∧ (∀ b ∈ bs, 0 < b.2) ∧
      finiteNetCoverTest (euclideanMetricName 2) (squareSamples q) (bs,cr.2) = true

private theorem squareCoverStage_re (q : ℕ → ℚ) (hq : Computable q) :
    IsREIn (∅ : Set ℕ) (squareCoverStage q) := by
  let τ := (ℕ × ℕ) × List (CompactRationalBall 2)
  have hbs : Computable (fun z : τ => z.2) := Computable.snd
  have hc : Computable (fun z : τ => z.1.1) := Computable.fst.comp Computable.fst
  have hr : Computable (fun z : τ => z.1.2) := Computable.snd.comp Computable.fst
  have henc := (finiteNet_balls_encode_computable 2).comp hbs
  have heq := Primrec.eq.decide.to_comp.comp henc hc
  have hvalid : PrimrecPred (fun b : CompactRationalBall 2 => (0 : ℚ) < b.2) :=
    ComputableReals.primrec_ratLt.comp (Primrec.const 0) Primrec.snd
  have hv := hvalid.forall_mem_list.decide.to_comp.comp hbs
  have ht := (finiteNetCoverTest_computable (euclideanMetricName 2)
    (squareSamples q) (squareSamples_computable q hq)).comp (hbs.pair hr)
  have hteq := Primrec.eq.decide.to_comp.comp ht (Computable.const true)
  have heqRE : IsREIn (∅ : Set ℕ) (fun z : τ => Encodable.encode z.2 = z.1.1) :=
    isREIn_of_computable_decide heq
  have hvRE : IsREIn (∅ : Set ℕ) (fun z : τ => ∀ b ∈ z.2, 0 < b.2) :=
    isREIn_of_computable_decide hv
  have htRE : IsREIn (∅ : Set ℕ) (fun z : τ =>
      finiteNetCoverTest (euclideanMetricName 2) (squareSamples q) (z.2,z.1.2) = true) :=
    isREIn_of_computable_decide hteq
  exact (heqRE.and (hvRE.and htRE)).exists

/-- The fibre set for a right-c.e. cutoff has an unrelativized
enumeration of all its finite rational open covers. -/
theorem effectivelyCompactIn_pinnedSquareFibreSet (cutoff : ℝ) (q : ℕ → ℚ)
    (hq : Computable q) (hanti : Antitone q)
    (hlim : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 cutoff)) :
    EffectivelyCompactIn 2 (∅ : Set ℕ) (pinnedSquareFibreSet cutoff) := by
  apply effectivelyCompactIn_of_coverData (isCompact_pinnedSquareFibreSet cutoff)
  refine ⟨squareCoverStage q, squareCoverStage_re q hq, ?_⟩
  intro code
  constructor
  · rintro ⟨bs,hcode,hpos,hcover⟩
    obtain ⟨r,hr⟩ := squareCoverTest_complete cutoff q hlim bs hcover
    exact ⟨r,bs,hcode,hpos,hr⟩
  · rintro ⟨r,bs,hcode,hpos,hr⟩
    exact ⟨bs,hcode,hpos,finiteNetCoverTest_sound (euclideanMetricName 2) (squareSamples q)
      (squareSamples_dense q (squareCutoff_le cutoff q hanti hlim)) bs r hr⟩

end

end Kolmogorov.PointToSet
