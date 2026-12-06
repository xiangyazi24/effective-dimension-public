/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.SelfSimilar.ComputableSearch
import EffectiveDimension.SelfSimilar.ClosedDomainComputable
import EffectiveDimension.Distance.CompactCoverRequests
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.GetD
import Mathlib.Topology.Compactness.Compact

/-!
# Computable finite approximations and compact covers

Two-sided rational finite approximations give a computable distance function
and a semidecision of finite rational open-ball covers. Compactness supplies
a uniform positive margin for every genuine cover.

J. H. Lutz and E. Mayordomo, Dimensions of Points in Self-Similar Fractals,
Theorem 6.1 and Corollary 6.2.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov Metric Set
open scoped Computability Topology BigOperators

noncomputable section

/-- A computable function can be mapped over a computable finite list,
uniformly in an external parameter. Lutz--Mayordomo, Theorem 6.1. -/
theorem computable_finiteList_map
    {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    [Inhabited β]
    (l : α → List β) (hl : Computable l)
    (f : α × β → γ) (hf : Computable f) :
    Computable (fun a => (l a).map (fun b => f (a, b))) := by
  have h := Computable.list_map hl hf.to₂
  exact h

private def rationalFiniteMinimum (xs : List ℚ) : ℚ :=
  xs.foldr min (xs.getD 0 0)

private theorem rationalFiniteMinimum_computable :
    Computable rationalFiniteMinimum := by
  have hstart := (Primrec.list_getD (0 : ℚ)).comp
    (Primrec.id (α := List ℚ)) (Primrec.const 0)
  have hfst : Primrec (fun z : List ℚ × (ℚ × ℚ) => z.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hsnd : Primrec (fun z : List ℚ × (ℚ × ℚ) => z.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hstep := ComputableReals.primrec_ratMin.comp hfst hsnd
  have h := Primrec.list_foldr (Primrec.id (α := List ℚ)) hstart hstep.to₂
  exact h.to_comp.of_eq fun _ => rfl

private theorem rationalFoldMinimum_mem (xs : List ℚ) (b : ℚ) :
    xs.foldr min b = b ∨ xs.foldr min b ∈ xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons q xs ih =>
      change min q (xs.foldr min b) = b ∨
        min q (xs.foldr min b) ∈ q :: xs
      by_cases hq : q ≤ xs.foldr min b
      · rw [min_eq_left hq]
        exact Or.inr (List.mem_cons_self)
      · rw [min_eq_right (le_of_not_ge hq)]
        rcases ih with ih | ih
        · exact Or.inl ih
        · exact Or.inr (List.mem_cons_of_mem q ih)

private theorem rationalFiniteMinimum_mem (xs : List ℚ) (hne : xs ≠ []) :
    rationalFiniteMinimum xs ∈ xs := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons q xs =>
      have h := rationalFoldMinimum_mem (q :: xs) q
      change (q :: xs).foldr min q ∈ q :: xs
      rcases h with h | h
      · rw [h]
        exact List.mem_cons_self
      · exact h

private theorem rationalFoldMinimum_le (xs : List ℚ) (b q : ℚ)
    (hq : q ∈ xs) :
    xs.foldr min b ≤ q := by
  induction xs with
  | nil => simp at hq
  | cons a xs ih =>
      change min a (xs.foldr min b) ≤ q
      rcases List.mem_cons.mp hq with h | h
      · subst q
        exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih h)

private theorem rationalFiniteMinimum_le (xs : List ℚ) (q : ℚ)
    (hq : q ∈ xs) :
    rationalFiniteMinimum xs ≤ q :=
  rationalFoldMinimum_le xs (xs.getD 0 0) q hq

private def finiteDistanceSamples {n : ℕ}
    (M : EuclideanMetricName n) (Q : ℕ → List ℕ)
    (z : ℕ × ℕ) : List ℚ :=
  (Q (z.2 + 2)).map (fun j => M.approx ((z.1, j), z.2 + 2))

private def finiteDistanceApproximation {n : ℕ}
    (M : EuclideanMetricName n) (Q : ℕ → List ℕ)
    (z : ℕ × ℕ) : ℚ :=
  rationalFiniteMinimum (finiteDistanceSamples M Q z)

private theorem finiteDistanceApproximation_computable {n : ℕ}
    (M : EuclideanMetricName n) (Q : ℕ → List ℕ)
    (hQ : Computable Q) :
    Computable (finiteDistanceApproximation M Q) := by
  have hprec : Primrec (fun z : ℕ × ℕ => z.2 + 2) :=
    Primrec.nat_add.comp Primrec.snd (Primrec.const 2)
  have hlist := hQ.comp hprec.to_comp
  have hparameter : Computable
      (fun z : (ℕ × ℕ) × ℕ => z.1) :=
    Computable.fst
  have hcenter : Computable
      (fun z : (ℕ × ℕ) × ℕ => z.2) :=
    Computable.snd
  have hquery := Computable.fst.comp hparameter
  have hprecision := hprec.to_comp.comp hparameter
  have hsample := M.approx_computable.comp
    ((hquery.pair hcenter).pair hprecision)
  have hsamples := computable_finiteList_map
    (fun z : ℕ × ℕ => Q (z.2 + 2)) hlist
    (fun z : (ℕ × ℕ) × ℕ => M.approx ((z.1.1, z.2), z.1.2 + 2))
    hsample
  have h := rationalFiniteMinimum_computable.comp hsamples
  exact h.of_eq fun _ => rfl

/-- A nonempty Euclidean set with computable finite ideal-point
approximations in both Hausdorff directions has computable distance.
Lutz--Mayordomo, Theorem 6.1, finite-level distance computation. -/
theorem computableEuclideanFunction_infDist_of_finiteApproximations
    (n : ℕ) (F : Set (EuclideanSpace ℝ (Fin n))) (hne : F.Nonempty)
    (Q : ℕ → List ℕ) (hQ : Computable Q)
    (hnear : ∀ r j, j ∈ Q r → ∃ y ∈ F,
      dist ((euclideanPresentation n).ι j) y ≤ dyadicRadius r)
    (hdense : ∀ r y, y ∈ F → ∃ j ∈ Q r,
      dist ((euclideanPresentation n).ι j) y ≤ dyadicRadius r) :
    ComputableEuclideanFunction n (fun x => Metric.infDist x F) := by
  refine ⟨finiteDistanceApproximation (euclideanMetricName n) Q,
    (finiteDistanceApproximation_computable (euclideanMetricName n) Q hQ).computableIn,
    ?_⟩
  intro i r
  have hlist : finiteDistanceSamples (euclideanMetricName n) Q (i, r) ≠ [] := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨j, hj, _⟩ := hdense (r + 2) y hy
    have hmem :
        (euclideanMetricName n).approx ((i, j), r + 2) ∈
          finiteDistanceSamples (euclideanMetricName n) Q (i, r) :=
      List.mem_map.mpr ⟨j, hj, rfl⟩
    intro heq
    simp [heq] at hmem
  have hself := rationalFiniteMinimum_mem
    (finiteDistanceSamples (euclideanMetricName n) Q (i, r)) hlist
  obtain ⟨j, hj, heq⟩ := List.mem_map.mp hself
  have hmetric := (euclideanMetricName n).approx_spec (i, j) (r + 2)
  have hlow :
      Metric.infDist ((euclideanPresentation n).ι i) F ≤
        (finiteDistanceApproximation (euclideanMetricName n) Q (i, r) : ℝ) +
          2 * dyadicRadius (r + 2) := by
    obtain ⟨y, hy, hjy⟩ := hnear (r + 2) j hj
    have hdist := Metric.infDist_le_dist_of_mem (x :=
      (euclideanPresentation n).ι i) hy
    have htriangle := dist_triangle
      ((euclideanPresentation n).ι i) ((euclideanPresentation n).ι j) y
    have hvalue :
        ((euclideanMetricName n).approx ((i, j), r + 2) : ℝ) =
          (finiteDistanceApproximation (euclideanMetricName n) Q (i, r) : ℝ) :=
      congrArg (fun q : ℚ => (q : ℝ)) heq
    rw [hvalue] at hmetric
    linarith only [hdist, htriangle, hjy, (abs_lt.mp hmetric).1]
  have hupp :
      (finiteDistanceApproximation (euclideanMetricName n) Q (i, r) : ℝ) -
          2 * dyadicRadius (r + 2) ≤
        Metric.infDist ((euclideanPresentation n).ι i) F := by
    apply (Metric.le_infDist hne).mpr
    intro y hy
    obtain ⟨j, hj, hjy⟩ := hdense (r + 2) y hy
    have hsample :
        (euclideanMetricName n).approx ((i, j), r + 2) ∈
          finiteDistanceSamples (euclideanMetricName n) Q (i, r) :=
      List.mem_map.mpr ⟨j, hj, rfl⟩
    have hminQ := rationalFiniteMinimum_le
      (finiteDistanceSamples (euclideanMetricName n) Q (i, r))
      ((euclideanMetricName n).approx ((i, j), r + 2)) hsample
    have hmin :
        (finiteDistanceApproximation (euclideanMetricName n) Q (i, r) : ℝ) ≤
          ((euclideanMetricName n).approx ((i, j), r + 2) : ℝ) := by
      exact_mod_cast hminQ
    have hm := (euclideanMetricName n).approx_spec (i, j) (r + 2)
    have htriangle := dist_triangle
      ((euclideanPresentation n).ι i) y ((euclideanPresentation n).ι j)
    rw [dist_comm y ((euclideanPresentation n).ι j)] at htriangle
    linarith only [hmin, (abs_lt.mp hm).2, htriangle, hjy]
  have hscale : 2 * dyadicRadius (r + 2) < dyadicRadius r := by
    have hshift : dyadicRadius (r + 2) = dyadicRadius r / 4 := by
      simp only [dyadicRadius, pow_add]
      norm_num; ring
    rw [hshift]
    linarith only [dyadicRadius_pos r]
  change |(finiteDistanceApproximation (euclideanMetricName n) Q (i, r) : ℝ) -
    Metric.infDist ((euclideanPresentation n).ι i) F| < dyadicRadius r
  apply abs_lt.mpr
  constructor <;> linarith only [hlow, hupp, hscale]

theorem finiteNet_list_all_computable
    {α β : Type*} [Primcodable α] [Primcodable β]
    (L : α → List β) (p : α → β → Bool)
    (hL : Computable L) (hp : Computable₂ p) :
    Computable (fun a => decide (∀ b ∈ L a, p a b = true)) := by
  have hmap := Computable.list_map hL hp
  have hid : Primrec (fun b : Bool => b) := Primrec.id
  have hall := (Primrec.eq.comp hid
    (Primrec.const true)).forall_mem_list.decide.to_comp
  have h := hall.comp hmap
  exact h.of_eq fun a => by simp

theorem finiteNet_list_any_computable
    {α β : Type*} [Primcodable α] [Primcodable β]
    (L : α → List β) (p : α → β → Bool)
    (hL : Computable L) (hp : Computable₂ p) :
    Computable (fun a => decide (∃ b ∈ L a, p a b = true)) := by
  have hmap := Computable.list_map hL hp
  have hid : Primrec (fun b : Bool => b) := Primrec.id
  have hany := (Primrec.eq.comp hid
    (Primrec.const true)).exists_mem_list.decide.to_comp
  have h := hany.comp hmap
  exact h.of_eq fun a => by simp

theorem finiteNet_encode_list_map
    {α : Type*} [Encodable α] (L : List α) :
    Encodable.encode L =
      Encodable.encode (L.map Encodable.encode) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      change _ = Nat.succ
        (Nat.pair (Encodable.encode a)
          (Encodable.encode (L.map Encodable.encode)))
      rw [← ih]
      rfl

theorem finiteNet_finArrow_encode
    {β : Type*} [Encodable β] (n : ℕ) (f : Fin n → β) :
    @Encodable.encode (Fin n → β) Encodable.finArrow f =
      Encodable.encode (List.ofFn f) := by
  have h := @Encodable.encode_ofEquiv _ _ _
    (Equiv.vectorEquivFin β n).symm f
  refine h.trans ?_
  change Encodable.encode
    ((Equiv.vectorEquivFin β n).symm f).val = _
  exact congrArg _ (List.Vector.toList_ofFn f)

theorem finiteNet_finPi_encode
    {β : Type*} [Encodable β] (n : ℕ) (f : Fin n → β) :
    @Encodable.encode (Fin n → β)
        (Encodable.finPi n (fun _ => β)) f =
      Encodable.encode
        (List.ofFn fun i => (⟨i, f i⟩ : Σ _ : Fin n, β)) := by
  have h := @Encodable.encode_ofEquiv _ _
    (@Subtype.encodable _ _ Encodable.finArrow _)
    (Equiv.piEquivSubtypeSigma (Fin n) (fun _ => β)) f
  refine h.trans ?_
  refine (@Encodable.Subtype.encode_eq _ _
    Encodable.finArrow _ _).trans ?_
  exact finiteNet_finArrow_encode _ _

theorem finiteNet_vector_encode (n : ℕ) (v : Fin n → ℚ) :
    Encodable.encode v =
      Encodable.encode
        (List.ofFn fun i : Fin n =>
          Nat.pair (i : ℕ) (Encodable.encode (v i))) := by
  rw [finiteNet_finPi_encode n v,
    finiteNet_encode_list_map, List.map_ofFn]
  rfl

theorem finiteNet_vector_encode_computable (n : ℕ) :
    Computable (fun v : Fin n → ℚ => Encodable.encode v) := by
  have hrat : Computable (fun q : ℚ => Encodable.encode q) :=
    ComputableReals.primrec_ratCode.to_comp
  have hentries : Computable (fun v : Fin n → ℚ =>
      List.ofFn fun i : Fin n =>
        Nat.pair (i : ℕ) (Encodable.encode (v i))) := by
    apply Computable.list_ofFn
    intro i
    have h := Primrec₂.natPair.to_comp.comp
      (Computable.const (i : ℕ))
      (hrat.comp
        (Computable.fin_app.comp Computable.id
          (Computable.const i)))
    exact h
  have h := Computable.encode.comp hentries
  exact h.of_eq fun v => (finiteNet_vector_encode n v).symm

theorem finiteNet_ball_encode_computable (n : ℕ) :
    Computable (fun b : CompactRationalBall n => Encodable.encode b) := by
  have hfst : Computable (fun b : CompactRationalBall n => b.1) :=
    Computable.fst
  have hsnd : Computable (fun b : CompactRationalBall n => b.2) :=
    Computable.snd
  have hrat : Computable (fun q : ℚ => Encodable.encode q) :=
    ComputableReals.primrec_ratCode.to_comp
  have h := Primrec₂.natPair.to_comp.comp
    ((finiteNet_vector_encode_computable n).comp hfst)
    (hrat.comp hsnd)
  exact h.of_eq fun _ => rfl

theorem finiteNet_balls_encode_computable (n : ℕ) :
    Computable (fun bs : List (CompactRationalBall n) =>
      Encodable.encode bs) := by
  have hid : Computable (fun bs : List (CompactRationalBall n) => bs) :=
    Computable.id
  have hb : Computable
      (fun z : List (CompactRationalBall n) × CompactRationalBall n => z.2) :=
    Computable.snd
  have hmap := Computable.list_map hid
    (((finiteNet_ball_encode_computable n).comp hb).to₂)
  have h := Computable.encode.comp hmap
  exact h.of_eq fun bs => (finiteNet_encode_list_map bs).symm

def finiteNetBallTest {n : ℕ}
    (M : EuclideanMetricName n) (jr : ℕ × ℕ)
    (b : CompactRationalBall n) : Bool :=
  decide (M.approx
    ((jr.1, @Encodable.encode (Fin n → ℚ)
      (@Primcodable.toEncodable _ _) b.1), jr.2) +
      (halfPowQ jr.2 + halfPowQ jr.2) < b.2)

theorem finiteNetBallTest_computable {n : ℕ}
    (M : EuclideanMetricName n) :
    Computable₂ (finiteNetBallTest M) := by
  have hf : Computable
      (fun z : (ℕ × ℕ) × CompactRationalBall n => z.1) :=
    Computable.fst
  have hb : Computable
      (fun z : (ℕ × ℕ) × CompactRationalBall n => z.2) :=
    Computable.snd
  have hleft : Computable (fun u : ℕ × ℕ => u.1) := Computable.fst
  have hright : Computable (fun u : ℕ × ℕ => u.2) := Computable.snd
  have hcenter : Computable (fun b : CompactRationalBall n => b.1) :=
    Computable.fst
  have hradius : Computable (fun b : CompactRationalBall n => b.2) :=
    Computable.snd
  have hj := hleft.comp hf
  have hr := hright.comp hf
  have hc := (@Computable.encode (Fin n → ℚ) _).comp
    (hcenter.comp hb)
  have hm := M.approx_computable.comp ((hj.pair hc).pair hr)
  have hδ := halfPowQ_computable.comp hr
  have hsum := computable₂_ratAdd.comp hm
    (computable₂_ratAdd.comp hδ hδ)
  have h := ComputableReals.primrec_ratLt.decide.to_comp.comp
    hsum (hradius.comp hb)
  exact h.to₂

def finiteNetCoverTest {n : ℕ}
    (M : EuclideanMetricName n) (Q : ℕ → List ℕ)
    (br : List (CompactRationalBall n) × ℕ) : Bool :=
  decide (∀ j ∈ Q br.2,
    ∃ b ∈ br.1, finiteNetBallTest M (j, br.2) b = true)

theorem finiteNetCoverTest_computable {n : ℕ}
    (M : EuclideanMetricName n) (Q : ℕ → List ℕ)
    (hQ : Computable Q) : Computable (finiteNetCoverTest M Q) := by
  have hbase : Computable
      (fun z : (List (CompactRationalBall n) × ℕ) × ℕ => z.1) :=
    Computable.fst
  have hindex : Computable
      (fun z : (List (CompactRationalBall n) × ℕ) × ℕ => z.2) :=
    Computable.snd
  have hballs : Computable
      (fun z : List (CompactRationalBall n) × ℕ => z.1) :=
    Computable.fst
  have hscale : Computable
      (fun z : List (CompactRationalBall n) × ℕ => z.2) :=
    Computable.snd
  have hargs := hindex.pair (hscale.comp hbase)
  have houter : Computable
      (fun z : ((List (CompactRationalBall n) × ℕ) × ℕ) ×
        CompactRationalBall n => z.1) := Computable.fst
  have hball : Computable
      (fun z : ((List (CompactRationalBall n) × ℕ) × ℕ) ×
        CompactRationalBall n => z.2) := Computable.snd
  have htest := (finiteNetBallTest_computable M).comp
    (hargs.comp houter) hball
  have hany := finiteNet_list_any_computable
    (fun z : (List (CompactRationalBall n) × ℕ) × ℕ => z.1.1)
    (fun z b => finiteNetBallTest M (z.2, z.1.2) b)
    (hballs.comp hbase) htest.to₂
  have hall := finiteNet_list_all_computable
    (fun br : List (CompactRationalBall n) × ℕ => Q br.2)
    (fun br j => decide
      (∃ b ∈ br.1, finiteNetBallTest M (j, br.2) b = true))
    (hQ.comp hscale) hany.to₂
  exact hall.of_eq fun br => by
    simp only [finiteNetCoverTest, decide_eq_true_eq]

def finiteNetShrunkUnion (n : ℕ)
    (bs : List (CompactRationalBall n)) (r : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ b ∈ bs, Metric.ball (euclideanRationalPoint n b.1)
    ((b.2 : ℝ) - 5 * dyadicRadius r)

theorem finiteNet_cover_margin {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : IsCompact F)
    (bs : List (CompactRationalBall n))
    (hcover : F ⊆ compactRationalBallUnion n bs) :
    ∃ r : ℕ, ∀ y ∈ F, ∃ b ∈ bs,
      dist y (euclideanRationalPoint n b.1) +
        5 * dyadicRadius r < b.2 := by
  have hopen : ∀ r, IsOpen (finiteNetShrunkUnion n bs r) := by
    intro r
    exact isOpen_iUnion fun b => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hmon : Monotone (finiteNetShrunkUnion n bs) := by
    intro r s hrs y hy
    obtain ⟨b, hb, hyb⟩ := Set.mem_iUnion₂.mp hy
    refine Set.mem_iUnion₂.mpr ⟨b, hb, ?_⟩
    apply Metric.ball_subset_ball ?_ hyb
    have h := dyadicRadius_antitone hrs
    linarith
  have hall : F ⊆ ⋃ r, finiteNetShrunkUnion n bs r := by
    intro y hy
    obtain ⟨b, hb, hyb⟩ := Set.mem_iUnion₂.mp (hcover hy)
    have hdist : dist y (euclideanRationalPoint n b.1) < (b.2 : ℝ) :=
      Metric.mem_ball.mp hyb
    obtain ⟨r, hr⟩ := exists_dyadicRadius_lt
      (show 0 < ((b.2 : ℝ) -
        dist y (euclideanRationalPoint n b.1)) / 5 by linarith)
    refine Set.mem_iUnion.mpr ⟨r,
      Set.mem_iUnion₂.mpr ⟨b, hb, ?_⟩⟩
    apply Metric.mem_ball.mpr
    linarith
  have hdir : Directed (· ⊆ ·) (finiteNetShrunkUnion n bs) := by
    intro r s
    exact ⟨max r s, hmon (Nat.le_max_left _ _),
      hmon (Nat.le_max_right _ _)⟩
  obtain ⟨r, hr⟩ := hF.elim_directed_cover
    (finiteNetShrunkUnion n bs) hopen hall hdir
  refine ⟨r, ?_⟩
  intro y hy
  obtain ⟨b, hb, hyb⟩ := Set.mem_iUnion₂.mp (hr hy)
  refine ⟨b, hb, ?_⟩
  have h := Metric.mem_ball.mp hyb
  linarith

theorem finiteNetCoverTest_sound {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))}
    (M : EuclideanMetricName n) (Q : ℕ → List ℕ)
    (hdense : ∀ r y, y ∈ F → ∃ j ∈ Q r,
      dist ((euclideanPresentation n).ι j) y ≤ dyadicRadius r)
    (bs : List (CompactRationalBall n)) (r : ℕ)
    (h : finiteNetCoverTest M Q (bs, r) = true) :
    F ⊆ compactRationalBallUnion n bs := by
  intro y hy
  obtain ⟨j, hj, hjy⟩ := hdense r y hy
  have htest : ∀ j ∈ Q r,
      ∃ b ∈ bs, finiteNetBallTest M (j, r) b = true := by
    simpa only [finiteNetCoverTest, decide_eq_true_eq] using h
  obtain ⟨b, hb, hball⟩ := htest j hj
  have hq : M.approx
      ((j, @Encodable.encode (Fin n → ℚ)
        (@Primcodable.toEncodable _ _) b.1), r) +
        (halfPowQ r + halfPowQ r) < b.2 := by
    simpa only [finiteNetBallTest, decide_eq_true_eq] using hball
  have hreal : (M.approx
      ((j, @Encodable.encode (Fin n → ℚ)
        (@Primcodable.toEncodable _ _) b.1), r) : ℝ) +
        (dyadicRadius r + dyadicRadius r) < b.2 := by
    have hcast : ((M.approx
        ((j, @Encodable.encode (Fin n → ℚ)
          (@Primcodable.toEncodable _ _) b.1), r) +
          (halfPowQ r + halfPowQ r) : ℚ) : ℝ) < (b.2 : ℝ) := by
      exact_mod_cast hq
    simpa only [Rat.cast_add, halfPowQ_cast] using hcast
  have hmetric := M.approx_spec
    (j, @Encodable.encode (Fin n → ℚ)
      (@Primcodable.toEncodable _ _) b.1) r
  have hcenter :
      (euclideanPresentation n).ι
        (@Encodable.encode (Fin n → ℚ)
          (@Primcodable.toEncodable _ _) b.1) =
      euclideanRationalPoint n b.1 := by
    simp [euclideanPresentation, euclideanRationalPoint]
  rw [hcenter] at hmetric
  refine Set.mem_iUnion₂.mpr ⟨b, hb, ?_⟩
  apply Metric.mem_ball.mpr
  have htri := dist_triangle y ((euclideanPresentation n).ι j)
    (euclideanRationalPoint n b.1)
  have hyj : dist y ((euclideanPresentation n).ι j) ≤ dyadicRadius r := by
    simpa only [dist_comm] using hjy
  have hmetricUpper :
      dist ((euclideanPresentation n).ι j)
        (euclideanRationalPoint n b.1) <
      (M.approx ((j, @Encodable.encode (Fin n → ℚ)
        (@Primcodable.toEncodable _ _) b.1), r) : ℝ) +
          dyadicRadius r := by
    have hh := (abs_lt.mp hmetric).1
    dsimp only [Prod.fst] at hh
    linarith only [hh]
  have hinside :
      dist y (euclideanRationalPoint n b.1) < (b.2 : ℝ) := by
    linarith only [hreal, htri, hyj, hmetricUpper]
  exact hinside

theorem finiteNetCoverTest_complete {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : IsCompact F)
    (M : EuclideanMetricName n) (Q : ℕ → List ℕ)
    (hnear : ∀ r j, j ∈ Q r → ∃ y ∈ F,
      dist ((euclideanPresentation n).ι j) y ≤ dyadicRadius r)
    (bs : List (CompactRationalBall n))
    (hcover : F ⊆ compactRationalBallUnion n bs) :
    ∃ r, finiteNetCoverTest M Q (bs, r) = true := by
  obtain ⟨r, hr⟩ := finiteNet_cover_margin hF bs hcover
  refine ⟨r, ?_⟩
  simp only [finiteNetCoverTest, decide_eq_true_eq]
  intro j hj
  obtain ⟨y, hy, hjy⟩ := hnear r j hj
  obtain ⟨b, hb, hyb⟩ := hr y hy
  refine ⟨b, hb, ?_⟩
  simp only [finiteNetBallTest, decide_eq_true_eq]
  have hmetric := M.approx_spec
    (j, @Encodable.encode (Fin n → ℚ)
      (@Primcodable.toEncodable _ _) b.1) r
  have hcenter :
      (euclideanPresentation n).ι
        (@Encodable.encode (Fin n → ℚ)
          (@Primcodable.toEncodable _ _) b.1) =
      euclideanRationalPoint n b.1 := by
    simp [euclideanPresentation, euclideanRationalPoint]
  rw [hcenter] at hmetric
  have htri := dist_triangle ((euclideanPresentation n).ι j) y
    (euclideanRationalPoint n b.1)
  have hreal : (M.approx
      ((j, @Encodable.encode (Fin n → ℚ)
        (@Primcodable.toEncodable _ _) b.1), r) : ℝ) +
        (dyadicRadius r + dyadicRadius r) < b.2 := by
    linarith [(abs_lt.mp hmetric).2, dyadicRadius_pos r]
  have hcast : ((M.approx
      ((j, @Encodable.encode (Fin n → ℚ)
        (@Primcodable.toEncodable _ _) b.1), r) +
        (halfPowQ r + halfPowQ r) : ℚ) : ℝ) < (b.2 : ℝ) := by
    simpa only [Rat.cast_add, halfPowQ_cast] using hreal
  exact_mod_cast hcast

private def finiteNetCoverStage {n : ℕ}
    (M : EuclideanMetricName n) (Q : ℕ → List ℕ)
    (cr : ℕ × ℕ) : Prop :=
  ∃ bs : List (CompactRationalBall n),
    Encodable.encode bs = cr.1 ∧
      (∀ b ∈ bs, 0 < b.2) ∧ finiteNetCoverTest M Q (bs, cr.2) = true

private theorem finiteNetCoverStage_re {n : ℕ}
    (M : EuclideanMetricName n) (Q : ℕ → List ℕ)
    (hQ : Computable Q) :
    IsREIn (∅ : Set ℕ) (finiteNetCoverStage M Q) := by
  have hcr : Computable
      (fun z : (ℕ × ℕ) × List (CompactRationalBall n) => z.1) :=
    Computable.fst
  have hbs : Computable
      (fun z : (ℕ × ℕ) × List (CompactRationalBall n) => z.2) :=
    Computable.snd
  have hfst : Computable (fun u : ℕ × ℕ => u.1) := Computable.fst
  have hsnd : Computable (fun u : ℕ × ℕ => u.2) := Computable.snd
  have henc := (finiteNet_balls_encode_computable n).comp hbs
  have heq := Primrec.eq.decide.to_comp.comp henc (hfst.comp hcr)
  have hvalid : PrimrecPred (fun b : CompactRationalBall n => 0 < b.2) :=
    ComputableReals.primrec_ratLt.comp (Primrec.const 0) Primrec.snd
  have hv := hvalid.forall_mem_list.decide.to_comp.comp hbs
  have ht := (finiteNetCoverTest_computable M Q hQ).comp
    (hbs.pair (hsnd.comp hcr))
  have hteq := Primrec.eq.decide.to_comp.comp ht (Computable.const true)
  have heqRE : IsREIn (∅ : Set ℕ)
      (fun z : (ℕ × ℕ) × List (CompactRationalBall n) =>
        Encodable.encode z.2 = z.1.1) :=
    isREIn_of_computable_decide heq
  have hvRE : IsREIn (∅ : Set ℕ)
      (fun z : (ℕ × ℕ) × List (CompactRationalBall n) =>
        ∀ b ∈ z.2, 0 < b.2) :=
    isREIn_of_computable_decide hv
  have htRE : IsREIn (∅ : Set ℕ)
      (fun z : (ℕ × ℕ) × List (CompactRationalBall n) =>
        finiteNetCoverTest M Q (z.2, z.1.2) = true) :=
    isREIn_of_computable_decide hteq
  exact (heqRE.and (hvRE.and htRE)).exists

/-- Computable rational finite nets give a complete semidecision of finite
rational covers. Lutz--Mayordomo, Theorem 6.1. -/
def computableCompactCoverData_of_finiteNets {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : IsCompact F) (Q : ℕ → List ℕ) (hQ : Computable Q)
    (hnear : ∀ r j, j ∈ Q r → ∃ y ∈ F,
      dist ((euclideanPresentation n).ι j) y ≤ dyadicRadius r)
    (hdense : ∀ r y, y ∈ F → ∃ j ∈ Q r,
      dist ((euclideanPresentation n).ι j) y ≤ dyadicRadius r) :
    ComputableCompactCoverData n F where
  stage := finiteNetCoverStage (euclideanMetricName n) Q
  stage_re := finiteNetCoverStage_re (euclideanMetricName n) Q hQ
  stage_spec := by
    intro code
    constructor
    · rintro ⟨bs, hcode, hpos, hcover⟩
      obtain ⟨r, hr⟩ := finiteNetCoverTest_complete hF
        (euclideanMetricName n) Q hnear bs hcover
      exact ⟨r, bs, hcode, hpos, hr⟩
    · rintro ⟨r, bs, hcode, hpos, hr⟩
      exact ⟨bs, hcode, hpos, finiteNetCoverTest_sound
        (euclideanMetricName n) Q hdense bs r hr⟩

/-- A compact set with computable two-sided rational finite nets is
effectively compact at the empty oracle. Lutz--Mayordomo,
Theorem 6.1 and Corollary 6.2. -/
theorem effectivelyCompactIn_of_finiteNets {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : IsCompact F) (Q : ℕ → List ℕ) (hQ : Computable Q)
    (hnear : ∀ r j, j ∈ Q r → ∃ y ∈ F,
      dist ((euclideanPresentation n).ι j) y ≤ dyadicRadius r)
    (hdense : ∀ r y, y ∈ F → ∃ j ∈ Q r,
      dist ((euclideanPresentation n).ι j) y ≤ dyadicRadius r) :
    EffectivelyCompactIn n (∅ : Set ℕ) F :=
  effectivelyCompactIn_of_coverData hF
    (computableCompactCoverData_of_finiteNets hF Q hQ hnear hdense)

private def rationalDisplacementTotal {k : ℕ}
    (M : (ℕ × ℕ) × ℕ → ℚ) (F : Fin k × (ℕ × ℕ) → ℕ) : ℚ :=
  ∑ i : Fin k, (|M ((F (i, (0, 0)), 0), 0)| + 2)

/-- The first ideal domain point has a positive rational displacement
radius obtained from the metric table, generator evaluations and a
rational margin below one for the ratios. Lutz--Mayordomo, Theorem 6.1. -/
theorem EuclideanComputableClosedDomainIFS.rational_displacement_bound
    {n k : ℕ} {S : ClosedDomainIFS n k}
    (hS : EuclideanComputableClosedDomainIFS S) :
    ∃ B : ℚ, 0 < B ∧
      (∑ i : Fin k,
        dist (S.step i (hS.domainPresentation.presentation.ι 0))
          (hS.domainPresentation.presentation.ι 0)) ≤
        (1 - S.ratios.maxRatio) * (B : ℝ) := by
  classical
  obtain ⟨A, hA⟩ := exists_variableRatioApproximation_of_computable_ratios
    (∅ : Set ℕ) S.ratios hS.ratios_computable
  obtain ⟨M, hM, hMetric⟩ := hS.domainPresentation.presentation_computable
  obtain ⟨F, hF, hGenerator⟩ := hS.closedDomainRepresentation.generator_evaluator
  have hδ : (0 : ℝ) < (A.δ : ℝ) := by exact_mod_cast A.δ_pos
  have hmax : S.ratios.maxRatio < 1 - (A.δ : ℝ) := by
    have hm : S.ratios.maxRatio ∈ Finset.univ.image S.ratios.ratio := by
      unfold VariableRatioSystem.maxRatio
      exact Finset.max'_mem _ _
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm
    rw [← heq]
    exact A.upper i
  have htotal : (0 : ℚ) ≤ rationalDisplacementTotal M F := by
    have hterm : ∀ i : Fin k,
        (0 : ℚ) ≤ |M ((F (i, (0, 0)), 0), 0)| + 2 := by
      intro i
      positivity
    simpa only [rationalDisplacementTotal] using
      (Finset.sum_nonneg
        (s := (Finset.univ : Finset (Fin k)))
        (f := fun i : Fin k =>
          (|M ((F (i, (0, 0)), 0), 0)| + 2 : ℚ))
        (fun i _ => hterm i))
  have hdisplacement (i : Fin k) :
      dist (S.step i (hS.domainPresentation.presentation.ι 0))
        (hS.domainPresentation.presentation.ι 0) ≤
      (|M ((F (i, (0, 0)), 0), 0)| + 2 : ℚ) := by
    have hg := hGenerator i 0 0
    have hm := hMetric (F (i, (0, 0)), 0) 0
    change dist
      (hS.domainPresentation.presentation.ι (F (i, (0, 0))))
      (S.step i (hS.domainPresentation.presentation.ι 0)) <
      dyadicRadius 0 at hg
    simp only [dyadicRadius, pow_zero] at hg
    change |(M ((F (i, (0, 0)), 0), 0) : ℝ) -
      dist (hS.domainPresentation.presentation.ι (F (i, (0, 0))))
        (hS.domainPresentation.presentation.ι 0)| < (2 : ℝ)⁻¹ ^ 0 at hm
    rw [pow_zero] at hm
    have ht := dist_triangle
      (S.step i (hS.domainPresentation.presentation.ι 0))
      (hS.domainPresentation.presentation.ι (F (i, (0, 0))))
      (hS.domainPresentation.presentation.ι 0)
    rw [dist_comm (S.step i (hS.domainPresentation.presentation.ι 0))
      (hS.domainPresentation.presentation.ι (F (i, (0, 0))))] at ht
    have habs := le_abs_self (M ((F (i, (0, 0)), 0), 0) : ℝ)
    simp only [Rat.cast_add, Rat.cast_abs, Rat.cast_ofNat]
    linarith only [hg, (abs_lt.mp hm).1, ht, habs]
  have hsum :
      (∑ i : Fin k,
        dist (S.step i (hS.domainPresentation.presentation.ι 0))
          (hS.domainPresentation.presentation.ι 0)) ≤
        (rationalDisplacementTotal M F : ℝ) := by
    unfold rationalDisplacementTotal
    push_cast
    apply Finset.sum_le_sum
      (s := (Finset.univ : Finset (Fin k)))
      (f := fun i : Fin k =>
        dist (S.step i (hS.domainPresentation.presentation.ι 0))
          (hS.domainPresentation.presentation.ι 0))
      (g := fun i : Fin k =>
        |((M ((F (i, (0, 0)), 0), 0) : ℚ) : ℝ)| + 2)
    intro i _
    simpa only [Rat.cast_add, Rat.cast_abs, Rat.cast_ofNat] using hdisplacement i
  refine ⟨(rationalDisplacementTotal M F + 1) / A.δ,
    div_pos (by linarith only [htotal]) A.δ_pos, ?_⟩
  have hB : (0 : ℝ) <
      (((rationalDisplacementTotal M F + 1) / A.δ : ℚ) : ℝ) := by
    exact_mod_cast (div_pos
      (show (0 : ℚ) < rationalDisplacementTotal M F + 1 by
        linarith only [htotal]) A.δ_pos)
  have hprod :
      (A.δ : ℝ) *
          (((rationalDisplacementTotal M F + 1) / A.δ : ℚ) : ℝ) =
        (rationalDisplacementTotal M F : ℝ) + 1 := by
    push_cast
    field_simp [hδ.ne']
  have hscale := mul_le_mul_of_nonneg_right
    (show (A.δ : ℝ) ≤ 1 - S.ratios.maxRatio by linarith only [hmax]) hB.le
  linarith only [hsum, hprod, hscale]

private def finiteNetOriginIndex (n : ℕ) : ℕ :=
  @Encodable.encode (Fin n → ℚ) (@Primcodable.toEncodable _ _) 0

private def finiteNetBoundingRadius {n : ℕ}
    (M : EuclideanMetricName n) (Q : ℕ → List ℕ) : ℚ :=
  1 + (Q 0).toFinset.sum
    (fun j => |M.approx ((j, finiteNetOriginIndex n), 0)| + 2)

/-- A single rational finite approximation yields an explicit rational
ball containing the set. The radius uses only finitely many metric
approximations. Lutz--Mayordomo, Theorem 6.1. -/
theorem finiteNets_rational_bounding_ball {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))}
    (Q : ℕ → List ℕ)
    (hdense : ∀ r y, y ∈ F → ∃ j ∈ Q r,
      dist ((euclideanPresentation n).ι j) y ≤ dyadicRadius r) :
    ∃ R : ℚ, 0 < R ∧
      F ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R : ℝ) := by
  have hzero : (euclideanPresentation n).ι (finiteNetOriginIndex n) = 0 := by
    ext i
    simp [finiteNetOriginIndex, euclideanPresentation]
  refine ⟨finiteNetBoundingRadius (euclideanMetricName n) Q, ?_, ?_⟩
  · unfold finiteNetBoundingRadius
    have hs : (0 : ℚ) ≤ (Q 0).toFinset.sum
        (fun j => |(euclideanMetricName n).approx
          ((j, finiteNetOriginIndex n), 0)| + 2) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith only [hs]
  · intro y hy
    obtain ⟨j, hj, hjy⟩ := hdense 0 y hy
    have hm := (euclideanMetricName n).approx_spec
      (j, finiteNetOriginIndex n) 0
    rw [hzero] at hm
    simp only [dyadicRadius, pow_zero] at hm hjy
    have hsingle := Finset.single_le_sum
      (s := (Q 0).toFinset)
      (f := fun j => |(euclideanMetricName n).approx
        ((j, finiteNetOriginIndex n), 0)| + 2)
      (fun _ _ => by positivity) (List.mem_toFinset.mpr hj)
    have hboundQ :
        |(euclideanMetricName n).approx ((j, finiteNetOriginIndex n), 0)| + 2 <
          finiteNetBoundingRadius (euclideanMetricName n) Q := by
      unfold finiteNetBoundingRadius
      linarith only [hsingle]
    have hbound :
        |((euclideanMetricName n).approx ((j, finiteNetOriginIndex n), 0) : ℝ)| + 2 <
          (finiteNetBoundingRadius (euclideanMetricName n) Q : ℝ) := by
      exact_mod_cast hboundQ
    have ht := dist_triangle y ((euclideanPresentation n).ι j)
      (0 : EuclideanSpace ℝ (Fin n))
    have hyj : dist y ((euclideanPresentation n).ι j) ≤ 1 := by
      simpa only [dist_comm] using hjy
    have ha := le_abs_self
      ((euclideanMetricName n).approx ((j, finiteNetOriginIndex n), 0) : ℝ)
    apply Metric.mem_closedBall.mpr
    linarith only [ht, hyj, (abs_lt.mp hm).1, ha, hbound]

end

end Kolmogorov.PointToSet
