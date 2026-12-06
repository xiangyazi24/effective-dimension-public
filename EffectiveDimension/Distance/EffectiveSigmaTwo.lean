/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CompactCoverRequests
import EffectiveDimension.SelfSimilar.ComputableCompactSets
import KolmogorovMathlib.AlgorithmicRandomness.OracleComputability

/-!
# The point-to-set principle for effective `Σ⁰₂` sets

N. Lutz and D. M. Stull, *Projection theorems using effective dimension*
(arXiv:1711.02124v2), Theorem 2.3 (Hitchcock's correspondence principle,
relativized): for every oracle `A` and every set `E ⊆ ℝⁿ` that is `Σ⁰₂`
relative to `A`,

  `dimH E = sup_{x ∈ E} dim^A(x)`.

A set is effectively closed relative to `A` (`Π⁰₁^A`) when its complement is
an `A`-enumerable union of rational open balls, and it is effectively `Σ⁰₂`
relative to `A` when it is a union of a sequence of uniformly `Π⁰₁^A` sets.

The proof shows that the intersection of a `Π⁰₁^A` set with a closed rational
cube is effectively compact relative to `A`: a finite list of rational balls
covers the intersection exactly when, at some stage and some dyadic grid
precision, every grid point of the cube is deep inside one of the listed
balls or inside one of the complement balls enumerated so far.  The
effectively compact point-to-set principle (Stull, Theorem 5) and countable
stability then give the equality.
-/

namespace Kolmogorov.PointToSet

open Set
open scoped Computability ENNReal

noncomputable section

/-! ### Closed rational cubes -/

/-- The closed cube `[-B, B]ⁿ`. -/
def euclideanBox (n B : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Icc (-(B : ℝ)) B}

theorem euclideanBox_isCompact (n B : ℕ) : IsCompact (euclideanBox n B) := by
  have h := (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc
      (a := -(B : ℝ)) (b := B))).image
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
  convert h using 1
  ext x
  constructor
  · intro hx
    exact ⟨EuclideanSpace.equiv (Fin n) ℝ x, fun i _ => hx i,
      (EuclideanSpace.equiv (Fin n) ℝ).symm_apply_apply x⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact hy i (mem_univ i)

theorem exists_mem_euclideanBox {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∃ B : ℕ, x ∈ euclideanBox n B := by
  obtain ⟨B, hB⟩ := exists_nat_ge (‖x‖)
  refine ⟨B, fun i => ?_⟩
  have h : |x i| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  exact abs_le.mp (h.trans hB)

theorem rationalLineGrid_bounds {B t : ℕ} {q : ℚ}
    (hq : q ∈ rationalLineGrid B t) : -(B : ℚ) ≤ q ∧ q ≤ B := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
  have ha' : (a : ℚ) ≤ 2 * B * 2 ^ t := by
    have := List.mem_range.mp ha
    exact_mod_cast Nat.lt_succ_iff.mp this
  have hp : (0 : ℚ) < 2 ^ t := by positivity
  have hhalf : halfPowQ t * 2 ^ t = 1 := by
    simp [halfPowQ, inv_pow]
  have hnonneg : 0 ≤ halfPowQ t := by
    unfold halfPowQ; positivity
  have hle : (a : ℚ) * halfPowQ t ≤ 2 * B := by
    calc (a : ℚ) * halfPowQ t ≤ (2 * B * 2 ^ t) * halfPowQ t :=
          mul_le_mul_of_nonneg_right ha' hnonneg
      _ = 2 * B * (halfPowQ t * 2 ^ t) := by ring
      _ = 2 * B := by rw [hhalf, mul_one]
  have hge : 0 ≤ (a : ℚ) * halfPowQ t := by positivity
  constructor <;> linarith

theorem coordinates_of_mem_rationalCubeGrid :
    ∀ (n B t : ℕ) (q : Fin n → ℚ), q ∈ rationalCubeGrid n B t →
      ∀ i, q i ∈ rationalLineGrid B t
  | 0, _, _, _, _, i => Fin.elim0 i
  | n + 1, B, t, q, hq, i => by
      obtain ⟨a, ha, hmem⟩ := List.mem_flatMap.mp hq
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hmem
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using ha
      · simpa only [Fin.cons_succ] using
          coordinates_of_mem_rationalCubeGrid n B t q' hq' j

/-- The cube grid lies in the cube. -/
theorem rationalCubeIndices_mem_box {n B r j : ℕ}
    (hj : j ∈ rationalCubeIndices n B r) :
    (euclideanPresentation n).ι j ∈ euclideanBox n B := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hj
  rw [rationalCubeIndex_center]
  intro i
  obtain ⟨h1, h2⟩ := rationalLineGrid_bounds
    (coordinates_of_mem_rationalCubeGrid n B _ q hq i)
  simp only [rationalEuclideanPoint]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- The cube grid is `2⁻ʳ`-dense in the cube. -/
theorem rationalCubeIndices_dense {n B : ℕ} (r : ℕ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ euclideanBox n B) :
    ∃ j ∈ rationalCubeIndices n B r,
      dist ((euclideanPresentation n).ι j) y ≤ dyadicRadius r := by
  have hcoords : ∀ i : Fin n,
      realDyadicGrid y ((r + 3) + dyadicGridShift n) i ∈
        rationalLineGrid B ((r + 3) + dyadicGridShift n) := fun i =>
    realDyadicFloor_mem_rationalLineGrid B
      ((r + 3) + dyadicGridShift n) (y i) (hy i)
  have hgrid := rationalCubeGrid_mem_of_coordinates n B
    ((r + 3) + dyadicGridShift n)
    (realDyadicGrid y ((r + 3) + dyadicGridShift n)) hcoords
  refine ⟨rationalCubeIndex n (realDyadicGrid y ((r + 3) + dyadicGridShift n)),
    List.mem_map.mpr ⟨_, hgrid, rfl⟩, ?_⟩
  rw [rationalCubeIndex_center]
  have h : dist (rationalEuclideanPoint
      (realDyadicGrid y ((r + 3) + dyadicGridShift n))) y <
      dyadicRadius (r + 3) := realDyadicGrid_mem_ball y (r + 3)
  exact h.le.trans (dyadicRadius_antitone (by omega))

/-! ### Effective closedness and effective `Σ⁰₂` -/

/-- A Euclidean set is effectively closed relative to `A` (`Π⁰₁^A`) when its
complement is the union of an `A`-enumerable family of rational open balls.
Lutz–Stull, Section 2. -/
def EffectivelyClosedIn (n : ℕ) (A : Set ℕ)
    (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ R : CompactRationalBall n → Prop, IsREIn A R ∧
    ∀ x, x ∉ C ↔ ∃ b, R b ∧ x ∈ compactRationalOpenBall n b

/-- A Euclidean set is effectively `Σ⁰₂` relative to `A` when it is the union
of a uniformly `Π⁰₁^A` sequence: the `i`-th set is the complement of the
union of the rational balls `b` with `R (i, b)`, for one `A`-enumerable `R`.
Lutz–Stull, Section 2. -/
def EffectivelySigmaTwoIn (n : ℕ) (A : Set ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ R : ℕ × CompactRationalBall n → Prop, IsREIn A R ∧
    ∀ x, x ∈ E ↔ ∃ i, ∀ b, R (i, b) → x ∉ compactRationalOpenBall n b

theorem EffectivelyClosedIn.isClosed {n : ℕ} {A : Set ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : EffectivelyClosedIn n A C) :
    IsClosed C := by
  obtain ⟨R, -, hR⟩ := hC
  have h : Cᶜ = ⋃ b ∈ {b | R b}, compactRationalOpenBall n b := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
    exact hR x
  rw [← isOpen_compl_iff, h]
  exact isOpen_biUnion fun _ _ => Metric.isOpen_ball

/-- The balls enumerated before stage `s`. -/
private def enumeratedBalls {n : ℕ} (e : ℕ → Option (CompactRationalBall n))
    (s : ℕ) : List (CompactRationalBall n) :=
  @Nat.rec (fun _ => List (CompactRationalBall n)) []
    (fun y ih => (fun p : ℕ × List (CompactRationalBall n) =>
      p.2 ++ (e p.1).toList) (y, ih)) s

private theorem mem_enumeratedBalls {n : ℕ}
    (e : ℕ → Option (CompactRationalBall n)) (s : ℕ)
    (b : CompactRationalBall n) :
    b ∈ enumeratedBalls e s ↔ ∃ t < s, e t = some b := by
  induction s with
  | zero => simp [enumeratedBalls]
  | succ s ih =>
      change b ∈ enumeratedBalls e s ++ (e s).toList ↔ _
      rw [List.mem_append, ih]
      constructor
      · rintro (⟨t, ht, hte⟩ | hb)
        · exact ⟨t, by omega, hte⟩
        · exact ⟨s, by omega, by simpa [Option.mem_toList] using hb⟩
      · rintro ⟨t, ht, hte⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
        · exact Or.inl ⟨t, ht, hte⟩
        · exact Or.inr (by simp [hte])

private theorem enumeratedBalls_computableIn {n : ℕ} {A : Set ℕ}
    (e : ℕ → Option (CompactRationalBall n))
    (he : ComputableIn {charOracle A} e) :
    ComputableIn {charOracle A} (enumeratedBalls e) := by
  have happ : Computable (fun z : List (CompactRationalBall n) ×
      Option (CompactRationalBall n) => z.1 ++ z.2.toList) :=
    (Primrec.list_append.comp Primrec.fst
      (Primrec.optionToList.comp Primrec.snd)).to_comp
  have hh : ComputableIn₂ {charOracle A}
      (fun (_ : ℕ) (p : ℕ × List (CompactRationalBall n)) =>
        p.2 ++ (e p.1).toList) := by
    have h1 : ComputableIn {charOracle A}
        (fun q : ℕ × (ℕ × List (CompactRationalBall n)) => q.2.2) :=
      ComputableIn.snd.comp ComputableIn.snd
    have h2 : ComputableIn {charOracle A}
        (fun q : ℕ × (ℕ × List (CompactRationalBall n)) => e q.2.1) :=
      he.comp (ComputableIn.fst.comp ComputableIn.snd)
    exact happ.computableIn.comp (h1.pair h2)
  exact ComputableIn.nat_rec (f := fun s : ℕ => s)
    (g := fun _ => ([] : List (CompactRationalBall n)))
    ComputableIn.id (ComputableIn.const _) hh

private theorem mem_compactRationalBallUnion {n : ℕ}
    (bs : List (CompactRationalBall n)) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ compactRationalBallUnion n bs ↔
      ∃ b ∈ bs, x ∈ compactRationalOpenBall n b := by
  simp only [compactRationalBallUnion, mem_iUnion, exists_prop]

private theorem finiteNetCoverTest_mono {n : ℕ}
    (M : EuclideanMetricName n) (Q : ℕ → List ℕ)
    {bs bs' : List (CompactRationalBall n)} (hsub : ∀ b ∈ bs, b ∈ bs')
    {r : ℕ} (h : finiteNetCoverTest M Q (bs, r) = true) :
    finiteNetCoverTest M Q (bs', r) = true := by
  simp only [finiteNetCoverTest, decide_eq_true_eq] at h ⊢
  intro j hj
  obtain ⟨b, hb, hbt⟩ := h j hj
  exact ⟨b, hsub b hb, hbt⟩

/-- **Effective compactness of a `Π⁰₁^A` set inside a cube.** -/
theorem EffectivelyClosedIn.inter_box {n : ℕ} {A : Set ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : EffectivelyClosedIn n A C)
    (B : ℕ) : EffectivelyCompactIn n A (C ∩ euclideanBox n B) := by
  classical
  have hclosed := hC.isClosed
  obtain ⟨R, hRre, hR⟩ := hC
  obtain ⟨e, he, hspec⟩ := (relative_enumeration A R).mp hRre
  let L := enumeratedBalls e
  let M := euclideanMetricName n
  let Q := rationalCubeIndices n B
  have hQ : Computable Q := rationalCubeIndices_computable n B
  have hLR : ∀ s b, b ∈ L s → R b := fun s b hb => by
    obtain ⟨t, -, ht⟩ := (mem_enumeratedBalls e s b).mp hb
    exact (hspec b).mpr ⟨t, ht⟩
  have hLmono : ∀ {s s'}, s ≤ s' → ∀ b ∈ L s, b ∈ L s' := by
    intro s s' hss' b hb
    obtain ⟨t, ht, hte⟩ := (mem_enumeratedBalls e s b).mp hb
    exact (mem_enumeratedBalls e s' b).mpr ⟨t, by omega, hte⟩
  have hbox := euclideanBox_isCompact n B
  refine ⟨hbox.inter_left hclosed, ?_⟩
  -- The stage predicate.
  let P : ℕ × (List (CompactRationalBall n) × ℕ × ℕ) → Prop := fun z =>
    Encodable.encode z.2.1 = z.1 ∧ (∀ b ∈ z.2.1, 0 < b.2) ∧
      finiteNetCoverTest M Q (z.2.1 ++ L z.2.2.1, z.2.2.2) = true
  have hPre : IsREIn A P := by
    have hcode : Computable
        (fun z : ℕ × (List (CompactRationalBall n) × ℕ × ℕ) => z.1) :=
      Computable.fst
    have hbs : Computable
        (fun z : ℕ × (List (CompactRationalBall n) × ℕ × ℕ) => z.2.1) :=
      Computable.fst.comp Computable.snd
    have hs : Computable
        (fun z : ℕ × (List (CompactRationalBall n) × ℕ × ℕ) => z.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hr : Computable
        (fun z : ℕ × (List (CompactRationalBall n) × ℕ × ℕ) => z.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have henc := (finiteNet_balls_encode_computable n).comp hbs
    have heq := Primrec.eq.decide.to_comp.comp henc hcode
    have hvalid : PrimrecPred (fun b : CompactRationalBall n => 0 < b.2) :=
      ComputableReals.primrec_ratLt.comp (Primrec.const 0) Primrec.snd
    have hv := hvalid.forall_mem_list.decide.to_comp.comp hbs
    have heqRE : IsREIn A
        (fun z : ℕ × (List (CompactRationalBall n) × ℕ × ℕ) =>
          Encodable.encode z.2.1 = z.1) :=
      isREIn_of_computable_decide heq
    have hvRE : IsREIn A
        (fun z : ℕ × (List (CompactRationalBall n) × ℕ × ℕ) =>
          ∀ b ∈ z.2.1, 0 < b.2) :=
      isREIn_of_computable_decide hv
    have hLc := enumeratedBalls_computableIn e he
    have hlist : ComputableIn {charOracle A}
        (fun z : ℕ × (List (CompactRationalBall n) × ℕ × ℕ) =>
          (z.2.1 ++ L z.2.2.1, z.2.2.2)) := by
      have happ : Computable (fun w : List (CompactRationalBall n) ×
          List (CompactRationalBall n) => w.1 ++ w.2) :=
        Primrec.list_append.to_comp
      exact (happ.computableIn.comp
        (hbs.computableIn.pair (hLc.comp hs.computableIn))).pair
          hr.computableIn
    have htest := (finiteNetCoverTest_computable M Q hQ).computableIn.comp
      hlist
    have htRE : IsREIn A
        (fun z : ℕ × (List (CompactRationalBall n) × ℕ × ℕ) =>
          finiteNetCoverTest M Q (z.2.1 ++ L z.2.2.1, z.2.2.2) = true) :=
      isREIn_of_computableIn_decide A _ (htest.of_eq fun z => by
        cases finiteNetCoverTest M Q (z.2.1 ++ L z.2.2.1, z.2.2.2) <;> rfl)
    exact heqRE.and (hvRE.and htRE)
  have hex : IsREIn A (fun code => ∃ w, P (code, w)) := IsREIn.exists hPre
  have hiff : ∀ code, code ∈ compactRationalCoverCodes n (C ∩ euclideanBox n B) ↔
      ∃ w, P (code, w) := by
    intro code
    constructor
    · rintro ⟨bs, hcode, hpos, hcover⟩
      -- The cube is covered by the listed balls and the complement balls.
      have hall : euclideanBox n B ⊆
          ⋃ s, compactRationalBallUnion n (bs ++ L s) := by
        intro x hx
        by_cases hxC : x ∈ C
        · obtain ⟨b, hb, hxb⟩ :=
            (mem_compactRationalBallUnion bs x).mp (hcover ⟨hxC, hx⟩)
          exact mem_iUnion.mpr ⟨0, (mem_compactRationalBallUnion _ x).mpr
            ⟨b, List.mem_append_left _ hb, hxb⟩⟩
        · obtain ⟨b, hRb, hxb⟩ := (hR x).mp hxC
          obtain ⟨t, ht⟩ := (hspec b).mp hRb
          refine mem_iUnion.mpr ⟨t + 1, (mem_compactRationalBallUnion _ x).mpr
            ⟨b, List.mem_append_right _ ?_, hxb⟩⟩
          exact (mem_enumeratedBalls e (t + 1) b).mpr ⟨t, by omega, ht⟩
      have hopen : ∀ s, IsOpen (compactRationalBallUnion n (bs ++ L s)) :=
        fun s => isOpen_biUnion fun _ _ => Metric.isOpen_ball
      have hdir : Directed (· ⊆ ·)
          (fun s => compactRationalBallUnion n (bs ++ L s)) := by
        intro s s'
        refine ⟨max s s', ?_, ?_⟩ <;>
        · intro x hx
          obtain ⟨b, hb, hxb⟩ := (mem_compactRationalBallUnion _ x).mp hx
          refine (mem_compactRationalBallUnion _ x).mpr ⟨b, ?_, hxb⟩
          rcases List.mem_append.mp hb with hb | hb
          · exact List.mem_append_left _ hb
          · exact List.mem_append_right _
              (hLmono (by omega) b hb)
      obtain ⟨s, hs⟩ := hbox.elim_directed_cover _ hopen hall hdir
      have hnear : ∀ r j, j ∈ Q r → ∃ y ∈ euclideanBox n B,
          dist ((euclideanPresentation n).ι j) y ≤ dyadicRadius r :=
        fun r j hj => ⟨_, rationalCubeIndices_mem_box hj,
          (dist_self _).le.trans (dyadicRadius_pos r).le⟩
      obtain ⟨r, hr⟩ := finiteNetCoverTest_complete hbox M Q hnear
        (bs ++ L s) hs
      exact ⟨(bs, s, r), hcode, hpos, hr⟩
    · rintro ⟨⟨bs, s, r⟩, hcode, hpos, hr⟩
      refine ⟨bs, hcode, hpos, ?_⟩
      have hdense : ∀ r y, y ∈ C ∩ euclideanBox n B → ∃ j ∈ Q r,
          dist ((euclideanPresentation n).ι j) y ≤ dyadicRadius r :=
        fun r y hy => rationalCubeIndices_dense r hy.2
      have hsound := finiteNetCoverTest_sound M Q hdense (bs ++ L s) r hr
      intro x hx
      obtain ⟨b, hb, hxb⟩ := (mem_compactRationalBallUnion _ x).mp (hsound hx)
      rcases List.mem_append.mp hb with hb | hb
      · exact (mem_compactRationalBallUnion _ x).mpr ⟨b, hb, hxb⟩
      · exact absurd hx.1 ((hR x).mpr ⟨b, hLR s b hb, hxb⟩)
  have hfun : (fun code => code ∈ compactRationalCoverCodes n
      (C ∩ euclideanBox n B)) = fun code => ∃ w, P (code, w) :=
    funext fun code => propext (hiff code)
  rw [hfun]
  exact hex

/-- The `i`-th closed piece of an effective `Σ⁰₂` set is `Π⁰₁^A`. -/
theorem EffectivelySigmaTwoIn.piece {n : ℕ} {A : Set ℕ}
    (R : ℕ × CompactRationalBall n → Prop) (hR : IsREIn A R) (i : ℕ) :
    EffectivelyClosedIn n A
      {x | ∀ b, R (i, b) → x ∉ compactRationalOpenBall n b} := by
  refine ⟨fun b => R (i, b), hR.comp ((ComputableIn.const i).pair
    ComputableIn.id), fun x => ?_⟩
  simp only [mem_ofPred_eq, not_forall, not_not, exists_prop]

/-- **Lutz–Stull, Theorem 2.3.** For every oracle `A` and every set `E ⊆ ℝⁿ`
that is `Σ⁰₂` relative to `A`, the Hausdorff dimension of `E` is the supremum
of the lower effective dimensions relative to `A` of its points. -/
theorem EffectivelySigmaTwoIn.pointToSet {n : ℕ} {A : Set ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : EffectivelySigmaTwoIn n A E) :
    _root_.dimH E =
      ⨆ x ∈ E, (staticPointDimensions (euclideanPresentation n) A x).1 := by
  apply le_antisymm (compactOracle_hausdorff_le_pointSup n A E)
  obtain ⟨R, hR, hE⟩ := hE
  apply iSup₂_le
  intro x hx
  obtain ⟨i, hi⟩ := (hE x).mp hx
  obtain ⟨B, hB⟩ := exists_mem_euclideanBox x
  let C : Set (EuclideanSpace ℝ (Fin n)) :=
    {y | ∀ b, R (i, b) → y ∉ compactRationalOpenBall n b}
  have hcompact := (EffectivelySigmaTwoIn.piece R hR i).inter_box B
  have hsub : C ∩ euclideanBox n B ⊆ E := fun y hy => (hE y).mpr ⟨i, hy.1⟩
  calc (staticPointDimensions (euclideanPresentation n) A x).1
      ≤ ⨆ y ∈ C ∩ euclideanBox n B,
          (staticPointDimensions (euclideanPresentation n) A y).1 :=
        le_iSup₂_of_le x ⟨hi, hB⟩ le_rfl
    _ = _root_.dimH (C ∩ euclideanBox n B) := hcompact.pointToSet.symm
    _ ≤ _root_.dimH E := dimH_mono hsub

/-- Every `Π⁰₁^A` set is effectively `Σ⁰₂` relative to `A`, so the
point-to-set equality holds for effectively closed sets. -/
theorem EffectivelyClosedIn.pointToSet {n : ℕ} {A : Set ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : EffectivelyClosedIn n A C) :
    _root_.dimH C =
      ⨆ x ∈ C, (staticPointDimensions (euclideanPresentation n) A x).1 := by
  obtain ⟨R, hRre, hR⟩ := hC
  refine EffectivelySigmaTwoIn.pointToSet ⟨fun z => R z.2,
    hRre.comp ComputableIn.snd, fun x => ?_⟩
  constructor
  · intro hx
    refine ⟨0, fun b hb hxb => ?_⟩
    exact (hR x).mpr ⟨b, hb, hxb⟩ hx
  · rintro ⟨_, hi⟩
    by_contra hx
    obtain ⟨b, hb, hxb⟩ := (hR x).mp hx
    exact hi b hb hxb

end

end Kolmogorov.PointToSet
