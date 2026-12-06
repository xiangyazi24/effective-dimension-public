/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.ProfilePartitionMixedRounding
import EffectiveDimension.Distance.ProfilePartitionShort
import EffectiveDimension.Projections.UniformBootstrapTransfer
import EffectiveDimension.Projections.UniformRoundingColors
import EffectiveDimension.Projections.UniformRoundingFloorYellow

namespace Kolmogorov.PointToSet

open EffectiveDimension.Distance.ProfilePartitionInteger
open scoped BigOperators

/-- Green is an accounting mark on an exactly yellow interval whose excess
is bounded by the rounding error. It is not a claim of exact teal. -/
def StullRoundingIntervalColors
    (A : Set ℕ) (x : PlanePoint) {r t M : ℕ} (Q : StullPrecisionPartition r t M)
    (colors : ℕ → StullBootstrapColor) (E : ℝ) : Prop :=
  ∀ i, i < Q.pieces →
    (colors i = .yellow →
      PinnedDistanceYellowInterval (pinnedDistancePrecisionProfile A x)
        (Q.endpoint i) (Q.endpoint (i+1))) ∧
    (colors i = .teal →
      PinnedDistanceTealInterval (pinnedDistancePrecisionProfile A x)
        (Q.endpoint i) (Q.endpoint (i+1))) ∧
    (colors i = .green →
      PinnedDistanceYellowInterval (pinnedDistancePrecisionProfile A x)
        (Q.endpoint i) (Q.endpoint (i+1)) ∧
      |(pinnedDistancePrecisionProfile A x (Q.endpoint (i+1)) -
        pinnedDistancePrecisionProfile A x (Q.endpoint i)) -
        ((Q.endpoint (i+1) : ℝ) - (Q.endpoint i : ℝ))| ≤ E)

private def closeScore (P : IntegerProfile) (E : ℝ) (a b : ℕ) : Prop :=
  |((P.value b : ℝ) - (P.value a : ℝ)) - ((b : ℝ) - (a : ℝ))| ≤ E

private noncomputable def roundedColor (P : IntegerProfile) (E : ℝ) (a b : ℕ) :
    StullBootstrapColor := by
  classical
  exact if PinnedDistanceYellowInterval (fun n => (P.value n : ℝ)) a b then
    if closeScore P E a b then .green else .yellow
  else .teal

private noncomputable def intNonYellow (P : IntegerProfile) (E : ℝ) (a b : ℕ) : ℝ :=
  if roundedColor P E a b = .teal then (b : ℝ) - (a : ℝ) else 0

private noncomputable def intGreen (P : IntegerProfile) (E : ℝ) (a b : ℕ) : ℝ :=
  if roundedColor P E a b = .green then (b : ℝ) - (a : ℝ) else 0

private theorem color_valid (P : IntegerProfile) (E : ℝ) {a b : ℕ}
    (hyht : PinnedDistanceYellowInterval (fun n => (P.value n : ℝ)) a b ∨
      PinnedDistanceTealInterval (fun n => (P.value n : ℝ)) a b) :
    (roundedColor P E a b = .yellow →
      PinnedDistanceYellowInterval (fun n => (P.value n : ℝ)) a b) ∧
    (roundedColor P E a b = .teal →
      PinnedDistanceTealInterval (fun n => (P.value n : ℝ)) a b) ∧
    (roundedColor P E a b = .green →
      PinnedDistanceYellowInterval (fun n => (P.value n : ℝ)) a b ∧
      closeScore P E a b) := by
  classical
  by_cases hy : PinnedDistanceYellowInterval (fun n => (P.value n : ℝ)) a b
  · by_cases hg : closeScore P E a b
    · simp [roundedColor, hy, hg]
    · simp [roundedColor, hy, hg]
  · simp [roundedColor, hy, hyht.resolve_left hy]

private theorem intNonYellow_le (P : IntegerProfile) (E : ℝ) {a b : ℕ} (hab : a ≤ b) :
    intNonYellow P E a b ≤ (b : ℝ) - (a : ℝ) := by
  unfold intNonYellow
  split
  · rfl
  · exact sub_nonneg.mpr (by exact_mod_cast hab)

private theorem intGreen_nonneg (P : IntegerProfile) (E : ℝ) {a b : ℕ} (hab : a ≤ b) :
    0 ≤ intGreen P E a b := by
  unfold intGreen
  split
  · exact sub_nonneg.mpr (by exact_mod_cast hab)
  · rfl

private theorem charges_floor (P : IntegerProfile) (E : ℝ) {a b t : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hy : Yellow (interpolate P.value) a b)
    (hclose : Green (interpolate P.value) t a b → closeScore P E ⌊a⌋₊ ⌊b⌋₊) :
    intNonYellow P E ⌊a⌋₊ ⌊b⌋₊ ≤ nonYellow (interpolate P.value) a b ∧
      greenLength (interpolate P.value) t a b ≤ intGreen P E ⌊a⌋₊ ⌊b⌋₊ + 2 := by
  classical
  have hi := pinnedYellow_floor P ha hab hy
  by_cases hg : Green (interpolate P.value) t a b
  · have hc := hclose hg
    simp only [intGreen, intNonYellow, roundedColor, nonYellow, greenLength, hg, hc, hi, hy,
      ite_true, reduceCtorEq, ite_false, le_refl, true_and]
    linarith [Nat.lt_floor_add_one b, Nat.floor_le ha]
  · constructor
    · rw [nonYellow, ite_eq_left hy]
      unfold intNonYellow roundedColor
      rw [ite_eq_left hi]
      split <;> simp
    · rw [greenLength, ite_eq_right hg]
      linarith only [intGreen_nonneg P E (Nat.floor_mono hab.le : ⌊a⌋₊ ≤ ⌊b⌋₊)]

private theorem charges_core (P : IntegerProfile) (E : ℝ) {a b t : ℝ}
    (hb : 0 ≤ b) (hcore : ⌈a⌉₊ ≤ ⌊b⌋₊)
    (hy : ¬ Yellow (interpolate P.value) a b) :
    intNonYellow P E ⌈a⌉₊ ⌊b⌋₊ ≤ nonYellow (interpolate P.value) a b ∧
      greenLength (interpolate P.value) t a b ≤ intGreen P E ⌈a⌉₊ ⌊b⌋₊ + 2 := by
  have hg : ¬ Green (interpolate P.value) t a b := fun h => hy h.1
  rw [nonYellow, ite_eq_right hy, greenLength, ite_eq_right hg]
  constructor
  · linarith [intNonYellow_le P E hcore, Nat.floor_le hb, Nat.le_ceil a]
  · linarith only [intGreen_nonneg P E hcore]

private theorem roundedPiece_colored (P : IntegerProfile) {a b t : ℕ} (hab : a < b)
    (h : MixedRoundedPiece (Admissible (interpolate P.value) (t : ℝ))
      (Yellow (interpolate P.value)) a b) :
    PinnedDistanceYellowInterval (fun n => (P.value n : ℝ)) a b ∨
      PinnedDistanceTealInterval (fun n => (P.value n : ℝ)) a b := by
  rcases h with hu | ⟨c,d,hreal,hy,rfl,rfl,hc,hd⟩ | ⟨c,d,hc,hcd,_,hy,rfl,rfl⟩
  · rw [hu]
    exact pinnedDistanceUnitInterval_colored _ _
  · exact Or.inr (pinnedTeal_inward P ((Nat.cast_nonneg _).trans hd)
      hab.le (hreal.2.resolve_left hy))
  · exact Or.inl (pinnedYellow_floor P hc hcd hy)

namespace RoundingNatChain

private theorem sum_fin {Q : ℕ → ℕ → Prop} {a b n : ℕ}
    (q : NatChain Q a b n) (w : ℕ → ℕ → ℝ) :
    q.sum w = ∑ i : Fin n, w (q.endpoint i.castSucc) (q.endpoint i.succ) := by
  induction q with
  | nil => simp [NatChain.sum]
  | @cons a b c n hab hp q ih =>
    rw [NatChain.sum, Fin.sum_univ_succ, ih]
    simp only [NatChain.endpoint, Fin.castSucc_zero, Fin.cases_zero, Fin.cases_succ,
      NatChain.endpoint_zero, Fin.castSucc_succ]

private def capIndex (n i : ℕ) : Fin (n+1) :=
  ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem capIndex_last (n : ℕ) : capIndex n n = Fin.last n :=
  Fin.ext (min_self n)

private theorem capIndex_castSucc {n : ℕ} (i : Fin n) :
    capIndex n i = i.castSucc := Fin.ext (min_eq_left i.isLt.le)

private theorem capIndex_succ {n : ℕ} (i : Fin n) :
    capIndex n (i+1) = i.succ := Fin.ext (min_eq_left (Nat.succ_le_of_lt i.isLt))

private def castEndpoints {Q : ℕ → ℕ → Prop} {a b x y n : ℕ}
    (h1 : a = x) (h2 : b = y) (q : NatChain Q a b n) : NatChain Q x y n :=
  h1 ▸ h2 ▸ q

private theorem sum_castEndpoints {Q : ℕ → ℕ → Prop} {a b x y n : ℕ}
    (h1 : a = x) (h2 : b = y) (q : NatChain Q a b n) (w : ℕ → ℕ → ℝ) :
    (castEndpoints h1 h2 q).sum w = q.sum w := by
  cases h1
  cases h2
  rfl

private noncomputable def asPartition {Q : ℕ → ℕ → Prop} {r s n M : ℕ}
    (q : NatChain Q 0 r n) (hc : n ≤ M)
    (hw : ∀ i j : ℕ, Q i j → j - i ≤ s) :
    StullPrecisionPartition r s M where
  pieces := n
  endpoint i := q.endpoint (capIndex n i)
  count_le := hc
  left := by simp [capIndex]
  right := by rw [capIndex_last, q.endpoint_last]
  strict i hi := by
    let j : Fin n := ⟨i, hi⟩
    rw [capIndex_castSucc j, capIndex_succ j]
    exact (q.endpoint_pair j).1
  upper i _ := by
    apply (q.endpoint_strictMono.monotone (show capIndex n i ≤ Fin.last n from
        show min i n ≤ n from min_le_right _ _)).trans_eq q.endpoint_last
  width i hi := by
    let j : Fin n := ⟨i, hi⟩
    rw [capIndex_castSucc j, capIndex_succ j]
    exact hw _ _ (q.endpoint_pair j).2

private theorem asPartition_sum {Q : ℕ → ℕ → Prop} {r s n M : ℕ}
    (q : NatChain Q 0 r n) (hc : n ≤ M)
    (hw : ∀ i j : ℕ, Q i j → j - i ≤ s) (w : ℕ → ℕ → ℝ) :
    q.sum w = ∑ i ∈ Finset.range n,
      w ((asPartition q hc hw).endpoint i) ((asPartition q hc hw).endpoint (i+1)) := by
  rw [sum_fin, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (asPartition q hc hw).endpoint i = q.endpoint i.castSucc by
    exact congrArg q.endpoint (capIndex_castSucc i),
    show (asPartition q hc hw).endpoint (i+1) = q.endpoint i.succ by
    exact congrArg q.endpoint (capIndex_succ i)]

end RoundingNatChain

/-- Weighted exact-local-colour rounding with bounded green excess. -/
theorem stullPrecisionPartition_mixed_round
    (A : Set ℕ) (x : PlanePoint) (P : IntegerProfile) (E : ℝ)
    (hprofile : ∀ i, (P.value i : ℝ) = pinnedDistancePrecisionProfile A x i)
    {r t n : ℕ} (ht : 1 ≤ t)
    (p : Chain (Admissible (interpolate P.value) (t : ℝ)) 0 (r : ℝ) n)
    (hclose : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ (r : ℝ) →
      Green (interpolate P.value) (t : ℝ) a b →
      |((P.value ⌊b⌋₊ : ℝ) - (P.value ⌊a⌋₊ : ℝ)) -
        ((⌊b⌋₊ : ℝ) - (⌊a⌋₊ : ℝ))| ≤ E) :
    ∃ Q : StullPrecisionPartition r t (2*n+1), ∃ colors : ℕ → StullBootstrapColor,
      StullRoundingIntervalColors A x Q colors E ∧
      (Q.toBootstrap (stullPrecisionAffineProfile A x) colors).nonYellowLength ≤
        p.sum (nonYellow (interpolate P.value)) + (n : ℝ) ∧
      p.sum (greenLength (interpolate P.value) (t : ℝ)) - 2*(n : ℝ) ≤
        (Q.toBootstrap (stullPrecisionAffineProfile A x) colors).greenLength := by
  classical
  let T := Admissible (interpolate P.value) (t : ℝ)
  let Y := Yellow (interpolate P.value)
  let u := nonYellow (interpolate P.value)
  let v := greenLength (interpolate P.value) (t : ℝ)
  have hw (a b : ℕ) (h : MixedRoundedPiece T Y a b) :
      b - a ≤ t := h.width_le ht (fun _ _ e => e.1)
  obtain ⟨m, hm, q0, hu0, hv0⟩ :=
    (p.roundMixed_weighted (by norm_num) (R := (r : ℝ)) le_rfl
      Y u v
      (intNonYellow P E) (intGreen P E)
      (fun a b hb _ => by dsimp [u]; unfold nonYellow; split <;> linarith)
      (fun a b hb _ => by dsimp [v]; unfold greenLength; split <;> linarith)
      (fun i => by
        have h1 := intNonYellow_le P E (Nat.le_succ i)
        refine ⟨?_, intGreen_nonneg P E (Nat.le_succ i)⟩
        push_cast at h1
        linarith)
      (fun a b ha hab hbr _ hy _ => charges_floor P E ha hab hy (hclose a b ha hab hbr))
      (fun a b ha hab _ hn hcore => charges_core P E (ha.trans hab.le) hcore.le hn))
  have hzero : ⌊(0 : ℝ)⌋₊ = 0 := Nat.floor_zero
  have hrFloor : ⌊(r : ℝ)⌋₊ = r := Nat.floor_natCast r
  let q := RoundingNatChain.castEndpoints hzero hrFloor q0
  have hu : q.sum (intNonYellow P E) ≤ p.sum u + (n : ℝ) :=
    (RoundingNatChain.sum_castEndpoints hzero hrFloor q0 _).trans_le hu0
  have hv : p.sum v - 2*(n : ℝ) ≤ q.sum (intGreen P E) :=
    hv0.trans_eq (RoundingNatChain.sum_castEndpoints hzero hrFloor q0 _).symm
  have hm' : m ≤ 2*n+1 := by omega
  let Q := RoundingNatChain.asPartition q hm' hw
  let colors : ℕ → StullBootstrapColor := fun i => roundedColor P E (Q.endpoint i) (Q.endpoint (i+1))
  refine ⟨Q, colors, ?_, ?_⟩
  · intro i hi
    have him : i < m := hi
    have he := q.endpoint_pair ⟨i,him⟩
    have hcol := color_valid P E (roundedPiece_colored P he.1 he.2)
    unfold closeScore at hcol
    let j : Fin m := ⟨i, him⟩
    have ha : Q.endpoint i = q.endpoint j.castSucc :=
      congrArg q.endpoint (RoundingNatChain.capIndex_castSucc j)
    have hb : Q.endpoint (i+1) = q.endpoint j.succ :=
      congrArg q.endpoint (RoundingNatChain.capIndex_succ j)
    simpa only [colors, ha, hb, hprofile] using hcol
  · have hU := RoundingNatChain.asPartition_sum q hm' hw (intNonYellow P E)
    have hV := RoundingNatChain.asPartition_sum q hm' hw (intGreen P E)
    have hpieces : Q.pieces = m := rfl
    constructor
    · simpa only [StullBootstrapPartition.nonYellowLength, StullBootstrapPartition.nonYellowPart,
        StullBootstrapPartition.length, StullPrecisionPartition.toBootstrap, hpieces, colors, Q, intNonYellow, u]
        using (hU.symm.trans_le hu)
    · simpa only [StullBootstrapPartition.greenLength, StullBootstrapPartition.greenPart,
        StullBootstrapPartition.length, StullPrecisionPartition.toBootstrap, hpieces, colors, Q, intGreen, v]
        using (hv.trans_eq hV)

/-- The bad (yellow-only) excess of a rounded piece ending at or below `r`. -/
private noncomputable def intExcess (P : IntegerProfile) (E : ℝ) (r : ℕ) (a b : ℕ) : ℝ := by
  classical
  exact if b ≤ r ∧ roundedColor P E a b = .yellow then
    ((P.value b : ℝ) - P.value a) - ((b : ℝ) - a) else 0

private theorem intExcess_le (P : IntegerProfile) (E : ℝ) (r : ℕ) (a b : ℕ) (X : ℝ)
    (hX : 0 ≤ X) (h : b ≤ r → ((P.value b : ℝ) - b) - ((P.value a : ℝ) - a) ≤ X) :
    intExcess P E r a b ≤ X := by
  classical
  unfold intExcess
  split
  · next hc => linarith [h hc.1]
  · exact hX

private theorem chain_sum_affine {Q : ℝ → ℝ → Prop} {a b : ℝ} {n : ℕ}
    (p : Chain Q a b n) (w : ℝ → ℝ → ℝ) (c κ : ℝ) :
    p.sum (fun x y => (w x y + c) / κ) = (p.sum w + (n : ℝ) * c) / κ := by
  induction p with
  | nil => simp [Chain.sum]
  | cons _ _ _ ih =>
    simp only [Chain.sum] at ih ⊢
    rw [ih]
    push_cast
    ring

/-- Rounding with the excess weight: the yellow-only excess of the rounded
partition is at most the excess of the real chain plus `3κ` per real piece,
where `κ` bounds the unit steps of the profile below `r`. -/
theorem stullPrecisionPartition_round_excess
    (A : Set ℕ) (x : PlanePoint) (P : IntegerProfile) (E κ : ℝ) (hκ : 1 ≤ κ)
    (hprofile : ∀ i, (P.value i : ℝ) = pinnedDistancePrecisionProfile A x i)
    {r t n M : ℕ} (hM : 2*n+1 ≤ M) (ht : 1 ≤ t)
    (hstep : ∀ i, i < r → (P.value (i+1) : ℝ) - P.value i ≤ κ)
    (p : Chain (Admissible (interpolate P.value) (t : ℝ)) 0 (r : ℝ) n) :
    ∃ Q : StullPrecisionPartition r t M, ∃ colors : ℕ → StullBootstrapColor,
      StullRoundingIntervalColors A x Q colors E ∧
      (Q.toBootstrap (stullPrecisionAffineProfile A x) colors).badExcess ≤
        p.sum (excess (interpolate P.value)) + 3 * κ * n := by
  classical
  have hκ0 : 0 < κ := by linarith
  let f := interpolate P.value
  let T := Admissible f (t : ℝ)
  let Y := Yellow f
  let u : ℝ → ℝ → ℝ := fun a b => (excess f a b + 2 * κ) / κ
  let U : ℕ → ℕ → ℝ := fun i j => intExcess P E r i j / κ
  have hw (a b : ℕ) (h : MixedRoundedPiece T Y a b) :
      b - a ≤ t := h.width_le ht (fun _ _ e => e.1)
  have hexc (a b : ℝ) : 0 ≤ excess f a b := le_max_right _ _
  have hfloorStep (a : ℝ) (ha : 0 ≤ a) (har : ⌊a⌋₊ < r) :
      f a - a ≤ ((P.value ⌊a⌋₊ : ℝ) - ⌊a⌋₊) + κ := by
    have h1 := interpolate_le_ceil P ha
    have h2 : ⌈a⌉₊ ≤ ⌊a⌋₊ + 1 := by
      apply Nat.ceil_le.mpr
      push_cast
      exact (Nat.lt_floor_add_one a).le
    have h3 : (P.value ⌈a⌉₊ : ℝ) ≤ P.value (⌊a⌋₊ + 1) := by exact_mod_cast P.mono h2
    have h4 := hstep _ har
    have h5 : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le ha
    change interpolate P.value a - a ≤ _
    linarith
  have hfloorUp (b : ℝ) (hb : 0 ≤ b) :
      ((P.value ⌊b⌋₊ : ℝ) - ⌊b⌋₊) ≤ (f b - b) + 1 := by
    have h1 := floor_le_interpolate P hb
    have h2 : b < (⌊b⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one b
    change _ ≤ interpolate P.value b - b + 1
    linarith
  have hceilDown (a : ℝ) (ha : 0 ≤ a) :
      (f a - a) - 1 ≤ ((P.value ⌈a⌉₊ : ℝ) - ⌈a⌉₊) := by
    have h1 := interpolate_le_ceil P ha
    have h2 : (⌈a⌉₊ : ℝ) < a + 1 := Nat.ceil_lt_add_one ha
    change interpolate P.value a - a - 1 ≤ _
    linarith
  obtain ⟨m, hm, q0, hu0, _⟩ :=
    (p.roundMixed_weighted (by norm_num) (R := (r : ℝ)) le_rfl
      Y u (fun _ _ => 0) U (fun _ _ => 0)
      (fun a b _ _ => div_nonneg (by linarith [hexc a b]) hκ0.le)
      (fun a b hab _ => by linarith)
      (fun i => by
        refine ⟨?_, le_rfl⟩
        rw [div_le_one hκ0]
        apply intExcess_le P E r i (i+1) κ hκ0.le
        intro hir
        have := hstep i (by omega)
        push_cast
        linarith)
      (fun a b ha hab hbr _ _ hlt => by
        refine ⟨?_, by norm_num⟩
        apply div_le_div_of_nonneg_right _ hκ0.le
        apply intExcess_le P E r _ _ _ (by linarith [hexc a b])
        intro _
        have hb0 : 0 ≤ b := ha.trans hab.le
        have hfr : ⌊b⌋₊ ≤ r := Nat.floor_le_of_le hbr |> fun h => by exact_mod_cast h
        have h1 := hfloorStep a ha (by omega)
        have h2 := hfloorUp b hb0
        have h3 : (f b - b) - (f a - a) ≤ excess f a b := le_max_left _ _
        linarith)
      (fun a b ha hab _ _ hlt => by
        refine ⟨?_, by norm_num⟩
        apply div_le_div_of_nonneg_right _ hκ0.le
        apply intExcess_le P E r _ _ _ (by linarith [hexc a b])
        intro _
        have hb0 : 0 ≤ b := ha.trans hab.le
        have h1 := hceilDown a ha
        have h2 := hfloorUp b hb0
        have h3 : (f b - b) - (f a - a) ≤ excess f a b := le_max_left _ _
        linarith))
  have hzero : ⌊(0 : ℝ)⌋₊ = 0 := Nat.floor_zero
  have hrFloor : ⌊(r : ℝ)⌋₊ = r := Nat.floor_natCast r
  let q := RoundingNatChain.castEndpoints hzero hrFloor q0
  have hu : q.sum U ≤ p.sum u + (n : ℝ) :=
    (RoundingNatChain.sum_castEndpoints hzero hrFloor q0 _).trans_le hu0
  have hm' : m ≤ M := by omega
  let Q := RoundingNatChain.asPartition q hm' hw
  let colors : ℕ → StullBootstrapColor :=
    fun i => roundedColor P E (Q.endpoint i) (Q.endpoint (i+1))
  refine ⟨Q, colors, ?_, ?_⟩
  · intro i hi
    have him : i < m := hi
    have he := q.endpoint_pair ⟨i,him⟩
    have hcol := color_valid P E (roundedPiece_colored P he.1 he.2)
    unfold closeScore at hcol
    let j : Fin m := ⟨i, him⟩
    have ha : Q.endpoint i = q.endpoint j.castSucc :=
      congrArg q.endpoint (RoundingNatChain.capIndex_castSucc j)
    have hb : Q.endpoint (i+1) = q.endpoint j.succ :=
      congrArg q.endpoint (RoundingNatChain.capIndex_succ j)
    simpa only [colors, ha, hb, hprofile] using hcol
  · have hU := RoundingNatChain.asPartition_sum q hm' hw U
    have hpieces : Q.pieces = m := rfl
    have hbad : (Q.toBootstrap (stullPrecisionAffineProfile A x) colors).badExcess =
        ∑ i ∈ Finset.range m, intExcess P E r (Q.endpoint i) (Q.endpoint (i+1)) := by
      unfold StullBootstrapPartition.badExcess
      change ∑ i ∈ Finset.range Q.pieces, _ = _
      rw [hpieces]
      apply Finset.sum_congr rfl
      intro i hi
      have hir : Q.endpoint (i+1) ≤ r := Q.upper (i+1) (by rw [hpieces]; exact Finset.mem_range.mp hi)
      simp only [StullBootstrapPartition.badContribution, StullBootstrapPartition.increment,
        StullBootstrapPartition.length, StullPrecisionPartition.toBootstrap,
        stullPrecisionAffineProfile_nat, intExcess, colors, hir, true_and, ← hprofile]
    have hsumU : q.sum U = (∑ i ∈ Finset.range m,
        intExcess P E r (Q.endpoint i) (Q.endpoint (i+1))) / κ := by
      rw [hU, Finset.sum_div]
    have hsumu : p.sum u = (p.sum (excess f) + (n : ℝ) * (2 * κ)) / κ :=
      chain_sum_affine p (excess f) (2 * κ) κ
    rw [hbad]
    rw [hsumU, hsumu] at hu
    have hrhs : (p.sum (excess f) + (n : ℝ) * (2 * κ)) / κ + (n : ℝ) =
        (p.sum (excess f) + 3 * κ * n) / κ := by
      field_simp
      ring
    rw [hrhs, div_le_div_iff_of_pos_right hκ0] at hu
    exact hu

end Kolmogorov.PointToSet
