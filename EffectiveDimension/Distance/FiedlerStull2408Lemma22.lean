/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakStripCounting
import EffectiveDimension.Distance.PinnedRecoveryComposition
import EffectiveDimension.Distance.PinnedLemma12
import EffectiveDimension.Projections.OracleConditionalRankLength
import EffectiveDimension.Line.CompetingLines

/-!
# Fiedler–Stull (2408.00889), Lemma 22: the trivial bound for distances

`K^{A,x}_{r,r,t}(y | |x - y|, y) ≤ r - t + ε r` for all large `t ≤ r`.

Given `y` to precision `t`, the distance `|x - y|` to precision `r` and the pin
`x` as an oracle, the point `y` lies in the intersection of a ball of radius
`O(2^{-t})` with an annulus of width `O(2^{-r})` around `x`. On the dyadic grid
of mesh `2^{-(r+1)}` this intersection has `O(2^{r-t})` points (rows of the grid
transversal to the radius meet the annulus in boundedly many points), the set
is enumerable relative to `(A, x)`, and the rank of the grid point next to `y`
costs `r - t + O(log r)` bits given the condition.

The statement is for `t` beyond a threshold depending on `|x - y|`, which is how
it is used (on the pieces of a partition of `[R, r]`).
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability
open EffectiveDimension.StullLemma12 (Plane rationalPoint)

noncomputable section

/-! ## Counting grid points in a ball and an annulus -/

private theorem fs22_rows (G : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℤ × ℤ)
    (hf : Function.Injective f) (a c E : ℝ) (y₀ : ℤ) (M N : ℕ) (hc : 0 < c)
    (hM : E / (2 * c) ≤ (M : ℝ))
    (hvert : ∀ Q ∈ G, |(f Q).2 - y₀| ≤ (N : ℤ))
    (hside : ∀ Q ∈ G, c ≤ ((f Q).1 : ℝ) - a)
    (hband : ∀ Q ∈ G, ∀ P ∈ G, (f Q).2 = (f P).2 →
      |(((f Q).1 : ℝ) - a) ^ 2 - (((f P).1 : ℝ) - a) ^ 2| ≤ E) :
    G.card ≤ (2 * M + 1) * (2 * N + 1) := by
  classical
  rw [← Finset.card_image_of_injective G hf]
  apply Cholak.annulus_grid_rows_card_le (G.image f) a c E y₀ M N hc hM
  · intro q hq
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hq
    exact hvert Q hQ
  · intro q hq
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hq
    exact hside Q hQ
  · intro q hq p hp h
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hp
    exact hband Q hQ P hP h

private theorem fs22_floor_row (q : ℤ) (Y R : ℝ) (N : ℕ) (h : |(q : ℝ) - Y| ≤ R)
    (hN : R + 1 ≤ N) : |q - ⌊Y⌋| ≤ (N : ℤ) := by
  have h1 := Int.floor_le Y
  have h2 := Int.lt_floor_add_one Y
  have hr : |((q - ⌊Y⌋ : ℤ) : ℝ)| ≤ (N : ℝ) := by
    push_cast
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]
  have : ((|q - ⌊Y⌋| : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by
    rw [Int.cast_abs]; exact_mod_cast hr
  exact_mod_cast this

private theorem fs22_band_row {A B A' Ps Ws : ℝ} (h1 : |A + B - Ps| ≤ Ws)
    (h2 : |A' + B - Ps| ≤ Ws) : |A - A'| ≤ 2 * Ws := by
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Grid points (in scaled integer coordinates) within `Rs` of `Y` in both
coordinates and within `Ws` of a circle around `X` (in squared distance),
when `|Y - X| = Ds ≥ 4 Rs`, number at most `(2M + 1)(2N + 1)` with
`N ≥ Rs + 1` and `M ≥ 4 Ws / Ds`. -/
theorem fs22_grid_count (G : Finset (ℤ × ℤ)) (X0 X1 Y0 Y1 Ds Rs Ws Ps : ℝ) (M N : ℕ)
    (hDs : 0 < Ds) (hgeom : (Y0 - X0) ^ 2 + (Y1 - X1) ^ 2 = Ds ^ 2) (hRs : Rs ≤ Ds / 4)
    (hN : Rs + 1 ≤ N) (hM : 4 * Ws / Ds ≤ M)
    (hbox : ∀ Q ∈ G, |(Q.1 : ℝ) - Y0| ≤ Rs ∧ |(Q.2 : ℝ) - Y1| ≤ Rs)
    (hband : ∀ Q ∈ G, |((Q.1 : ℝ) - X0) ^ 2 + ((Q.2 : ℝ) - X1) ^ 2 - Ps| ≤ Ws) :
    G.card ≤ (2 * M + 1) * (2 * N + 1) := by
  have hc : 0 < Ds / 4 := by positivity
  have hM' : 2 * Ws / (2 * (Ds / 4)) ≤ (M : ℝ) := by
    have : 2 * Ws / (2 * (Ds / 4)) = 4 * Ws / Ds := by field_simp
    rw [this]; exact hM
  have hsq : ∀ u : ℝ, Ds ^ 2 / 2 ≤ u ^ 2 → Ds / 2 ≤ u ∨ Ds / 2 ≤ -u := by
    intro u hu
    by_contra hne
    push Not at hne
    nlinarith [hne.1, hne.2]
  rcases le_total (Ds ^ 2 / 2) ((Y0 - X0) ^ 2) with h0 | h0
  · -- rows along the second coordinate
    rcases hsq _ h0 with hs | hs
    · apply fs22_rows G id Function.injective_id X0 (Ds / 4) (2 * Ws) ⌊Y1⌋ M N hc hM'
      · intro Q hQ; exact fs22_floor_row _ _ _ _ (hbox Q hQ).2 hN
      · intro Q hQ
        have := abs_le.mp (hbox Q hQ).1
        simp only [id]; linarith [this.1]
      · intro Q hQ P hP h
        simp only [id] at h ⊢
        have hb := hband P hP
        rw [← h] at hb
        exact fs22_band_row (hband Q hQ) hb
    · apply fs22_rows G (fun Q => (-Q.1, Q.2))
        (fun Q P h => by
          simp only [Prod.mk.injEq, neg_inj] at h
          exact Prod.ext h.1 h.2) (-X0) (Ds / 4) (2 * Ws) ⌊Y1⌋ M N hc hM'
      · intro Q hQ; exact fs22_floor_row _ _ _ _ (hbox Q hQ).2 hN
      · intro Q hQ
        have := abs_le.mp (hbox Q hQ).1
        push_cast; linarith [this.2]
      · intro Q hQ P hP h
        simp only at h ⊢
        push_cast
        have e1 : (-(Q.1 : ℝ) - -X0) ^ 2 = ((Q.1 : ℝ) - X0) ^ 2 := by ring
        have e2 : (-(P.1 : ℝ) - -X0) ^ 2 = ((P.1 : ℝ) - X0) ^ 2 := by ring
        rw [e1, e2]
        have hb := hband P hP
        rw [← h] at hb
        exact fs22_band_row (hband Q hQ) hb
  · -- rows along the first coordinate
    have h1 : Ds ^ 2 / 2 ≤ (Y1 - X1) ^ 2 := by linarith
    rcases hsq _ h1 with hs | hs
    · apply fs22_rows G (fun Q => (Q.2, Q.1))
        (fun Q P h => by
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.2 h.1) X1 (Ds / 4) (2 * Ws) ⌊Y0⌋ M N hc hM'
      · intro Q hQ; exact fs22_floor_row _ _ _ _ (hbox Q hQ).1 hN
      · intro Q hQ
        have := abs_le.mp (hbox Q hQ).2
        simp only; linarith [this.1]
      · intro Q hQ P hP h
        simp only at h ⊢
        have hb := hband P hP
        rw [← h] at hb
        have hQ' := hband Q hQ
        rw [add_comm] at hQ' hb
        exact fs22_band_row hQ' hb
    · apply fs22_rows G (fun Q => (-Q.2, Q.1))
        (fun Q P h => by
          simp only [Prod.mk.injEq, neg_inj] at h
          exact Prod.ext h.2 h.1) (-X1) (Ds / 4) (2 * Ws) ⌊Y0⌋ M N hc hM'
      · intro Q hQ; exact fs22_floor_row _ _ _ _ (hbox Q hQ).1 hN
      · intro Q hQ
        have := abs_le.mp (hbox Q hQ).2
        push_cast; linarith [this.2]
      · intro Q hQ P hP h
        simp only at h ⊢
        push_cast
        have e1 : (-(Q.2 : ℝ) - -X1) ^ 2 = ((Q.2 : ℝ) - X1) ^ 2 := by ring
        have e2 : (-(P.2 : ℝ) - -X1) ^ 2 = ((P.2 : ℝ) - X1) ^ 2 := by ring
        rw [e1, e2]
        have hb := hband P hP
        rw [← h] at hb
        have hQ' := hband Q hQ
        rw [add_comm] at hQ' hb
        exact fs22_band_row hQ' hb

/-! ## Plane geometry in coordinates -/

private theorem fs22_dist_sq (z w : Plane) :
    dist z w ^ 2 = (z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private theorem fs22_coord_le (z w : Plane) (i : Fin 2) : |z i - w i| ≤ dist z w := by
  have h := fs22_dist_sq z w
  have hsq : (z i - w i) ^ 2 ≤ dist z w ^ 2 := by
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]; nlinarith [sq_nonneg (z 1 - w 1)]
    · simp only [Fin.mk_one, Fin.isValue]; nlinarith [sq_nonneg (z 0 - w 0)]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq dist_nonneg]
  exact Real.sqrt_le_sqrt hsq

/-! ## Grid points -/

/-- The grid point with integer coordinates `Q` at mesh `2^{-L}`. -/
def fs22GridPt (L : ℕ) (Q : ℤ × ℤ) : Fin 2 → ℚ := ![(Q.1 : ℚ) / 2 ^ L, (Q.2 : ℚ) / 2 ^ L]

/-- Coordinatewise dyadic floor at level `L`. -/
def fs22Snap (L : ℕ) (q : Fin 2 → ℚ) : Fin 2 → ℚ := fun i => rationalDyadicFloor (q i) L

private theorem fs22Snap_eq (L : ℕ) (q : Fin 2 → ℚ) :
    fs22Snap L q = fs22GridPt L (⌊q 0 * 2 ^ L⌋, ⌊q 1 * 2 ^ L⌋) := by
  funext i
  fin_cases i <;> simp [fs22Snap, fs22GridPt, rationalDyadicFloor]

private theorem fs22Snap_gridPt (L : ℕ) (Q : ℤ × ℤ) :
    fs22Snap L (fs22GridPt L Q) = fs22GridPt L Q := by
  have hP : (2 : ℚ) ^ L ≠ 0 := by positivity
  funext i
  fin_cases i <;> simp [fs22Snap, fs22GridPt, rationalDyadicFloor, div_mul_cancel₀ _ hP]

private theorem fs22_gridPt_real (L : ℕ) (Q : ℤ × ℤ) :
    (Q.1 : ℝ) = (2 : ℝ) ^ L * (rationalPoint (fs22GridPt L Q) 0) ∧
      (Q.2 : ℝ) = (2 : ℝ) ^ L * (rationalPoint (fs22GridPt L Q) 1) := by
  have hP : (2 : ℝ) ^ L ≠ 0 := by positivity
  constructor <;> simp [rationalPoint, fs22GridPt] <;> field_simp

/-! ## The enumerable relation -/

/-- The grid level `r + 1` read from the key. -/
def fs22Level (key : BitString) : ℕ := decodeBits (decodeFirst (decodeFirst key)) + 1

/-- The radial search input `(center, distance, r - 12, t - 4)` read from the key. -/
def fs22Input (key : BitString) : StullSearchInput :=
  (stullVectorDecode 2 (decodeSecond (decodeFirst (decodeSecond key))),
    stullVectorDecode 1 (decodeFirst (decodeFirst (decodeSecond key))) 0,
    decodeBits (decodeFirst (decodeFirst key)) - 12,
    decodeBits (decodeSecond (decodeFirst key)) - 4)

/-- Grid points of level `r + 1` accepted by the radial test. -/
def fs22Rel (x : Plane) (key w : BitString) : Prop :=
  w = stullVectorCode 2 (fs22Snap (fs22Level key) (stullVectorDecode 2 w)) ∧
    stullAccept x (fs22Input key) (stullVectorDecode 2 w)

private theorem fs22Level_computable : Computable fs22Level :=
  Computable.succ.comp (decodeBits_computable.comp
    (decodeFirst_computable.comp decodeFirst_computable))

private theorem fs22Input_computable : Computable fs22Input := by
  have h1 : Computable (fun key : BitString =>
      stullVectorDecode 2 (decodeSecond (decodeFirst (decodeSecond key)))) :=
    (stullVectorDecode_computable 2).comp (decodeSecond_computable.comp
      (decodeFirst_computable.comp decodeSecond_computable))
  have h2 : Computable (fun key : BitString =>
      stullVectorDecode 1 (decodeFirst (decodeFirst (decodeSecond key))) 0) :=
    Computable.fin_app.comp ((stullVectorDecode_computable 1).comp (decodeFirst_computable.comp
      (decodeFirst_computable.comp decodeSecond_computable))) (Computable.const 0)
  have h3 : Computable (fun key : BitString => decodeBits (decodeFirst (decodeFirst key)) - 12) :=
    Primrec.nat_sub.to_comp.comp (decodeBits_computable.comp
      (decodeFirst_computable.comp decodeFirst_computable)) (Computable.const 12)
  have h4 : Computable (fun key : BitString => decodeBits (decodeSecond (decodeFirst key)) - 4) :=
    Primrec.nat_sub.to_comp.comp (decodeBits_computable.comp
      (decodeSecond_computable.comp decodeFirst_computable)) (Computable.const 4)
  exact h1.pair (h2.pair (h3.pair h4))

private theorem fs22SnapCode_computable :
    Computable (fun z : BitString × BitString =>
      stullVectorCode 2 (fs22Snap (fs22Level z.1) (stullVectorDecode 2 z.2))) := by
  have hv : Computable (fun z : BitString × BitString =>
      fs22Snap (fs22Level z.1) (stullVectorDecode 2 z.2)) := by
    apply computable_rational_coordinates
    intro i
    have hq : Computable (fun z : BitString × BitString => stullVectorDecode 2 z.2 i) :=
      Computable.fin_app.comp ((stullVectorDecode_computable 2).comp Computable.snd)
        (Computable.const i)
    have h := rationalDyadicFloor_computable.comp (hq.pair (fs22Level_computable.comp Computable.fst))
    exact h.of_eq (fun _ => rfl)
  exact (stullVectorCode_computable 2).comp hv

theorem fs22Rel_uniformlyREIn (A : Set ℕ) (x : Plane) :
    UniformlyREIn (oracleJoin A (pointOracle x)) (fs22Rel x) := by
  unfold UniformlyREIn fs22Rel
  have hEq : IsREIn (oracleJoin A (pointOracle x)) (fun z : BitString × BitString =>
      z.2 = stullVectorCode 2 (fs22Snap (fs22Level z.1) (stullVectorDecode 2 z.2))) := by
    apply isREIn_of_computable_decide
    have heq₂ : Computable (fun p : BitString × BitString => decide (p.1 = p.2)) :=
      (Primrec.eq : PrimrecRel ((· = ·) : BitString → BitString → Prop)).decide.to_comp
    exact (heq₂.comp (Computable.snd.pair fs22SnapCode_computable)).of_eq (fun _ => rfl)
  have hAcc : IsREIn (oracleJoin A (pointOracle x)) (fun z : BitString × BitString =>
      stullAccept x (fs22Input z.1) (stullVectorDecode 2 z.2)) :=
    @IsREIn.comp (BitString × BitString) (StullSearchInput × StullRatPoint) _ _ _
      (fun ap => stullAccept x ap.1 ap.2) (stullAccept_isREIn_pointOracleJoin A x)
      (fun z => (fs22Input z.1, stullVectorDecode 2 z.2))
      ((fs22Input_computable.comp Computable.fst).pair
        ((stullVectorDecode_computable 2).comp Computable.snd)).computableIn
  exact hEq.and hAcc

/-! ## A finite section containing every accepted point -/

/-- A box bound for the integer coordinates of accepted grid points. -/
def fs22Bound (key : BitString) : ℕ :=
  ⌈(|(fs22Input key).1 0| + |(fs22Input key).1 1| + 1) * (2 : ℚ) ^ fs22Level key⌉₊ + 1

open Classical in
/-- Accepted grid points in the box, in integer coordinates. -/
def fs22Grid (x : Plane) (key : BitString) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(fs22Bound key : ℤ)) (fs22Bound key)) ×ˢ
    (Finset.Icc (-(fs22Bound key : ℤ)) (fs22Bound key))).filter
      (fun Q => fs22Rel x key (stullVectorCode 2 (fs22GridPt (fs22Level key) Q)))

/-- The codes of the accepted grid points. -/
def fs22Section (x : Plane) (key : BitString) : Finset BitString :=
  (fs22Grid x key).image (fun Q => stullVectorCode 2 (fs22GridPt (fs22Level key) Q))

private theorem fs22_floor_mem (v V : ℚ) (hv : |v| ≤ V) :
    ⌊v⌋ ∈ Finset.Icc (-((⌈V⌉₊ + 1 : ℕ) : ℤ)) ((⌈V⌉₊ + 1 : ℕ) : ℤ) := by
  have h1 := Int.floor_le v
  have h2 := Int.lt_floor_add_one v
  have hK := Nat.le_ceil V
  have hv' := abs_le.mp hv
  rw [Finset.mem_Icc]
  constructor
  · have : (-(((⌈V⌉₊ + 1 : ℕ) : ℤ)) : ℚ) ≤ (⌊v⌋ : ℚ) := by push_cast; linarith [hv'.1]
    exact_mod_cast this
  · have : (⌊v⌋ : ℚ) ≤ (((⌈V⌉₊ + 1 : ℕ) : ℤ) : ℚ) := by push_cast; linarith [hv'.2]
    exact_mod_cast this

theorem fs22Section_mem (x : Plane) (key z : BitString) (hz : fs22Rel x key z) :
    z ∈ fs22Section x key := by
  classical
  set L := fs22Level key
  set q := stullVectorDecode 2 z
  set c := (fs22Input key).1
  set Q : ℤ × ℤ := (⌊q 0 * 2 ^ L⌋, ⌊q 1 * 2 ^ L⌋)
  have hzQ : z = stullVectorCode 2 (fs22GridPt L Q) := by
    have := hz.1; rwa [fs22Snap_eq] at this
  have hclose : ∀ i : Fin 2, |q i| ≤ |c 0| + |c 1| + 1 := by
    intro i
    have hd := hz.2.1
    have hco := fs22_coord_le (rationalPoint q) (rationalPoint c) i
    have hsd : (stullDyadic (fs22Input key).2.2.2 : ℝ) ≤ 1 := by
      rw [stullDyadic_cast]; exact pow_le_one₀ (by norm_num) (by norm_num)
    have hlt : |((q i : ℚ) : ℝ) - ((c i : ℚ) : ℝ)| < 1 := by
      have : rationalPoint q i - rationalPoint c i = ((q i : ℚ) : ℝ) - ((c i : ℚ) : ℝ) := by
        simp [rationalPoint]
      rw [← this]; linarith
    have hlt' : |q i - c i| < 1 := by exact_mod_cast hlt
    have hci : |c i| ≤ |c 0| + |c 1| := by
      fin_cases i <;> simp
    have := abs_sub_abs_le_abs_sub (q i) (c i)
    linarith
  have hbox : ∀ i : Fin 2, ⌊q i * 2 ^ L⌋ ∈ Finset.Icc (-(fs22Bound key : ℤ)) (fs22Bound key) := by
    intro i
    apply fs22_floor_mem
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ L)]
    exact mul_le_mul_of_nonneg_right (hclose i) (by positivity)
  unfold fs22Section
  rw [Finset.mem_image]
  refine ⟨Q, ?_, hzQ.symm⟩
  unfold fs22Grid
  rw [Finset.mem_filter, Finset.mem_product]
  exact ⟨⟨hbox 0, hbox 1⟩, hzQ ▸ hz⟩

/-! ## Counting accepted grid points -/

private theorem fs22_two_pow_mul_inv (r t : ℕ) (htr : t ≤ r) :
    (2 : ℝ) ^ (r + 1) * (2 : ℝ)⁻¹ ^ t = 2 * (2 : ℝ) ^ (r - t) := by
  have : r + 1 = (r - t) + t + 1 := by omega
  rw [this, pow_add, pow_add, inv_pow]
  field_simp

private theorem fs22_dyadic_ball (t : ℕ) (ht : 4 ≤ t) :
    (stullDyadic (t - 4) : ℝ) / 8 = 2 * (2 : ℝ)⁻¹ ^ t := by
  rw [stullDyadic_cast]
  have : t = (t - 4) + 4 := by omega
  rw [this, pow_add, Nat.add_sub_cancel]
  norm_num
  ring

private theorem fs22_dyadic_band (r : ℕ) (hr : 12 ≤ r) :
    (stullDyadic (r - 12 + 12) : ℝ) = (2 : ℝ)⁻¹ ^ r := by
  rw [stullDyadic_cast, Nat.sub_add_cancel hr]

/-- Accepted grid points of level `r + 1` for the input `(c, ρ, r - 12, t - 4)`,
when `c` is `2^{-t}`-close to `y`, `ρ` is `2^{-r}`-close to `|x - y|` and
`12 · 2^{-t} ≤ |x - y|`, number fewer than `2^{r - t + 13}`. -/
theorem fs22_card_lt (x y : Plane) (r t : ℕ) (c : Fin 2 → ℚ) (ρ : ℚ)
    (ht : 12 ≤ t) (htr : t ≤ r) (hd : 12 * (2 : ℝ)⁻¹ ^ t ≤ dist x y)
    (hc : dist (rationalPoint c) y < (2 : ℝ)⁻¹ ^ t)
    (hρ : |(ρ : ℝ) - dist x y| < (2 : ℝ)⁻¹ ^ r)
    (G : Finset (ℤ × ℤ))
    (hG : ∀ Q ∈ G, stullAccept x (c, ρ, r - 12, t - 4) (fs22GridPt (r + 1) Q)) :
    G.card < 2 ^ (r - t + 13) := by
  set S : ℝ := (2 : ℝ) ^ (r + 1)
  set u : ℝ := (2 : ℝ)⁻¹ ^ t
  set h : ℝ := (2 : ℝ)⁻¹ ^ r
  set d : ℝ := dist x y
  have hS : 0 < S := by positivity
  have hu : 0 < u := by positivity
  have hh : 0 < h := by positivity
  have hSh : S * h = 2 := by
    have := fs22_two_pow_mul_inv r r le_rfl
    rw [Nat.sub_self, pow_zero, mul_one] at this
    exact this
  have hSu : S * u = 2 * (2 : ℝ) ^ (r - t) := fs22_two_pow_mul_inv r t htr
  have hhu : h ≤ u := pow_le_pow_of_le_one (by norm_num) (by norm_num) htr
  have hd0 : 0 < d := by linarith
  have hhd : h ≤ d := by linarith
  have hm1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r - t) := one_le_pow₀ (by norm_num)
  have hu4 : (stullDyadic (t - 4) : ℝ) / 8 = 2 * u := fs22_dyadic_ball t (by omega)
  have hr12 : (stullDyadic (r - 12 + 12) : ℝ) = h := fs22_dyadic_band r (by omega)
  have hcount := fs22_grid_count G (S * x 0) (S * x 1) (S * y 0) (S * y 1) (S * d)
    (S * (3 * u)) (S ^ 2 * (4 * h) * (2 * d + 4 * h)) (S ^ 2 * d ^ 2) 192 (7 * 2 ^ (r - t))
    (by positivity)
    (by
      have := fs22_dist_sq x y
      have h2 : (S * y 0 - S * x 0) ^ 2 + (S * y 1 - S * x 1) ^ 2 =
          S ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by ring
      rw [h2, ← this]; ring)
    (by nlinarith)
    (by push_cast; nlinarith)
    (by
      rw [div_le_iff₀ (by positivity)]
      have e : 4 * (S ^ 2 * (4 * h) * (2 * d + 4 * h)) = S * (32 * (2 * d + 4 * h)) := by
        have : S ^ 2 * (4 * h) = 4 * S * (S * h) := by ring
        rw [this, hSh]; ring
      rw [e]
      have : 32 * (2 * d + 4 * h) ≤ 192 * d := by linarith
      have := mul_le_mul_of_nonneg_left this hS.le
      push_cast; linarith)
    (by
      intro Q hQ
      obtain ⟨hball, _⟩ := hG Q hQ
      simp only at hball
      rw [hu4] at hball
      have hpy : dist (rationalPoint (fs22GridPt (r + 1) Q)) y < 3 * u := by
        have := dist_triangle (rationalPoint (fs22GridPt (r + 1) Q)) (rationalPoint c) y
        linarith
      obtain ⟨e1, e2⟩ := fs22_gridPt_real (r + 1) Q
      have c0 := fs22_coord_le (rationalPoint (fs22GridPt (r + 1) Q)) y 0
      have c1 := fs22_coord_le (rationalPoint (fs22GridPt (r + 1) Q)) y 1
      constructor
      · rw [e1, ← mul_sub, abs_mul, abs_of_pos hS]
        exact mul_le_mul_of_nonneg_left (by linarith) hS.le
      · rw [e2, ← mul_sub, abs_mul, abs_of_pos hS]
        exact mul_le_mul_of_nonneg_left (by linarith) hS.le)
    (by
      intro Q hQ
      obtain ⟨_, hband⟩ := hG Q hQ
      simp only at hband
      rw [hr12] at hband
      set p := rationalPoint (fs22GridPt (r + 1) Q)
      obtain ⟨e1, e2⟩ := fs22_gridPt_real (r + 1) Q
      have hsq := fs22_dist_sq x p
      have hexp : ((Q.1 : ℝ) - S * x 0) ^ 2 + ((Q.2 : ℝ) - S * x 1) ^ 2 - S ^ 2 * d ^ 2 =
          S ^ 2 * (dist x p ^ 2 - d ^ 2) := by
        rw [e1, e2, hsq]; ring
      rw [hexp, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < S ^ 2), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hed : |dist x p - d| < 4 * h := by
        have := abs_sub_le (dist x p) (ρ : ℝ) d
        linarith
      have hfac : dist x p ^ 2 - d ^ 2 = (dist x p - d) * (dist x p + d) := by ring
      rw [hfac, abs_mul]
      have hpos : 0 ≤ dist x p + d := by positivity
      rw [abs_of_nonneg hpos]
      have hle : dist x p + d ≤ 2 * d + 4 * h := by
        have := (abs_lt.mp hed).2; linarith
      exact mul_le_mul hed.le hle hpos (by positivity))
  have hlt : (2 * 192 + 1) * (2 * (7 * 2 ^ (r - t)) + 1) < 2 ^ (r - t + 13) := by
    rw [pow_add]
    have : 1 ≤ 2 ^ (r - t) := Nat.one_le_two_pow
    omega
  exact lt_of_le_of_lt hcount hlt

/-! ## Lemma 22 -/

private theorem fs22_scalar_dist (k : ℕ) (d : ℝ) :
    dist ((euclideanPresentation 1).ι k) (stullScalarPoint d) =
      |(stullRationalCenter 1 k 0 : ℝ) - d| := by
  rw [stullRationalCenter_ι, EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg,
    Real.dist_eq]
  simp [stullScalarPoint]

private theorem fs22_key (r t : ℕ) (c : Fin 2 → ℚ) (ρv : Fin 1 → ℚ) (σ : BitString) :
    fs22Level (pairCode (pairCode (natBits r) (natBits t))
        (pairCode (pairCode (stullVectorCode 1 ρv) (stullVectorCode 2 c)) σ)) = r + 1 ∧
      fs22Input (pairCode (pairCode (natBits r) (natBits t))
        (pairCode (pairCode (stullVectorCode 1 ρv) (stullVectorCode 2 c)) σ)) =
        (c, ρv 0, r - 12, t - 4) := by
  simp [fs22Level, fs22Input, decodeFirst_pairCode, decodeSecond_pairCode, natBits,
    decodeBits_natBits]

/-- The grid point of level `r + 1` below `y` is within `2^{-r}` of `y`. -/
private theorem fs22_snap_close (y : Plane) (r : ℕ) :
    dist (rationalPoint (fs22GridPt (r + 1) (⌊y 0 * (2 : ℝ) ^ (r + 1)⌋, ⌊y 1 * (2 : ℝ) ^ (r + 1)⌋)))
      y < (2 : ℝ)⁻¹ ^ r := by
  set L := r + 1
  set p := rationalPoint (fs22GridPt L (⌊y 0 * (2 : ℝ) ^ L⌋, ⌊y 1 * (2 : ℝ) ^ L⌋))
  obtain ⟨e1, e2⟩ := fs22_gridPt_real L (⌊y 0 * (2 : ℝ) ^ L⌋, ⌊y 1 * (2 : ℝ) ^ L⌋)
  simp only at e1 e2
  set S : ℝ := (2 : ℝ) ^ L
  set h1 : ℝ := (2 : ℝ)⁻¹ ^ L
  have hS : 0 < S := by positivity
  have hh1 : 0 < h1 := by positivity
  have hSh : S * h1 = 1 := by
    simp only [S, h1]; rw [inv_pow, mul_inv_cancel₀ (by positivity)]
  have hr2 : (2 : ℝ)⁻¹ ^ r = 2 * h1 := by simp only [h1, L, pow_succ]; ring
  have f0 := Int.floor_le (y 0 * S)
  have g0 := Int.lt_floor_add_one (y 0 * S)
  have f1 := Int.floor_le (y 1 * S)
  have g1 := Int.lt_floor_add_one (y 1 * S)
  rw [e1] at f0 g0
  rw [e2] at f1 g1
  have a0 : 0 ≤ y 0 - p 0 ∧ y 0 - p 0 < h1 := by
    constructor <;> nlinarith
  have a1 : 0 ≤ y 1 - p 1 ∧ y 1 - p 1 < h1 := by
    constructor <;> nlinarith
  have hsq := fs22_dist_sq p y
  have hlt : dist p y ^ 2 < ((2 : ℝ)⁻¹ ^ r) ^ 2 := by
    rw [hsq, hr2]
    nlinarith [a0.1, a0.2, a1.1, a1.2]
  have := abs_lt_of_sq_lt_sq hlt (by positivity)
  rwa [abs_of_nonneg dist_nonneg] at this

/-- **Fiedler–Stull (2408.00889), Lemma 22.** With the pin `x` in the oracle,
`y` at precision `r` costs at most `r - t + ε r` bits given `|x - y|` at
precision `r` and `y` at precision `t`, for all `t ≤ r` beyond a threshold
(depending on `|x - y|` and `ε`). -/
theorem fiedlerStull2408_lemma22 (A : Set ℕ) (x y : Plane) (hxy : x ≠ y) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ R : ℕ, ∀ t r : ℕ, R ≤ t → t ≤ r →
      stullThreePrecisionComplexity (oracleJoin A (pointOracle x)) y (dist x y) r r t [] ≤
        (⌊((r : ℝ) - t) + ε * r⌋₊ : ℕ) := by
  have hd0 : 0 < dist x y := dist_pos.mpr hxy
  obtain ⟨C, hC, hcode⟩ := exists_oraclePrefixComplexityNat_le_conditional_short_rank
    (oracleJoin A (pointOracle x)) (fs22Rel x) (fs22Rel_uniformlyREIn A x)
  obtain ⟨R₁, hR₁⟩ := eventually_logarithmic_precision_bound (C + 30) ε hε
  obtain ⟨R₂, hR₂⟩ := exists_pow_lt_of_lt_one (show 0 < dist x y / 12 by positivity)
    (show (2 : ℝ)⁻¹ < 1 by norm_num)
  refine ⟨max (max R₁ R₂) 12, ?_⟩
  intro t r ht htr
  have ht12 : 12 ≤ t := le_trans (le_max_right _ _) ht
  have htR₂ : R₂ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have hrR₁ : R₁ ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (ht.trans htr)
  have hu : 12 * (2 : ℝ)⁻¹ ^ t ≤ dist x y := by
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) htR₂
    linarith
  unfold stullThreePrecisionComplexity
  refine iSup₂_le fun j hj => iSup₂_le fun k hk => ?_
  have hc : dist (rationalPoint (stullRationalCenter 2 j)) y < (2 : ℝ)⁻¹ ^ t := by
    have := hj; rw [stullRationalCenter_ι] at this; exact this
  have hρ : |((stullRationalCenter 1 k 0 : ℚ) : ℝ) - dist x y| < (2 : ℝ)⁻¹ ^ r := by
    have := hk; rw [fs22_scalar_dist] at this; exact this
  rw [stullRationalCenter_code 1 k, stullRationalCenter_code 2 j]
  set c := stullRationalCenter 2 j
  set ρv := stullRationalCenter 1 k
  set qs := fs22GridPt (r + 1) (⌊y 0 * (2 : ℝ) ^ (r + 1)⌋, ⌊y 1 * (2 : ℝ) ^ (r + 1)⌋)
  set w := stullVectorCode 2 qs
  set s := pairCode (natBits r) (natBits t)
  set v := pairCode (pairCode (stullVectorCode 1 ρv) (stullVectorCode 2 c)) ([] : BitString)
  have hLev : fs22Level (pairCode s v) = r + 1 := (fs22_key r t c ρv []).1
  have hInp : fs22Input (pairCode s v) = (c, ρv 0, r - 12, t - 4) := (fs22_key r t c ρv []).2
  have hqy : dist (rationalPoint qs) y < (2 : ℝ)⁻¹ ^ r := fs22_snap_close y r
  have hrt : (2 : ℝ)⁻¹ ^ r ≤ (2 : ℝ)⁻¹ ^ t := pow_le_pow_of_le_one (by norm_num) (by norm_num) htr
  have hw : fs22Rel x (pairCode s v) w := by
    refine ⟨?_, ?_⟩
    · rw [hLev]
      simp only [w, stullVectorDecode_code, qs, fs22Snap_gridPt]
    · rw [hInp]
      simp only [w, stullVectorDecode_code]
      refine ⟨?_, ?_⟩
      · simp only
        rw [fs22_dyadic_ball t (by omega)]
        have := dist_triangle (rationalPoint qs) y (rationalPoint c)
        rw [dist_comm y] at this
        linarith
      · simp only
        rw [fs22_dyadic_band r (by omega)]
        have h1 : |dist x (rationalPoint qs) - dist x y| ≤ dist (rationalPoint qs) y := by
          rw [dist_comm x, dist_comm x]; exact abs_dist_sub_le _ _ _
        have h2 := abs_sub_le (dist x (rationalPoint qs)) (dist x y) ((ρv 0 : ℚ) : ℝ)
        rw [abs_sub_comm (dist x y)] at h2
        have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ r := by positivity
        linarith
  have hcard : (fs22Section x (pairCode s v)).card < 2 ^ (r - t + 13) := by
    classical
    refine lt_of_le_of_lt Finset.card_image_le ?_
    apply fs22_card_lt x y r t c (ρv 0) ht12 htr hu hc hρ
    intro Q hQ
    unfold fs22Grid at hQ
    have hR := (Finset.mem_filter.mp hQ).2.2
    rw [hInp, hLev, stullVectorDecode_code] at hR
    exact hR
  have hK := hcode s v w hw (r - t + 13) (fs22Section x) (fs22Section_mem x) hcard
  refine iInf₂_le_of_le (decodeBits w) ?_ ?_
  · rw [stullRationalCenter_explicit_ι]
    exact hqy
  · rw [stullRationalCenter_explicit_code]
    -- the length of the key header
    set ℓ := (natBits r).length
    have hℓt : (natBits t).length ≤ ℓ := by
      simp only [ℓ, natBits]
      rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
      exact Nat.size_le_size htr
    have hℓr : ℓ ≤ r := by
      simp only [ℓ, natBits]
      rw [Nat.size_eq_bits_len]
      exact Nat.size_le.mpr Nat.lt_two_pow_self
    have hs : s.length ≤ 3 * ℓ + 1 := by
      simp only [s, length_pairCode]; omega
    set Lg := Real.logb 2 ((r : ℝ) + 2)
    have hLg0 : 0 ≤ Lg := Real.logb_nonneg (by norm_num) (by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)])
    have hℓLg : (ℓ : ℝ) ≤ Lg + 1 := by
      have h := length_bits_le_logb_add_one r
      have hm : Real.logb 2 ((r : ℝ) + 1) ≤ Lg :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      simp only [ℓ, natBits]
      linarith
    have hsR : (s.length : ℝ) ≤ 3 * (ℓ : ℝ) + 1 := by exact_mod_cast hs
    have hℓrR : (ℓ : ℝ) ≤ r := by exact_mod_cast hℓr
    have hJ : (((r - t + 13 : ℕ)) : ℝ) = (r : ℝ) - t + 13 := by
      rw [Nat.cast_add, Nat.cast_sub htr]; norm_num
    have hlog : Real.logb 2 ((((r - t + 13 : ℕ)) : ℝ) + 2 * (s.length : ℝ) + 2) ≤ 4 + Lg := by
      have h16 : Real.logb 2 (16 * ((r : ℝ) + 2)) = 4 + Lg := by
        rw [Real.logb_mul (by norm_num) (by positivity)]
        have : Real.logb 2 (16 : ℝ) = 4 := by
          rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]
          norm_num
        rw [this]
      rw [← h16]
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      rw [hJ]
      have : (t : ℝ) ≥ 0 := Nat.cast_nonneg t
      linarith
    have hreal : (oraclePrefixComplexityNat (oracleJoin A (pointOracle x)) w v : ℝ) ≤
        ((r : ℝ) - t) + ε * r := by
      have hb : (C + 30) * Lg + (C + 30) ≤ ε * r := hR₁ r hrR₁
      rw [hJ] at hlog
      have hmul : 8 * Lg ≤ (C + 30) * Lg := mul_le_mul_of_nonneg_right (by linarith) hLg0
      rw [hJ] at hK
      linarith
    have hfl := Nat.le_floor hreal
    exact_mod_cast hfl

end

end Kolmogorov.PointToSet
