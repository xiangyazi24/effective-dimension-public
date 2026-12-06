/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Data.Rat.Denumerable
import Mathlib.Computability.Primrec.List
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import KolmogorovMathlib.Foundation.NatEncoding
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval

namespace EffectiveDimension.StullLemma12

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem round_bound (z : ℝ) :
    |(⌊z + 1 / 2⌋ : ℤ) - z| ≤ 1 / 2 := by
  apply abs_le.mpr
  constructor
  · have := Int.lt_floor_add_one (z + 1 / 2)
    linarith
  · have := Int.floor_le (z + 1 / 2)
    linarith

theorem round_range (z : ℝ) (k : ℕ) (hz : |z| < k) :
    ⌊z + 1 / 2⌋ ∈ Finset.Icc (-(k : ℤ)) k := by
  have hz := abs_lt.mp hz
  have h := abs_le.mp (round_bound z)
  simp only [Finset.mem_Icc]
  constructor <;> by_contra! hn
  · have hc : (⌊z + 1 / 2⌋ : ℤ) + 1 ≤ -(k : ℤ) := by omega
    have hc' := (Int.cast_le (R := ℝ)).mpr hc
    push_cast at hc'
    linarith
  · have hc : (k : ℤ) + 1 ≤ ⌊z + 1 / 2⌋ := by omega
    have hc' := (Int.cast_le (R := ℝ)).mpr hc
    push_cast at hc'
    linarith

theorem scaled_enclosure {h R : ℝ} (hR : 0 < R) (hh : h ≤ R / 8192)
    {z p c y : Plane} (hz : dist z p < 4 * h)
    (hp : dist p c < R / 8) (hc : dist c y < R / 64) :
    dist z y < R := by
  have h1 := dist_triangle z p y
  have h2 := dist_triangle p c y
  linarith

theorem witness_in_search_cell {h R : ℝ} (hR : 0 < R) (hh : h ≤ R / 8192)
    {p c y : Plane} (hp : dist p y < h) (hc : dist c y < R / 64) :
    dist p c < R / 8 := by
  have := dist_triangle p y c
  rw [dist_comm y c] at this
  linarith


/-- Exact finite square menu, independent of the center and the scale. -/
def squareMenu (k : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(k : ℤ)) k)

theorem squareMenu_card (k : ℕ) : (squareMenu k).card = (2 * k + 1)^2 := by
  rw [squareMenu, Fintype.card_piFinset_const]
  have h : (Finset.Icc (-(k : ℤ)) k).card = 2 * k + 1 := by
    rw [Int.card_Icc]
    omega
  rw [h]

/-- This coordinate formula preserves rational centers when the scale is rational. -/
noncomputable def shifted (q : Plane) (δ : ℝ) (j : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 (fun i => q i + δ * j i)

theorem planar_offset (q y : Plane) (δ : ℝ) (k : ℕ) (hδ : 0 < δ)
    (hq : dist q y < δ * k) :
    ∃ j ∈ squareMenu k, dist (shifted q δ j) y < δ := by
  let j : Fin 2 → ℤ := fun i => ⌊(y i - q i) / δ + 1 / 2⌋
  have hr (i : Fin 2) := abs_le.mp (round_bound ((y i - q i) / δ))
  refine ⟨j, ?_, ?_⟩
  · rw [squareMenu, Fintype.mem_piFinset]
    intro i
    apply round_range
    rw [abs_div, abs_of_pos hδ, div_lt_iff₀ hδ, mul_comm]
    have h := PiLp.dist_apply_le q y i
    rw [Real.dist_eq, abs_sub_comm] at h
    exact h.trans_lt hq
  · have he (i : Fin 2) : |shifted q δ j i - y i| ≤ δ / 2 := by
      apply abs_le.mpr
      change -(δ / 2) ≤ q i + δ * (j i : ℝ) - y i ∧
        q i + δ * (j i : ℝ) - y i ≤ δ / 2
      obtain ⟨hl, hu⟩ := hr i
      have hl' := mul_le_mul_of_nonneg_left hl hδ.le
      have hu' := mul_le_mul_of_nonneg_left hu hδ.le
      change -(1 / 2) ≤ (j i : ℝ) - (y i - q i) / δ at hl
      change (j i : ℝ) - (y i - q i) / δ ≤ 1 / 2 at hu
      change δ * (-(1 / 2)) ≤ δ * ((j i : ℝ) - (y i - q i) / δ) at hl'
      change δ * ((j i : ℝ) - (y i - q i) / δ) ≤ δ * (1 / 2) at hu'
      rw [mul_sub, mul_div_cancel₀ _ hδ.ne'] at hl' hu'
      constructor <;> linarith
    have h2 := EuclideanSpace.dist_sq_eq (shifted q δ j) y
    rw [Fin.sum_univ_two] at h2
    simp only [Real.dist_eq] at h2
    have hb (i : Fin 2) := (sq_le_sq₀ (abs_nonneg (shifted q δ j i - y i))
      (div_nonneg hδ.le (by norm_num))).2 (he i)
    by_contra! hf
    have hf2 := (sq_le_sq₀ hδ.le dist_nonneg).2 hf
    nlinarith [hb 0, hb 1, sq_pos_of_pos hδ]


theorem spatial_menu (q y : Plane) (R : ℝ) (hR : 0 < R)
    (hq : dist q y < R) :
    ∃ j ∈ squareMenu 64, dist (shifted q (R / 64) j) y < R / 64 := by
  apply planar_offset q y (R / 64) 64 (by positivity)
  norm_num
  linarith

theorem scalar_menu (v d h : ℝ) (hh : 0 < h) (hv : |v - d| < 4096 * h) :
    ∃ j ∈ Finset.Icc (-8193 : ℤ) 8193, |(v + j * (h / 2)) - d| ≤ h / 4 := by
  let u := (d - v) / (h / 2)
  let j := ⌊u + 1 / 2⌋
  have hh' : 0 < h / 2 := by positivity
  have hu : |u| < (8193 : ℕ) := by
    dsimp [u]
    rw [abs_div, abs_of_pos hh', div_lt_iff₀ hh', abs_sub_comm]
    linarith
  refine ⟨j, round_range u 8193 hu, ?_⟩
  have he : (v + (j : ℝ) * (h / 2)) - d = (h / 2) * ((j : ℝ) - u) := by
    dsimp [u]
    rw [mul_sub, mul_div_cancel₀ _ hh'.ne']
    ring
  rw [he, abs_mul, abs_of_pos hh']
  have hm := mul_le_mul_of_nonneg_left (round_bound u) hh'.le
  linarith

theorem dyadic_scale_ratio {t r : ℕ} (htr : t < r) :
    ((2 : ℝ) ^ (r + 12))⁻¹ ≤ ((2 : ℝ) ^ t)⁻¹ / 8192 := by
  have hpow : (2 : ℝ) ^ (t + 13) ≤ (2 : ℝ) ^ (r + 12) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hsmall : ((2 : ℝ) ^ (r + 12))⁻¹ ≤ ((2 : ℝ) ^ (t + 13))⁻¹ :=
    inv_anti₀ (by positivity) hpow
  convert hsmall using 1
  rw [pow_add]
  norm_num
  ring

theorem local_grid (p y : Plane) (m : ℕ) (s : ℝ) (hs : 0 < s)
    (hpy : dist p y < (2 : ℝ)^m * 2 * s) :
    ∃ j ∈ squareMenu (2^(m+5)+2), dist (shifted p (s / 16) j) y < s := by
  have hδ : 0 < s / 16 := by positivity
  have hpc : dist p y < s / 16 * ((2^(m+5)+2 : ℕ) : ℝ) := by
    push_cast
    rw [pow_add]
    norm_num
    nlinarith
  obtain ⟨j, hm, hj⟩ := planar_offset p y (s / 16) _ hδ hpc
  exact ⟨j, hm, hj.trans (by linarith)⟩

theorem local_grid_card (m : ℕ) :
    (squareMenu (2^(m+5)+2)).card < 2^(2*m+16) := by
  rw [squareMenu_card]
  have hpow : 0 < 2^m := by positivity
  have hb : 2 * (2^(m+5)+2) + 1 < 2^m * 256 := by
    rw [pow_add]
    norm_num
    omega
  have hsq := Nat.pow_lt_pow_left hb (by decide : 2 ≠ 0)
  calc
    _ < (2^m * 256)^2 := hsq
    _ = ((2 : ℕ)^(m+8))^2 := by rw [pow_add]; norm_num
    _ = _ := by rw [← pow_mul]; congr 1; omega


/-- Rational embedding used by the finite menus. -/
noncomputable def rationalPoint (q : Fin 2 → ℚ) : Plane := WithLp.toLp 2 (fun i => (q i : ℝ))

/-- This offset operation is purely rational; evaluating it does not require `y`. -/
def rationalShift (q : Fin 2 → ℚ) (δ : ℚ) (j : Fin 2 → ℤ) (i : Fin 2) : ℚ :=
  q i + δ * j i

theorem rationalShift_spec (q : Fin 2 → ℚ) (δ : ℚ) (j : Fin 2 → ℤ) :
    rationalPoint (rationalShift q δ j) = shifted (rationalPoint q) (δ : ℝ) j := by
  apply WithLp.ofLp_injective
  funext i
  change ((q i + δ * (j i : ℚ) : ℚ) : ℝ) = (q i : ℝ) + (δ : ℝ) * (j i : ℝ)
  push_cast
  rfl


/-- The local grid at scale 4096 h: a point within 4096 h of y has a menu shift within h of y. -/
theorem local_grid_scale_4096 (p y : Plane) (h : ℝ) (hh : 0 < h)
    (hpy : dist p y < 4096 * h) :
    ∃ j ∈ squareMenu (2^(11+5)+2), dist (shifted p (h / 16) j) y < h := by
  apply local_grid p y 11 h hh
  norm_num
  exact hpy

theorem radial_witness {x p y : Plane} {v h : ℝ} (hh : 0 < h)
    (hp : dist p y < h) (hv : |v - dist x y| ≤ h / 4) :
    |dist x p - v| < 3 * h := by
  have h1 := dist_triangle x p y
  have h2 := dist_triangle x y p
  rw [dist_comm y p] at h2
  have hv := abs_le.mp hv
  apply abs_lt.mpr
  constructor <;> linarith

theorem radial_first_hit {x p y : Plane} {v h : ℝ} (hh : 0 < h)
    (hp : |dist x p - v| < 3 * h) (hv : |v - dist x y| ≤ h / 4) :
    |dist x p - dist x y| < 4 * h := by
  have hp := abs_lt.mp hp
  have hv := abs_le.mp hv
  apply abs_lt.mpr
  constructor <;> linarith


/-- Row-major bounded grid-offset decoding from one natural index. -/
def menuAt (k u : ℕ) (i : Fin 2) : ℤ :=
  (if i = 0 then (u / (2*k+1) : ℕ) else u % (2*k+1) : ℕ) - (k : ℤ)

/-- Every actual point in the menu has an index below the exact square extent. -/
theorem menuAt_surj (k : ℕ) {j : Fin 2 → ℤ} (hj : j ∈ squareMenu k) :
    ∃ u : ℕ, u < (2*k+1)^2 ∧ menuAt k u = j := by
  have hj' (i : Fin 2) := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hj i)
  let A := (j 0 + k).toNat
  let B := (j 1 + k).toNat
  let d := 2*k+1
  have hA : A < d := by have := hj' 0; dsimp [A, d]; omega
  have hB : B < d := by have := hj' 1; dsimp [B, d]; omega
  have hd : 0 < d := by dsimp [d]; omega
  let u := B + d*A
  refine ⟨u, ?_, ?_⟩
  · have hm := Nat.mul_le_mul_left d (show A+1 ≤ d by omega)
    change B + d * A < d^2
    rw [pow_two]
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega
  · have hu_div : u / d = A := by simp [u, Nat.add_mul_div_left, hd, Nat.div_eq_of_lt hB]
    have hu_mod : u % d = B := by simp [u, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hB]
    funext i
    fin_cases i
    · change (u / d : ℕ) - (k : ℤ) = j 0
      rw [hu_div]
      have := hj' 0
      dsimp [A]
      omega
    · change (u % d : ℕ) - (k : ℤ) = j 1
      rw [hu_mod]
      have := hj' 1
      dsimp [B]
      omega


/-- A short binary index suffices to decode a nearby rational grid point. -/
theorem rational_local_grid_index (p : Fin 2 → ℚ) (y : Plane) (m : ℕ) (s : ℚ)
    (hs : 0 < s) (hpy : dist (rationalPoint p) y < (2 : ℝ)^m * 2 * (s : ℝ)) :
    ∃ u : ℕ, u < 2^(2*m+16) ∧
      dist (rationalPoint (rationalShift p (s / 16) (menuAt (2^(m+5)+2) u))) y < (s : ℝ) := by
  have hs' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  obtain ⟨j, hmem, hj⟩ := local_grid (rationalPoint p) y m (s : ℝ) hs' hpy
  obtain ⟨u, hu, hdecode⟩ := menuAt_surj _ hmem
  have hcard := local_grid_card m
  rw [squareMenu_card] at hcard
  refine ⟨u, hu.trans hcard, ?_⟩
  rw [rationalShift_spec, hdecode]
  push_cast
  exact hj

end EffectiveDimension.StullLemma12



/-! Computable rational offsets for the finite grids in Stull, Lemma 12. -/

namespace Kolmogorov.PointToSet

open EffectiveDimension.StullLemma12 (menuAt rationalShift)
open scoped Computability ENNReal

noncomputable def stullRadius (p : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ p
private theorem stullRadius_pos (p : ℕ) : 0 < stullRadius p := by
  unfold stullRadius
  positivity

def stullVectorCode (d : ℕ) (q : Fin d → ℚ) : List Bool :=
  Nat.bits (@Encodable.encode (Fin d → ℚ) (@Primcodable.toEncodable _ _) q)

/-- The rational finite vector decoded from a bit string, with the zero
vector returned for malformed strings. See Lutz–Lutz (2018), Section 4. -/
def stullVectorDecode (d : ℕ) (s : List Bool) : Fin d → ℚ :=
  (@Encodable.decode (Fin d → ℚ) (@Primcodable.toEncodable _ _) (decodeBits s)).getD
    (fun _ => 0)

/-- Encoded rational vectors decode to the vectors they represent.
See Lutz–Lutz (2018), Section 4. -/
@[simp] theorem stullVectorDecode_code
    (d : ℕ) (q : Fin d → ℚ) :
    stullVectorDecode d (stullVectorCode d q) = q := by
  have hbits (t : ℕ) : decodeBits (Nat.bits t) = t := decodeBits_natBits t
  simp only [stullVectorDecode, stullVectorCode,
    hbits, Encodable.encodek, Option.getD_some]

/-- Rational finite-vector encoding is computable in the vector.
See Lutz–Lutz (2018), Section 4. -/
theorem stullVectorCode_computable (d : ℕ) :
    Computable (stullVectorCode d) := by
  have henc : Computable (fun q : Fin d → ℚ =>
      @Encodable.encode (Fin d → ℚ) (@Primcodable.toEncodable _ _) q) :=
    Computable.encode
  exact natBits_computable.comp henc

/-- Rational finite-vector decoding is computable in the code.
See Lutz–Lutz (2018), Section 4. -/
theorem stullVectorDecode_computable (d : ℕ) :
    Computable (stullVectorDecode d) := by
  have hdec : Computable (fun k : ℕ =>
      @Encodable.decode (Fin d → ℚ) (@Primcodable.toEncodable _ _) k) :=
    Computable.decode
  exact Computable.option_getD
    (hdec.comp decodeBits_computable)
    (Computable.const (fun _ => (0 : ℚ)))

theorem stullDyadicUnit_computable :
    Computable (fun r : ℕ => ((2 : ℚ) ^ r)⁻¹) := by
  have h : Computable
      (fun r : ℕ => (1 : ℚ) / ((2 ^ r : ℕ) : ℚ)) :=
    computable_of_num_den
      (N := fun _ : ℕ => (1 : ℤ))
      (D := fun r : ℕ => 2 ^ r)
      (Computable.const 1) comp_pow
      (fun r => pow_pos (by norm_num : 0 < (2 : ℕ)) r)
      (fun _ => rfl)
  exact h.of_eq (fun r => by simp [one_div, Nat.cast_pow])


theorem stullMenuAt_computable (i : Fin 2) :
    Computable (fun z : ℕ × ℕ => menuAt z.1 z.2 i) := by
  have hd : Computable (fun z : ℕ × ℕ => 2 * z.1 + 1) :=
    Computable₂.comp Primrec.nat_add.to_comp
      (Computable₂.comp Primrec.nat_mul.to_comp (Computable.const 2) Computable.fst)
      (Computable.const 1)
  have hk : Computable (fun z : ℕ × ℕ => (z.1 : ℤ)) :=
    ComputableReals.primrec_natCastInt.to_comp.comp Computable.fst
  by_cases hi : i = 0
  · have hq := Computable₂.comp Primrec.nat_div.to_comp Computable.snd hd
    have hq' := ComputableReals.primrec_natCastInt.to_comp.comp hq
    have h := Computable₂.comp primrec_intSub.to_comp hq' hk
    exact h.of_eq fun z => by simp [menuAt, hi]
  · have hq := Computable₂.comp Primrec.nat_mod.to_comp Computable.snd hd
    have hq' := ComputableReals.primrec_natCastInt.to_comp.comp hq
    have h := Computable₂.comp primrec_intSub.to_comp hq' hk
    exact h.of_eq fun z => by simp [menuAt, hi]

private theorem stullCastIntRat_computable :
    Computable (fun (z : ℤ) => (z : ℚ)) := by
  have h := computable_of_num_den (f := fun z : ℤ => (z : ℚ))
    (N := id) (D := fun _ => (1 : ℕ)) Computable.id (Computable.const 1)
    (fun _ => by decide) (fun _ => by simp)
  exact h

/-- Apply a ranked offset at the prescribed dyadic mesh to a canonical rational
point code. The size parameter and rank are ordinary machine inputs. -/
def stullDyadicOffsetCode (s : List Bool) (meshExp k u : ℕ) : List Bool :=
  stullVectorCode 2
    (rationalShift (stullVectorDecode 2 s)
      ((2 : ℚ) ^ meshExp)⁻¹ (menuAt k u))

abbrev StullOffsetInput := ((List Bool × ℕ) × ℕ) × ℕ

theorem stullDyadicOffsetCode_computable :
    Computable (fun z : StullOffsetInput =>
      stullDyadicOffsetCode z.1.1.1 z.1.1.2 z.1.2 z.2) := by
  have hs : Computable (fun z : StullOffsetInput =>
      stullVectorDecode 2 z.1.1.1) :=
    (stullVectorDecode_computable 2).comp
      (Computable.fst.comp (Computable.fst.comp Computable.fst))
  have hr : Computable (fun z : StullOffsetInput => z.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hm := stullDyadicUnit_computable.comp hr
  have hk : Computable (fun z : StullOffsetInput => z.1.2) :=
    Computable.snd.comp Computable.fst
  have hc (i : Fin 2) : Computable (fun z : StullOffsetInput =>
      rationalShift (stullVectorDecode 2 z.1.1.1)
        ((2 : ℚ) ^ z.1.1.2)⁻¹ (menuAt z.1.2 z.2) i) := by
    have hb := Computable.fin_app.comp hs (Computable.const i)
    have hji := (stullMenuAt_computable i).comp (hk.pair Computable.snd)
    have hj := stullCastIntRat_computable.comp hji
    have hmul := computable₂_ratMul.comp hm hj
    have hadd := computable₂_ratAdd.comp hb hmul
    exact hadd.of_eq fun _ => by simp only [rationalShift, id_eq]
  have hv := Computable.vector_ofFn hc
  have h := Primrec.vector_get'.to_comp.comp hv
  have hvector : Computable (fun z : StullOffsetInput =>
      rationalShift (stullVectorDecode 2 z.1.1.1)
        ((2 : ℚ) ^ z.1.1.2)⁻¹ (menuAt z.1.2 z.2)) :=
    h.of_eq (fun z => by funext i; simp only [List.Vector.get_ofFn])
  have hout := (stullVectorCode_computable 2).comp hvector
  exact hout.of_eq fun _ => by simp only [stullDyadicOffsetCode]

/-- Fixed 12-step refinement; the additional four bits set the grid mesh. -/
def stullLiftCode (s : List Bool) (r u : ℕ) :=
  stullDyadicOffsetCode s (r+16) (2^(11+5)+2) u

theorem stullLiftCode_computable :
    Computable (fun z : (List Bool × ℕ) × ℕ => stullLiftCode z.1.1 z.1.2 z.2) := by
  have hr : Computable (fun z : (List Bool × ℕ) × ℕ => z.1.2) :=
    Computable.snd.comp Computable.fst
  have harg := Computable₂.comp Primrec.nat_add.to_comp hr (Computable.const 16)
  have hfirst := (Computable.fst.comp Computable.fst).pair harg
  have hsk := hfirst.pair (Computable.const (2^(11+5)+2 : ℕ))
  have h := stullDyadicOffsetCode_computable.comp (hsk.pair Computable.snd)
  exact h.of_eq fun _ => by simp only [stullLiftCode]



private theorem stullRadius_shift (r : ℕ) :
    stullRadius r = 4096 * stullRadius (r+12) := by
  rw [stullRadius, stullRadius, pow_add]
  norm_num
  ring

private theorem stullMesh_shift (r : ℕ) :
    ((2 : ℚ)^(r+12))⁻¹ / 16 = ((2 : ℚ)^(r+16))⁻¹ := by
  rw [show r + 16 = (r+12)+4 by omega, pow_add, mul_inv]
  norm_num
  ring

/-- A nearby rational point is decoded by a fixed-size index from any coarse
rational center; the center need not be a canonical grid point. -/
theorem stullLiftCode_witness (q : Fin 2 → ℚ) (z : EuclideanSpace ℝ (Fin 2))
    (r : ℕ) (hq : dist (EffectiveDimension.StullLemma12.rationalPoint q) z < stullRadius r) :
    ∃ u < 2^38, ∃ p : Fin 2 → ℚ,
      stullLiftCode (stullVectorCode 2 q) r u =
        stullVectorCode 2 p ∧
      dist (EffectiveDimension.StullLemma12.rationalPoint p) z < stullRadius (r+12) := by
  let h : ℚ := ((2 : ℚ)^(r+12))⁻¹
  have hh : 0 < h := by dsimp [h]; positivity
  have hcast : (h : ℝ) = stullRadius (r+12) := by
    simp [h, stullRadius, inv_pow]
  have hd : dist (EffectiveDimension.StullLemma12.rationalPoint q) z <
      (2 : ℝ)^11 * 2 * (h : ℝ) := by
    rw [hcast]
    norm_num
    rw [← stullRadius_shift]
    exact hq
  obtain ⟨u, hu, hclose⟩ := EffectiveDimension.StullLemma12.rational_local_grid_index
    q z 11 h hh hd
  let p := rationalShift q (h/16) (menuAt (2^(11+5)+2) u)
  refine ⟨u, hu, p, ?_, ?_⟩
  · simp only [stullLiftCode, stullDyadicOffsetCode, stullVectorDecode_code, p]
    rw [show h / 16 = ((2 : ℚ)^(r+16))⁻¹ from stullMesh_shift r]
  · rw [← hcast]
    exact hclose

private theorem stullPlanarRank (q y : EuclideanSpace ℝ (Fin 2))
    (δ : ℝ) (k : ℕ) (hδ : 0 < δ) (h : dist q y < δ * k) :
    ∃ u < (2*k+1)^2,
      dist (EffectiveDimension.StullLemma12.shifted q δ (menuAt k u)) y < δ := by
  obtain ⟨j, hj, hj'⟩ := EffectiveDimension.StullLemma12.planar_offset q y δ k hδ h
  obtain ⟨u, hu, hdu⟩ := EffectiveDimension.StullLemma12.menuAt_surj k (j := j) hj
  exact ⟨u, hu, hdu.symm ▸ hj'⟩

/-- The rational center of the smaller search ball is obtained from the
original spatial condition by a bounded index into the square menu. -/
theorem stullSpatialCode_witness (q : Fin 2 → ℚ) (y : EuclideanSpace ℝ (Fin 2))
    (t : ℕ) (hq : dist (EffectiveDimension.StullLemma12.rationalPoint q) y < stullRadius t) :
    ∃ u < 129^2, ∃ c : Fin 2 → ℚ,
      stullDyadicOffsetCode (stullVectorCode 2 q) (t+6) 64 u =
        stullVectorCode 2 c ∧
      dist (EffectiveDimension.StullLemma12.rationalPoint c) y < stullRadius t / 64 := by
  let δ : ℚ := ((2 : ℚ)^(t+6))⁻¹
  have hδ : (δ : ℝ) = stullRadius t / 64 := by
    simp only [δ, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat]
    rw [pow_add, mul_inv, stullRadius, inv_pow]
    norm_num
    ring
  have hpos : 0 < stullRadius t / 64 := div_pos (stullRadius_pos t) (by norm_num)
  have hq' : dist (EffectiveDimension.StullLemma12.rationalPoint q) y < stullRadius t / 64 * (64 : ℕ) := by
    norm_num
    linarith
  obtain ⟨u, hu, hnear⟩ := stullPlanarRank (EffectiveDimension.StullLemma12.rationalPoint q) y
    (stullRadius t / 64) 64 hpos hq'
  let c := rationalShift q δ (menuAt 64 u)
  refine ⟨u, hu, c, ?_, ?_⟩
  · simp only [stullDyadicOffsetCode, stullVectorDecode_code, c, δ]
  · rw [show c = rationalShift q δ (menuAt 64 u) from rfl,
      EffectiveDimension.StullLemma12.rationalShift_spec, hδ]
    exact hnear

/-- Apply the finite scalar-radius menu to a rational distance condition. -/
def stullScalarOffset (v : ℚ) (r u : ℕ) : ℚ :=
  v + (((u : ℤ) - 8193 : ℤ) : ℚ) * ((2 : ℚ) ^ (r+13))⁻¹

theorem stullScalarOffset_computable :
    Computable (fun z : (ℚ × ℕ) × ℕ => stullScalarOffset z.1.1 z.1.2 z.2) := by
  have hu : Computable (fun z : (ℚ × ℕ) × ℕ => (z.2 : ℤ)) :=
    ComputableReals.primrec_natCastInt.to_comp.comp Computable.snd
  have hj := Computable₂.comp primrec_intSub.to_comp hu (Computable.const 8193)
  have hq := stullCastIntRat_computable.comp hj
  have hr : Computable (fun z : (ℚ × ℕ) × ℕ => z.1.2 + 13) :=
    Computable₂.comp Primrec.nat_add.to_comp (Computable.snd.comp Computable.fst)
      (Computable.const 13)
  have hp := stullDyadicUnit_computable.comp hr
  have hm := computable₂_ratMul.comp hq hp
  have h := computable₂_ratAdd.comp (Computable.fst.comp Computable.fst) hm
  exact h.of_eq fun _ => by simp only [stullScalarOffset]

theorem stullScalarOffset_witness (v : ℚ) (d : ℝ) (r : ℕ)
    (hv : |(v : ℝ) - d| < stullRadius r) :
    ∃ u < 16387, |(stullScalarOffset v r u : ℝ) - d| ≤ stullRadius (r+12) / 4 := by
  rw [stullRadius_shift] at hv
  obtain ⟨j, hj, hclose⟩ := EffectiveDimension.StullLemma12.scalar_menu
    (v : ℝ) d (stullRadius (r+12)) (stullRadius_pos _) hv
  have hb := Finset.mem_Icc.mp hj
  let u := (j+8193).toNat
  have hju : (u : ℤ) - 8193 = j := by dsimp [u]; omega
  have hu : u < 16387 := by dsimp [u]; omega
  refine ⟨u, hu, ?_⟩
  have hm : (((2 : ℚ)^(r+13))⁻¹ : ℝ) = stullRadius (r+12) / 2 := by
    simp only [Rat.cast_ofNat]
    rw [show r + 13 = (r+12)+1 by omega, pow_add, mul_inv, stullRadius, inv_pow]
    norm_num
    ring
  unfold stullScalarOffset
  push_cast
  rw [show (u : ℝ) - 8193 = (j : ℝ) by exact_mod_cast hju]
  -- The cast of the dyadic mesh is the same positive real scale.
  simp only [Rat.cast_ofNat] at hm
  rw [hm]
  simpa only [mul_comm (j : ℝ)] using hclose


/-- Canonical rational code of a point in the local grid from the first-hit
output, the precision, the missing-scale index, and the cell index. -/
def stullLocalGridCode (s : List Bool) (r m u : ℕ) : List Bool :=
  stullDyadicOffsetCode s (r+4) (2^(m+5)+2) u

theorem stullLocalGridCode_computable :
    Computable (fun z : StullOffsetInput =>
      stullLocalGridCode z.1.1.1 z.1.1.2 z.1.2 z.2) := by
  have hr : Computable (fun z : StullOffsetInput => z.1.1.2 + 4) :=
    Computable₂.comp Primrec.nat_add.to_comp
      (Computable.snd.comp (Computable.fst.comp Computable.fst))
      (Computable.const 4)
  have hm : Computable (fun z : StullOffsetInput => z.1.2 + 5) :=
    Computable₂.comp Primrec.nat_add.to_comp
      (Computable.snd.comp Computable.fst) (Computable.const 5)
  have hk := Computable₂.comp Primrec.nat_add.to_comp (comp_pow.comp hm) (Computable.const 2)
  have hs := (Computable.fst.comp (Computable.fst.comp Computable.fst)).pair hr
  have h := stullDyadicOffsetCode_computable.comp ((hs.pair hk).pair Computable.snd)
  exact h.of_eq fun _ => by simp only [stullLocalGridCode]

theorem stullLocalGridCode_witness (q : Fin 2 → ℚ) (y : EuclideanSpace ℝ (Fin 2))
    (r m : ℕ) (hq : dist (EffectiveDimension.StullLemma12.rationalPoint q) y <
      (2 : ℝ)^m * 2 * stullRadius r) :
    ∃ u < 2^(2*m+16), ∃ p : Fin 2 → ℚ,
      stullLocalGridCode (stullVectorCode 2 q) r m u =
        stullVectorCode 2 p ∧
      dist (EffectiveDimension.StullLemma12.rationalPoint p) y < stullRadius r := by
  let h : ℚ := ((2 : ℚ)^r)⁻¹
  have hh : 0 < h := by dsimp [h]; positivity
  have hcast : (h : ℝ) = stullRadius r := by simp [h, stullRadius, inv_pow]
  have hd : dist (EffectiveDimension.StullLemma12.rationalPoint q) y <
      (2 : ℝ)^m * 2 * (h : ℝ) := by
    rw [hcast]
    exact hq
  obtain ⟨u, hu, hclose⟩ := EffectiveDimension.StullLemma12.rational_local_grid_index
    q y m h hh hd
  let p := rationalShift q (h/16) (menuAt (2^(m+5)+2) u)
  refine ⟨u, hu, p, ?_, ?_⟩
  · have hmesh : h / 16 = ((2 : ℚ)^(r+4))⁻¹ := by
      dsimp [h]
      rw [pow_add, mul_inv]
      norm_num
      ring
    simp only [stullLocalGridCode, stullDyadicOffsetCode, stullVectorDecode_code, p]
    rw [hmesh]
  · rw [← hcast]
    exact hclose

end Kolmogorov.PointToSet
