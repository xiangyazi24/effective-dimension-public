/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.LineIncidenceNormalize

namespace Kolmogorov.PointToSet
open scoped Computability
noncomputable section

/-- The left endpoint of the coarse dyadic slope interval.
Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7, (14). -/
def fwCoarseSlope (k : ℕ) (ell : PlanePoint) : ℝ :=
  (FrostmanDyadic.coord k ell 0 : ℝ) / (2 : ℝ)^k

/-- The signed vertical strip address after subtracting the coarse slope.
Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7, (14). -/
def fwStrip (k : ℕ) (x ell : PlanePoint) : ℤ :=
  ⌊(2 : ℝ)^k * (x 1 - fwCoarseSlope k ell * x 0)⌋

/-- The point in the slope-suffix chart, obtained by horizontal contraction
and vertical strip normalization, contraction and translation.
Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7, (14). -/
def fwSuffixPoint (k : ℕ) (x ell : PlanePoint) : PlanePoint :=
  lineParameters (x 0/4)
    (((2 : ℝ)^k * (x 1-fwCoarseSlope k ell*x 0) -
      (fwStrip k x ell : ℝ))/4 + 1/2)

/-- Graph parameters in the same slope-suffix chart as the transformed point.
Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7, (14). -/
def fwSuffixLine (k : ℕ) (x ell : PlanePoint) : PlanePoint :=
  lineParameters ((2 : ℝ)^k*(ell 0-fwCoarseSlope k ell))
    (((2 : ℝ)^k*ell 1 - (fwStrip k x ell : ℝ))/4 + 1/2)

/-- The floor of the strip coordinate evaluated at the lower-left level-`n`
grid representative `X / 2^n` with coarse slope `P / 2^k`. The signed
integer quotient implements this floor, including for negative numerators.
The map is total; the uniform approximation to `fwStrip k x ell` is for
`k ≤ n`, `InUnitSquare x`, `InUnitSquare ell`, `X = FrostmanDyadic.coord n x`
and `P = FrostmanDyadic.coord k ell 0`. On these inputs the strip-address
error is at most two, by `fw_suffix_strip_and_point_offsets`.
Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7, (14). -/
def fwStripApprox (n k : ℕ) (X : DyadicCellCode) (P : ℤ) : ℤ :=
  ((2 : ℤ)^k * X 1 - P*X 0) / (2 : ℤ)^n

/-- For `k ≤ n`, the rounded signed level-`(n-k)` grid approximation is
obtained by applying the affine chart with coarse slope `P / 2^k` and
signed strip `J` to the lower-left level-`n` grid representative `X / 2^n`.
The uniform error bound applies when `k ≤ n`, both `x` and `ell` lie in
the half-open unit square, `X = FrostmanDyadic.coord n x`,
`P = FrostmanDyadic.coord k ell 0`, and `J = fwStrip k x ell`.
For those data, `fw_suffix_strip_and_point_offsets` bounds the error in
each signed coordinate by four. This total signed arithmetic map does not
enforce normalization on arbitrary inputs; on the intended domain above its
output is normalized at level n-k.
Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7, (14). -/
def fwSuffixPointApprox (n k : ℕ) (X : DyadicCellCode)
    (P J : ℤ) : DyadicCellCode :=
  ![X 0 / (2 : ℤ)^(k+2),
    ((2 : ℤ)^k*X 1-P*X 0-J*(2 : ℤ)^n+(2 : ℤ)^(n+1)) /
      (2 : ℤ)^(k+2)]

/-- Signed arithmetic for the level-`(n-k)` line address, with floor
division in the intercept coordinate. For `k ≤ n`, normalized `x` and
`ell`, the genuine level-`n` line address `L = FrostmanDyadic.coord n ell`,
`P = FrostmanDyadic.coord k ell 0`, and the common signed strip
`J = fwStrip k x ell`, the result is exactly the address of
`fwSuffixLine k x ell` at level `n-k`, by `fw_suffix_line_addresses`.
The map is total even for `n < k`, when natural subtraction truncates,
but the stated suffix interpretation is for `k ≤ n`. Exactness here is
an identity of signed addresses, not a normalization guarantee; the
unit-square conclusion for the transformed line follows from the
incidence and unit-square hypotheses of `fw_suffix_chart_unit`.
Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7, (14). -/
def fwSuffixLineAddr (n k : ℕ) (L : DyadicCellCode)
    (P J : ℤ) : DyadicCellCode :=
  ![L 0-P*(2 : ℤ)^(n-k),
    (L 1-J*(2 : ℤ)^(n-k)+(2 : ℤ)^(n-k+1))/4]

/-- Apply the inverse affine point map with supplied coarse slope
`P / 2^k` and signed strip `J` to the lower-left level-`j` grid
representative `Y / 2^j`, then take the coordinatewise level-`j` floors.
This is a signed integer address, not an exact inverse of finite-address
rounding. It can have a negative coordinate even when `Y` is the address
of an actual transformed point in the unit square. To recover the original
normalized point address for genuine chart data, the bounded signed
correction guaranteed by `fw_suffix_inverse_point_offset` must be applied
before naturalizing the coordinates.
Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7, (14). -/
def fwSuffixInversePointApprox (j k : ℕ) (Y : DyadicCellCode)
    (P J : ℤ) : DyadicCellCode :=
  ![4*Y 0,
    (4*P*Y 0+4*Y 1+(J-2)*(2 : ℤ)^j)/(2 : ℤ)^k]

private theorem coord_floor_bounds (n : ℕ) (z : PlanePoint) (i : Fin 2) :
    (FrostmanDyadic.coord n z i : ℝ) ≤ z i * (2 : ℝ)^n ∧
      z i * (2 : ℝ)^n < (FrostmanDyadic.coord n z i : ℝ) + 1 := by
  rw [coord_eq_floor_mul]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

private theorem normalized_coord_floor_bounds (n : ℕ) (z : PlanePoint)
    (hz : InUnitSquare z) (i : Fin 2) :
    ((FrostmanDyadic.coord n z i).toNat : ℝ) ≤ z i * (2 : ℝ)^n ∧
      z i * (2 : ℝ)^n < ((FrostmanDyadic.coord n z i).toNat : ℝ) + 1 := by
  have hc : ((FrostmanDyadic.coord n z i).toNat : ℝ) =
      (FrostmanDyadic.coord n z i : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (coord_normalized_of_unit hz n i).1
  rw [hc]
  exact coord_floor_bounds n z i

private theorem floor_offset_bound {a b : ℝ} {d : ℤ}
    (h : |a-b| ≤ (d : ℝ)) : |⌊a⌋-⌊b⌋| ≤ d := by
  rw [abs_le] at h ⊢
  have ha₀ := Int.floor_le a
  have ha₁ := Int.lt_floor_add_one a
  have hb₀ := Int.floor_le b
  have hb₁ := Int.lt_floor_add_one b
  have hlo : ((-d-1 : ℤ) : ℝ) < ((⌊a⌋-⌊b⌋ : ℤ) : ℝ) := by
    push_cast
    linarith only [ha₁, hb₀, h.1]
  have hhi : ((⌊a⌋-⌊b⌋ : ℤ) : ℝ) < ((d+1 : ℤ) : ℝ) := by
    push_cast
    linarith only [ha₀, hb₁, h.2]
  have hlo' : -d-1 < ⌊a⌋-⌊b⌋ := by exact_mod_cast hlo
  have hhi' : ⌊a⌋-⌊b⌋ < d+1 := by exact_mod_cast hhi
  constructor <;> omega

private theorem floor_quotient_offset {a : ℝ} {p q d : ℤ}
    (hq : 0 ≤ q) (h : |a - (p : ℝ)/(q : ℝ)| ≤ (d : ℝ)) :
    |⌊a⌋ - p/q| ≤ d := by
  have he : ⌊(p : ℝ)/(q : ℝ)⌋ = p/q := by
    rw [Int.floor_div_cast_of_nonneg hq, Int.floor_intCast]
  rw [← he]
  exact floor_offset_bound h

private theorem coarse_slope_scaled (k : ℕ) (ell : PlanePoint) :
    (2 : ℝ)^k * fwCoarseSlope k ell =
      (FrostmanDyadic.coord k ell 0 : ℝ) := by
  unfold fwCoarseSlope
  field_simp [show (2 : ℝ)^k ≠ 0 by positivity]

private theorem coarse_slope_unit (k : ℕ) (ell : PlanePoint)
    (hl : InUnitSquare ell) :
    0 ≤ fwCoarseSlope k ell ∧ fwCoarseSlope k ell < 1 := by
  have h := coord_normalized_of_unit hl k 0
  have h₀ : 0 ≤ (FrostmanDyadic.coord k ell 0 : ℝ) := by
    exact_mod_cast h.1
  have h₁ : (FrostmanDyadic.coord k ell 0 : ℝ) < (2 : ℝ)^k := by
    exact_mod_cast h.2
  unfold fwCoarseSlope
  refine ⟨div_nonneg h₀ (by positivity), ?_⟩
  apply (div_lt_iff₀ (by positivity : 0 < (2 : ℝ)^k)).2
  simpa only [one_mul] using h₁

private theorem unit_product_bounds {a b : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    0 ≤ a*b ∧ a*b ≤ 1 := by
  refine ⟨mul_nonneg ha₀ hb₀, ?_⟩
  calc
    a*b ≤ 1*b := mul_le_mul_of_nonneg_right ha₁ hb₀
    _ ≤ 1 := by simpa only [one_mul] using hb₁

private theorem strip_address_bounds (k : ℕ) (x ell : PlanePoint)
    (hx : InUnitSquare x) (hl : InUnitSquare ell) :
    -(2 : ℤ)^k ≤ fwStrip k x ell ∧ fwStrip k x ell < (2 : ℤ)^k := by
  have ha := coarse_slope_unit k ell hl
  have hp := unit_product_bounds ha.1 ha.2.le (hx 0).1 (hx 0).2.le
  have hlow : -1 ≤ x 1-fwCoarseSlope k ell*x 0 :=
    by linarith only [(hx 1).1, hp.2]
  have hhigh : x 1-fwCoarseSlope k ell*x 0 < 1 :=
    by linarith only [(hx 1).2, hp.1]
  have hpow : 0 < (2 : ℝ)^k := by positivity
  unfold fwStrip
  constructor
  · apply Int.le_floor.mpr
    push_cast
    have h := mul_le_mul_of_nonneg_left hlow hpow.le
    linarith only [h]
  · apply Int.floor_lt.mpr
    push_cast
    have h := mul_lt_mul_of_pos_left hhigh hpow
    simpa only [mul_one] using h

/-- For an original point `x` and graph parameters `ell` already in the
half-open unit square `[0,1)²`, with `x` incident to the graph
`x 1 = ell 0 * x 0 + ell 1`, the suffix chart preserves incidence and keeps
both transformed points in the half-open unit square. This is not a
normalization theorem for arbitrary planar inputs. The signed strip lies
in the integer interval `[-2^k, 2^k)`, which contains exactly `2^(k+1)`
integers.
Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7, (14). -/
theorem fw_suffix_chart_unit
    (k : ℕ) (x ell : PlanePoint)
    (hx : InUnitSquare x) (hl : InUnitSquare ell)
    (hi : x 1 = ell 0 * x 0 + ell 1) :
    InUnitSquare (fwSuffixPoint k x ell) ∧
    InUnitSquare (fwSuffixLine k x ell) ∧
    (fwSuffixPoint k x ell) 1 =
      (fwSuffixLine k x ell) 0*(fwSuffixPoint k x ell) 0 +
        (fwSuffixLine k x ell) 1 ∧
    -(2 : ℤ)^k ≤ fwStrip k x ell ∧ fwStrip k x ell < (2 : ℤ)^k := by
  have hs := coord_floor_bounds k ell 0
  have hscale := coarse_slope_scaled k ell
  have hfrac : 0 ≤ (2 : ℝ)^k*(ell 0-fwCoarseSlope k ell) ∧
      (2 : ℝ)^k*(ell 0-fwCoarseSlope k ell) < 1 := by
    rw [mul_sub, hscale]
    constructor <;> linarith only [hs.1, hs.2]
  let v : ℝ := (2 : ℝ)^k * (x 1-fwCoarseSlope k ell*x 0)
  have hstrip : 0 ≤ v-(fwStrip k x ell : ℝ) ∧
      v-(fwStrip k x ell : ℝ) < 1 := by
    change 0 ≤ v-(⌊v⌋ : ℤ) ∧ v-(⌊v⌋ : ℤ) < 1
    constructor <;> linarith only [Int.floor_le v, Int.lt_floor_add_one v]
  have hX₀ : 0 ≤ (fwSuffixPoint k x ell) 0 ∧
      (fwSuffixPoint k x ell) 0 < 1/4 := by
    simp only [fwSuffixPoint, lineParameters_zero]
    constructor <;> linarith only [(hx 0).1, (hx 0).2]
  have hX₁ : 1/2 ≤ (fwSuffixPoint k x ell) 1 ∧
      (fwSuffixPoint k x ell) 1 < 3/4 := by
    simp only [fwSuffixPoint, lineParameters_one]
    change 1/2 ≤ (v-(fwStrip k x ell : ℝ))/4+1/2 ∧
      (v-(fwStrip k x ell : ℝ))/4+1/2 < 3/4
    constructor <;> linarith only [hstrip.1, hstrip.2]
  have hL₀ : 0 ≤ (fwSuffixLine k x ell) 0 ∧
      (fwSuffixLine k x ell) 0 < 1 := by
    simpa only [fwSuffixLine, lineParameters_zero] using hfrac
  have hinc : (fwSuffixPoint k x ell) 1 =
      (fwSuffixLine k x ell) 0*(fwSuffixPoint k x ell) 0 +
        (fwSuffixLine k x ell) 1 := by
    simp only [fwSuffixPoint, fwSuffixLine, lineParameters_zero, lineParameters_one]
    rw [hi]; ring
  have hprod₀ : 0 ≤ (fwSuffixLine k x ell) 0*(fwSuffixPoint k x ell) 0 :=
    mul_nonneg hL₀.1 hX₀.1
  have hprod₁ : (fwSuffixLine k x ell) 0*(fwSuffixPoint k x ell) 0 ≤ 1/4 := by
    calc
      _ ≤ 1*(fwSuffixPoint k x ell) 0 :=
        mul_le_mul_of_nonneg_right hL₀.2.le hX₀.1
      _ ≤ 1/4 := by simpa only [one_mul] using hX₀.2.le
  have hL₁ : 0 ≤ (fwSuffixLine k x ell) 1 ∧ (fwSuffixLine k x ell) 1 < 1 := by
    constructor <;> linarith only [hinc, hprod₀, hprod₁, hX₁.1, hX₁.2]
  refine ⟨?_, ?_, hinc, strip_address_bounds k x ell hx hl⟩
  · intro i
    fin_cases i
    · change 0 ≤ (fwSuffixPoint k x ell) 0 ∧ (fwSuffixPoint k x ell) 0 < 1
      exact ⟨hX₀.1, hX₀.2.trans (by norm_num)⟩
    · change 0 ≤ (fwSuffixPoint k x ell) 1 ∧ (fwSuffixPoint k x ell) 1 < 1
      exact ⟨(by norm_num : (0 : ℝ) ≤ 1/2).trans hX₁.1,
        hX₁.2.trans (by norm_num)⟩
  · intro i
    fin_cases i
    · exact hL₀
    · exact hL₁

/-- The fine point address and coarse slope address locate the signed strip
within two integers, and determine each transformed point address within
four integers once the strip is supplied. Thus strip recovery requires
only bounded correction advice. Csörnyei–Stull, arXiv:2508.18228v4,
Theorem 3.7, (14). -/
theorem fw_suffix_strip_and_point_offsets
    (n k : ℕ) (hk : k ≤ n) (x ell : PlanePoint)
    (hx : InUnitSquare x) (hl : InUnitSquare ell) :
    let X := FrostmanDyadic.coord n x
    let P := FrostmanDyadic.coord k ell 0
    let J := fwStrip k x ell
    |J-fwStripApprox n k X P| ≤ (2 : ℤ) ∧
    ∀ i : Fin 2,
      |FrostmanDyadic.coord (n-k) (fwSuffixPoint k x ell) i -
        fwSuffixPointApprox n k X P J i| ≤ (4 : ℤ) := by
  let X := FrostmanDyadic.coord n x
  let P := FrostmanDyadic.coord k ell 0
  let J := fwStrip k x ell
  let D : ℝ := (2 : ℝ)^k
  let F : ℝ := (2 : ℝ)^(n-k)
  let E : ℝ := (2 : ℝ)^n
  let a := fwCoarseSlope k ell
  change |J-fwStripApprox n k X P| ≤ (2 : ℤ) ∧
    ∀ i : Fin 2,
      |FrostmanDyadic.coord (n-k) (fwSuffixPoint k x ell) i -
        fwSuffixPointApprox n k X P J i| ≤ (4 : ℤ)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hF : 0 < F := by dsimp only [F]; positivity
  have hD₁ : 1 ≤ D := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hF₁ : 1 ≤ F := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hDF : D*F = E := by
    dsimp only [D, F, E]
    rw [← pow_add, show k+(n-k) = n by omega]
  have hD₄ : (2 : ℝ)^(k+2) = 4*D := by
    change (2 : ℝ)^(k+2) = 4*(2 : ℝ)^k
    rw [pow_add]; ring
  have hPa : D*a = (P : ℝ) := coarse_slope_scaled k ell
  have ha : 0 ≤ a ∧ a < 1 := coarse_slope_unit k ell hl
  have hX (i : Fin 2) : (X i : ℝ) ≤ x i*E ∧ x i*E < (X i : ℝ)+1 := by
    have hb := normalized_coord_floor_bounds n x hx i
    have hc : ((X i).toNat : ℝ) = (X i : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (coord_normalized_of_unit hx n i).1
    change ((X i).toNat : ℝ) ≤ x i*E ∧
      x i*E < ((X i).toNat : ℝ)+1 at hb
    simpa only [hc] using hb
  have he₀ : 0 ≤ x 0*E-(X 0 : ℝ) ∧ x 0*E-(X 0 : ℝ) ≤ 1 := by
    constructor <;> linarith only [(hX 0).1, (hX 0).2]
  have he₁ : 0 ≤ x 1*E-(X 1 : ℝ) ∧ x 1*E-(X 1 : ℝ) ≤ 1 := by
    constructor <;> linarith only [(hX 1).1, (hX 1).2]
  have heprod := unit_product_bounds ha.1 ha.2.le he₀.1 he₀.2
  have herr : |(x 1*E-(X 1 : ℝ))-a*(x 0*E-(X 0 : ℝ))| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith only [he₁.1, he₁.2, heprod.1, heprod.2]
  have hstripReal : D*(x 1-a*x 0) = (x 1*E-a*(x 0*E))/F := by
    rw [← hDF]
    field_simp [hF.ne']
  have hstripApproxReal : (D*(X 1 : ℝ)-(P : ℝ)*(X 0 : ℝ))/E =
      ((X 1 : ℝ)-a*(X 0 : ℝ))/F := by
    rw [← hPa, ← hDF]
    field_simp [hD.ne', hF.ne']
  have hvertReal : ((D*(x 1-a*x 0)-(J : ℝ))/4+1/2)*F =
      (x 1*E-a*(x 0*E)-(J : ℝ)*F+2*F)/4 := by
    rw [← hDF]; ring
  have hvertApproxReal :
      (D*(X 1 : ℝ)-(P : ℝ)*(X 0 : ℝ)-(J : ℝ)*E+(2 : ℝ)^(n+1)) /
        (2 : ℝ)^(k+2) =
        ((X 1 : ℝ)-a*(X 0 : ℝ)-(J : ℝ)*F+2*F)/4 := by
    rw [pow_succ (2 : ℝ) n, hD₄, ← hPa]
    change (D*(X 1 : ℝ)-(D*a)*(X 0 : ℝ)-(J : ℝ)*E+E*2)/(4*D) = _
    rw [← hDF]
    field_simp [hD.ne']
  constructor
  · change |⌊D*(x 1-a*x 0)⌋ -
        ((2 : ℤ)^k*X 1-P*X 0)/(2 : ℤ)^n| ≤ (2 : ℤ)
    apply floor_quotient_offset (by positivity)
    push_cast
    change |D*(x 1-a*x 0)-(D*(X 1 : ℝ)-(P : ℝ)*(X 0 : ℝ))/E| ≤ (2 : ℝ)
    rw [hstripReal, hstripApproxReal, ← sub_div]
    have hdiff :
        (x 1*E-a*(x 0*E))-((X 1 : ℝ)-a*(X 0 : ℝ)) =
          (x 1*E-(X 1 : ℝ))-a*(x 0*E-(X 0 : ℝ)) := by ring
    rw [hdiff, abs_div, abs_of_pos hF]
    apply (div_le_iff₀ hF).2
    linarith only [herr, hF₁]
  · intro i
    fin_cases i
    · rw [coord_eq_floor_mul]
      change |⌊x 0/4*F⌋ - X 0/(2 : ℤ)^(k+2)| ≤ (4 : ℤ)
      apply floor_quotient_offset (by positivity)
      push_cast
      change |x 0/4*F-(X 0 : ℝ)/(2 : ℝ)^(k+2)| ≤ (4 : ℝ)
      rw [hD₄]
      have hdiff : x 0/4*F-(X 0 : ℝ)/(4*D) =
          (x 0*E-(X 0 : ℝ))/(4*D) := by
        rw [← hDF]
        field_simp [hD.ne']
      have hden : 0 < 4*D := by positivity
      rw [hdiff, abs_div, abs_of_pos hden, abs_of_nonneg he₀.1]
      apply (div_le_iff₀ hden).2
      linarith only [he₀.2, hD₁]
    · rw [coord_eq_floor_mul]
      change |⌊((D*(x 1-a*x 0)-(J : ℝ))/4+1/2)*F⌋ -
        ((2 : ℤ)^k*X 1-P*X 0-J*(2 : ℤ)^n+(2 : ℤ)^(n+1)) /
          (2 : ℤ)^(k+2)| ≤ (4 : ℤ)
      apply floor_quotient_offset (by positivity)
      push_cast
      change |((D*(x 1-a*x 0)-(J : ℝ))/4+1/2)*F -
        (D*(X 1 : ℝ)-(P : ℝ)*(X 0 : ℝ)-(J : ℝ)*E+(2 : ℝ)^(n+1)) /
          (2 : ℝ)^(k+2)| ≤ (4 : ℝ)
      rw [hvertReal, hvertApproxReal, ← sub_div]
      have hdiff :
          (x 1*E-a*(x 0*E)-(J : ℝ)*F+2*F) -
            ((X 1 : ℝ)-a*(X 0 : ℝ)-(J : ℝ)*F+2*F) =
              (x 1*E-(X 1 : ℝ))-a*(x 0*E-(X 0 : ℝ)) := by ring
      rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith only [herr]

/-- For any real slope, including negative slopes and dyadic boundaries,
the level-`j` transformed slope address is the nonnegative Euclidean
remainder modulo `2^j` of the level-`(k+j)` signed slope address: the
subtracted multiple of `2^j` uses the level-`k` floor address as quotient.
For slopes in `[0,1)`, this remainder represents the last `j` bits of the
width-`(k+j)` binary address padded with leading zeros, interpreted with
width `j` (empty when `j = 0`). It is not a literal suffix assertion for
arbitrary signed numerals or for the unpadded `natBits` encoding.
Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7, (14). -/
theorem fw_suffix_slope_address
    (j k : ℕ) (x ell : PlanePoint) :
    FrostmanDyadic.coord j (fwSuffixLine k x ell) 0 =
      FrostmanDyadic.coord (k+j) ell 0 -
        (2 : ℤ)^j * FrostmanDyadic.coord k ell 0 := by
  have hscale := coarse_slope_scaled k ell
  rw [coord_eq_floor_mul j (fwSuffixLine k x ell) 0]
  simp only [fwSuffixLine, lineParameters_zero]
  have he :
      (2 : ℝ)^k*(ell 0-fwCoarseSlope k ell)*(2 : ℝ)^j =
        ell 0*(2 : ℝ)^(k+j) -
          (((2 : ℤ)^j * FrostmanDyadic.coord k ell 0 : ℤ) : ℝ) := by
    push_cast
    rw [pow_add, ← hscale]; ring
  rw [he, Int.floor_sub_intCast, ← coord_eq_floor_mul (k+j) ell 0]

/-- For `k ≤ n` and original point and line parameters in the half-open
unit square, the chart line address at level `n-k` is exactly the signed
integer map `fwSuffixLineAddr` of the genuine level-`n` line address.
Given `n`, `k`, the actual coarse slope address `P`, and the common signed
strip `J`, the original slope address is recovered from the suffix slope
address, and the original intercept address from the suffix intercept
address and a remainder in `{0,1,2,3}`. Two extra bits suffice for this
remainder only, in addition to the supplied chart data; the suffix
intercept and two bits alone do not determine the original intercept.
The identities concern signed addresses, with no incidence assumption;
normalization of the transformed line is guaranteed under the additional
incidence hypothesis of `fw_suffix_chart_unit`.
Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7, (14). -/
theorem fw_suffix_line_addresses
    (n k : ℕ) (hk : k ≤ n) (x ell : PlanePoint)
    (hx : InUnitSquare x) (hl : InUnitSquare ell) :
    let L := FrostmanDyadic.coord n ell
    let P := FrostmanDyadic.coord k ell 0
    let J := fwStrip k x ell
    let L' := FrostmanDyadic.coord (n-k) (fwSuffixLine k x ell)
    L' = fwSuffixLineAddr n k L P J ∧
    ∃ r : ℤ, 0 ≤ r ∧ r < 4 ∧
      L 1 = 4*L' 1 + J*(2 : ℤ)^(n-k) -
        (2 : ℤ)^(n-k+1) + r := by
  let L := FrostmanDyadic.coord n ell
  let P := FrostmanDyadic.coord k ell 0
  let J := fwStrip k x ell
  let L' := FrostmanDyadic.coord (n-k) (fwSuffixLine k x ell)
  let U : ℤ := L 1-J*(2 : ℤ)^(n-k)+(2 : ℤ)^(n-k+1)
  change L' = fwSuffixLineAddr n k L P J ∧
    ∃ r : ℤ, 0 ≤ r ∧ r < 4 ∧
      L 1 = 4*L' 1 + J*(2 : ℤ)^(n-k) - (2 : ℤ)^(n-k+1) + r
  have hsum : k+(n-k) = n := by omega
  have hpow : (2 : ℝ)^k*(2 : ℝ)^(n-k) = (2 : ℝ)^n := by
    rw [← pow_add, hsum]
  have h₀ : L' 0 = L 0-P*(2 : ℤ)^(n-k) := by
    change FrostmanDyadic.coord (n-k) (fwSuffixLine k x ell) 0 =
      FrostmanDyadic.coord n ell 0 -
        FrostmanDyadic.coord k ell 0 * (2 : ℤ)^(n-k)
    rw [fw_suffix_slope_address, hsum, mul_comm ((2 : ℤ)^(n-k))]
  have h₁ : L' 1 = U/4 := by
    change FrostmanDyadic.coord (n-k) (fwSuffixLine k x ell) 1 = U/4
    rw [coord_eq_floor_mul]
    simp only [fwSuffixLine, lineParameters_one]
    have he :
        (((2 : ℝ)^k*ell 1-(J : ℝ))/4+1/2)*(2 : ℝ)^(n-k) =
          (ell 1*(2 : ℝ)^n -
            ((J*(2 : ℤ)^(n-k) : ℤ) : ℝ) +
            (((2 : ℤ)^(n-k+1) : ℤ) : ℝ))/4 := by
      push_cast
      rw [← hpow, pow_succ (2 : ℝ) (n-k)]; ring
    change ⌊(((2 : ℝ)^k*ell 1-(J : ℝ))/4+1/2)*(2 : ℝ)^(n-k)⌋ = U/4
    rw [he]
    calc
      _ = ⌊ell 1*(2 : ℝ)^n -
          ((J*(2 : ℤ)^(n-k) : ℤ) : ℝ) +
          (((2 : ℤ)^(n-k+1) : ℤ) : ℝ)⌋ / 4 := by
        simpa only [Int.cast_ofNat] using
          (Int.floor_div_cast_of_nonneg (by norm_num : 0 ≤ (4 : ℤ))
            (ell 1*(2 : ℝ)^n - ((J*(2 : ℤ)^(n-k) : ℤ) : ℝ) +
              (((2 : ℤ)^(n-k+1) : ℤ) : ℝ)))
      _ = U/4 := by
        rw [Int.floor_add_intCast, Int.floor_sub_intCast,
          ← coord_eq_floor_mul n ell 1]
  refine ⟨?_, ?_⟩
  · funext i
    fin_cases i
    · change L' 0 = L 0-P*(2 : ℤ)^(n-k)
      exact h₀
    · change L' 1 = U/4
      exact h₁
  · -- A multiple-of-four translation permits ordinary natural remainder
    -- advice even when the signed intercept numerator is negative.
    let V : ℤ := U + 4*(2 : ℤ)^n
    have hpowZ : (2 : ℤ)^k*(2 : ℤ)^(n-k) = (2 : ℤ)^n := by
      rw [← pow_add, hsum]
    have hJ : J < (2 : ℤ)^k := (strip_address_bounds k x ell hx hl).2
    have hprod : J*(2 : ℤ)^(n-k) ≤ (2 : ℤ)^n := by
      rw [← hpowZ]
      exact mul_le_mul_of_nonneg_right hJ.le (by positivity)
    have hL : 0 ≤ L 1 := (coord_normalized_of_unit hl n 1).1
    have hn : 0 ≤ (2 : ℤ)^n := by positivity
    have hf : 0 ≤ (2 : ℤ)^(n-k+1) := by positivity
    have hV : 0 ≤ V := by
      change 0 ≤ L 1-J*(2 : ℤ)^(n-k)+(2 : ℤ)^(n-k+1)+4*(2 : ℤ)^n
      omega
    have hc : (V.toNat : ℤ) = V := Int.toNat_of_nonneg hV
    let r : ℕ := V.toNat % 4
    have hr : r < 4 := Nat.mod_lt _ (by decide)
    have hrmod : (r : ℤ) = U % 4 := by
      change ((V.toNat % 4 : ℕ) : ℤ) = U % 4
      rw [Int.natCast_mod, hc]
      change (U+4*(2 : ℤ)^n)%4 = U%4
      omega
    have hdiv : 4*L' 1 + U%4 = U := by
      rw [h₁]
      exact Int.mul_ediv_add_emod U 4
    refine ⟨(r : ℤ), by positivity, by exact_mod_cast hr, ?_⟩
    rw [hrmod]
    change 4*L' 1 + U%4 = L 1-J*(2 : ℤ)^(n-k)+(2 : ℤ)^(n-k+1) at hdiv
    omega

/-- Inverting the moving chart at any common precision changes each
original point address by at most nine integers. The bound is independent
of the coarse precision and signed strip.
Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7, (14). -/
theorem fw_suffix_inverse_point_offset
    (j k : ℕ) (x ell : PlanePoint)
    (hx : InUnitSquare x) (hl : InUnitSquare ell) :
    ∀ i : Fin 2,
      |FrostmanDyadic.coord j x i -
        fwSuffixInversePointApprox j k
          (FrostmanDyadic.coord j (fwSuffixPoint k x ell))
          (FrostmanDyadic.coord k ell 0) (fwStrip k x ell) i| ≤ (9 : ℤ) := by
  let y := fwSuffixPoint k x ell
  let Y := FrostmanDyadic.coord j y
  let P := FrostmanDyadic.coord k ell 0
  let J := fwStrip k x ell
  let D : ℝ := (2 : ℝ)^k
  let F : ℝ := (2 : ℝ)^j
  let a := fwCoarseSlope k ell
  have hD : 0 < D := by dsimp only [D]; positivity
  have hD₁ : 1 ≤ D := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hPa : D*a = (P : ℝ) := coarse_slope_scaled k ell
  have ha : 0 ≤ a ∧ a < 1 := coarse_slope_unit k ell hl
  have hY (i : Fin 2) : (Y i : ℝ) ≤ y i*F ∧ y i*F < (Y i : ℝ)+1 :=
    coord_floor_bounds j y i
  have he₀ : 0 ≤ y 0*F-(Y 0 : ℝ) ∧ y 0*F-(Y 0 : ℝ) ≤ 1 := by
    constructor <;> linarith only [(hY 0).1, (hY 0).2]
  have he₁ : 0 ≤ y 1*F-(Y 1 : ℝ) ∧ y 1*F-(Y 1 : ℝ) ≤ 1 := by
    constructor <;> linarith only [(hY 1).1, (hY 1).2]
  have hzero : x 0 = 4*y 0 := by
    simp only [y, fwSuffixPoint, lineParameters_zero]
    ring
  have hone : x 1 = 4*a*y 0+(4*y 1+(J : ℝ)-2)/D := by
    dsimp only [a, y, J, D]
    simp only [fwSuffixPoint, lineParameters_zero, lineParameters_one]
    field_simp [show (2 : ℝ)^k ≠ 0 by positivity]; ring
  have hprod := unit_product_bounds ha.1 ha.2.le he₀.1 he₀.2
  have hquot : 0 ≤ (y 1*F-(Y 1 : ℝ))/D ∧
      (y 1*F-(Y 1 : ℝ))/D ≤ 1 := by
    refine ⟨div_nonneg he₁.1 hD.le, ?_⟩
    apply (div_le_iff₀ hD).2
    linarith only [he₁.2, hD₁]
  intro i
  fin_cases i
  · have hnorm := (coord_normalized_of_unit hx j 0).1
    have hnat : ((FrostmanDyadic.coord j x 0).toNat : ℤ) =
        FrostmanDyadic.coord j x 0 := Int.toNat_of_nonneg hnorm
    change |FrostmanDyadic.coord j x 0-4*Y 0| ≤ (9 : ℤ)
    rw [← hnat]
    have hfloor : ((FrostmanDyadic.coord j x 0).toNat : ℤ) = ⌊x 0*F⌋ := by
      rw [hnat, coord_eq_floor_mul]
    have hfloorY : ⌊((4*Y 0 : ℤ) : ℝ)⌋ = 4*Y 0 :=
      Int.floor_intCast _
    rw [hfloor, ← hfloorY]
    apply floor_offset_bound
    push_cast
    change |x 0*F-4*(Y 0 : ℝ)| ≤ (9 : ℝ)
    have he : x 0*F-4*(Y 0 : ℝ) = 4*(y 0*F-(Y 0 : ℝ)) := by
      rw [hzero]; ring
    rw [he, abs_of_nonneg (mul_nonneg (by norm_num) he₀.1)]
    linarith only [he₀.2]
  · rw [coord_eq_floor_mul]
    change |⌊x 1*F⌋ -
      (4*P*Y 0+4*Y 1+(J-2)*(2 : ℤ)^j)/(2 : ℤ)^k| ≤ (9 : ℤ)
    apply floor_quotient_offset (by positivity)
    push_cast
    change |x 1*F-(4*(P : ℝ)*(Y 0 : ℝ)+4*(Y 1 : ℝ)+((J : ℝ)-2)*F)/D| ≤
      (9 : ℝ)
    have he : x 1*F -
        (4*(P : ℝ)*(Y 0 : ℝ)+4*(Y 1 : ℝ)+((J : ℝ)-2)*F)/D =
          4*(a*(y 0*F-(Y 0 : ℝ)))+4*((y 1*F-(Y 1 : ℝ))/D) := by
      rw [hone, ← hPa]
      field_simp [hD.ne']; ring
    rw [he]
    have hnonneg : 0 ≤ 4*(a*(y 0*F-(Y 0 : ℝ)))+4*((y 1*F-(Y 1 : ℝ))/D) := by
      linarith only [hprod.1, hquot.1]
    rw [abs_of_nonneg hnonneg]
    linarith only [hprod.2, hquot.2]

end
end Kolmogorov.PointToSet
