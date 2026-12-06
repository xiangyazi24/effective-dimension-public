/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.OSThm91

/-!
# Orponen–Shmerkin–Wang, Theorem 2.7, from Orponen–Shmerkin Theorem 1.3

Source: T. Orponen, P. Shmerkin, H. Wang, arXiv:2209.00348v1, Theorem 2.7 (text l. 400–415), which is
OS arXiv:2106.03338v3, Theorem 1.3 restated for tubes through points; OSW say the deduction is
straightforward and do not write it. Here OS Theorem 1.3 is `os_thm_91`.

Encoding. At scale `δ = 2^{-N}` a point is a square `p ∈ ℤ²` of `[0, 2^N)²` (coordinates dilated by
`2^N`) and a tube is a parameter cell `T ∈ ℤ²`: slope `T₁ δ ∈ [-1, 1)` and intercept `T₂`, in the
chart `y = a x + b`; the second chart `x = a y + b` is the first after swapping the coordinates of the
points. Incidence is near-incidence with a fixed constant `K` (`osNear`), not the exact dyadic
incidence `osMeets` of OS. Non-concentration of points and of tubes is the dyadic `(δ, s, C)`
condition of OS Definitions 2.1–2.2; in two charts it is asked of each chart separately
(`OSChartNonconc`).

* `osMeets_osPin`: the tube of slope `a` pinned at the corner of `p` meets `p`;
* `osPin_close`: a tube near-incident to `p` is within `K + 1` intercept cells of the pinned one;
* `IsDyadicNonconcentrated.image_close`, `card_biUnion_image_close`: moving every tube by a bounded
  number of intercept cells costs constant factors;
* `osw_thm_27_chart`: one chart; `osw_thm_27`: both charts (OSW Theorem 2.7 for `δ = 2^{-N}`,
  `N ≥ N₀(s, t, K)`, with `ε = ε(s, t)` independent of `K`).

The uniformity of `ε` in the tube exponent (needed by the bootstrap, OSW Corollary 2.18) is
`osw_thm_27_unif` (`Geometry/OSWThm27Unif`).
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- Near-incidence of the tube `T` (slope `T₁ 2^{-n}`, dilated intercept `T₂`) with the square `p`,
in integer form: `|T₁ p₁ + T₂ 2ⁿ − p₂ 2ⁿ| ≤ K 2ⁿ`. -/
def osNear (n K : ℕ) (p T : ℤ × ℤ) : Prop :=
  |T.1 * p.1 + T.2 * 2 ^ n - p.2 * 2 ^ n| ≤ (K : ℤ) * 2 ^ n

/-- The tube of slope `a` through the corner of `p`, rounded down on the intercept grid. -/
def osPin (n : ℕ) (p : ℤ × ℤ) (a : ℤ) : ℤ × ℤ := (a, p.2 - a * p.1 / 2 ^ n)

theorem osMeets_osPin (n : ℕ) (p : ℤ × ℤ) (a : ℤ) : osMeets n p (osPin n p a) := by
  have hN : (0 : ℤ) < 2 ^ n := by positivity
  have h1 := Int.ediv_mul_le (a * p.1) hN.ne'
  have h2 := Int.lt_ediv_add_one_mul_self (a * p.1) hN
  unfold osPin osMeets
  generalize a * p.1 / 2 ^ n = q at h1 h2 ⊢
  have hδ := osSide_mul_two_pow n
  have hs := FrostmanDyadic.side_pos n
  have r1 : (q : ℝ) * 2 ^ n ≤ (a : ℝ) * p.1 := by exact_mod_cast h1
  have r2 : (a : ℝ) * p.1 < ((q : ℝ) + 1) * 2 ^ n := by exact_mod_cast h2
  have k1 : (q : ℝ) ≤ (a : ℝ) * FrostmanDyadic.side n * p.1 := by
    have := mul_le_mul_of_nonneg_right r1 hs.le
    calc (q : ℝ) = q * 2 ^ n * FrostmanDyadic.side n := by
          rw [mul_assoc, mul_comm ((2 : ℝ) ^ n), hδ, mul_one]
      _ ≤ (a : ℝ) * p.1 * FrostmanDyadic.side n := this
      _ = _ := by ring
  have k2 : (a : ℝ) * FrostmanDyadic.side n * p.1 < q + 1 := by
    have := mul_lt_mul_of_pos_right r2 hs
    calc (a : ℝ) * FrostmanDyadic.side n * p.1 = a * p.1 * FrostmanDyadic.side n := by ring
      _ < (q + 1) * 2 ^ n * FrostmanDyadic.side n := this
      _ = q + 1 := by rw [mul_assoc, mul_comm ((2 : ℝ) ^ n), hδ, mul_one]
  refine ⟨p.1, a * FrostmanDyadic.side n, ((p.2 - q : ℤ) : ℝ), le_rfl, by linarith, le_rfl,
    by linarith, le_rfl, by linarith, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith

/-- A tube near-incident to `p` is within `K + 1` intercept cells of the pinned tube of its slope. -/
theorem osPin_close {n K : ℕ} {p T : ℤ × ℤ} (h : osNear n K p T) :
    (osPin n p T.1).1 = T.1 ∧ |(osPin n p T.1).2 - T.2| ≤ ((K + 1 : ℕ) : ℤ) := by
  refine ⟨rfl, ?_⟩
  unfold osNear at h
  unfold osPin
  have hN : (0 : ℤ) < 2 ^ n := by positivity
  have h1 := Int.ediv_mul_le (T.1 * p.1) hN.ne'
  have h2 := Int.lt_ediv_add_one_mul_self (T.1 * p.1) hN
  generalize T.1 * p.1 / 2 ^ n = q at h1 h2 ⊢
  generalize (2 : ℤ) ^ n = L at h1 h2 h hN ⊢
  push_cast
  rw [abs_le] at h ⊢
  obtain ⟨h3, h4⟩ := h
  have e1 : (p.2 - q - T.2) * L < ((K : ℤ) + 1) * L := by nlinarith
  have e2 : -((K : ℤ) + 1) * L < (p.2 - q - T.2) * L := by nlinarith
  constructor
  · exact (lt_of_mul_lt_mul_right e2 hN.le).le
  · exact (lt_of_mul_lt_mul_right e1 hN.le).le

/-- Floor division by `L > 0` does not increase integer distances. -/
theorem ediv_sub_ediv_abs_le {L a b K : ℤ} (hL : 0 < L) (h : |a - b| ≤ K) :
    |a / L - b / L| ≤ K := by
  have h1 := Int.ediv_mul_le a hL.ne'
  have h2 := Int.lt_ediv_add_one_mul_self a hL
  have h3 := Int.ediv_mul_le b hL.ne'
  have h4 := Int.lt_ediv_add_one_mul_self b hL
  rw [abs_le] at h ⊢
  obtain ⟨h5, h6⟩ := h
  have hK : 0 ≤ K := by linarith
  have hKL : K ≤ K * L := by nlinarith
  have e1 : (a / L - b / L) * L < (K + 1) * L := by nlinarith
  have e2 : -(K + 1) * L < (a / L - b / L) * L := by nlinarith
  have f1 := lt_of_mul_lt_mul_right e1 hL.le
  have f2 := lt_of_mul_lt_mul_right e2 hL.le
  constructor <;> omega

/-- Moving each cell by at most `K₁` in the second coordinate loses at most a factor `2K₁ + 1`. -/
theorem card_le_mul_card_image_close {S : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℤ × ℤ} {K₁ : ℕ}
    (hf : ∀ x ∈ S, (f x).1 = x.1 ∧ |(f x).2 - x.2| ≤ K₁) :
    S.card ≤ (2 * K₁ + 1) * (S.image f).card := by
  refine card_le_mul_card_image S _ fun y _ => ?_
  calc (S.filter (fun x => f x = y)).card
      ≤ ((Icc (y.2 - K₁) (y.2 + K₁)).image (fun b => (y.1, b))).card := by
        refine card_le_card fun x hx => ?_
        rw [mem_filter] at hx
        obtain ⟨hx, rfl⟩ := hx
        obtain ⟨h1, h2⟩ := hf x hx
        rw [mem_image]
        refine ⟨x.2, ?_, Prod.ext h1 rfl⟩
        rw [mem_Icc]; rw [abs_le] at h2; constructor <;> linarith
    _ ≤ (Icc (y.2 - K₁) (y.2 + K₁)).card := card_image_le
    _ = 2 * K₁ + 1 := by rw [Int.card_Icc]; omega

/-- Moving each cell by at most `K₁` in the second coordinate keeps a `(δ, s)`-set a `(δ, s)`-set. -/
theorem IsDyadicNonconcentrated.image_close {n : ℕ} {s C : ℝ} {S : Finset (ℤ × ℤ)}
    (hS : IsDyadicNonconcentrated n s C S) {f : ℤ × ℤ → ℤ × ℤ} {K₁ : ℕ}
    (hf : ∀ x ∈ S, (f x).1 = x.1 ∧ |(f x).2 - x.2| ≤ K₁) :
    IsDyadicNonconcentrated n s ((2 * K₁ + 1) * (2 * K₁ + 1) * C) (S.image f) := by
  have hcard : (S.card : ℝ) ≤ (2 * K₁ + 1) * (S.image f).card := by
    exact_mod_cast card_le_mul_card_image_close hf
  obtain ⟨hne, hs, hC, hd⟩ := hS
  refine ⟨hne.image f, hs, by positivity, fun m hm Q => ?_⟩
  have hL : (0 : ℤ) < 2 ^ (n - m) := by positivity
  have hsub : dyadicDescendants m n (S.image f) Q ⊆
      (S.filter (fun x => osAnc m n (f x) = Q)).image f := by
    intro y hy
    unfold dyadicDescendants at hy
    rw [mem_filter, mem_image] at hy
    obtain ⟨⟨x, hx, rfl⟩, hQ⟩ := hy
    exact mem_image_of_mem f (mem_filter.mpr ⟨hx, hQ⟩)
  have hsub2 : S.filter (fun x => osAnc m n (f x) = Q) ⊆
      (Icc (-(K₁ : ℤ)) K₁).biUnion (fun j => dyadicDescendants m n S (Q.1, Q.2 + j)) := by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨hx, hQ⟩ := hx
    obtain ⟨h1, h2⟩ := hf x hx
    rw [osAnc_eq] at hQ
    have hq1 : Q.1 = x.1 / 2 ^ (n - m) := by rw [← hQ, h1]
    have hq2 : Q.2 = (f x).2 / 2 ^ (n - m) := by rw [← hQ]
    have hj := ediv_sub_ediv_abs_le hL (a := x.2) (b := (f x).2) (K := K₁)
      (by rw [abs_sub_comm]; exact h2)
    rw [mem_biUnion]
    refine ⟨x.2 / 2 ^ (n - m) - Q.2, ?_, ?_⟩
    · rw [mem_Icc, hq2]; rw [abs_le] at hj; exact hj
    · unfold dyadicDescendants
      rw [mem_filter]
      refine ⟨hx, ?_⟩
      have e := osAnc_eq m n x
      simp only [osAnc] at e
      rw [e, hq1]
      ext <;> simp
  have hsum : ((dyadicDescendants m n (S.image f) Q).card : ℝ) ≤
      ∑ j ∈ Icc (-(K₁ : ℤ)) K₁, ((dyadicDescendants m n S (Q.1, Q.2 + j)).card : ℝ) := by
    have := (card_le_card hsub).trans (card_image_le.trans ((card_le_card hsub2).trans
      card_biUnion_le))
    exact_mod_cast this
  have hsp : 0 ≤ (FrostmanDyadic.side m) ^ s := Real.rpow_nonneg (FrostmanDyadic.side_pos m).le _
  have hIcc : ((Icc (-(K₁ : ℤ)) K₁).card : ℝ) = 2 * K₁ + 1 := by
    rw [Int.card_Icc]
    have : ((K₁ : ℤ) + 1 - -(K₁ : ℤ)).toNat = 2 * K₁ + 1 := by omega
    rw [this]; push_cast; ring
  calc ((dyadicDescendants m n (S.image f) Q).card : ℝ)
      ≤ ∑ j ∈ Icc (-(K₁ : ℤ)) K₁, C * FrostmanDyadic.side m ^ s * S.card :=
        hsum.trans (sum_le_sum fun j _ => hd m hm _)
    _ = (2 * K₁ + 1) * (C * FrostmanDyadic.side m ^ s * S.card) := by
        rw [sum_const, nsmul_eq_mul, hIcc]
    _ ≤ (2 * K₁ + 1) * (C * FrostmanDyadic.side m ^ s * ((2 * K₁ + 1) * (S.image f).card)) := by
        gcongr
    _ = (2 * K₁ + 1) * (2 * K₁ + 1) * C * FrostmanDyadic.side m ^ s * (S.image f).card := by ring

/-- Moving the tubes through each point by at most `K₁` intercept cells grows the union by at most
the factor `2K₁ + 1`. -/
theorem card_biUnion_image_close {P : Finset (ℤ × ℤ)} {Tf : ℤ × ℤ → Finset (ℤ × ℤ)}
    {f : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ} {K₁ : ℕ}
    (hf : ∀ p ∈ P, ∀ x ∈ Tf p, (f p x).1 = x.1 ∧ |(f p x).2 - x.2| ≤ K₁) :
    (P.biUnion fun p => (Tf p).image (f p)).card ≤ (2 * K₁ + 1) * (P.biUnion Tf).card := by
  have hsub : (P.biUnion fun p => (Tf p).image (f p)) ⊆
      ((P.biUnion Tf) ×ˢ Icc (-(K₁ : ℤ)) K₁).image (fun z => (z.1.1, z.1.2 + z.2)) := by
    intro y hy
    simp only [mem_biUnion, mem_image] at hy
    obtain ⟨p, hp, x, hx, rfl⟩ := hy
    obtain ⟨h1, h2⟩ := hf p hp x hx
    rw [mem_image]
    refine ⟨(x, (f p x).2 - x.2), mem_product.mpr ⟨mem_biUnion.mpr ⟨p, hp, hx⟩, ?_⟩, ?_⟩
    · rw [mem_Icc]; rw [abs_le] at h2; exact h2
    · exact Prod.ext h1.symm (by simp)
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_image_le
    _ = (P.biUnion Tf).card * (2 * K₁ + 1) := by
        rw [card_product, Int.card_Icc]; congr 1; omega
    _ = _ := mul_comm _ _

/-- A constant is eventually below `δ^{-κ}`. -/
theorem exists_le_side_rpow_neg (A : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, A ≤ FrostmanDyadic.side N ^ (-κ) := by
  obtain ⟨N₀, hN₀⟩ := os_poly_le_exp 0 ⌈A⌉₊ hκ
  refine ⟨N₀, fun N hN => ?_⟩
  have h := hN₀ N hN
  rw [pow_zero, one_mul] at h
  rw [side_neg_rpow_eq]
  have h2 : (⌈A⌉₊ : ℝ) ≤ (2 : ℝ) ^ ⌈A⌉₊ := by
    exact_mod_cast (Nat.lt_two_pow_self).le
  exact (Nat.le_ceil A).trans (h2.trans h)

/-- **OSW Theorem 2.7**, one chart (`y = a x + b`, `|a| ≤ 1`), near-incidence with constant `K`. -/
theorem osw_thm_27_chart {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t) (ht2 : t ≤ 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (P : Finset (ℤ × ℤ))
      (Tf : ℤ × ℤ → Finset (ℤ × ℤ)),
      (∀ p ∈ P, OSUnitCell N p) →
      IsDyadicNonconcentrated N t (FrostmanDyadic.side N ^ (-ε)) P →
      (∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK N T ∧ osNear N K p T) →
      (∀ p ∈ P, IsDyadicNonconcentrated N s (FrostmanDyadic.side N ^ (-ε)) (Tf p)) →
      FrostmanDyadic.side N ^ (-(2 * s + ε)) ≤ ((P.biUnion Tf).card : ℝ) := by
  obtain ⟨ε₀, hε₀, N₁, hN₁⟩ := os_thm_91 hs0 hs1 hst ht2
  refine ⟨ε₀ / 2, by positivity, fun K => ?_⟩
  set A : ℝ := (2 * ((K + 1 : ℕ) : ℝ) + 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1) with hA
  obtain ⟨N₂, hN₂⟩ := exists_le_side_rpow_neg A (half_pos hε₀)
  refine ⟨max N₁ N₂, fun N hN P Tf hP hPt hinc hTf => ?_⟩
  have hAN := hN₂ N (le_of_max_le_right hN)
  set d := FrostmanDyadic.side N with hd
  have hd0 : 0 < d := FrostmanDyadic.side_pos N
  have hd1 : d ≤ 1 := by
    rw [hd]; unfold FrostmanDyadic.side; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hsplit : d ^ (-ε₀) = d ^ (-(ε₀ / 2)) * d ^ (-(ε₀ / 2)) := by
    rw [← Real.rpow_add hd0]; ring_nf
  have h1A : (1 : ℝ) ≤ A := by rw [hA]; push_cast; nlinarith
  have hpos : 0 < d ^ (-(ε₀ / 2)) := Real.rpow_pos_of_pos hd0 _
  have hmono : d ^ (-(ε₀ / 2)) ≤ d ^ (-ε₀) := by
    rw [hsplit]; nlinarith
  have hclose : ∀ p ∈ P, ∀ T ∈ Tf p, (osPin N p T.1).1 = T.1 ∧
      |(osPin N p T.1).2 - T.2| ≤ ((K + 1 : ℕ) : ℤ) := fun p hp T hT =>
    osPin_close (hinc p hp T hT).2
  have key := hN₁ N (le_of_max_le_left hN) P (fun p => (Tf p).image (fun T => osPin N p T.1)) hP
    (hPt.mono_const hmono) ?_ ?_
  · have hU := card_biUnion_image_close (f := fun p T => osPin N p T.1) hclose
    have hU' : (((P.biUnion fun p => (Tf p).image (fun T => osPin N p T.1)).card : ℕ) : ℝ) ≤
        (2 * ((K + 1 : ℕ) : ℝ) + 1) * (P.biUnion Tf).card := by exact_mod_cast hU
    have hc1 : (2 * ((K + 1 : ℕ) : ℝ) + 1) ≤ A := by
      rw [hA]; push_cast; nlinarith
    have hX : (0 : ℝ) ≤ (P.biUnion Tf).card := Nat.cast_nonneg _
    have e : d ^ (-(2 * s + ε₀)) = d ^ (-(2 * s + ε₀ / 2)) * d ^ (-(ε₀ / 2)) := by
      rw [← Real.rpow_add hd0]; ring_nf
    rw [e] at key
    have k2 : d ^ (-(2 * s + ε₀ / 2)) * d ^ (-(ε₀ / 2)) ≤
        (P.biUnion Tf).card * d ^ (-(ε₀ / 2)) := by
      calc _ ≤ _ := key
        _ ≤ (2 * ((K + 1 : ℕ) : ℝ) + 1) * (P.biUnion Tf).card := hU'
        _ ≤ A * (P.biUnion Tf).card := mul_le_mul_of_nonneg_right hc1 hX
        _ ≤ d ^ (-(ε₀ / 2)) * (P.biUnion Tf).card := mul_le_mul_of_nonneg_right hAN hX
        _ = _ := mul_comm _ _
    exact le_of_mul_le_mul_right k2 hpos
  · intro p hp T' hT'
    rw [mem_image] at hT'
    obtain ⟨T, hT, rfl⟩ := hT'
    exact ⟨(hinc p hp T hT).1, osMeets_osPin N p T.1⟩
  · intro p hp
    have h := (hTf p hp).image_close (f := fun T => osPin N p T.1) (K₁ := K + 1)
      (hclose p hp)
    refine h.mono_const ?_
    rw [hsplit]
    have : ((2 * ((K + 1 : ℕ) : ℝ) + 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1)) = A := rfl
    rw [this]
    nlinarith

/-! ### Two charts -/

/-- The points as seen in chart `c`: unchanged for `y = a x + b` (`false`), swapped for
`x = a y + b` (`true`). -/
def osChartPt (c : Bool) (p : ℤ × ℤ) : ℤ × ℤ := if c then p.swap else p

theorem osChartPt_osChartPt (c : Bool) (p : ℤ × ℤ) : osChartPt c (osChartPt c p) = p := by
  cases c <;> simp [osChartPt]

theorem OSUnitCell.chartPt {n : ℕ} {p : ℤ × ℤ} (hp : OSUnitCell n p) (c : Bool) :
    OSUnitCell n (osChartPt c p) := by
  unfold OSUnitCell at hp ⊢
  cases c <;> simp [osChartPt] <;> tauto

theorem IsDyadicNonconcentrated.chartPt {n : ℕ} {s C : ℝ} {S : Finset (ℤ × ℤ)}
    (hS : IsDyadicNonconcentrated n s C S) (c : Bool) :
    IsDyadicNonconcentrated n s C (S.image (osChartPt c)) := by
  cases c
  · have e : (osChartPt false) = id := funext fun p => by simp [osChartPt]
    rw [e, image_id]; exact hS
  · have e : (osChartPt true) = Prod.swap := funext fun p => by simp [osChartPt]
    rw [e]; exact hS.swap

/-- The tubes of a two-chart family that lie in chart `c`. -/
def osChart (c : Bool) (Tx : Finset (Bool × (ℤ × ℤ))) : Finset (ℤ × ℤ) :=
  (Tx.filter (·.1 = c)).image Prod.snd

/-- A two-chart family of tubes is a `(δ, s, C)`-set if each chart satisfies the descendant bound
relative to the whole family. -/
def OSChartNonconc (n : ℕ) (s C : ℝ) (Tx : Finset (Bool × (ℤ × ℤ))) : Prop :=
  Tx.Nonempty ∧ 0 ≤ s ∧ 0 ≤ C ∧ ∀ c : Bool, ∀ m ≤ n, ∀ Q : ℤ × ℤ,
    ((dyadicDescendants m n (osChart c Tx) Q).card : ℝ) ≤ C * FrostmanDyadic.side m ^ s * Tx.card

theorem card_osChart (c : Bool) (Tx : Finset (Bool × (ℤ × ℤ))) :
    (osChart c Tx).card = (Tx.filter (·.1 = c)).card :=
  card_image_of_injOn fun _ hx _ hy h =>
    Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h

theorem card_osChart_add (Tx : Finset (Bool × (ℤ × ℤ))) :
    (osChart true Tx).card + (osChart false Tx).card = Tx.card := by
  rw [card_osChart, card_osChart, ← card_filter_add_card_filter_not (s := Tx) (fun x => x.1 = true)]
  congr 2

/-- The heavier chart of a two-chart `(δ, s, C)`-set is a `(δ, s, 2C)`-set. -/
theorem OSChartNonconc.chart {n : ℕ} {s C : ℝ} {Tx : Finset (Bool × (ℤ × ℤ))}
    (hT : OSChartNonconc n s C Tx) {c : Bool} (hc : Tx.card ≤ 2 * (osChart c Tx).card) :
    IsDyadicNonconcentrated n s (2 * C) (osChart c Tx) := by
  obtain ⟨hne, hs, hC, hd⟩ := hT
  have h0 := hne.card_pos
  have hne' : (osChart c Tx).Nonempty := card_pos.mp (by omega)
  refine ⟨hne', hs, by positivity, fun m hm Q => (hd c m hm Q).trans ?_⟩
  have hsp : 0 ≤ (FrostmanDyadic.side m) ^ s := Real.rpow_nonneg (FrostmanDyadic.side_pos m).le _
  have hc' : (Tx.card : ℝ) ≤ 2 * (osChart c Tx).card := by exact_mod_cast hc
  calc C * FrostmanDyadic.side m ^ s * Tx.card
      ≤ C * FrostmanDyadic.side m ^ s * (2 * (osChart c Tx).card) := by gcongr
    _ = 2 * C * FrostmanDyadic.side m ^ s * (osChart c Tx).card := by ring

/-- **OSW Theorem 2.7** (dyadic scales `δ = 2^{-N}`, tubes in both charts, near-incidence with
constant `K`). If `P` is a `(δ, t, δ^{-ε})`-set of squares of `[0,1)²` and every `p ∈ P` carries a
two-chart `(δ, s, δ^{-ε})`-set of tubes near-incident to it, then the tubes number at least
`δ^{-2s-ε}`. -/
theorem osw_thm_27 {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hst : s < t) (ht2 : t ≤ 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (P : Finset (ℤ × ℤ))
      (Tf : ℤ × ℤ → Finset (Bool × (ℤ × ℤ))),
      (∀ p ∈ P, OSUnitCell N p) →
      IsDyadicNonconcentrated N t (FrostmanDyadic.side N ^ (-ε)) P →
      (∀ p ∈ P, ∀ T ∈ Tf p, OSSlopeOK N T.2 ∧ osNear N K (osChartPt T.1 p) T.2) →
      (∀ p ∈ P, OSChartNonconc N s (FrostmanDyadic.side N ^ (-ε)) (Tf p)) →
      FrostmanDyadic.side N ^ (-(2 * s + ε)) ≤ ((P.biUnion Tf).card : ℝ) := by
  obtain ⟨ε₁, hε₁, hchart⟩ := osw_thm_27_chart hs0 hs1 hst ht2
  refine ⟨ε₁ / 2, by positivity, fun K => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hchart K
  obtain ⟨N₂, hN₂⟩ := exists_le_side_rpow_neg 2 (half_pos hε₁)
  refine ⟨max N₁ N₂, fun N hN P Tf hP hPt hinc hTf => ?_⟩
  have h2N := hN₂ N (le_of_max_le_right hN)
  set d := FrostmanDyadic.side N with hd
  have hd0 : 0 < d := FrostmanDyadic.side_pos N
  have hd1 : d ≤ 1 := by
    rw [hd]; unfold FrostmanDyadic.side; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hsplit : d ^ (-ε₁) = d ^ (-(ε₁ / 2)) * d ^ (-(ε₁ / 2)) := by
    rw [← Real.rpow_add hd0]; ring_nf
  have hpos : 0 < d ^ (-(ε₁ / 2)) := Real.rpow_pos_of_pos hd0 _
  have hmono2 : 2 * d ^ (-(ε₁ / 2)) ≤ d ^ (-ε₁) := by rw [hsplit]; nlinarith
  -- the heavier chart at each point
  let cp : ℤ × ℤ → Bool := fun p =>
    if (Tf p).card ≤ 2 * (osChart true (Tf p)).card then true else false
  have hcp : ∀ p, (Tf p).card ≤ 2 * (osChart (cp p) (Tf p)).card := by
    intro p
    have := card_osChart_add (Tf p)
    simp only [cp]
    split_ifs with h
    · exact h
    · omega
  -- the heavier chart among the points
  let c : Bool := if P.card ≤ 2 * (P.filter (cp · = true)).card then true else false
  set Pc := P.filter (cp · = c) with hPcdef
  have hPc : P.card ≤ 2 * Pc.card := by
    have e := card_filter_add_card_filter_not (s := P) (fun p => cp p = true)
    have e2 : P.filter (fun p => ¬ cp p = true) = P.filter (fun p => cp p = false) :=
      filter_congr fun p _ => by simp
    rw [e2] at e
    simp only [hPcdef, c]
    split_ifs with h
    · exact h
    · omega
  have hPne := hPt.1
  have hPcne : Pc.Nonempty := card_pos.mp (by have := hPne.card_pos; omega)
  have hPc' := hPt.of_subset (filter_subset _ P) hPcne (r := 2) (by exact_mod_cast hPc)
  have key := hN₁ N (le_of_max_le_left hN) (Pc.image (osChartPt c))
    (fun q => osChart c (Tf (osChartPt c q))) ?_ ?_ ?_ ?_
  · have hsub : ((Pc.image (osChartPt c)).biUnion fun q => osChart c (Tf (osChartPt c q))) ⊆
        (P.biUnion Tf).image Prod.snd := by
      intro T' hT'
      simp only [mem_biUnion, mem_image] at hT'
      obtain ⟨q, ⟨p, hp, rfl⟩, hT'⟩ := hT'
      rw [osChartPt_osChartPt] at hT'
      unfold osChart at hT'
      rw [mem_image] at hT' ⊢
      obtain ⟨T, hT, rfl⟩ := hT'
      exact ⟨T, mem_biUnion.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hT).1⟩, rfl⟩
    have hcard : (((Pc.image (osChartPt c)).biUnion fun q =>
        osChart c (Tf (osChartPt c q))).card : ℝ) ≤ (P.biUnion Tf).card := by
      exact_mod_cast (card_le_card hsub).trans card_image_le
    refine le_trans ?_ (key.trans hcard)
    exact Real.rpow_le_rpow_of_exponent_ge hd0 hd1 (by linarith)
  · intro q hq
    rw [mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact (hP p (mem_filter.mp hp).1).chartPt c
  · exact (hPc'.chartPt c).mono_const hmono2
  · intro q hq T' hT'
    rw [mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rw [osChartPt_osChartPt] at hT'
    unfold osChart at hT'
    rw [mem_image] at hT'
    obtain ⟨T, hT, rfl⟩ := hT'
    rw [mem_filter] at hT
    have h := hinc p (mem_filter.mp hp).1 T hT.1
    rw [hT.2] at h
    exact h
  · intro q hq
    rw [mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rw [osChartPt_osChartPt]
    have hcpc : cp p = c := (mem_filter.mp hp).2
    have h := (hTf p (mem_filter.mp hp).1).chart (c := c) (hcpc ▸ hcp p)
    exact h.mono_const hmono2

end

end Kolmogorov.PointToSet
