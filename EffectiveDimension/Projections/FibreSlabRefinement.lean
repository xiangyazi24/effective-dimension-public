/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.SlabLatticeCount
import EffectiveDimension.Projections.FibreSearch
import EffectiveDimension.Euclidean.PointChainComparison
import EffectiveDimension.Line.AdvisedGrid
import EffectiveDimension.Line.AdvisedChain
import EffectiveDimension.Oracle.RankCoding
import EffectiveDimension.Oracle.LiteralLength

/-!
# Refinement inside a fibre slab

Knowing a rational point `p` within `M 2^{-s}` of `z`, a rational
approximation `v` of the unit direction `e`, and a rational approximation
`t` of the scalar `e · z`, the dyadic grid point of `z` at precision `r` is
one of at most `O(2^{(d-1)(r-s)})` lattice points: the cube around `p`
meets the slab `|v · q - t| ≤ H 2^{-r}` in a set whose `d - 1` transverse
coordinates range freely and whose last coordinate is pinned.
So the grid point costs `(d-1)(r-s) + O(log r)` bits beyond `p`, `v`, `t`.

Compare `advisedPrecisionComplexityNat_le_coarse_rationalCode`, which
pays `d(r-s)` without the scalar. This is the slab-counting step for Lutz–Stull, arXiv:1711.02124v2, Lemma 6.
-/

namespace Kolmogorov.PointToSet

open scoped Computability BigOperators RealInnerProductSpace

private theorem slabRationalSum_computable {α : Type*} [Primcodable α]
    {d : ℕ} (f : α → Fin d → ℚ) (hf : ∀ j, Computable (fun a => f a j)) :
    Computable (fun a => ∑ j, f a j) := by
  induction d with
  | zero =>
    simpa only [Finset.univ_eq_empty, Finset.sum_empty] using
      (Computable.const (α := α) (0 : ℚ))
  | succ d ih =>
    have ht : Computable (fun a => ∑ j : Fin d, f a j.succ) :=
      ih (fun a j => f a j.succ) (fun j => hf j.succ)
    have h := computable₂_ratAdd.comp (hf 0) ht
    exact h.of_eq (fun a => by rw [Fin.sum_univ_succ])

/-- The parameter record: the coarse centre `p`, the rational direction
`v`, the fine precision `r` and the coarse precision `s`. The slab is
centred at the scalar `v · p`. -/
def fibreSlabParam {d : ℕ} (p v : Fin d → ℚ) (r s : ℕ) : BitString :=
  pairCode (pairCode (pairCode (rationalEuclideanVectorCode d p) (rationalEuclideanVectorCode d v))
    (natBits r)) (natBits s)

/-- The slab test. A record is the code of an integer vector `m`; the
lattice point is `2^{-r} m`. It must lie in the Euclidean ball of radius
`M 2^{-s} + d 2^{-r}` around `p` and in the slab `|v · q - v · p| ≤ H 2^{-r}`. -/
def fibreSlabTest (d : ℕ) (M H : ℚ) (a u : BitString) : Bool :=
  let p := rationalEuclideanVectorDecode d (decodeFirst (decodeFirst (decodeFirst a)))
  let v := rationalEuclideanVectorDecode d (decodeSecond (decodeFirst (decodeFirst a)))
  let r := decodeBits (decodeSecond (decodeFirst a))
  let s := decodeBits (decodeSecond a)
  let t := ∑ j, v j * p j
  let m := rationalEuclideanVectorDecode d u
  let er : ℚ := ((2 : ℚ) ^ r)⁻¹
  let es : ℚ := ((2 : ℚ) ^ s)⁻¹
  let ρ : ℚ := M * es + (d : ℚ) * er
  let err : ℚ := (∑ j, v j * (m j * er)) - t
  decide (rationalEuclideanVectorCode d m = u) &&
    decide ((∑ j, ((m j).den : ℚ)) = (d : ℚ)) &&
    decide ((∑ j, (m j * er - p j) ^ 2) ≤ ρ ^ 2) &&
    decide (-(H * er) ≤ err) && decide (err ≤ H * er)

theorem fibreSlabTest_computable (d : ℕ) (M H : ℚ) :
    Computable (fun a : BitString × BitString => fibreSlabTest d M H a.1 a.2) := by
  let T := BitString × BitString
  have hfst : Computable (fun a : T => a.1) := Computable.fst
  have hsnd : Computable (fun a : T => a.2) := Computable.snd
  have hff : Computable (fun a : T => decodeFirst (decodeFirst a.1)) :=
    decodeFirst_computable.comp (decodeFirst_computable.comp hfst)
  have hp := (rationalEuclideanVectorDecode_computable d).comp (decodeFirst_computable.comp hff)
  have hv := (rationalEuclideanVectorDecode_computable d).comp (decodeSecond_computable.comp hff)
  have hr : Computable (fun a : T => decodeBits (decodeSecond (decodeFirst a.1))) :=
    decodeBits_computable.comp (decodeSecond_computable.comp (decodeFirst_computable.comp hfst))
  have hs : Computable (fun a : T => decodeBits (decodeSecond a.1)) :=
    decodeBits_computable.comp (decodeSecond_computable.comp hfst)
  have hm := (rationalEuclideanVectorDecode_computable d).comp hsnd
  have her := computable_rational_dyadic_unit.comp hr
  have hes := computable_rational_dyadic_unit.comp hs
  have hpc (j : Fin d) := Computable.fin_app.comp hp (Computable.const j)
  have hvc (j : Fin d) := Computable.fin_app.comp hv (Computable.const j)
  have hmc (j : Fin d) := Computable.fin_app.comp hm (Computable.const j)
  have htc := slabRationalSum_computable _ (fun j => computable₂_ratMul.comp (hvc j) (hpc j))
  have hq' (j : Fin d) := computable₂_ratMul.comp (hmc j) her
  have hdiff (j : Fin d) := computable₂_ratSub.comp (hq' j) (hpc j)
  have hsq : Computable (fun a : T => ∑ j,
      (rationalEuclideanVectorDecode d a.2 j *
        ((2 : ℚ) ^ decodeBits (decodeSecond (decodeFirst a.1)))⁻¹ -
        rationalEuclideanVectorDecode d (decodeFirst (decodeFirst (decodeFirst a.1))) j) ^ 2) :=
    slabRationalSum_computable _ (fun j =>
      (computable₂_ratMul.comp (hdiff j) (hdiff j)).of_eq (fun _ => by simp only [pow_two, id_eq]))
  have hρ := computable₂_ratAdd.comp (computable₂_ratMul.comp (Computable.const M) hes)
    (computable₂_ratMul.comp (Computable.const (d : ℚ)) her)
  have hρ2 := (computable₂_ratMul.comp hρ hρ).of_eq (fun _ => (pow_two _).symm)
  have hdot := slabRationalSum_computable _ (fun j => computable₂_ratMul.comp (hvc j) (hq' j))
  have herr := computable₂_ratSub.comp hdot htc
  have hHer := computable₂_ratMul.comp (Computable.const H) her
  have hneg := Kolmogorov.ComputableReals.computable_ratNeg.comp hHer
  have hden (j : Fin d) := Kolmogorov.ComputableReals.computable_natCastRat.comp
    (Kolmogorov.ComputableReals.primrec_ratDen.to_comp.comp (hmc j))
  have hdens := slabRationalSum_computable _ hden
  have hle : Computable (fun ab : ℚ × ℚ => decide (ab.1 ≤ ab.2)) :=
    Kolmogorov.ComputableReals.primrec_ratLe.decide.to_comp
  have heqQ : Computable (fun ab : ℚ × ℚ => decide (ab.1 = ab.2)) :=
    Primrec.beq.to_comp
  have heqB : Computable (fun ab : BitString × BitString => decide (ab.1 = ab.2)) :=
    Primrec.beq.to_comp
  have hcode := (rationalEuclideanVectorCode_computable d).comp hm
  have h₀ := heqB.comp (hcode.pair hsnd)
  have h₁ := heqQ.comp (hdens.pair (Computable.const (d : ℚ)))
  have h₂ := hle.comp (hsq.pair hρ2)
  have h₃ := hle.comp (hneg.pair herr)
  have h₄ := hle.comp (herr.pair hHer)
  have hand : Computable₂ (fun a b : Bool => a && b) := Primrec.and.to_comp.to₂
  exact (hand.comp (hand.comp (hand.comp (hand.comp h₀ h₁) h₂) h₃) h₄).of_eq (fun _ => rfl)

/-- The relation enumerated by rank coding. -/
def FibreSlabRel (d : ℕ) (M H : ℚ) (a u : BitString) : Prop :=
  fibreSlabTest d M H a u = true

theorem fibreSlabRel_uniformlyREIn (A : Set ℕ) (d : ℕ) (M H : ℚ) :
    UniformlyREIn A (FibreSlabRel d M H) := by
  unfold UniformlyREIn FibreSlabRel
  apply isREIn_of_computable_decide
  exact (fibreSlabTest_computable d M H).of_eq (fun z => by simp)

/-- Unfolding the test at a concrete parameter record. -/
theorem fibreSlabRel_param_iff (d : ℕ) (M H : ℚ) (p v : Fin d → ℚ)
    (r s : ℕ) (u : BitString) :
    FibreSlabRel d M H (fibreSlabParam p v r s) u ↔
      rationalEuclideanVectorCode d (rationalEuclideanVectorDecode d u) = u ∧
      (∑ j, ((rationalEuclideanVectorDecode d u j).den : ℚ)) = (d : ℚ) ∧
      (∑ j, (rationalEuclideanVectorDecode d u j * ((2 : ℚ) ^ r)⁻¹ - p j) ^ 2) ≤
        (M * ((2 : ℚ) ^ s)⁻¹ + (d : ℚ) * ((2 : ℚ) ^ r)⁻¹) ^ 2 ∧
      -(H * ((2 : ℚ) ^ r)⁻¹) ≤
        (∑ j, v j * (rationalEuclideanVectorDecode d u j * ((2 : ℚ) ^ r)⁻¹)) -
          ∑ j, v j * p j ∧
      (∑ j, v j * (rationalEuclideanVectorDecode d u j * ((2 : ℚ) ^ r)⁻¹)) -
          ∑ j, v j * p j ≤ H * ((2 : ℚ) ^ r)⁻¹ := by
  simp only [FibreSlabRel, fibreSlabTest, fibreSlabParam,
    decodeFirst_pairCode, decodeSecond_pairCode, rationalEuclideanVectorDecode_code,
    natBits, decodeBits_natBits, Bool.and_eq_true, decide_eq_true_eq]
  tauto


/-- A rational vector whose denominators sum to the dimension is integral. -/
theorem rat_vec_den_one_of_sum {d : ℕ} (m : Fin d → ℚ)
    (h : (∑ j, ((m j).den : ℚ)) = (d : ℚ)) (j : Fin d) : (m j).den = 1 := by
  have hN : (∑ i, (m i).den) = d := by exact_mod_cast h
  have hpos : ∀ i, 1 ≤ (m i).den := fun i => (m i).den_pos
  have herase : (Finset.univ.erase j).card ≤ ∑ i ∈ Finset.univ.erase j, (m i).den := by
    calc (Finset.univ.erase j).card = ∑ _i ∈ Finset.univ.erase j, 1 := by simp
      _ ≤ ∑ i ∈ Finset.univ.erase j, (m i).den := Finset.sum_le_sum (fun i _ => hpos i)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hN
  rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at herase
  have := hpos j
  have hd : 1 ≤ d := Fin.pos_iff_nonempty.mpr ⟨j⟩
  omega

private theorem slab_rank_le_card {κ : Type*} [DecidableEq κ]
    (A : Set ℕ) (P : BitString → BitString → Prop)
    (hP : UniformlyREIn A P) (key : BitString → κ) (a : BitString) (S : Finset κ)
    (hkey : ∀ v, P a v → key v ∈ S)
    (hinj : ∀ u v, P a u → P a v → key u = key v → u = v)
    (w : BitString) (hw : P a w) :
    enumRank A P hP a w ≤ S.card := by
  let t := enumFirstStage A P hP a w
  let L := enumerationPrefix (enumSection A P hP a) (t + 1)
  have ht : enumSection A P hP a t = some w :=
    enumFirstStage_spec A P hP a w hw
  have hLP : ∀ v ∈ L, P a v := by
    intro v hv
    obtain ⟨s, _, hs⟩ :=
      (enumerationPrefix_mem (enumSection A P hP a) (t + 1) v).mp hv
    exact (enumSection_range A P hP a v).mpr ⟨s, hs⟩
  have hnd : L.Nodup :=
    enumerationPrefix_nodup (enumSection A P hP a)
      (enumSection_injective A P hP a) (t + 1)
  have hmap : (L.map key).Nodup :=
    List.Nodup.map_on (fun u hu v hv huv => hinj u v (hLP u hu) (hLP v hv) huv) hnd
  have hsubset : (L.map key).toFinset ⊆ S := by
    intro k hk
    have hk' : k ∈ L.map key := by simpa using hk
    obtain ⟨v, hv, hvk⟩ := List.mem_map.mp hk'
    rw [← hvk]
    exact hkey v (hLP v hv)
  have hrank : enumRank A P hP a w = L.length := by
    rw [enumRank_eq_of_stage A P hP a t w ht]
    simp [L, enumerationPrefix, ht]
  calc
    enumRank A P hP a w = L.length := hrank
    _ = (L.map key).toFinset.card := by
      rw [List.toFinset_card_of_nodup hmap, List.length_map]
    _ ≤ S.card := Finset.card_le_card hsubset

/-- A unit vector has a coordinate of absolute value at least `1/d`. -/
theorem exists_coord_ge_inv_dim {d : ℕ} (e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) :
    ∃ k : Fin d, 1 / (d : ℝ) ≤ |e k| := by
  have hsq : ∑ k, (e k) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq e
    rw [he] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  by_contra hno
  push Not at hno
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; simp at hsq
    · exact h0
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hlt : ∑ k, (e k) ^ 2 < ∑ _k : Fin d, (1 / (d : ℝ)) ^ 2 := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
    · intro k _
      have := hno k
      rw [← sq_abs]
      exact pow_lt_pow_left₀ this (abs_nonneg _) (by norm_num)
  rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have h1 : (d : ℝ) * (1 / (d : ℝ)) ^ 2 = 1 / d := by field_simp
  rw [h1] at hlt
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [lt_div_iff₀ hdr] at hlt
  linarith

private theorem slab_dyadic_cast (r : ℕ) : ((((2 : ℚ) ^ r)⁻¹ : ℚ) : ℝ) = dyadicRadius r := by
  simp [dyadicRadius, inv_pow]

private theorem slab_sum_sq_cast {d : ℕ} (g p : Fin d → ℚ) :
    ((∑ j, (g j - p j) ^ 2 : ℚ) : ℝ) =
      (dist (rationalEuclideanPoint g) (rationalEuclideanPoint p)) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [rationalEuclideanPoint_apply, Real.dist_eq, sq_abs]

private theorem slab_dot_cast {d : ℕ} (v g : Fin d → ℚ) :
    ((∑ j, v j * g j : ℚ) : ℝ) =
      inner ℝ (rationalEuclideanPoint v) (rationalEuclideanPoint g) := by
  simp [PiLp.inner_apply, rationalEuclideanPoint_apply, mul_comm]

/-- The integer vector of the grid point of `z`. -/
noncomputable def slabGridInt {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r : ℕ) : Fin d → ℚ :=
  fun j => ((⌊z j * (2 : ℝ) ^ r⌋ : ℤ) : ℚ)

theorem slabGridInt_scale {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    (fun j => slabGridInt z r j * ((2 : ℚ) ^ r)⁻¹) = realDyadicGrid z r := by
  funext j
  simp [slabGridInt, realDyadicGrid, realDyadicFloor, div_eq_mul_inv]

/-- The grid point of `z` passes the slab test. -/
theorem fibreSlab_member_grid {d : ℕ} (hd : 0 < d) (M Z : ℚ)
    (z e : EuclideanSpace ℝ (Fin d)) (p v : Fin d → ℚ) (r s : ℕ) (T₀ : ℚ)
    (he : ‖e‖ = 1) (hz : ‖z‖ ≤ Z)
    (hv : dist (rationalEuclideanPoint v) e ≤ dyadicRadius r)
    (ht : |inner ℝ e z - inner ℝ (rationalEuclideanPoint v) (rationalEuclideanPoint p)| ≤
      T₀ * dyadicRadius r)
    (hp : dist (rationalEuclideanPoint p) z ≤ M * dyadicRadius s)
    (hr1 : dyadicRadius r ≤ 1) :
    FibreSlabRel d M (Z + 2 * d + T₀) (fibreSlabParam p v r s)
      (rationalEuclideanVectorCode d (slabGridInt z r)) := by
  rw [fibreSlabRel_param_iff]
  simp only [rationalEuclideanVectorDecode_code]
  have hscale : ∀ j, slabGridInt z r j * ((2 : ℚ) ^ r)⁻¹ = realDyadicGrid z r j :=
    fun j => congrFun (slabGridInt_scale z r) j
  simp only [hscale]
  let g := realDyadicGrid z r
  let G := rationalEuclideanPoint g
  have hrpos : 0 < dyadicRadius r := by unfold dyadicRadius; positivity
  have hspos : 0 < dyadicRadius s := by unfold dyadicRadius; positivity
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsqrt : Real.sqrt d ≤ d := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hGz : dist G z ≤ Real.sqrt d * dyadicRadius r := realDyadicGrid_dist_le z r
  have hr' : ((2 : ℝ) ^ r)⁻¹ = dyadicRadius r := by simp [dyadicRadius, inv_pow]
  have hs' : ((2 : ℝ) ^ s)⁻¹ = dyadicRadius s := by simp [dyadicRadius, inv_pow]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · have : ∀ j, (slabGridInt z r j).den = 1 := fun j => by simp [slabGridInt]
    simp [this]
  · rw [← Rat.cast_le (K := ℝ), slab_sum_sq_cast]
    push_cast
    rw [hr', hs']
    have hGP : dist G (rationalEuclideanPoint p) ≤ M * dyadicRadius s + d * dyadicRadius r := by
      have := dist_triangle G z (rationalEuclideanPoint p)
      rw [dist_comm z] at this
      nlinarith [mul_le_mul_of_nonneg_right hsqrt hrpos.le]
    exact pow_le_pow_left₀ dist_nonneg hGP 2
  · have hG : ‖G‖ ≤ Z + Real.sqrt d := by
      have h1 : ‖G‖ ≤ ‖z‖ + dist G z := by
        rw [dist_eq_norm]
        calc ‖G‖ = ‖z + (G - z)‖ := by rw [add_sub_cancel]
          _ ≤ ‖z‖ + ‖G - z‖ := norm_add_le _ _
      nlinarith [mul_le_mul_of_nonneg_left hr1 (Real.sqrt_nonneg (d : ℝ))]
    have hsplit : inner ℝ (rationalEuclideanPoint v) G - inner ℝ (rationalEuclideanPoint v) (rationalEuclideanPoint p) =
        inner ℝ (rationalEuclideanPoint v - e) G + inner ℝ e (G - z) +
          (inner ℝ e z - inner ℝ (rationalEuclideanPoint v) (rationalEuclideanPoint p)) := by
      rw [inner_sub_left, inner_sub_right]
      ring
    have hA : |inner ℝ (rationalEuclideanPoint v - e) G| ≤ dyadicRadius r * (Z + Real.sqrt d) := by
      calc |inner ℝ (rationalEuclideanPoint v - e) G|
          ≤ ‖rationalEuclideanPoint v - e‖ * ‖G‖ := abs_real_inner_le_norm _ _
        _ ≤ dyadicRadius r * (Z + Real.sqrt d) := by
          rw [← dist_eq_norm]
          exact mul_le_mul hv hG (norm_nonneg _) hrpos.le
    have hB : |inner ℝ e (G - z)| ≤ Real.sqrt d * dyadicRadius r := by
      calc |inner ℝ e (G - z)| ≤ ‖e‖ * ‖G - z‖ := abs_real_inner_le_norm _ _
        _ ≤ Real.sqrt d * dyadicRadius r := by rw [he, one_mul, ← dist_eq_norm]; exact hGz
    have htot : |inner ℝ (rationalEuclideanPoint v) G - inner ℝ (rationalEuclideanPoint v) (rationalEuclideanPoint p)| ≤
        ((Z : ℝ) + 2 * d + T₀) * dyadicRadius r := by
      rw [hsplit]
      have := abs_add_three (inner ℝ (rationalEuclideanPoint v - e) G) (inner ℝ e (G - z))
        (inner ℝ e z - inner ℝ (rationalEuclideanPoint v) (rationalEuclideanPoint p))
      nlinarith [mul_le_mul_of_nonneg_right hsqrt hrpos.le]
    rw [abs_le] at htot
    have hdot : ∑ j, ((v j : ℚ) : ℝ) * ((realDyadicGrid z r j : ℚ) : ℝ) =
        inner ℝ (rationalEuclideanPoint v) G := by
      have := slab_dot_cast v (realDyadicGrid z r)
      push_cast at this
      exact this
    have hdotp : ∑ j, ((v j : ℚ) : ℝ) * ((p j : ℚ) : ℝ) =
        inner ℝ (rationalEuclideanPoint v) (rationalEuclideanPoint p) := by
      have := slab_dot_cast v p
      push_cast at this
      exact this
    constructor
    · rw [← Rat.cast_le (K := ℝ)]
      push_cast
      rw [hr', hdot, hdotp]
      linarith [htot.1]
    · rw [← Rat.cast_le (K := ℝ)]
      push_cast
      rw [hr', hdot, hdotp]
      linarith [htot.2]

/-- The rank of a member is at most `(2^{r-s} (2M+2d+1))^{d-1} (4dH+1)`. -/
theorem fibreSlab_rank_le {d : ℕ} (hd : 0 < d) (A : Set ℕ) (M H : ℚ)
    (hM : 0 ≤ M) (hH : 0 ≤ H)
    (e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1)
    (p v : Fin d → ℚ) (r s : ℕ) (hsr : s ≤ r)
    (hv : dist (rationalEuclideanPoint v) e ≤ dyadicRadius r)
    (hr2 : 2 * (d : ℝ) * dyadicRadius r ≤ 1)
    (u : BitString) (hu : FibreSlabRel d M H (fibreSlabParam p v r s) u) :
    (enumRank A (FibreSlabRel d M H) (fibreSlabRel_uniformlyREIn A d M H)
        (fibreSlabParam p v r s) u : ℝ) ≤
      ((2 : ℝ) ^ (r - s) * (2 * M + 2 * d + 1)) ^ (d - 1) * (4 * d * H + 1) := by
  classical
  let a := fibreSlabParam p v r s
  let R := FibreSlabRel d M H
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hrpos : 0 < dyadicRadius r := by unfold dyadicRadius; positivity
  have hr' : ((2 : ℝ) ^ r)⁻¹ = dyadicRadius r := by simp [dyadicRadius, inv_pow]
  have h2r : (0 : ℝ) < 2 ^ r := by positivity
  -- a coordinate where `v` is large
  obtain ⟨k0, hk0⟩ := exists_coord_ge_inv_dim e he
  have hvk : 1 / (2 * (d : ℝ)) ≤ |(v k0 : ℝ)| := by
    have hc : |(v k0 : ℝ) - e k0| ≤ dyadicRadius r := by
      have := PiLp.norm_apply_le (rationalEuclideanPoint v - e) k0
      rw [← dist_eq_norm] at this
      simpa [Real.norm_eq_abs] using this.trans hv
    have hsmall : dyadicRadius r ≤ 1 / (2 * d) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h1 : 1 / (2 * (d : ℝ)) = 1 / d - 1 / (2 * d) := by field_simp; ring
    have := abs_sub_abs_le_abs_sub (e k0) ((v k0 : ℝ))
    rw [abs_sub_comm] at hc
    linarith
  -- real data
  let ρ : ℝ := (M : ℝ) * ((2 : ℝ) ^ s)⁻¹ + (d : ℝ) * ((2 : ℝ) ^ r)⁻¹
  let X : Fin d → ℝ := fun j => (2 : ℝ) ^ r * (p j : ℝ)
  let Rr : ℝ := (2 : ℝ) ^ r * ρ
  have hρ : 0 ≤ ρ := by positivity
  let T : Finset (Fin d → ℤ) :=
    (Fintype.piFinset fun j => Finset.Icc ⌈X j - Rr⌉ ⌊X j + Rr⌋).filter
      (fun mz => R a (rationalEuclideanVectorCode d (fun j => (mz j : ℚ))))
  let S : Finset (Fin d → ℚ) := T.image (fun mz j => (mz j : ℚ))
  have hkey : ∀ w, R a w → rationalEuclideanVectorDecode d w ∈ S := by
    intro w hw
    have hw' := (fibreSlabRel_param_iff d M H p v r s w).mp hw
    obtain ⟨hcode, hden, hball, _, _⟩ := hw'
    set m := rationalEuclideanVectorDecode d w with hm
    let mz : Fin d → ℤ := fun j => (m j).num
    have hcast : (fun j => (mz j : ℚ)) = m := by
      funext j
      exact Rat.coe_int_num_of_den_eq_one (rat_vec_den_one_of_sum m hden j)
    refine Finset.mem_image.mpr ⟨mz, ?_, hcast⟩
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro j
      have hρq : 0 ≤ M * ((2 : ℚ) ^ s)⁻¹ + (d : ℚ) * ((2 : ℚ) ^ r)⁻¹ := by positivity
      have hterm : (m j * ((2 : ℚ) ^ r)⁻¹ - p j) ^ 2 ≤
          (M * ((2 : ℚ) ^ s)⁻¹ + (d : ℚ) * ((2 : ℚ) ^ r)⁻¹) ^ 2 :=
        le_trans (Finset.single_le_sum (f := fun i => (m i * ((2 : ℚ) ^ r)⁻¹ - p i) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ j)) hball
      have habs := abs_le_of_sq_le_sq' hterm hρq
      have habsR : -(ρ) ≤ ((m j : ℚ) : ℝ) * ((2 : ℝ) ^ r)⁻¹ - p j ∧
          ((m j : ℚ) : ℝ) * ((2 : ℝ) ^ r)⁻¹ - p j ≤ ρ := by
        constructor
        · have := (Rat.cast_le (K := ℝ)).mpr habs.1; push_cast at this
          dsimp only [ρ]; exact this
        · have := (Rat.cast_le (K := ℝ)).mpr habs.2; push_cast at this
          dsimp only [ρ]; exact this
      have hcast_mz : ((mz j : ℤ) : ℝ) = ((m j : ℚ) : ℝ) := by
        rw [← congrFun hcast j]; push_cast; rfl
      have hmul : ((m j : ℚ) : ℝ) = (2 : ℝ) ^ r * (((m j : ℚ) : ℝ) * ((2 : ℝ) ^ r)⁻¹) := by
        field_simp
      refine Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
      · rw [hcast_mz, hmul]; dsimp only [X, Rr]
        nlinarith [habsR.1]
      · rw [hcast_mz, hmul]; dsimp only [X, Rr]
        nlinarith [habsR.2]
    · show R a _
      rw [hcast, hm, hcode]
      exact hw
  have hinj : ∀ u w, R a u → R a w →
      rationalEuclideanVectorDecode d u = rationalEuclideanVectorDecode d w → u = w := by
    intro u w hu hw huw
    have h1 := ((fibreSlabRel_param_iff d M H p v r s u).mp hu).1
    have h2 := ((fibreSlabRel_param_iff d M H p v r s w).mp hw).1
    rw [← h1, ← h2, huw]
  have hrank := slab_rank_le_card A R (fibreSlabRel_uniformlyREIn A d M H)
    (rationalEuclideanVectorDecode d) a S hkey hinj u hu
  have hST : S.card ≤ T.card := Finset.card_image_le
  -- counting
  have hcount := slab_lattice_card_le (fun j => (v j : ℝ)) k0 (1 / (2 * (d : ℝ)))
    (by positivity) hvk X ((2 : ℝ) ^ r * ∑ j, (v j : ℝ) * (p j : ℝ)) Rr (H : ℝ) (by positivity) (by exact_mod_cast hH) T
    (by
      intro mz hcast_mz
      obtain ⟨hbox, hR⟩ := Finset.mem_filter.mp hcast_mz
      rw [Fintype.mem_piFinset] at hbox
      refine ⟨fun j => ?_, ?_⟩
      · obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hbox j)
        have h1 := Int.ceil_le.mp hlo
        have h2 := Int.le_floor.mp hhi
        rw [abs_le]; constructor <;> linarith
      · have hR' := (fibreSlabRel_param_iff d M H p v r s _).mp hR
        simp only [rationalEuclideanVectorDecode_code] at hR'
        obtain ⟨_, _, _, hlo, hhi⟩ := hR'
        have hloR : -((H : ℝ) * ((2 : ℝ) ^ r)⁻¹) ≤
            (∑ j, (v j : ℝ) * ((mz j : ℝ) * ((2 : ℝ) ^ r)⁻¹))
              - ∑ j, (v j : ℝ) * (p j : ℝ) := by
          have := (Rat.cast_le (K := ℝ)).mpr hlo
          push_cast at this
          exact this
        have hhiR : (∑ j, (v j : ℝ) * ((mz j : ℝ) * ((2 : ℝ) ^ r)⁻¹))
              - ∑ j, (v j : ℝ) * (p j : ℝ) ≤
            (H : ℝ) * ((2 : ℝ) ^ r)⁻¹ := by
          have := (Rat.cast_le (K := ℝ)).mpr hhi
          push_cast at this
          exact this
        have hscale : ∑ j, (v j : ℝ) * (mz j : ℝ) - (2 : ℝ) ^ r * ∑ j, (v j : ℝ) * (p j : ℝ) =
            (2 : ℝ) ^ r * ((∑ j, (v j : ℝ) * ((mz j : ℝ) * ((2 : ℝ) ^ r)⁻¹))
              - ∑ j, (v j : ℝ) * (p j : ℝ)) := by
          have hsum : ∑ j, (v j : ℝ) * (mz j : ℝ) =
              (2 : ℝ) ^ r * ∑ j, (v j : ℝ) * ((mz j : ℝ) * ((2 : ℝ) ^ r)⁻¹) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            field_simp
          rw [hsum]; ring
        rw [hscale, abs_mul, abs_of_pos h2r]
        have hinv : (2 : ℝ) ^ r * ((2 : ℝ) ^ r)⁻¹ = 1 := by field_simp
        have hy := abs_le.mpr ⟨hloR, hhiR⟩
        calc (2 : ℝ) ^ r * |(∑ j, (v j : ℝ) * ((mz j : ℝ) * ((2 : ℝ) ^ r)⁻¹))
              - ∑ j, (v j : ℝ) * (p j : ℝ)|
            ≤ (2 : ℝ) ^ r * ((H : ℝ) * ((2 : ℝ) ^ r)⁻¹) :=
              mul_le_mul_of_nonneg_left hy h2r.le
          _ = H := by field_simp)
  -- numeric simplification
  have hRr : 2 * Rr + 1 ≤ (2 : ℝ) ^ (r - s) * (2 * M + 2 * d + 1) := by
    have hpow : (2 : ℝ) ^ r * ((2 : ℝ) ^ s)⁻¹ = (2 : ℝ) ^ (r - s) := by
      rw [pow_sub₀ (2 : ℝ) (by norm_num) hsr]
    have hinv : (2 : ℝ) ^ r * ((2 : ℝ) ^ r)⁻¹ = 1 := by field_simp
    have h1 : (1 : ℝ) ≤ 2 ^ (r - s) := one_le_pow₀ (by norm_num)
    have hMr : (0 : ℝ) ≤ M := by exact_mod_cast hM
    have : Rr = (M : ℝ) * 2 ^ (r - s) + d := by
      dsimp only [Rr, ρ]
      rw [mul_add, ← mul_assoc, mul_comm ((2 : ℝ) ^ r) (M : ℝ), mul_assoc, hpow,
        ← mul_assoc, mul_comm ((2 : ℝ) ^ r) (d : ℝ), mul_assoc, hinv, mul_one]
    rw [this]
    nlinarith
  have hκ : 2 * (H : ℝ) / (1 / (2 * (d : ℝ))) + 1 = 4 * d * H + 1 := by
    field_simp; ring
  rw [hκ] at hcount
  have hRrnn : 0 ≤ 2 * Rr + 1 := by positivity
  calc (enumRank A (FibreSlabRel d M H) (fibreSlabRel_uniformlyREIn A d M H)
        (fibreSlabParam p v r s) u : ℝ) ≤ (T.card : ℝ) := by
        exact_mod_cast hrank.trans hST
    _ ≤ (2 * Rr + 1) ^ (d - 1) * (4 * d * H + 1) := hcount
    _ ≤ ((2 : ℝ) ^ (r - s) * (2 * M + 2 * d + 1)) ^ (d - 1) * (4 * d * H + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact pow_le_pow_left₀ hRrnn hRr _

/-- Decoder: scale the integer record by the fine precision read from the
parameter record. -/
def fibreSlabDecode (d : ℕ) (w : BitString) : BitString :=
  rationalEuclideanVectorCode d (fun j => rationalEuclideanVectorDecode d (decodeSecond w) j *
    ((2 : ℚ) ^ (decodeBits (decodeSecond (decodeFirst (decodeFirst w)))))⁻¹)

theorem fibreSlabDecode_computable (d : ℕ) : Computable (fibreSlabDecode d) := by
  have hm := (rationalEuclideanVectorDecode_computable d).comp decodeSecond_computable
  have hr : Computable (fun w : BitString => decodeBits (decodeSecond (decodeFirst (decodeFirst w)))) :=
    decodeBits_computable.comp (decodeSecond_computable.comp
      (decodeFirst_computable.comp decodeFirst_computable))
  have her := computable_rational_dyadic_unit.comp hr
  have hvec : Computable (fun w : BitString => fun j : Fin d =>
      rationalEuclideanVectorDecode d (decodeSecond w) j *
        ((2 : ℚ) ^ (decodeBits (decodeSecond (decodeFirst (decodeFirst w)))))⁻¹) := by
    apply computable_rational_coordinates
    intro j
    exact computable₂_ratMul.comp (Computable.fin_app.comp hm (Computable.const j)) her
  exact (rationalEuclideanVectorCode_computable d).comp hvec

theorem fibreSlabDecode_grid {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (p v : Fin d → ℚ)
    (r s : ℕ) :
    fibreSlabDecode d (pairCode (fibreSlabParam p v r s)
      (rationalEuclideanVectorCode d (slabGridInt z r))) =
      rationalEuclideanVectorCode d (realDyadicGrid z r) := by
  simp only [fibreSlabDecode, fibreSlabParam, decodeFirst_pairCode,
    decodeSecond_pairCode, rationalEuclideanVectorDecode_code, natBits, decodeBits_natBits]
  rw [← slabGridInt_scale z r]

/-- **Refinement inside a fibre slab.** With a coarse rational centre `p`
at precision `s` and a rational direction `v` available, and `e · z` within
`T₀ 2^{-r}` of `v · p`, the grid point of `z` at precision `r` costs
`(d-1)(r-s) + O(log r)`. -/
theorem fibreSlab_refinement (d : ℕ) (hd : 0 < d) (A : Set ℕ) (M Z T₀ : ℚ)
    (hM : 0 ≤ M) (hZ : 0 ≤ Z) (hT₀ : 0 ≤ T₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : BitString) (z e : EuclideanSpace ℝ (Fin d))
      (p v : Fin d → ℚ) (r s : ℕ),
      ‖e‖ = 1 → ‖z‖ ≤ Z → s ≤ r → 2 * (d : ℝ) * dyadicRadius r ≤ 1 →
      dist (rationalEuclideanPoint v) e ≤ dyadicRadius r →
      |inner ℝ e z - inner ℝ (rationalEuclideanPoint v) (rationalEuclideanPoint p)| ≤
        T₀ * dyadicRadius r →
      dist (rationalEuclideanPoint p) z ≤ M * dyadicRadius s →
      (advisedPrecisionComplexityNat d A z r τ : ℝ) ≤
        (oraclePrefixComplexityNat A
          (pairCode (rationalEuclideanVectorCode d p) (rationalEuclideanVectorCode d v)) τ : ℝ) +
        ((d : ℝ) - 1) * ((r : ℝ) - s) + C * Real.logb 2 ((r : ℝ) + 2) + C := by
  let H : ℚ := Z + 2 * d + T₀
  have hH : 0 ≤ H := by positivity
  let Rel := FibreSlabRel d M H
  have hRel := fibreSlabRel_uniformlyREIn A d M H
  obtain ⟨cR, hcR⟩ := oraclePrefixComplexityNat_le_enumRank A Rel hRel
  obtain ⟨cL, hcL⟩ := oracleComplexity_le_length_add_log A
  obtain ⟨cG, hG⟩ := advisedPrecisionComplexity_gridCode_equiv d hd A
  obtain ⟨cF, hcF⟩ := oracle_output_map_le A (fibreSlabDecode d) (fibreSlabDecode_computable d)
  obtain ⟨cCh, hCh⟩ := oracle_string_chain_in_context A
  obtain ⟨cCm, hCm⟩ := oracle_condition_map_le A decodeSecond decodeSecond_computable
  have hpc : Computable (fun w : BitString × ℕ => pairCode w.1 (natBits w.2)) := by
    have h := pairCode_computable.comp
      (Computable.fst.pair (natBits_computable.comp Computable.snd))
    exact h
  obtain ⟨cP, hP⟩ := oracle_precision_parameter_conditional_cost A
    (fun w : BitString × ℕ => pairCode w.1 (natBits w.2)) hpc
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let B : ℝ := 2 * M + 2 * d + 1
  let W : ℝ := 4 * d * H + 1
  have hMr : (0 : ℝ) ≤ M := by exact_mod_cast hM
  have hHr : (0 : ℝ) ≤ H := by exact_mod_cast hH
  have hB : 1 ≤ B := by dsimp only [B]; linarith
  have hW : 1 ≤ W := by dsimp only [W]; nlinarith
  have hlB : 0 ≤ Real.logb 2 B := Real.logb_nonneg (by norm_num) hB
  have hlW : 0 ≤ Real.logb 2 W := Real.logb_nonneg (by norm_num) hW
  let C₁ : ℝ := 2 + ((d : ℝ) - 1) * Real.logb 2 B + Real.logb 2 W
  have hC₁ : 2 ≤ C₁ := by
    dsimp only [C₁]; nlinarith [mul_nonneg (sub_nonneg.mpr hdR) hlB]
  have hlD : 0 ≤ Real.logb 2 ((d : ℝ) + C₁ + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  let C : ℝ := |cG| + 6 + C₁ + 2 * Real.logb 2 ((d : ℝ) + C₁ + 1) + |cL| + cR + cCm +
    |cCh| + cF + 2 * |cP|
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro τ z e p v r s he hz hsr hr2 hv ht hp
  have hrpos : 0 < dyadicRadius r := by unfold dyadicRadius; positivity
  have hr1 : dyadicRadius r ≤ 1 := by nlinarith
  let a := fibreSlabParam p v r s
  let X := pairCode (rationalEuclideanVectorCode d p) (rationalEuclideanVectorCode d v)
  let u := rationalEuclideanVectorCode d (slabGridInt z r)
  let Gc := rationalEuclideanVectorCode d (realDyadicGrid z r)
  have hu : Rel a u := fibreSlab_member_grid hd M Z z e p v r s T₀ he hz hv ht hp hr1
  let i := enumRank A Rel hRel a u
  have hi0 : 0 < i := enumRank_pos A Rel hRel a u hu
  have hiN := fibreSlab_rank_le hd A M H hM hH e he p v r s hsr hv hr2 u hu
  let L := Real.logb 2 ((r : ℝ) + 2)
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  -- (1)
  have h1 := (hG τ z r).1
  -- (2)
  have h2 : (oraclePrefixComplexityNat A Gc τ : ℝ) ≤
      (oraclePrefixComplexityNat A (pairCode a u) τ : ℝ) + cF := by
    have := hcF (pairCode a u) τ
    rw [fibreSlabDecode_grid] at this
    exact_mod_cast this
  -- (3)
  have h3 := (hCh τ a u).1
  -- (4)
  have h4 : (oraclePrefixComplexityNat A u (pairCode τ a) : ℝ) ≤
      (oraclePrefixComplexityNat A u a : ℝ) + cCm := by
    have := hCm u (pairCode τ a)
    rw [decodeSecond_pairCode] at this
    exact_mod_cast this
  -- (5)
  have h5 : (oraclePrefixComplexityNat A u a : ℝ) ≤ (oracleNatComplexity A i : ℝ) + cR := by
    exact_mod_cast hcR a u hu
  -- (6)
  have h6 : (oraclePrefixComplexityNat A a τ : ℝ) ≤
      (oraclePrefixComplexityNat A (pairCode X (natBits r)) τ : ℝ) +
        2 * Real.logb 2 ((s : ℝ) + 1) + cP :=
    hP (pairCode X (natBits r)) τ s
  have h6' : (oraclePrefixComplexityNat A (pairCode X (natBits r)) τ : ℝ) ≤
      (oraclePrefixComplexityNat A X τ : ℝ) + 2 * Real.logb 2 ((r : ℝ) + 1) + cP :=
    hP X τ r
  have h11' : Real.logb 2 ((r : ℝ) + 1) ≤ L :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  -- (7)
  have h7 := hcL (natBits i)
  change (oracleNatComplexity A i : ℝ) ≤ ((Nat.bits i).length : ℝ) +
    2 * Real.logb 2 (((Nat.bits i).length : ℝ) + 1) + cL at h7
  -- (8)
  have h8 := length_bits_le_logb_add_one i
  -- (9)
  let k : ℕ := r - s
  have hk : ((k : ℕ) : ℝ) = (r : ℝ) - s := by
    dsimp only [k]; rw [Nat.cast_sub hsr]
  let Nr : ℝ := ((2 : ℝ) ^ k * B) ^ (d - 1) * W
  have hNr1 : 1 ≤ Nr := by
    dsimp only [Nr]
    have : 1 ≤ (2 : ℝ) ^ k * B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hB
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ this) hW
  have hlogNr : Real.logb 2 Nr = ((d : ℝ) - 1) * ((r : ℝ) - s) +
      ((d : ℝ) - 1) * Real.logb 2 B + Real.logb 2 W := by
    dsimp only [Nr]
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ k * B := by positivity
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), Nat.cast_sub hd, hk]
    push_cast
    ring
  have hiNr : (i : ℝ) ≤ Nr := hiN
  have h9 : Real.logb 2 ((i : ℝ) + 1) ≤ 1 + Real.logb 2 Nr := by
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi0
    calc Real.logb 2 ((i : ℝ) + 1) ≤ Real.logb 2 (2 * Nr) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      _ = 1 + Real.logb 2 Nr := by
          rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
  have hlen : ((Nat.bits i).length : ℝ) ≤ ((d : ℝ) - 1) * ((r : ℝ) - s) + C₁ := by
    dsimp only [C₁]; linarith
  -- (10)
  have hrs : (r : ℝ) - s ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have hrs0 : 0 ≤ (r : ℝ) - s := by rw [← hk]; positivity
  have h10 : Real.logb 2 (((Nat.bits i).length : ℝ) + 1) ≤
      L + Real.logb 2 ((d : ℝ) + C₁ + 1) := by
    have hbound : ((Nat.bits i).length : ℝ) + 1 ≤ ((r : ℝ) + 2) * ((d : ℝ) + C₁ + 1) := by
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith [mul_le_mul_of_nonneg_left hrs (sub_nonneg.mpr hdR)]
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hbound
    rw [Real.logb_mul (by positivity) (by positivity)] at this
    exact this
  -- (11)
  have h11 : Real.logb 2 ((s : ℝ) + 1) ≤ L := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    have : (s : ℝ) ≤ r := by exact_mod_cast hsr
    linarith
  have hcGL : cG * L ≤ |cG| * L := mul_le_mul_of_nonneg_right (le_abs_self cG) hL
  have hCge : |cG| + 6 ≤ C := by
    dsimp only [C]
    have := abs_nonneg cL; have := abs_nonneg cCh; have := abs_nonneg cP
    have : (0 : ℝ) ≤ cR := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ cCm := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ cF := Nat.cast_nonneg _
    linarith
  have hCL : (|cG| + 6) * L ≤ C * L := mul_le_mul_of_nonneg_right hCge hL
  have hconst : C₁ + 2 * Real.logb 2 ((d : ℝ) + C₁ + 1) + cL + cR + cCm + cCh + cF + 2 * cP + cG ≤ C := by
    dsimp only [C]
    linarith [le_abs_self cL, le_abs_self cCh, le_abs_self cP, le_abs_self cG]
  change (advisedPrecisionComplexityNat d A z r τ : ℝ) ≤
    (oraclePrefixComplexityNat A X τ : ℝ) + ((d : ℝ) - 1) * ((r : ℝ) - s) + C * L + C
  linarith only [h1, h2, h3, h4, h5, h6, h6', h7, hlen, h10, h11, h11', hcGL, hCL, hconst]


end Kolmogorov.PointToSet
