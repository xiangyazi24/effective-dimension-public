/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.SumProductElimination

/-!
# Iterating the elimination step

Bookkeeping for O'Regan–Shmerkin–Wang (arXiv:2511.21656), proof of Theorem 1.1: starting from
`|v · A^(m+1)| ≥ λ`, apply `le_volume_dirProj_tail_prodDiff` `m` times with summand counts that
depend only on uniform bounds (`λ`, a lower bound on the diameter, an upper bound on `|a|`), and
keep track of the containment of the iterated sets in `M·K^(P) − M·K^(P)`.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace Kolmogorov.PointToSet

/-! ### Signed multiples of a set -/

/-- `L Z − L Z`, the differences of two `L`-fold sums from `Z`. -/
def sdiffSet (L : ℕ) (Z : Set ℝ) : Set ℝ := L • Z - L • Z

theorem sdiffSet_add_mem {Z : Set ℝ} {k l : ℕ} {x y : ℝ} (hx : x ∈ sdiffSet k Z)
    (hy : y ∈ sdiffSet l Z) : x + y ∈ sdiffSet (k + l) Z := by
  obtain ⟨s, hs, t, ht, rfl⟩ := hx
  obtain ⟨s', hs', t', ht', rfl⟩ := hy
  refine ⟨s + s', ?_, t + t', ?_, by ring⟩ <;> rw [add_nsmul]
  · exact Set.add_mem_add hs hs'
  · exact Set.add_mem_add ht ht'

theorem sdiffSet_neg_mem {Z : Set ℝ} {k : ℕ} {x : ℝ} (hx : x ∈ sdiffSet k Z) :
    -x ∈ sdiffSet k Z := by
  obtain ⟨s, hs, t, ht, rfl⟩ := hx
  exact ⟨t, ht, s, hs, by ring⟩

theorem mem_nsmul_of_mul_mem {X Y : Set ℝ} {x y : ℝ} (hx : x ∈ X) :
    ∀ b : ℕ, y ∈ b • Y → x * y ∈ b • (X * Y)
  | 0, hy => by
      rw [zero_nsmul] at hy ⊢
      rw [Set.mem_zero] at hy ⊢
      rw [hy, mul_zero]
  | b + 1, hy => by
      rw [succ_nsmul] at hy ⊢
      obtain ⟨y1, hy1, y2, hy2, rfl⟩ := hy
      rw [mul_add]
      exact Set.add_mem_add (mem_nsmul_of_mul_mem hx b hy1) (Set.mul_mem_mul hx hy2)

theorem mul_mem_nsmul_mul {X Y : Set ℝ} {y : ℝ} {b : ℕ} (hy : y ∈ b • Y) :
    ∀ (a : ℕ) {x : ℝ}, x ∈ a • X → x * y ∈ (a * b) • (X * Y)
  | 0, x, hx => by
      rw [zero_nsmul, Set.mem_zero] at hx
      rw [hx, zero_mul, zero_mul, zero_nsmul, Set.mem_zero]
  | a + 1, x, hx => by
      rw [succ_nsmul] at hx
      obtain ⟨x1, hx1, x2, hx2, rfl⟩ := hx
      rw [add_mul, add_mul, one_mul, add_nsmul]
      exact Set.add_mem_add (mul_mem_nsmul_mul hy a hx1) (mem_nsmul_of_mul_mem hx2 b hy)

theorem sdiffSet_mul_mem {X : Set ℝ} {M : ℕ} {x y : ℝ} (hx : x ∈ sdiffSet M X)
    (hy : y ∈ sdiffSet M X) : x * y ∈ sdiffSet (2 * (M * M)) (X * X) := by
  obtain ⟨s, hs, t, ht, rfl⟩ := hx
  obtain ⟨s', hs', t', ht', rfl⟩ := hy
  refine ⟨s * s' + t * t', ?_, s * t' + t * s', ?_, by ring⟩ <;> rw [two_mul, add_nsmul]
  · exact Set.add_mem_add (mul_mem_nsmul_mul hs' M hs) (mul_mem_nsmul_mul ht' M ht)
  · exact Set.add_mem_add (mul_mem_nsmul_mul ht' M hs) (mul_mem_nsmul_mul hs' M ht)

theorem nsmul_sdiffSet_mem {Z : Set ℝ} {R : ℕ} :
    ∀ (N : ℕ) {x : ℝ}, x ∈ N • sdiffSet R Z → x ∈ sdiffSet (N * R) Z
  | 0, x, hx => by
      rw [zero_nsmul, Set.mem_zero] at hx
      exact ⟨0, by simp, 0, by simp, by simp [hx]⟩
  | N + 1, x, hx => by
      rw [succ_nsmul] at hx
      obtain ⟨x1, hx1, x2, hx2, rfl⟩ := hx
      rw [add_mul, one_mul]
      exact sdiffSet_add_mem (nsmul_sdiffSet_mem N hx1) hx2

/-- Containment of `prodDiff A N` when `A ⊆ M·X − M·X`. -/
theorem prodDiff_subset_sdiffSet {A X : Set ℝ} {M : ℕ} (hA : A ⊆ sdiffSet M X) (N : ℕ) :
    prodDiff A N ⊆ sdiffSet (4 * N * (M * M)) (X * X) := by
  have hAA : A * A ⊆ sdiffSet (2 * (M * M)) (X * X) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact sdiffSet_mul_mem (hA ha) (hA hb)
  rintro _ ⟨s, hs, t, ht, rfl⟩
  have hs' := nsmul_sdiffSet_mem N (Set.nsmul_subset_nsmul_left hAA hs)
  have ht' := nsmul_sdiffSet_mem N (Set.nsmul_subset_nsmul_left hAA ht)
  have := sdiffSet_add_mem hs' (sdiffSet_neg_mem ht')
  rw [← sub_eq_add_neg] at this
  show s - t ∈ _
  convert this using 2
  ring

/-! ### Size bounds -/

theorem abs_le_of_mem_nsmul {Z : Set ℝ} {B : ℝ} (hZ : ∀ z ∈ Z, |z| ≤ B) :
    ∀ (k : ℕ) {x : ℝ}, x ∈ k • Z → |x| ≤ k * B
  | 0, x, hx => by
      rw [zero_nsmul, Set.mem_zero] at hx
      simp [hx]
  | k + 1, x, hx => by
      rw [succ_nsmul] at hx
      obtain ⟨x1, hx1, x2, hx2, rfl⟩ := hx
      have h1 := abs_le_of_mem_nsmul hZ k hx1
      have h2 := hZ x2 hx2
      calc |x1 + x2| ≤ |x1| + |x2| := abs_add_le _ _
        _ ≤ k * B + B := add_le_add h1 h2
        _ = ((k + 1 : ℕ) : ℝ) * B := by push_cast; ring

theorem abs_le_of_mem_prodDiff {A : Set ℝ} {M : ℝ} (hA : ∀ a ∈ A, |a| ≤ M) (N : ℕ) {x : ℝ}
    (hx : x ∈ prodDiff A N) : |x| ≤ 2 * N * M ^ 2 := by
  have hAA : ∀ z ∈ A * A, |z| ≤ M ^ 2 := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [abs_mul, sq]
    exact mul_le_mul (hA a ha) (hA b hb) (abs_nonneg _) ((abs_nonneg a).trans (hA a ha))
  obtain ⟨s, hs, t, ht, rfl⟩ := hx
  have h1 := abs_le_of_mem_nsmul hAA N hs
  have h2 := abs_le_of_mem_nsmul hAA N ht
  calc |s - t| ≤ |s| + |t| := abs_sub _ _
    _ ≤ N * M ^ 2 + N * M ^ 2 := add_le_add h1 h2
    _ = 2 * N * M ^ 2 := by ring

/-- The diameter squares under `A ↦ prodDiff A N` (`N ≥ 1`). -/
theorem sq_diam_le_diam_prodDiff {A : Set ℝ} (hA : IsCompact A) (hAne : A.Nonempty) {N : ℕ}
    (hN : 1 ≤ N) :
    (sSup A - sInf A) ^ 2 ≤ sSup (prodDiff A N) - sInf (prodDiff A N) := by
  set D := sSup A - sInf A
  have hsup := hA.sSup_mem hAne
  have hinf := hA.sInf_mem hAne
  have hP : IsCompact (prodDiff A N) := isCompact_prodDiff hA N
  have hmem : ∀ a ∈ A, a * D ∈ prodDiff A N ∧ -(a * D) ∈ prodDiff A N := by
    intro a ha
    have h1 : sSup A * a - sInf A * a ∈ prodDiff A N :=
      prodDiff_mono hAne hN (prodDiff_one_mem hsup hinf ha)
    have heq : sSup A * a - sInf A * a = a * D := by simp only [D]; ring
    rw [heq] at h1
    exact ⟨h1, prodDiff_neg_mem h1⟩
  have hbig : ∃ a ∈ A, D / 2 ≤ |a| := by
    by_contra h
    push Not at h
    have h1 := h _ hsup
    have h2 := h _ hinf
    have : D ≤ |sSup A| + |sInf A| := by
      simp only [D]
      calc sSup A - sInf A ≤ |sSup A - sInf A| := le_abs_self _
        _ ≤ |sSup A| + |sInf A| := abs_sub _ _
    linarith
  obtain ⟨a, ha, haD⟩ := hbig
  have hD0 : 0 ≤ D := by
    simp only [D]
    linarith [csInf_le hA.bddBelow ha, le_csSup hA.bddAbove ha]
  obtain ⟨hx1, hx2⟩ := hmem a ha
  have hs1 := le_csSup hP.bddAbove hx1
  have hs2 := le_csSup hP.bddAbove hx2
  have hi1 := csInf_le hP.bddBelow hx1
  have hi2 := csInf_le hP.bddBelow hx2
  have habs : 2 * |a * D| ≤ sSup (prodDiff A N) - sInf (prodDiff A N) := by
    rcases abs_cases (a * D) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  rw [abs_mul, abs_of_nonneg hD0] at habs
  nlinarith

/-! ### Uniform parameters -/

/-- Uniform bounds carried through the iteration: measure lower bound `lam`, diameter lower bound
`Dlo`, absolute bound `Mabs`, and the containment `A ⊆ Mk·K^P − Mk·K^P`. -/
structure ElimParams where
  lam : ℝ
  Dlo : ℝ
  Mabs : ℝ
  Mk : ℕ
  P : ℕ

/-- Summand count of one step, uniform in the set. -/
noncomputable def elimStepN (m : ℕ) (p : ElimParams) : ℕ :=
  12 * elimCount m (2 * p.Mabs) p.lam + 8

/-- Parameters after one elimination step. -/
noncomputable def elimStep (m : ℕ) (p : ElimParams) : ElimParams where
  lam := p.Dlo * p.lam
  Dlo := p.Dlo ^ 2
  Mabs := 2 * elimStepN m p * p.Mabs ^ 2
  Mk := 4 * elimStepN m p * (p.Mk * p.Mk)
  P := 2 * p.P

/-- Parameters after `m` elimination steps (from dimension `m+1` down to `1`). -/
noncomputable def elimIter : ℕ → ElimParams → ElimParams
  | 0, p => p
  | m + 1, p => elimIter m (elimStep m p)

theorem elimCount_mono {m : ℕ} {D D' lam : ℝ} (hlam : 0 < lam) (hDD' : D ≤ D') :
    elimCount m D lam ≤ elimCount m D' lam := by
  unfold elimCount
  gcongr

theorem dirCube_tail {m : ℕ} {v : Fin (m + 2) → ℝ} (hv : v ∈ dirCube (m + 2)) :
    Fin.tail v ∈ dirCube (m + 1) := fun j _ => hv j.succ trivial

/-- The quantitative conditions on the current set. -/
structure ElimBounds (p : ElimParams) (A : Set ℝ) : Prop where
  compact : IsCompact A
  nonempty : A.Nonempty
  abs_le : ∀ a ∈ A, |a| ≤ p.Mabs
  diam : p.Dlo ≤ sSup A - sInf A
  Dlo_pos : 0 < p.Dlo
  lam_pos : 0 < p.lam

/-- The set conditions carried through the iteration. -/
structure ElimInvariant (K : Set ℝ) (p : ElimParams) (A : Set ℝ) : Prop
    extends ElimBounds p A where
  sub : A ⊆ sdiffSet p.Mk (K ^ p.P)

/-- One step preserves the bounds and the measure bound. -/
theorem ElimBounds.step {p : ElimParams} {A : Set ℝ} (h : ElimBounds p A)
    {m : ℕ} {v : Fin (m + 2) → ℝ} (hv : v ∈ dirCube (m + 2))
    (hS : ENNReal.ofReal p.lam ≤ volume (dirProj v '' Set.pi univ fun _ => A)) :
    ElimBounds (elimStep m p) (prodDiff A (elimStepN m p)) ∧
      ENNReal.ofReal (elimStep m p).lam ≤
        volume (dirProj (Fin.tail v) '' Set.pi univ fun _ => prodDiff A (elimStepN m p)) := by
  have hDle : sSup A - sInf A ≤ 2 * p.Mabs := by
    have h1 := h.abs_le _ (h.compact.sSup_mem h.nonempty)
    have h2 := h.abs_le _ (h.compact.sInf_mem h.nonempty)
    calc sSup A - sInf A ≤ |sSup A - sInf A| := le_abs_self _
      _ ≤ |sSup A| + |sInf A| := abs_sub _ _
      _ ≤ 2 * p.Mabs := by linarith
  have hN1 : 1 ≤ elimStepN m p := by unfold elimStepN; omega
  have hmono : prodDiff A (12 * elimCount m (sSup A - sInf A) p.lam + 8) ⊆
      prodDiff A (elimStepN m p) := by
    refine prodDiff_mono h.nonempty ?_
    unfold elimStepN
    have := elimCount_mono (m := m) h.lam_pos hDle
    omega
  refine ⟨⟨isCompact_prodDiff h.compact _, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨a, ha⟩ := h.nonempty
    exact ⟨_, prodDiff_mono h.nonempty hN1 (prodDiff_one_mem ha ha ha)⟩
  · intro x hx
    exact abs_le_of_mem_prodDiff h.abs_le _ hx
  · show p.Dlo ^ 2 ≤ _
    refine le_trans ?_ (sq_diam_le_diam_prodDiff h.compact h.nonempty hN1)
    exact pow_le_pow_left₀ h.Dlo_pos.le h.diam 2
  · exact pow_pos h.Dlo_pos 2
  · exact mul_pos h.Dlo_pos h.lam_pos
  · have hel := le_volume_dirProj_tail_prodDiff h.compact h.nonempty hv h.lam_pos hS
    refine le_trans ?_ (hel.trans (measure_mono (image_mono (Set.pi_mono fun _ _ => hmono))))
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h.diam h.lam_pos.le)

/-- One step preserves the invariant and the measure bound. -/
theorem ElimInvariant.step {K : Set ℝ} {p : ElimParams} {A : Set ℝ} (h : ElimInvariant K p A)
    {m : ℕ} {v : Fin (m + 2) → ℝ} (hv : v ∈ dirCube (m + 2))
    (hS : ENNReal.ofReal p.lam ≤ volume (dirProj v '' Set.pi univ fun _ => A)) :
    ElimInvariant K (elimStep m p) (prodDiff A (elimStepN m p)) ∧
      ENNReal.ofReal (elimStep m p).lam ≤
        volume (dirProj (Fin.tail v) '' Set.pi univ fun _ => prodDiff A (elimStepN m p)) := by
  obtain ⟨hb, hS'⟩ := h.toElimBounds.step hv hS
  refine ⟨⟨hb, ?_⟩, hS'⟩
  show _ ⊆ sdiffSet (4 * elimStepN m p * (p.Mk * p.Mk)) (K ^ (2 * p.P))
  rw [two_mul, pow_add]
  exact prodDiff_subset_sdiffSet h.sub _

/-- In dimension one the projected set is a dilate of `A` by `v₀ ≤ 1`. -/
theorem volume_dirProj_one_le {A : Set ℝ} {v : Fin 1 → ℝ} (hv : v ∈ dirCube 1) :
    volume (dirProj v '' Set.pi univ fun _ => A) ≤ volume A := by
  have hsub : dirProj v '' Set.pi univ (fun _ => A) ⊆ v 0 • A := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x 0, hx 0 trivial, by simp [dirProj]⟩
  refine (measure_mono hsub).trans ?_
  rw [Measure.addHaar_smul, Module.finrank_self, pow_one]
  have hv0 := hv 0 trivial
  have : ENNReal.ofReal |v 0| ≤ 1 := by
    rw [abs_of_nonneg (by linarith [hv0.1])]
    exact ENNReal.ofReal_le_one.2 hv0.2
  calc ENNReal.ofReal |v 0| * volume A ≤ 1 * volume A := by gcongr
    _ = volume A := one_mul _

/-- **Iteration.** From `|v · A^(m+1)| ≥ λ` under the invariant, the final signed product set
`Mk·K^P − Mk·K^P` (parameters `elimIter m p`) has measure at least `(elimIter m p).lam`. -/
theorem ElimInvariant.iterate (K : Set ℝ) :
    ∀ (m : ℕ) {p : ElimParams} {A : Set ℝ}, ElimInvariant K p A →
      ∀ {v : Fin (m + 1) → ℝ}, v ∈ dirCube (m + 1) →
        ENNReal.ofReal p.lam ≤ volume (dirProj v '' Set.pi univ fun _ => A) →
        ENNReal.ofReal (elimIter m p).lam ≤
          volume (sdiffSet (elimIter m p).Mk (K ^ (elimIter m p).P))
  | 0, p, A, h, v, hv, hS => by
      simp only [elimIter]
      exact hS.trans ((volume_dirProj_one_le hv).trans (measure_mono h.sub))
  | m + 1, p, A, h, v, hv, hS => by
      obtain ⟨h', hS'⟩ := h.step hv hS
      exact ElimInvariant.iterate K m h' (dirCube_tail hv) hS'

end Kolmogorov.PointToSet
