/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CubeMarstrand
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Algebra.Order.Round

/-!
# Eliminating a direction from a projected product set

O'Regan–Shmerkin–Wang (arXiv:2511.21656), Lemma 3.2, simplified. For compact `A ⊂ ℝ` of
diameter `D > 0` and a direction `v ∈ [1/2,1]^(m+2)` with `|v · A^(m+2)| ≥ λ > 0`,
the set `A₁ = N(A·A) − N(A·A)` satisfies `|v' · A₁^(m+1)| ≥ D λ`, where `v'` drops the first
coordinate and `N` depends only on `m`, `D` and `λ`.

The source proof places lattice translates of `A^n` in a cylinder (Blichfeldt, its Lemma 3.1)
and finds two whose projections overlap. Here the overlap comes from a one-parameter family of
lattice vectors `(k, p_k, 0, …, 0)` with `|v₀ k + v₁ p_k| ≤ 1/2`, and the pigeonhole is on
Lebesgue measure in an interval; no orthogonal change of variables is needed.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace Kolmogorov.PointToSet

/-! ### Signed sums of products -/

/-- `N(A·A) − N(A·A)`. -/
def prodDiff (A : Set ℝ) (k : ℕ) : Set ℝ := k • (A * A) - k • (A * A)

theorem prodDiff_add_mem {A : Set ℝ} {k l : ℕ} {x y : ℝ} (hx : x ∈ prodDiff A k)
    (hy : y ∈ prodDiff A l) : x + y ∈ prodDiff A (k + l) := by
  obtain ⟨s, hs, t, ht, rfl⟩ := hx
  obtain ⟨s', hs', t', ht', rfl⟩ := hy
  refine ⟨s + s', ?_, t + t', ?_, by ring⟩ <;> rw [add_nsmul]
  · exact Set.add_mem_add hs hs'
  · exact Set.add_mem_add ht ht'

theorem prodDiff_neg_mem {A : Set ℝ} {k : ℕ} {x : ℝ} (hx : x ∈ prodDiff A k) :
    -x ∈ prodDiff A k := by
  obtain ⟨s, hs, t, ht, rfl⟩ := hx
  exact ⟨t, ht, s, hs, by ring⟩

theorem prodDiff_mono {A : Set ℝ} (hA : A.Nonempty) {k l : ℕ} (hkl : k ≤ l) :
    prodDiff A k ⊆ prodDiff A l := by
  rintro _ ⟨s, hs, t, ht, rfl⟩
  obtain ⟨a, ha⟩ := hA
  have hw : (l - k) • (a * a) ∈ (l - k) • (A * A) := Set.nsmul_mem_nsmul (Set.mul_mem_mul ha ha)
  have hl : l • (A * A) = k • (A * A) + (l - k) • (A * A) := by
    rw [← add_nsmul, Nat.add_sub_cancel' hkl]
  refine ⟨s + (l - k) • (a * a), ?_, t + (l - k) • (a * a), ?_, by ring⟩ <;> rw [hl]
  · exact Set.add_mem_add hs hw
  · exact Set.add_mem_add ht hw

theorem prodDiff_one_mem {A : Set ℝ} {a b y : ℝ} (ha : a ∈ A) (hb : b ∈ A) (hy : y ∈ A) :
    a * y - b * y ∈ prodDiff A 1 :=
  ⟨a * y, by simpa using Set.mul_mem_mul ha hy, b * y, by simpa using Set.mul_mem_mul hb hy, rfl⟩

theorem prodDiff_natMul_mem {A : Set ℝ} {k : ℕ} {x : ℝ} (hx : x ∈ prodDiff A k) (n : ℕ) :
    (n : ℝ) * x ∈ prodDiff A (n * k) := by
  obtain ⟨s, hs, t, ht, rfl⟩ := hx
  refine ⟨n • s, ?_, n • t, ?_, by rw [nsmul_eq_mul, nsmul_eq_mul]; ring⟩ <;>
    rw [mul_comm, mul_nsmul]
  · exact Set.nsmul_mem_nsmul hs
  · exact Set.nsmul_mem_nsmul ht

theorem prodDiff_intMul_mem {A : Set ℝ} {k : ℕ} {x : ℝ} (hx : x ∈ prodDiff A k) (z : ℤ) :
    (z : ℝ) * x ∈ prodDiff A (z.natAbs * k) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using prodDiff_natMul_mem hx n
  · have := prodDiff_neg_mem (prodDiff_natMul_mem hx n)
    simp only [Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, neg_mul]
    exact this

theorem isCompact_prodDiff {A : Set ℝ} (hA : IsCompact A) (k : ℕ) : IsCompact (prodDiff A k) := by
  have hP : IsCompact (A * A) := hA.mul hA
  have hk : IsCompact (k • (A * A)) := by
    induction k with
    | zero => simp
    | succ n ih => rw [succ_nsmul]; exact ih.add hP
  rw [prodDiff, sub_eq_add_neg]; exact hk.add hk.neg

/-! ### The algebraic step -/

/-- If `v₀ d = Σ_{j≥1} v_j e_j`, then `d · (v · A^(m+2)) ⊆ v' · B^(m+1)` whenever
`e_j x + d y ∈ B` for `x, y ∈ A`. -/
theorem smul_dirProj_image_subset {m : ℕ} (v : Fin (m + 2) → ℝ) (A B : Set ℝ) (d : ℝ)
    (e : Fin (m + 1) → ℝ) (hdep : ∑ j, v j.succ * e j = v 0 * d)
    (hB : ∀ j, ∀ x ∈ A, ∀ y ∈ A, e j * x + d * y ∈ B) :
    d • (dirProj v '' Set.pi univ fun _ => A) ⊆
      dirProj (Fin.tail v) '' Set.pi univ fun _ => B := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨fun j => e j * x 0 + d * x j.succ,
    fun j _ => hB j _ (hx 0 trivial) _ (hx _ trivial), ?_⟩
  simp only [dirProj, Fin.tail, smul_eq_mul]
  rw [Fin.sum_univ_succ (f := fun j => v j * x j)]
  have h1 : ∑ j : Fin (m + 1), v j.succ * (e j * x 0 + d * x j.succ) =
      x 0 * ∑ j, v j.succ * e j + d * ∑ j : Fin (m + 1), v j.succ * x j.succ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, hdep]; ring

/-- Volume form of the algebraic step. -/
theorem volume_dirProj_le_of_dep {m : ℕ} (v : Fin (m + 2) → ℝ) (A B : Set ℝ) (d : ℝ)
    (e : Fin (m + 1) → ℝ) (hdep : ∑ j, v j.succ * e j = v 0 * d)
    (hB : ∀ j, ∀ x ∈ A, ∀ y ∈ A, e j * x + d * y ∈ B) :
    ENNReal.ofReal |d| * volume (dirProj v '' Set.pi univ fun _ => A) ≤
      volume (dirProj (Fin.tail v) '' Set.pi univ fun _ => B) := by
  have h := measure_mono (μ := volume) (smul_dirProj_image_subset v A B d e hdep hB)
  rwa [Measure.addHaar_smul, Module.finrank_self, pow_one] at h

/-! ### Pigeonhole on translates -/

/-- `Q` translates of a set of measure `≥ λ` inside an interval of length `< Qλ` overlap. -/
theorem exists_translate_overlap {S : Set ℝ} (hSm : MeasurableSet S) {lam : ℝ}
    (hS : ENNReal.ofReal lam ≤ volume S) {Q : ℕ} (c : ℕ → ℝ) {L R : ℝ}
    (hsub : ∀ k < Q, ∀ x ∈ S, x + c k ∈ Icc L R) (hLR : L ≤ R) (hQ : R - L < Q * lam) :
    ∃ k < Q, ∃ k' < Q, k ≠ k' ∧ ∃ x ∈ S, ∃ y ∈ S, x + c k = y + c k' := by
  by_contra hcon
  push Not at hcon
  set T : ℕ → Set ℝ := fun k => (fun x => x + -c k) ⁻¹' S
  have hT : ∀ k, T k = (fun x => x + c k) '' S := fun k => by
    ext z; simp only [T, mem_preimage, mem_image]
    exact ⟨fun h => ⟨z + -c k, h, by ring⟩, by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
  have hdisj : (↑(Finset.range Q) : Set ℕ).PairwiseDisjoint T := by
    intro k hk k' hk' hkk'
    rw [Function.onFun, Set.disjoint_left, hT, hT]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyz⟩
    exact hcon k (Finset.mem_range.1 hk) k' (Finset.mem_range.1 hk') hkk' x hx y hy hyz.symm
  have hle : ∑ k ∈ Finset.range Q, volume (T k) ≤ ENNReal.ofReal (R - L) := by
    rw [← measure_biUnion_finset hdisj fun k _ => measurable_add_const _ hSm, ← Real.volume_Icc]
    refine measure_mono (iUnion₂_subset fun k hk => ?_)
    rw [hT]; rintro _ ⟨x, hx, rfl⟩
    exact hsub k (Finset.mem_range.1 hk) x hx
  have hvol : ∀ k, volume (T k) = volume S := fun k => measure_preimage_add_right _ _ _
  simp only [hvol, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  have h2 : ENNReal.ofReal (Q * lam) ≤ ENNReal.ofReal (R - L) := by
    rcases le_or_gt lam 0 with hl | hl
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hl)]
      exact zero_le
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact (by gcongr : (Q : ℝ≥0∞) * ENNReal.ofReal lam ≤ Q * volume S).trans hle
  have h3 := (ENNReal.ofReal_le_ofReal_iff' ).1 h2
  rcases h3 with h3 | h3
  · linarith
  · linarith

/-! ### Lemma 3.2 -/

/-- Number of translates used in the elimination step. -/
noncomputable def elimCount (m : ℕ) (D lam : ℝ) : ℕ := ⌈((m : ℝ) + 4) * D / lam⌉₊ + 1

/-- **O'Regan–Shmerkin–Wang, Lemma 3.2 (one-parameter lattice version).** For compact nonempty
`A ⊂ ℝ`, `D = sup A − inf A`, a direction `v ∈ [1/2,1]^(m+2)` and `|v · A^(m+2)| ≥ λ > 0`,
the set `A₁ = N(A·A) − N(A·A)` with `N = 12 Q + 8`, `Q = ⌈(m+4)D/λ⌉ + 1`, satisfies
`|v' · A₁^(m+1)| ≥ D λ`, where `v'` drops the first coordinate of `v`. -/
theorem le_volume_dirProj_tail_prodDiff {m : ℕ} {A : Set ℝ} (hA : IsCompact A)
    (hAne : A.Nonempty) {v : Fin (m + 2) → ℝ} (hv : v ∈ dirCube (m + 2)) {lam : ℝ}
    (hlam : 0 < lam) (hS : ENNReal.ofReal lam ≤ volume (dirProj v '' Set.pi univ fun _ => A)) :
    ENNReal.ofReal ((sSup A - sInf A) * lam) ≤
      volume (dirProj (Fin.tail v) '' Set.pi univ fun _ =>
        prodDiff A (12 * elimCount m (sSup A - sInf A) lam + 8)) := by
  set D := sSup A - sInf A with hD
  set Q := elimCount m D lam with hQdef
  have hlo : ∀ a ∈ A, sInf A ≤ a := fun a ha => csInf_le hA.bddBelow ha
  have hhi : ∀ a ∈ A, a ≤ sSup A := fun a ha => le_csSup hA.bddAbove ha
  have hsupA : sSup A ∈ A := hA.sSup_mem hAne
  have hinfA : sInf A ∈ A := hA.sInf_mem hAne
  have hD0 : 0 ≤ D := by obtain ⟨a, ha⟩ := hAne; linarith [hlo a ha, hhi a ha]
  have hvj : ∀ j, v j ∈ Icc (1 / 2 : ℝ) 1 := fun j => hv j trivial
  have hv0 := hvj 0
  have hv1 := hvj 1
  -- lattice vectors `(k, p k, 0, …)` with small projection
  set p : ℕ → ℤ := fun k => round (-(v 0 * k) / v 1) with hpdef
  set sh : ℕ → ℝ := fun k => v 0 * k + v 1 * p k with hshdef
  have hv1pos : 0 < v 1 := by linarith [hv1.1]
  have hsh : ∀ k, |sh k| ≤ 1 / 2 := by
    intro k
    have hr := abs_sub_round (-(v 0 * k) / v 1)
    have heq : sh k = -(v 1 * (-(v 0 * k) / v 1 - p k)) := by
      simp only [hshdef]; field_simp; ring
    rw [heq, abs_neg, abs_mul, abs_of_pos hv1pos]
    calc v 1 * |-(v 0 * k) / v 1 - p k| ≤ 1 * (1 / 2) :=
          mul_le_mul hv1.2 hr (abs_nonneg _) zero_le_one
      _ = 1 / 2 := by ring
  have hp : ∀ k, |(p k : ℝ)| ≤ 2 * k + 1 := by
    intro k
    have hr := abs_sub_round (-(v 0 * k) / v 1)
    have hy : |-(v 0 * k) / v 1| ≤ 2 * k := by
      rw [abs_div, abs_neg, abs_of_pos hv1pos, abs_of_nonneg (by nlinarith [hv0.1] :
        (0 : ℝ) ≤ v 0 * k), div_le_iff₀ hv1pos]
      nlinarith [hv0.2, hv1.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have := abs_sub_abs_le_abs_sub (p k : ℝ) (-(v 0 * k) / v 1)
    rw [abs_sub_comm] at this
    linarith
  -- the projected set lies in an interval
  set S := dirProj v '' Set.pi univ fun _ => A with hSdef
  have hSc : IsCompact S := (isCompact_univ_pi fun _ => hA).image (continuous_dirProj v)
  set lo := ∑ j, v j * sInf A
  set hi := ∑ j, v j * sSup A
  have hSsub : ∀ x ∈ S, x ∈ Icc lo hi := by
    rintro _ ⟨a, ha, rfl⟩
    constructor <;> refine Finset.sum_le_sum fun j _ => ?_ <;>
      refine mul_le_mul_of_nonneg_left ?_ (by linarith [(hvj j).1])
    · exact hlo _ (ha j trivial)
    · exact hhi _ (ha j trivial)
  have hwidth : hi - lo ≤ ((m : ℝ) + 2) * D := by
    have : hi - lo = ∑ j, v j * D := by
      simp only [hi, lo, hD, ← Finset.sum_sub_distrib, mul_sub]
    rw [this]
    calc ∑ j, v j * D ≤ ∑ _j : Fin (m + 2), 1 * D :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hvj j).2 hD0
      _ = ((m : ℝ) + 2) * D := by simp
  have hlohi : lo ≤ hi := by
    obtain ⟨a, ha⟩ := hAne
    have h := hSsub _ ⟨fun _ => a, fun _ _ => ha, rfl⟩
    exact h.1.trans h.2
  have hQ : ((m : ℝ) + 4) * D < Q * lam := by
    have h1 := Nat.le_ceil (((m : ℝ) + 4) * D / lam)
    have h2 : ((m : ℝ) + 4) * D / lam < Q := by
      simp only [hQdef, elimCount]; push_cast; linarith
    rwa [div_lt_iff₀ hlam] at h2
  obtain ⟨k, hk, k', hk', hkk', x, hx, y, hy, hxy⟩ :=
    exists_translate_overlap hSc.isClosed.measurableSet hS (Q := Q) (fun k => 2 * D * sh k)
      (L := lo - D) (R := hi + D)
      (fun k _ x hxS => by
        have h := hSsub x hxS
        have h2 : |2 * D * sh k| ≤ D := by
          rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * D)]
          nlinarith [hsh k]
        rw [abs_le] at h2
        exact ⟨by linarith [h.1, h2.1], by linarith [h.2, h2.2]⟩)
      (by linarith) (by linarith)
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  set μz : ℤ := (k : ℤ) - k' with hμz
  set q : ℤ := p k - p k' with hq
  set d : ℝ := a 0 - b 0 + 2 * D * μz with hd
  set e : Fin (m + 1) → ℝ :=
    fun j => -(a j.succ - b j.succ) - (if j = 0 then 2 * D * q else 0) with he
  -- the linear dependency
  have hdep : ∑ j, v j.succ * e j = v 0 * d := by
    have hite : ∑ j : Fin (m + 1), v j.succ * (if j = 0 then 2 * D * q else 0) =
        v 1 * (2 * D * q) := by
      simp [mul_ite, Finset.sum_ite_eq']
    have hsplit : ∑ j, v j.succ * e j = -(∑ j : Fin (m + 1), v j.succ * a j.succ) +
        ∑ j : Fin (m + 1), v j.succ * b j.succ -
        ∑ j : Fin (m + 1), v j.succ * (if j = 0 then 2 * D * q else 0) := by
      simp only [he, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      ring
    rw [hsplit, hite]
    simp only [dirProj, Fin.sum_univ_succ (f := fun j => v j * a j),
      Fin.sum_univ_succ (f := fun j => v j * b j), hshdef] at hxy
    simp only [hd, hμz, hq]
    push_cast
    linear_combination -hxy
  -- the coefficient `d` is large
  have hdD : D ≤ |d| := by
    have hab : |a 0 - b 0| ≤ D := by
      rw [abs_le]
      constructor <;> linarith [hlo _ (ha 0 trivial), hhi _ (ha 0 trivial),
        hlo _ (hb 0 trivial), hhi _ (hb 0 trivial)]
    have hμ1 : (1 : ℝ) ≤ |(μz : ℝ)| := by
      have : μz ≠ 0 := by simp only [hμz]; omega
      exact_mod_cast Int.one_le_abs this
    have h2 : 2 * D ≤ |2 * D * μz| := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * D)]
      nlinarith
    have h3 : |2 * D * μz| ≤ |d| + |a 0 - b 0| := by
      have : 2 * D * μz = d - (a 0 - b 0) := by simp only [hd]; ring
      rw [this]; exact abs_sub _ _
    linarith
  -- membership in `N(A·A) − N(A·A)`
  have hpk : (p k).natAbs ≤ 2 * k + 1 := by
    have h : ((p k).natAbs : ℝ) ≤ 2 * k + 1 := by rw [Nat.cast_natAbs, Int.cast_abs]; exact hp k
    exact_mod_cast h
  have hpk' : (p k').natAbs ≤ 2 * k' + 1 := by
    have h : ((p k').natAbs : ℝ) ≤ 2 * k' + 1 := by rw [Nat.cast_natAbs, Int.cast_abs]; exact hp k'
    exact_mod_cast h
  have hqb : q.natAbs ≤ 4 * Q := by
    have := Int.natAbs_sub_le (p k) (p k'); simp only [hq]; omega
  have hμb : μz.natAbs ≤ Q := by simp only [hμz]; omega
  have hN : ∀ j, ∀ x ∈ A, ∀ y ∈ A, e j * x + d * y ∈ prodDiff A (12 * Q + 8) := by
    intro j x hx y hy
    set qj : ℤ := if j = 0 then q else 0 with hqj
    have hqjb : qj.natAbs ≤ q.natAbs := by simp only [hqj]; split_ifs <;> simp
    have m1 := prodDiff_one_mem (ha 0 trivial) (hb 0 trivial) hy
    have m2 := prodDiff_intMul_mem (prodDiff_one_mem hsupA hinfA hy) (2 * μz)
    have m3 := prodDiff_neg_mem (prodDiff_one_mem (ha j.succ trivial) (hb j.succ trivial) hx)
    have m4 := prodDiff_intMul_mem (prodDiff_one_mem hsupA hinfA hx) (-2 * qj)
    have hsum := prodDiff_add_mem (prodDiff_add_mem m3 m4) (prodDiff_add_mem m1 m2)
    have heq : e j * x + d * y = (-(a j.succ * x - b j.succ * x) +
        ((-2 * qj : ℤ) : ℝ) * (sSup A * x - sInf A * x)) +
        ((a 0 * y - b 0 * y) + ((2 * μz : ℤ) : ℝ) * (sSup A * y - sInf A * y)) := by
      simp only [he, hd, hD, hqj]
      split_ifs <;> push_cast <;> ring
    rw [heq]
    refine prodDiff_mono hAne ?_ hsum
    have h1 : (-2 * qj).natAbs ≤ 2 * q.natAbs := by
      rw [Int.natAbs_mul]; simp; omega
    have h2 : (2 * μz).natAbs ≤ 2 * Q := by rw [Int.natAbs_mul]; simp; omega
    simp only [mul_one]
    omega
  calc ENNReal.ofReal (D * lam) ≤ ENNReal.ofReal (|d| * lam) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hdD hlam.le)
    _ = ENNReal.ofReal |d| * ENNReal.ofReal lam := ENNReal.ofReal_mul (abs_nonneg _)
    _ ≤ ENNReal.ofReal |d| * volume S := by gcongr
    _ ≤ _ := volume_dirProj_le_of_dep v A _ d e hdep hN

end Kolmogorov.PointToSet
