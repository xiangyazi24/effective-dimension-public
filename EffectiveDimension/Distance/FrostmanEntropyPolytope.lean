/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.FrostmanEntropyLimit

/-!
# Cumulative cylinder masses for Frostman entropy maximization

For the entropy selection argument for Fiedler–Stull, arXiv:2309.11701,
Lemma 39, each finite feasible vector is represented by its cumulative
masses. The projection to an earlier depth keeps the cuts between the
corresponding consecutive blocks of leaves.
-/

namespace Kolmogorov.PointToSet

open Filter Finset Set
open scoped BigOperators Topology

/-- Ordered cumulative masses from zero to one on the cuts at depth `k`. -/
def frostmanCDFLevelSet (k : ℕ) : Set (Fin (4 ^ k + 1) → Set.Icc (0 : ℝ) 1) :=
  {C | Monotone C ∧ (C 0 : ℝ) = 0 ∧ (C (Fin.last (4 ^ k)) : ℝ) = 1}

/-- The cumulative distribution functions of the level-`k` leaves. -/
abbrev FrostmanCDFLevel (k : ℕ) := ↥(frostmanCDFLevelSet k)

/-- All levels of cumulative masses before imposing tree consistency. -/
abbrev FrostmanCDFArray := ∀ k : ℕ, FrostmanCDFLevel k

/-- The real cumulative mass at a cut. -/
def frostmanCDFEval {k : ℕ} (C : FrostmanCDFLevel k) (i : Fin (4 ^ k + 1)) : ℝ := C.1 i

/-- Cumulative mass is monotone in the cut index. -/
theorem frostmanCDFEval_mono {k : ℕ} (C : FrostmanCDFLevel k) : Monotone (frostmanCDFEval C) :=
  fun _ _ hij => C.2.1 hij

/-- The cut before all leaves has mass zero. -/
@[simp] theorem frostmanCDFEval_zero {k : ℕ} (C : FrostmanCDFLevel k) : frostmanCDFEval C 0 = 0 :=
  C.2.2.1

/-- The cut after all leaves has mass one. -/
@[simp] theorem frostmanCDFEval_last {k : ℕ} (C : FrostmanCDFLevel k) :
    frostmanCDFEval C (Fin.last (4 ^ k)) = 1 := C.2.2.2

/-- The mass between the cuts immediately before and after a leaf. -/
def frostmanCDFMass {k : ℕ} (C : FrostmanCDFLevel k) (i : Fin (4 ^ k)) : ℝ :=
  frostmanCDFEval C i.succ - frostmanCDFEval C i.castSucc

/-- Each individual leaf mass is nonnegative. -/
theorem frostmanCDFMass_nonneg {k : ℕ} (C : FrostmanCDFLevel k) (i : Fin (4 ^ k)) :
    0 ≤ frostmanCDFMass C i := by
  exact sub_nonneg.mpr (frostmanCDFEval_mono C (show i.val ≤ i.val + 1 from Nat.le_succ _))

/-- The leaf masses of each level sum to one. -/
theorem frostmanCDFMass_sum {k : ℕ} (C : FrostmanCDFLevel k) :
    ∑ i, frostmanCDFMass C i = 1 := by
  let v (j : ℕ) : ℝ := if hj : j < 4 ^ k + 1 then frostmanCDFEval C ⟨j, hj⟩ else 1
  have hv (i : Fin (4 ^ k + 1)) : v i.val = frostmanCDFEval C i := dite_eq_left i.isLt
  calc
    _ = ∑ i : Fin (4 ^ k), (v (i.val + 1) - v i.val) := by
      apply sum_congr rfl
      intro i _
      rw [frostmanCDFMass, ← hv i.succ, ← hv i.castSucc]
      rfl
    _ = ∑ j ∈ range (4 ^ k), (v (j + 1) - v j) :=
      (Finset.sum_range fun j => v (j + 1) - v j).symm
    _ = v (4 ^ k) - v 0 := sum_range_sub v _
    _ = 1 := by
      rw [show v (4 ^ k) = 1 from (hv (Fin.last _)).trans (frostmanCDFEval_last C),
        show v 0 = 0 from (hv 0).trans (frostmanCDFEval_zero C), sub_zero]

private theorem four_pow_mul_gap {k N : ℕ} (h : k ≤ N) :
    4 ^ k * 4 ^ (N - k) = (4 : ℕ) ^ N := by
  rw [← pow_add, Nat.add_sub_of_le h]

/-- The cut of the depth-`N` leaves at the end of the first `i` blocks from level `k`. -/
def frostmanCDFCut {k N : ℕ} (h : k ≤ N) (i : Fin (4 ^ k + 1)) : Fin (4 ^ N + 1) :=
  ⟨i.val * 4 ^ (N - k), Nat.lt_succ_of_le (by
    rw [← four_pow_mul_gap h]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt))⟩

/-- Projection to a coarser depth, retaining only cuts at block boundaries. -/
def frostmanCDFPrefix {k N : ℕ} (h : k ≤ N) (C : FrostmanCDFLevel N) : FrostmanCDFLevel k := by
  refine ⟨fun i => C.1 (frostmanCDFCut h i), ?_, ?_, ?_⟩
  · intro i j hij
    exact C.2.1 (show i.val * 4 ^ (N - k) ≤ j.val * 4 ^ (N - k) from
      Nat.mul_le_mul_right _ hij)
  · change frostmanCDFEval C (frostmanCDFCut h 0) = 0
    rw [show frostmanCDFCut h 0 = 0 by apply Fin.ext; exact Nat.zero_mul _, frostmanCDFEval_zero]
  · change frostmanCDFEval C (frostmanCDFCut h (Fin.last _)) = 1
    rw [show frostmanCDFCut h (Fin.last _) = Fin.last _ by
      apply Fin.ext
      exact four_pow_mul_gap h, frostmanCDFEval_last]

/-- Coarsening retains the cut at the boundary of the corresponding block. -/
@[simp] theorem frostmanCDFEval_prefix {k N : ℕ} (h : k ≤ N) (C : FrostmanCDFLevel N)
    (i : Fin (4 ^ k + 1)) : frostmanCDFEval (frostmanCDFPrefix h C) i =
      frostmanCDFEval C (frostmanCDFCut h i) := rfl

/-- Projection to the original depth preserves the cumulative vector. -/
@[simp] theorem frostmanCDFPrefix_self {k : ℕ} (C : FrostmanCDFLevel k) :
    frostmanCDFPrefix (Nat.le_refl k) C = C := by
  apply Subtype.ext
  funext i
  change C.1 (frostmanCDFCut (Nat.le_refl k) i) = C.1 i
  have h : frostmanCDFCut (Nat.le_refl k) i = i := Fin.ext (by simp [frostmanCDFCut])
  rw [h]

/-- Successive projections agree with direct projection to the coarsest level. -/
theorem frostmanCDFPrefix_comp {j k N : ℕ} (hj : j ≤ k) (hk : k ≤ N) (C : FrostmanCDFLevel N) :
    frostmanCDFPrefix hj (frostmanCDFPrefix hk C) = frostmanCDFPrefix (hj.trans hk) C := by
  apply Subtype.ext
  funext i
  change C.1 (frostmanCDFCut hk (frostmanCDFCut hj i)) = C.1 (frostmanCDFCut (hj.trans hk) i)
  have h : frostmanCDFCut hk (frostmanCDFCut hj i) = frostmanCDFCut (hj.trans hk) i := by
    apply Fin.ext
    change (i.val * 4 ^ (k - j)) * 4 ^ (N - k) = i.val * 4 ^ (N - j)
    rw [Nat.mul_assoc, ← pow_add, show (k - j) + (N - k) = N - j by omega]
  rw [h]

/-- A terminal cumulative distribution respects the rational caps at every
prefix level through its depth. A zero cap enforces a zero cylinder mass. -/
def FrostmanCDFFeasible (cap : ∀ k : ℕ, Fin (4 ^ k) → ℚ) {N : ℕ}
    (C : FrostmanCDFLevel N) : Prop :=
  ∀ k (hk : k ≤ N) (i : Fin (4 ^ k)), frostmanCDFMass (frostmanCDFPrefix hk C) i ≤ (cap k i : ℝ)

private theorem isClosed_forall_cdf {X : Type*} {ι : Sort*} [TopologicalSpace X]
    {p : ι → X → Prop} (hp : ∀ i, IsClosed {x | p i x}) : IsClosed {x | ∀ i, p i x} := by
  rw [show {x | ∀ i, p i x} = ⋂ i, {x | p i x} by ext x; simp only [Set.mem_ofPred_eq, mem_iInter]]
  exact isClosed_iInter hp

private theorem continuous_underlyingCDFEval {k : ℕ} (i : Fin (4 ^ k + 1)) :
    Continuous (fun C : Fin (4 ^ k + 1) → Set.Icc (0 : ℝ) 1 => (C i : ℝ)) :=
  continuous_subtype_val.comp (continuous_apply i)

private theorem isClosed_frostmanCDFLevelSet (k : ℕ) : IsClosed (frostmanCDFLevelSet k) := by
  change IsClosed
    ({C : Fin (4 ^ k + 1) → Set.Icc (0 : ℝ) 1 | Monotone C} ∩
      ({C | (C 0 : ℝ) = 0} ∩ {C | (C (Fin.last (4 ^ k)) : ℝ) = 1}))
  refine IsClosed.inter ?_ ((isClosed_eq (continuous_underlyingCDFEval (0 : Fin (4 ^ k + 1)))
    continuous_const).inter (isClosed_eq (continuous_underlyingCDFEval (Fin.last (4 ^ k))) continuous_const))
  change IsClosed {C : Fin (4 ^ k + 1) → Set.Icc (0 : ℝ) 1 |
    ∀ i j, i ≤ j → (C i : ℝ) ≤ (C j : ℝ)}
  exact isClosed_forall_cdf (fun i => isClosed_forall_cdf (fun j =>
    isClosed_forall_cdf (fun _ : i ≤ j =>
      isClosed_le (continuous_underlyingCDFEval i) (continuous_underlyingCDFEval j))))

/-- The cumulative vectors at a fixed depth form a compact space. -/
instance (k : ℕ) : CompactSpace (FrostmanCDFLevel k) := by
  let _ : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact isCompact_iff_compactSpace.mp (isClosed_frostmanCDFLevelSet k).isCompact

/-- Each cut evaluation is continuous on the space of level distributions. -/
theorem continuous_frostmanCDFEval {k : ℕ} (i : Fin (4 ^ k + 1)) :
    Continuous (fun C : FrostmanCDFLevel k => frostmanCDFEval C i) :=
  (continuous_underlyingCDFEval i).comp continuous_subtype_val

/-- Each leaf mass depends continuously on the cumulative vector. -/
theorem continuous_frostmanCDFMass {k : ℕ} (i : Fin (4 ^ k)) :
    Continuous (fun C : FrostmanCDFLevel k => frostmanCDFMass C i) :=
  (continuous_frostmanCDFEval i.succ).sub (continuous_frostmanCDFEval i.castSucc)

/-- Arrays constrained through depth `N`, with unrestricted levels above it. -/
def frostmanCDFStage (cap : ∀ k : ℕ, Fin (4 ^ k) → ℚ) (N : ℕ) : Set FrostmanCDFArray :=
  {A | (∀ k l (hkl : k ≤ l), l ≤ N → ∀ i,
      frostmanCDFEval (A k) i = frostmanCDFEval (A l) (frostmanCDFCut hkl i)) ∧
    ∀ k, k ≤ N → ∀ i, frostmanCDFMass (A k) i ≤ (cap k i : ℝ)}

/-- The stage constraints grow stronger as depth increases. -/
theorem frostmanCDFStage_antitone (cap : ∀ k : ℕ, Fin (4 ^ k) → ℚ) :
    Antitone (frostmanCDFStage cap) := by
  intro N M h A hA
  exact ⟨fun k l hkl hl i => hA.1 k l hkl (hl.trans h) i,
    fun k hk i => hA.2 k (hk.trans h) i⟩

/-- Cut consistency and the coordinate caps define a closed set. -/
theorem isClosed_frostmanCDFStage (cap : ∀ k : ℕ, Fin (4 ^ k) → ℚ) (N : ℕ) :
    IsClosed (frostmanCDFStage cap N) := by
  change IsClosed
    ({A : FrostmanCDFArray | ∀ k l (hkl : k ≤ l), l ≤ N → ∀ i,
        frostmanCDFEval (A k) i = frostmanCDFEval (A l) (frostmanCDFCut hkl i)} ∩
      {A | ∀ k, k ≤ N → ∀ i, frostmanCDFMass (A k) i ≤ (cap k i : ℝ)})
  apply IsClosed.inter
  · refine isClosed_forall_cdf (fun k => isClosed_forall_cdf (fun l =>
      isClosed_forall_cdf (fun hkl : k ≤ l => isClosed_forall_cdf (fun _ : l ≤ N =>
        isClosed_forall_cdf (fun i => ?_)))))
    exact isClosed_eq ((continuous_frostmanCDFEval i).comp (continuous_apply k))
      ((continuous_frostmanCDFEval (frostmanCDFCut hkl i)).comp (continuous_apply l))
  · refine isClosed_forall_cdf (fun k => isClosed_forall_cdf (fun _ : k ≤ N =>
      isClosed_forall_cdf (fun i => ?_)))
    exact isClosed_le ((continuous_frostmanCDFMass i).comp (continuous_apply k)) continuous_const

private def frostmanCDFLastLeaf (k : ℕ) : FrostmanCDFLevel k := by
  let v : Fin (4 ^ k + 1) → Set.Icc (0 : ℝ) 1 := fun i =>
    if i.val < 4 ^ k then ⟨0, le_rfl, zero_le_one⟩ else ⟨1, zero_le_one, le_rfl⟩
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i j hij
    change (v i : ℝ) ≤ (v j : ℝ)
    by_cases hj : j.val < 4 ^ k
    · have hi := lt_of_le_of_lt (show i.val ≤ j.val from hij) hj
      simp only [v, ite_eq_left hi, ite_eq_left hj, le_refl]
    · have hvj : (v j : ℝ) = 1 := by simp only [v, ite_eq_right hj]
      rw [hvj]
      exact (v i).2.2
  · have hp : 0 < (4 : ℕ) ^ k := by positivity
    simp [v, hp]
  · simp only [v, Fin.val_last, lt_self_iff_false, ite_false]

/-- Embed a terminal vector into the product of all levels by using its
prefixes through its depth and a fixed distribution at each later depth. -/
def frostmanCDFExtended {N : ℕ} (C : FrostmanCDFLevel N) : FrostmanCDFArray :=
  fun k => if hk : k ≤ N then frostmanCDFPrefix hk C else frostmanCDFLastLeaf k

/-- Extension to an array uses the prescribed prefixes at all earlier levels. -/
@[simp] theorem frostmanCDFExtended_of_le {k N : ℕ} (C : FrostmanCDFLevel N) (hk : k ≤ N) :
    frostmanCDFExtended C k = frostmanCDFPrefix hk C := dite_eq_left hk

/-- In a feasible array, each earlier level is the projection of the terminal vector. -/
theorem frostmanCDFStage_prefix {cap : ∀ k : ℕ, Fin (4 ^ k) → ℚ} {k N : ℕ}
    {A : FrostmanCDFArray} (hA : A ∈ frostmanCDFStage cap N) (hk : k ≤ N) :
    A k = frostmanCDFPrefix hk (A N) := by
  apply Subtype.ext
  funext i
  exact Subtype.ext (hA.1 k N hk le_rfl i)

/-- The terminal vector of a feasible array satisfies every ancestral cap. -/
theorem frostmanCDFStage_terminal_feasible {cap : ∀ k : ℕ, Fin (4 ^ k) → ℚ} {N : ℕ}
    {A : FrostmanCDFArray} (hA : A ∈ frostmanCDFStage cap N) : FrostmanCDFFeasible cap (A N) := by
  intro k hk i
  rw [← frostmanCDFStage_prefix hA hk]
  exact hA.2 k hk i

/-- Extending a feasible vector gives an array satisfying its stage. -/
theorem frostmanCDFExtended_mem_stage {cap : ∀ k : ℕ, Fin (4 ^ k) → ℚ} {N : ℕ}
    {C : FrostmanCDFLevel N} (hC : FrostmanCDFFeasible cap C) :
    frostmanCDFExtended C ∈ frostmanCDFStage cap N := by
  constructor
  · intro k l hkl hl i
    rw [frostmanCDFExtended_of_le C (hkl.trans hl), frostmanCDFExtended_of_le C hl,
      ← frostmanCDFPrefix_comp hkl hl C, frostmanCDFEval_prefix]
  · intro k hk i
    rw [frostmanCDFExtended_of_le C hk]
    exact hC k hk i

/-- A feasible terminal vector exists exactly when the array stage is nonempty. -/
theorem frostmanCDFStage_nonempty_iff {cap : ∀ k : ℕ, Fin (4 ^ k) → ℚ} {N : ℕ} :
    (frostmanCDFStage cap N).Nonempty ↔ ∃ C : FrostmanCDFLevel N, FrostmanCDFFeasible cap C := by
  constructor
  · rintro ⟨A, hA⟩
    exact ⟨A N, frostmanCDFStage_terminal_feasible hA⟩
  · rintro ⟨C, hC⟩
    exact ⟨frostmanCDFExtended C, frostmanCDFExtended_mem_stage hC⟩

/-- The mass function at positive depths, indexed by `n = depth - 1`. -/
def frostmanCDFArrayMass (n : ℕ) (A : FrostmanCDFArray) : Fin (4 ^ (n + 1)) → ℝ :=
  frostmanCDFMass (A (n + 1))

/-- The full weighted entropy of an array's cylinder marginals. -/
noncomputable def frostmanCDFScore (A : FrostmanCDFArray) : ℝ :=
  frostmanEntropyScore (cylinderMarginalEntropy frostmanCDFArrayMass) A

/-- The finite weighted entropy of a terminal vector at depth `n + 1`. -/
noncomputable def frostmanCDFTerminalScore {n : ℕ} (C : FrostmanCDFLevel (n + 1)) : ℝ :=
  frostmanEntropyPartial (cylinderMarginalEntropy frostmanCDFArrayMass) n (frostmanCDFExtended C)

/-- The partial score of a feasible array is determined by its terminal vector. -/
theorem frostmanCDFStage_score_eq {cap : ∀ k : ℕ, Fin (4 ^ k) → ℚ} {n : ℕ}
    {A : FrostmanCDFArray} (hA : A ∈ frostmanCDFStage cap (n + 1)) :
    frostmanEntropyPartial (cylinderMarginalEntropy frostmanCDFArrayMass) n A =
      frostmanCDFTerminalScore (A (n + 1)) := by
  unfold frostmanCDFTerminalScore frostmanEntropyPartial
  apply sum_congr rfl
  intro j hj
  have hle : j + 1 ≤ n + 1 := Nat.succ_le_of_lt (mem_range.mp hj)
  simp only [frostmanEntropyTerm, cylinderMarginalEntropy, frostmanCDFArrayMass,
    frostmanCDFExtended_of_le _ hle, ← frostmanCDFStage_prefix hA hle]

/-- Finite feasibility at every depth gives a consistent maximizing array.
The maxima over the finite terminal vectors, plus the explicit entropy tails,
converge to the full entropy of that array. -/
theorem exists_frostmanCDFEntropy_maximizers (cap : ∀ k : ℕ, Fin (4 ^ k) → ℚ)
    (hne : ∀ n : ℕ, ∃ C : FrostmanCDFLevel (n + 1), FrostmanCDFFeasible cap C) :
    ∃ A : FrostmanCDFArray, (∀ N, A ∈ frostmanCDFStage cap N) ∧
      (∀ B : FrostmanCDFArray, (∀ N, B ∈ frostmanCDFStage cap N) → frostmanCDFScore B ≤ frostmanCDFScore A) ∧
      frostmanCDFScore A ∈ Set.Icc 0 3 ∧
      ∃ q : ∀ n : ℕ, FrostmanCDFLevel (n + 1),
        (∀ n, FrostmanCDFFeasible cap (q n) ∧ ∀ C : FrostmanCDFLevel (n + 1),
          FrostmanCDFFeasible cap C → frostmanCDFTerminalScore C ≤ frostmanCDFTerminalScore (q n)) ∧
        (∀ n, frostmanCDFScore A ≤ frostmanCDFTerminalScore (q n) + frostmanEntropyTail n) ∧
        Tendsto (fun n => frostmanCDFTerminalScore (q n) + frostmanEntropyTail n)
          atTop (𝓝 (frostmanCDFScore A)) := by
  let P n := frostmanCDFStage cap (n + 1)
  have hanti : Antitone P := fun _ _ h => frostmanCDFStage_antitone cap (Nat.succ_le_succ h)
  have hclosed (n : ℕ) : IsClosed (P n) := isClosed_frostmanCDFStage cap (n + 1)
  have hPne (n : ℕ) : (P n).Nonempty := frostmanCDFStage_nonempty_iff.mpr (hne n)
  have hcont n i : Continuous (fun A : FrostmanCDFArray => frostmanCDFArrayMass n A i) :=
    (continuous_frostmanCDFMass i).comp (continuous_apply (n + 1))
  obtain ⟨A, hA, hAmax, hAvalue, B, hB, hlo, hlim⟩ :=
    exists_frostmanCylinderEntropy_maximizers (ι := fun n => Fin (4 ^ (n + 1)))
      (fun n => Fintype.card_fin (4 ^ (n + 1))) P hanti hclosed (hclosed 0).isCompact hPne
      frostmanCDFArrayMass hcont
      (fun n C i => frostmanCDFMass_nonneg (C (n + 1)) i)
      (fun n C => frostmanCDFMass_sum (C (n + 1)))
  have hAstages (N : ℕ) : A ∈ frostmanCDFStage cap N :=
    frostmanCDFStage_antitone cap (Nat.le_succ N) (mem_iInter.mp hA N)
  let q (n : ℕ) := B n (n + 1)
  have hBscore (n : ℕ) :
      frostmanEntropyPartial (cylinderMarginalEntropy frostmanCDFArrayMass) n (B n) =
        frostmanCDFTerminalScore (q n) := frostmanCDFStage_score_eq (hB n).1
  refine ⟨A, hAstages, fun C hC => hAmax C (mem_iInter.mpr fun n => hC (n + 1)), hAvalue,
    q, ?_, ?_, ?_⟩
  · intro n
    refine ⟨frostmanCDFStage_terminal_feasible (hB n).1, fun C hC => ?_⟩
    rw [← hBscore n]
    exact (hB n).2 _ (frostmanCDFExtended_mem_stage hC)
  · intro n
    rw [← hBscore n]
    exact hlo n
  · apply hlim.congr
    intro n
    rw [hBscore n]

end Kolmogorov.PointToSet
