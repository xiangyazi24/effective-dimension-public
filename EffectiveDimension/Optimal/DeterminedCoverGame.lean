/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.EuclideanDyadicHausdorffNull

/-! # Determinacy and positive-dimensional analytic subsets

For Stull, *Optimal oracles for point-to-set principles*, Corollary 16.
In the cover game I announces finite batches of cylinders, and II writes an
address digit by digit. All game moves are coded by single natural numbers.
A second-player strategy which always avoids the announcements parametrizes
an analytic subset of positive content. No regularity of the payoff is needed.
-/

namespace Kolmogorov.PointToSet

open Set Filter MeasureTheory Encodable
open scoped ENNReal NNReal Topology

/-- The axiom of determinacy, as a proposition (not a global axiom): for every
payoff on the two streams in an alternating game on the naturals, I can force
its complement or II can force the payoff. A strategy need only take the
opponent's past moves: its own past moves can be reconstructed. I moves first. -/
def IntegerGameDeterminacy : Prop :=
  ∀ W : (ℕ → ℕ) → (ℕ → ℕ) → Prop,
    (∃ σ : (k : ℕ) → (Fin k → ℕ) → ℕ,
      ∀ y : ℕ → ℕ, ¬ W (fun k => σ k (fun i => y i.val)) y) ∨
    (∃ τ : (k : ℕ) → (Fin (k+1) → ℕ) → ℕ,
      ∀ u : ℕ → ℕ, W u (fun k => τ k (fun i => u i.val)))

namespace EuclideanDyadic

private def batchSet {d : ℕ} (F : Finset (Word d)) : Set (Address d) :=
  ⋃ w ∈ F, wordCell w

/-- A null set can be caught by finite batches with *any* prescribed sequence
of positive budgets. Including the `n`th word in the `n`th truncation ensures
exhaustion even for words of weight zero. -/
private theorem exists_budgeted_cover {d : ℕ} (q : ℝ) {A : Set (Address d)}
    (hA : dyadicWordCapacity q A = 0) (b : ℕ → ℝ≥0) (hb : ∀ n, 0 < b n) :
    ∃ S : ℕ → Finset (Word d), (∀ n, ∑ w ∈ S n, wordWeight q w ≤ b n) ∧
      A ⊆ ⋃ n, batchSet (S n) := by
  classical
  have h : dyadicWordCapacity q A < (b 0 : ℝ≥0∞) := hA.trans_lt (ENNReal.coe_pos.mpr (hb 0))
  unfold dyadicWordCapacity cellCoverCapacity at h
  simp only [iInf_lt_iff] at h
  obtain ⟨x, hcov, hsum⟩ := h
  let f (w : Word d) := if x w = true then wordWeight q w else 0
  have hfin : (∑' w, f w) ≠ ⊤ := (hsum.trans_le le_top).ne
  have htail (n : ℕ) : ∃ J : Finset (Word d),
      (∑' w : {w : Word d // w ∉ J}, f w.val) < (b (n+1) : ℝ≥0∞) :=
    ((ENNReal.tendsto_tsum_compl_atTop_zero hfin).eventually_lt_const
      (ENNReal.coe_pos.mpr (hb (n+1)))).exists
  choose J hJ using htail
  let _ : Encodable (Word d) := Encodable.ofCountable _
  let enum (k : ℕ) : Word d := (decode k).getD ⟨0, Fin.elim0⟩
  let F (k : ℕ) := insert (enum k) (J k)
  let S : ℕ → Finset (Word d)
    | 0 => (F 0).filter fun w => x w = true
    | k+1 => (F (k+1)).filter fun w => x w = true ∧ w ∉ J k
  refine ⟨S, ?_, ?_⟩
  · intro k
    cases k with
    | zero =>
      calc
        _ = ∑ w ∈ F 0, f w := Finset.sum_filter _ _
        _ ≤ (∑' w, f w) := ENNReal.sum_le_tsum _
        _ ≤ _ := hsum.le
    | succ k =>
      let U : Set (Word d) := (J k : Set (Word d))ᶜ
      calc
        _ = ∑ w ∈ S (k+1), U.indicator f w := by
          apply Finset.sum_congr rfl
          intro w hw
          obtain ⟨_, hx, hj⟩ := Finset.mem_filter.mp hw
          simp only [Set.indicator_of_mem (show w ∈ U from hj), f, hx, ite_true]
        _ ≤ ∑' w, U.indicator f w := ENNReal.sum_le_tsum _
        _ = ∑' w : U, f w.val := (tsum_subtype U f).symm
        _ ≤ _ := (hJ k).le
  · intro a ha
    obtain ⟨w, hx, hw⟩ := by simpa only [mem_iUnion, exists_prop] using hcov ha
    have hex : ∃ k, w ∈ F k := ⟨encode w, by simp [F, enum]⟩
    let k := Nat.find hex
    have hk : w ∈ F k := Nat.find_spec hex
    refine mem_iUnion.mpr ⟨k, mem_iUnion₂.mpr ⟨w, ?_, hw⟩⟩
    cases he : k with
    | zero => exact Finset.mem_filter.mpr ⟨he ▸ hk, hx⟩
    | succ n =>
      refine Finset.mem_filter.mpr ⟨he ▸ hk, hx, fun hj => ?_⟩
      have hlt : n < Nat.find hex := by change n < k; omega
      exact Nat.find_min hex hlt (Finset.mem_insert_of_mem hj)

/-- Under determinacy, a positive dyadic word content in the Euclidean
exponent range has a positive-content subset parametrized continuously by
Baire space. This is the game step in Stull's Corollary 16. -/
theorem exists_positive_range_of_determinacy (hAD : IntegerGameDeterminacy)
    {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 0 ≤ q) (hqD : q ≤ d)
    {A : Set (Address d)} (hA : 0 < dyadicWordCapacity q A) :
    ∃ g : (ℕ → ℕ) → Address d, Continuous g ∧ range g ⊆ A ∧
      0 < dyadicWordCapacity q (range g) := by
  classical
  let _ : Encodable (Word d) := Encodable.ofCountable _
  obtain ⟨budget, hpos, hsum⟩ := ENNReal.exists_pos_sum_of_countable hA.ne' (Word d)
  have hmin (k : ℕ) : ∃ b : ℝ≥0, 0 < b ∧ ∀ h : Fin k → (Fin d → Fin 2), b ≤ budget ⟨k,h⟩ := by
    obtain ⟨h, _, hh⟩ := Finset.univ.exists_min_image
      (fun h : Fin k → (Fin d → Fin 2) => budget ⟨k,h⟩) Finset.univ_nonempty
    exact ⟨_, hpos ⟨k,h⟩, fun v => hh v (Finset.mem_univ v)⟩
  choose b hb hbudget using hmin
  let raw (m : ℕ) : Finset (Word d) := (decode m).getD ∅
  let S (k m : ℕ) := if (∑ w ∈ raw m, wordWeight q w) ≤ b k then raw m else ∅
  have hS (k m : ℕ) : ∑ w ∈ S k m, wordWeight q w ≤ b k := by
    dsimp only [S]; split_ifs with h
    · exact h
    · simp
  let digit (m : ℕ) : Fin d → Fin 2 := (decode m).getD 0
  let addr (y : ℕ → ℕ) : Address d := fun k => digit (y k)
  let W (u y : ℕ → ℕ) := addr y ∈ A ∧ ∀ k, addr y ∉ batchSet (S k (u k))
  rcases hAD W with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
  · let U (w : Word d) := batchSet (S w.1 (σ w.1 (fun i => encode (w.2 i))))
    have hcov : A ⊆ ⋃ w, U w := by
      intro z hz
      let y (k : ℕ) := encode (z k)
      have hyd : addr y = z := by funext k; simp [addr, y, digit]
      have h := hσ y
      simp only [W, hyd, hz, true_and, not_forall, not_not] at h
      obtain ⟨k, hk⟩ := h
      exact mem_iUnion.mpr ⟨⟨k, fun i => z i.val⟩, hk⟩
    have hU (w : Word d) : dyadicWordCapacity q (U w) ≤ budget w :=
      (dyadicWordCapacity_le_of_finite_cover q _ Subset.rfl).trans
        ((hS _ _).trans (ENNReal.coe_le_coe.mpr (hbudget w.1 w.2)))
    let V (j : ℕ) := ⋃ w ∈ decode₂ (Word d) j, U w
    have he : (⋃ j, V j) = ⋃ w, U w := iUnion_decode₂ U
    have hle := (dyadicWordCapacity_mono q (hcov.trans he.ge)).trans
      (dyadicWordCapacity_iUnion_le hd hq hqD V)
    have hts : (∑' j, dyadicWordCapacity q (V j)) = ∑' w, dyadicWordCapacity q (U w) :=
      tsum_iUnion_decode₂ _ (dyadicWordCapacity_empty q) U
    exact False.elim (hsum.not_ge ((hle.trans_eq hts).trans (ENNReal.tsum_le_tsum hU)))
  · let g (u : ℕ → ℕ) := addr (fun k => τ k (fun i => u i.val))
    have hc : Continuous g := by
      refine continuous_pi fun k => ?_
      have h₁ : Continuous (fun u : ℕ → ℕ => fun i : Fin (k+1) => u i.val) :=
        continuous_pi fun i => continuous_apply i.val
      exact (continuous_of_discreteTopology (f := fun v => digit (τ k v))).comp h₁
    refine ⟨g, hc, ?_, pos_iff_ne_zero.mpr ?_⟩
    · rintro _ ⟨u, rfl⟩; exact (hτ u).1
    · intro hz
      obtain ⟨F, hF, hcover⟩ := exists_budgeted_cover q hz b hb
      let u (k : ℕ) := encode (F k)
      have hu (k) : S k (u k) = F k := by simp [S, u, raw, hF k]
      obtain ⟨k,hk⟩ := mem_iUnion.mp (hcover (mem_range_self u))
      exact (hτ u).2 k (hu k ▸ hk)

end EuclideanDyadic
end Kolmogorov.PointToSet
