/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Projections.DyadicSelectedSize
import EffectiveDimension.Projections.DyadicCapNormalization
import EffectiveDimension.Projections.SaturatedRankCap

/-! # Address selection and all-scale concentration from nonsaturation -/

namespace Kolmogorov.PointToSet

/-- Saturation uses the full budget universe, so its answer is independent
of the original family's advice. -/
theorem dyadicBudgetSaturation_advice_iff
    (A : Set ℕ) (d n a b m : ℕ) (w candidate : BitString) :
    dyadicBudgetSaturation A d (dyadicBudgetKey n a b w) (pairCode (natBits m) candidate) ↔
      dyadicBudgetSaturation A d (dyadicBudgetKey n a b []) (pairCode (natBits m) candidate) := by
  have hw := dyadicBudgetFibre_lt_cap_iff_not_saturation A d n a b m w candidate
  have h₀ := dyadicBudgetFibre_lt_cap_iff_not_saturation A d n a b m [] candidate
  dsimp only at hw h₀
  rw [dyadicBudgetCap_key] at hw h₀
  simpa only [not_not] using not_congr (hw.symm.trans h₀)

/-- For a nonsaturated target, retain the cell and assemble the size and
all-scale concentration bounds, with one copy of the original advice.
The padding is explicit in the exponent. -/
theorem exists_dyadicAddressSelection_of_nonsaturation
    (A : Set ℕ) (R : BitString → BitString → Prop) (hR : UniformlyREIn A R)
    (cutoff d : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (w : BitString) (P : Finset DyadicCellCode) (Q : DyadicCellCode),
        0 < n →
        IsNormalizedDyadicFamily n P →
        EnumeratesDyadicFamily R n w P →
        Q ∈ P →
        let a := oracleComplexity A (dyadicCellWord n Q)
        let b := ⌊t*(n:ℝ)⌋₊
        b ≤ a →
        (∀ m, cutoff ≤ m → m ≤ n →
          ¬ dyadicBudgetSaturation A d (dyadicBudgetKey n a b [])
            (pairCode (natBits m) (dyadicCellWord m (dyadicAncestorAddress m n Q)))) →
        ∃ T : Finset DyadicCellCode, T ⊆ P ∧ Q ∈ T ∧
          (2:ℝ)^((a:ℝ) - C*Real.logb 2 ((n:ℝ)+2) - (w.length:ℝ)) ≤ (T.card:ℝ) ∧
          ∀ m ≤ n, ∀ U,
            (ancestorFibreCard (fun m => dyadicAncestorAddress m n) m U T : ℝ) ≤
              (2:ℝ)^((w.length:ℝ) + C*Real.logb 2 ((n:ℝ)+2) +
                (dyadicBudgetPadding d n:ℝ) + 2 + t*(cutoff:ℝ) - t*(m:ℝ))*(T.card:ℝ) := by
  obtain ⟨B,hB,hB'⟩ := dyadicCell_conditional_complexity_linear A
  obtain ⟨C,hC,hSelect⟩ := exists_dyadicBudgetSelectedFamily_size A R hR cutoff d B
    (zero_le_one.trans hB)
  refine ⟨C,hC,?_⟩
  intro n w P Q hn hp he hQ
  dsimp only
  intro hb hs
  let a := oracleComplexity A (dyadicCellWord n Q)
  let b := ⌊t*(n:ℝ)⌋₊
  have haL : (a:ℝ) ≤ B*((n:ℝ)+2) := hB' n Q [] (hp Q hQ)
  have hbL : (b:ℝ) ≤ B*((n:ℝ)+2) := (by exact_mod_cast hb : (b:ℝ) ≤ a).trans haL
  obtain ⟨T,hT,hnorm,_,hcap,hretain,hsize⟩ := hSelect n a b w haL hbL
  have hU : Q ∈ dyadicCellComplexityFiber A a n [] := by
    apply (mem_dyadicCellComplexityFiber A a n [] Q).mpr
    refine ⟨hp Q hQ,?_⟩
    exact le_rfl
  have hQ' : Q ∈ dyadicBudgetInputFamily A R n a w := by
    classical
    refine Finset.mem_filter.mpr ⟨hU,?_⟩
    exact (he (dyadicCellWord n Q)).mpr (Finset.mem_image.mpr ⟨Q,hQ,rfl⟩)
  have hQT : Q ∈ T := by
    apply hretain Q hQ'
    intro m hc hm
    rw [dyadicGreedyAncestor_cell]
    refine (dyadicBudgetFibre_lt_cap_iff_not_saturation A d n a b m w _).mpr ?_
    exact fun hh => hs m hc hm ((dyadicBudgetSaturation_advice_iff A d n a b m w _).mp hh)
  have hsize' := hsize Q hQT
  refine ⟨T,hT.trans (dyadicBudgetInputFamily_subset_of_enumerates A R n a w P he hp),hQT,hsize',?_⟩
  intro m hm U
  have hL : 0 ≤ C*Real.logb 2 ((n:ℝ)+2) :=
    mul_nonneg hC (Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
  have hFN : (ancestorFibreCard (fun m => dyadicAncestorAddress m n) m U T : ℝ) ≤ T.card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset (fun y => dyadicAncestorAddress m n y = U) T)
  refine dyadicFibre_le_normalizedScale (q := b*m/n) ht hL (Nat.cast_nonneg _)
    (dyadicScaledBudget_le hb hm) (dyadicSlope_sub_two_le_scaledFloor hn hm) hsize' hFN ?_
  intro hc
  have h := hcap m hc hm U
  rw [dyadicBudgetCap_key] at h
  exact_mod_cast h

end Kolmogorov.PointToSet
