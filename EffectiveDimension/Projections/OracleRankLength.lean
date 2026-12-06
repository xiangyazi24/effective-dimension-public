/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Oracle.RankCoding
import EffectiveDimension.Oracle.LiteralLength

/-! # Explicit length consequences of finite oracle enumeration ranks -/

namespace Kolmogorov.PointToSet

/-- A uniformly enumerable relation admits a one-based rank code with leading
cost J when the fibre embeds in a finite set of size strictly less than 2^J.
The parameter is framed; this bound is intended for short parameters,
not for an advice string whose length must be charged only once. -/
theorem exists_oracleComplexity_le_short_rank
    (A : Set ℕ) (P : BitString → BitString → Prop) (hP : UniformlyREIn A P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a w : BitString) (_hw : P a w) (J : ℕ)
      (S : BitString → Finset BitString), (∀ a' z, P a' z → z ∈ S a') → (S a).card < 2^J →
      (oracleComplexity A w : ℝ) ≤
        (J : ℝ) + 2*(a.length : ℝ) + 1 +
        2*Real.logb 2 ((J : ℝ) + 2*(a.length : ℝ) + 2) + C := by
  obtain ⟨c, hc⟩ := oracleComplexity_le_framed_enumRank A P hP
  obtain ⟨d, hd⟩ := oracleComplexity_le_length_add_log A
  refine ⟨max 0 (d+c), le_max_left _ _, ?_⟩
  intro a w hw J S hS hj
  let rank := enumRank A P hP a w
  have hr : rank ≤ (S a).card :=
    enumRank_le_card A P hP id S hS (fun _ _ _ _ _ he => he) a w hw
  have hlen : (natBits rank).length ≤ J := length_natBits_lt_pow (hr.trans_lt hj)
  let s := pairCode a (natBits rank)
  have hs : s.length ≤ J+2*a.length+1 := by
    dsimp [s]
    rw [length_pairCode]
    omega
  have hs' : (s.length : ℝ) ≤ (J : ℝ)+2*a.length+1 := by exact_mod_cast hs
  have hl : Real.logb 2 ((s.length : ℝ)+1) ≤
      Real.logb 2 ((J : ℝ)+2*a.length+2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hm : (oracleComplexity A w : ℝ) ≤ (oracleComplexity A s : ℝ) + c := by
    exact_mod_cast hc a w hw
  linarith [hd s, le_max_right 0 (d+(c : ℝ))]

end Kolmogorov.PointToSet
