/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Oracle.ShortestProgram
import EffectiveDimension.Line.AdvisedChain
import EffectiveDimension.Oracle.LiteralLength

/-!
# Information in a shortest conditional program

A shortest program of a fine string relative to a coarse string
has a literal-complexity bound, preserves coarse information up to
logarithmic overhead, and caps the information accessible to a
conditioned decoder.

Reference: Lutz–Stull (2020), Lemma 3.3.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability

private def swapPairCode (s : BitString) : BitString :=
  pairCode (decodeSecond s) (decodeFirst s)

private theorem swapPairCode_computable : Computable swapPairCode := by
  have hargs : Computable
      (fun s : BitString => (decodeSecond s, decodeFirst s)) :=
    decodeSecond_computable.pair decodeFirst_computable
  have h := pairCode_computable.comp hargs
  exact h

private def emptyFirstPairCode (s : BitString) : BitString :=
  pairCode [] s

private theorem emptyFirstPairCode_computable :
    Computable emptyFirstPairCode := by
  have hargs : Computable
      (fun s : BitString => (([] : BitString), s)) :=
    (Computable.const []).pair Computable.id
  have h := pairCode_computable.comp hargs
  exact h

/-- The literal prefix description of a shortest conditional program
costs its minimum length and twice a logarithm of that length.
See Lutz–Stull (2020), Lemma 3.3. -/
theorem shortestConditionalProgram_complexity_le (A : Set ℕ) :
    ∃ c : ℝ, ∀ w x z : BitString,
      (oraclePrefixComplexityNat A
        (shortestConditionalProgram A w x) z : ℝ) ≤
        (oraclePrefixComplexityNat A x w : ℝ) +
          2 * Real.logb 2
            ((oraclePrefixComplexityNat A x w : ℝ) + 1) + c := by
  obtain ⟨c, hc⟩ := oraclePrefixComplexityNat_le_length_add_log A
  refine ⟨c, ?_⟩
  intro w x z
  have h := hc (shortestConditionalProgram A w x) z
  simpa only [shortestConditionalProgram_length] using h

private theorem oracle_information_exchange
    (A : Set ℕ) :
    ∃ c : ℝ, ∀ v u : BitString,
      (oracleComplexity A v : ℝ) +
        (oraclePrefixComplexityNat A u v : ℝ) ≤
        (oracleComplexity A u : ℝ) +
          (oraclePrefixComplexityNat A v u : ℝ) +
          2 * Real.logb 2 ((oracleComplexity A v : ℝ) + 1) + c := by
  obtain ⟨cchain, hchain⟩ := oracle_string_chain_in_context A
  obtain ⟨cswap, hswap⟩ :=
    oracle_output_map_le A swapPairCode swapPairCode_computable
  obtain ⟨cpair, hpair⟩ :=
    oracle_condition_map_le A emptyFirstPairCode
      emptyFirstPairCode_computable
  obtain ⟨cforget, hforget⟩ :=
    oracle_condition_map_le A decodeSecond decodeSecond_computable
  refine ⟨2 * cchain + (cswap : ℝ) + (cpair : ℝ) +
    (cforget : ℝ), ?_⟩
  intro v u
  have hlower :
      (oracleComplexity A v : ℝ) +
        (oraclePrefixComplexityNat A u (pairCode [] v) : ℝ) ≤
          (oraclePrefixComplexityNat A (pairCode v u) [] : ℝ) +
          2 * Real.logb 2 ((oracleComplexity A v : ℝ) + 1) +
            cchain := by
    simpa only [oracleComplexity] using
      (hchain ([] : BitString) v u).2
  have hupper :
      (oraclePrefixComplexityNat A (pairCode u v) [] : ℝ) ≤
        (oracleComplexity A u : ℝ) +
          (oraclePrefixComplexityNat A v (pairCode [] u) : ℝ) +
            cchain := by
    simpa only [oracleComplexity] using
      (hchain ([] : BitString) u v).1
  have hswapNat :
      oraclePrefixComplexityNat A (pairCode v u) [] ≤
        oraclePrefixComplexityNat A (pairCode u v) [] + cswap := by
    simpa only [swapPairCode, decodeFirst_pairCode,
      decodeSecond_pairCode] using hswap (pairCode u v) []
  have hpairNat :
      oraclePrefixComplexityNat A u v ≤
        oraclePrefixComplexityNat A u (pairCode [] v) + cpair := by
    simpa only [emptyFirstPairCode] using hpair u v
  have hforgetNat :
      oraclePrefixComplexityNat A v (pairCode [] u) ≤
        oraclePrefixComplexityNat A v u + cforget := by
    simpa only [decodeSecond_pairCode] using
      hforget v (pairCode [] u)
  have hswapReal :
      (oraclePrefixComplexityNat A (pairCode v u) [] : ℝ) ≤
        (oraclePrefixComplexityNat A (pairCode u v) [] : ℝ) +
          (cswap : ℝ) := by
    exact_mod_cast hswapNat
  have hpairReal :
      (oraclePrefixComplexityNat A u v : ℝ) ≤
        (oraclePrefixComplexityNat A u (pairCode [] v) : ℝ) +
          (cpair : ℝ) := by
    exact_mod_cast hpairNat
  have hforgetReal :
      (oraclePrefixComplexityNat A v (pairCode [] u) : ℝ) ≤
        (oraclePrefixComplexityNat A v u : ℝ) +
          (cforget : ℝ) := by
    exact_mod_cast hforgetNat
  linarith only [hlower, hupper, hswapReal, hpairReal,
    hforgetReal]

private theorem shortestConditionalProgram_context_transfer
    (A : Set ℕ) :
    ∃ c : ℕ, ∀ w x y : BitString,
      oraclePrefixComplexityNat A
        (shortestConditionalProgram A w x) w ≤
        oraclePrefixComplexityNat A
          (shortestConditionalProgram A w x) y +
        oraclePrefixComplexityNat A y w + c := by
  obtain ⟨crecover, hrecover⟩ := oracle_recover_advice A
  obtain ⟨cforget, hforget⟩ :=
    oracle_condition_map_le A decodeSecond decodeSecond_computable
  refine ⟨crecover + cforget, ?_⟩
  intro w x y
  let σ : BitString := shortestConditionalProgram A w x
  have hrecoverNat :
      oraclePrefixComplexityNat A σ w ≤
        oraclePrefixComplexityNat A σ (pairCode w y) +
          oraclePrefixComplexityNat A y w + crecover :=
    hrecover y σ w
  have hforgetNat :
      oraclePrefixComplexityNat A σ (pairCode w y) ≤
        oraclePrefixComplexityNat A σ y + cforget := by
    simpa only [decodeSecond_pairCode] using
      hforget σ (pairCode w y)
  change oraclePrefixComplexityNat A σ w ≤
    oraclePrefixComplexityNat A σ y +
      oraclePrefixComplexityNat A y w + (crecover + cforget)
  omega

/-- A shortest program cannot significantly erase information
already present in the coarse condition: the loss is at most the
conditional description of that information from the coarse string,
plus the two logarithmic terms of the symmetry argument.
See Lutz–Stull (2020), Lemma 3.3. -/
theorem shortestConditionalProgram_preserves_information (A : Set ℕ) :
    ∃ c : ℝ, ∀ w x y : BitString,
      (oracleComplexity A y : ℝ) ≤
        (oraclePrefixComplexityNat A y
          (shortestConditionalProgram A w x) : ℝ) +
          (oraclePrefixComplexityNat A y w : ℝ) +
          2 * Real.logb 2
            ((oraclePrefixComplexityNat A x w : ℝ) + 1) +
          2 * Real.logb 2 ((oracleComplexity A y : ℝ) + 1) + c := by
  obtain ⟨csym, hsym⟩ := oracle_information_exchange A
  obtain ⟨clit, hlit⟩ := shortestConditionalProgram_complexity_le A
  obtain ⟨ctrans, htrans⟩ := shortestConditionalProgram_context_transfer A
  obtain ⟨cinc, hinc⟩ := shortestConditionalProgram_incompressible A
  refine ⟨csym + clit + (ctrans : ℝ) + (cinc : ℝ), ?_⟩
  intro w x y
  let σ : BitString := shortestConditionalProgram A w x
  have hsymReal :
      (oracleComplexity A y : ℝ) +
        (oraclePrefixComplexityNat A σ y : ℝ) ≤
      (oracleComplexity A σ : ℝ) +
        (oraclePrefixComplexityNat A y σ : ℝ) +
        2 * Real.logb 2 ((oracleComplexity A y : ℝ) + 1) +
          csym :=
    hsym y σ
  have hlitReal :
      (oracleComplexity A σ : ℝ) ≤
        (oraclePrefixComplexityNat A x w : ℝ) +
          2 * Real.logb 2
            ((oraclePrefixComplexityNat A x w : ℝ) + 1) + clit := by
    simpa only [oracleComplexity] using hlit w x []
  have htransNat :
      oraclePrefixComplexityNat A σ w ≤
        oraclePrefixComplexityNat A σ y +
          oraclePrefixComplexityNat A y w + ctrans :=
    htrans w x y
  have htransReal :
      (oraclePrefixComplexityNat A σ w : ℝ) ≤
        (oraclePrefixComplexityNat A σ y : ℝ) +
          (oraclePrefixComplexityNat A y w : ℝ) +
          (ctrans : ℝ) := by
    exact_mod_cast htransNat
  have hincNat :
      oraclePrefixComplexityNat A x w ≤
        oraclePrefixComplexityNat A σ w + cinc :=
    hinc w x
  have hincReal :
      (oraclePrefixComplexityNat A x w : ℝ) ≤
        (oraclePrefixComplexityNat A σ w : ℝ) +
          (cinc : ℝ) := by
    exact_mod_cast hincNat
  change
    (oracleComplexity A y : ℝ) ≤
      (oraclePrefixComplexityNat A y σ : ℝ) +
        (oraclePrefixComplexityNat A y w : ℝ) +
        2 * Real.logb 2
          ((oraclePrefixComplexityNat A x w : ℝ) + 1) +
        2 * Real.logb 2 ((oracleComplexity A y : ℝ) + 1) +
        (csym + clit + (ctrans : ℝ) + (cinc : ℝ))
  linarith only [hsymReal, hlitReal, htransReal, hincReal]



private theorem shortestConditionalProgram_output_from_advice
    (A : Set ℕ) :
    ∃ c : ℕ, ∀ w x : BitString,
      oraclePrefixComplexityNat A x
        (shortestConditionalProgram A w x) ≤
          oracleComplexity A w + c := by
  have hU : PartrecIn {charOracle A} (optimalOraclePrefix A) :=
    (isDecompressorIn_iff_partrecIn _ _).mp
      (exists_optimalOraclePrefix_spec A).1
  let F : BitString × BitString →. BitString :=
    fun sa => optimalOraclePrefix A (sa.2, sa.1)
  have hswap : Computable
      (fun sa : BitString × BitString => (sa.2, sa.1)) :=
    Computable.snd.pair Computable.fst
  have hF : PartrecIn {charOracle A} F := by
    have h := hU.comp hswap.computableIn
    exact h
  obtain ⟨crun, hrun⟩ := oracle_partial_map_le A F hF
  obtain ⟨cignore, hignore⟩ :=
    oracle_condition_map_le A (fun _ : BitString => ([] : BitString))
      (Computable.const [])
  refine ⟨crun + cignore, ?_⟩
  intro w x
  let σ : BitString := shortestConditionalProgram A w x
  have hmem : x ∈ F (w, σ) :=
    shortestConditionalProgram_produces A w x
  have hrunNat :
      oraclePrefixComplexityNat A x σ ≤
        oraclePrefixComplexityNat A w σ + crun :=
    hrun w σ x hmem
  have hignoreNat :
      oraclePrefixComplexityNat A w σ ≤
        oracleComplexity A w + cignore := by
    simpa only [oracleComplexity] using hignore w σ
  change oraclePrefixComplexityNat A x σ ≤
    oracleComplexity A w + (crun + cignore)
  omega

private theorem oracle_output_condition_chain
    (A : Set ℕ) :
    ∃ c : ℝ, ∀ σ x y : BitString,
      (oraclePrefixComplexityNat A y σ : ℝ) ≤
        (oraclePrefixComplexityNat A x σ : ℝ) +
          (oraclePrefixComplexityNat A y x : ℝ) + c := by
  obtain ⟨cchain, hchain⟩ := oracle_string_chain_in_context A
  obtain ⟨coutput, houtput⟩ :=
    oracle_output_map_le A decodeSecond decodeSecond_computable
  obtain ⟨cforget, hforget⟩ :=
    oracle_condition_map_le A decodeSecond decodeSecond_computable
  refine ⟨cchain + (coutput : ℝ) + (cforget : ℝ), ?_⟩
  intro σ x y
  have hchainReal :
      (oraclePrefixComplexityNat A (pairCode x y) σ : ℝ) ≤
        (oraclePrefixComplexityNat A x σ : ℝ) +
          (oraclePrefixComplexityNat A y (pairCode σ x) : ℝ) +
            cchain :=
    (hchain σ x y).1
  have houtputNat :
      oraclePrefixComplexityNat A y σ ≤
        oraclePrefixComplexityNat A (pairCode x y) σ +
          coutput := by
    simpa only [decodeSecond_pairCode] using
      houtput (pairCode x y) σ
  have hforgetNat :
      oraclePrefixComplexityNat A y (pairCode σ x) ≤
        oraclePrefixComplexityNat A y x + cforget := by
    simpa only [decodeSecond_pairCode] using
      hforget y (pairCode σ x)
  have houtputReal :
      (oraclePrefixComplexityNat A y σ : ℝ) ≤
        (oraclePrefixComplexityNat A (pairCode x y) σ : ℝ) +
          (coutput : ℝ) := by
    exact_mod_cast houtputNat
  have hforgetReal :
      (oraclePrefixComplexityNat A y (pairCode σ x) : ℝ) ≤
        (oraclePrefixComplexityNat A y x : ℝ) +
          (cforget : ℝ) := by
    exact_mod_cast hforgetNat
  linarith only [hchainReal, houtputReal, hforgetReal]

/-- Conditioning on the selected shortest program gives no more
information about another string than a description of its original
coarse condition and a conditional description from the fine string,
up to a constant depending only on the oracle.
See Lutz–Stull (2020), Lemma 3.3. -/
theorem shortestConditionalProgram_caps_information (A : Set ℕ) :
    ∃ c : ℕ, ∀ w x y : BitString,
      oraclePrefixComplexityNat A y
          (shortestConditionalProgram A w x) ≤
        oracleComplexity A w +
          oraclePrefixComplexityNat A y x + c := by
  obtain ⟨coutput, houtput⟩ :=
    shortestConditionalProgram_output_from_advice A
  obtain ⟨cchain, hchain⟩ := oracle_output_condition_chain A
  let N : ℕ := ⌈max cchain 0⌉₊
  refine ⟨coutput + N, ?_⟩
  intro w x y
  let σ : BitString := shortestConditionalProgram A w x
  have hchainReal :
      (oraclePrefixComplexityNat A y σ : ℝ) ≤
        (oraclePrefixComplexityNat A x σ : ℝ) +
          (oraclePrefixComplexityNat A y x : ℝ) + cchain :=
    hchain σ x y
  have houtputNat :
      oraclePrefixComplexityNat A x σ ≤
        oracleComplexity A w + coutput :=
    houtput w x
  have houtputReal :
      (oraclePrefixComplexityNat A x σ : ℝ) ≤
        (oracleComplexity A w : ℝ) + (coutput : ℝ) := by
    exact_mod_cast houtputNat
  have hceil : cchain ≤ (N : ℝ) := by
    dsimp only [N]
    exact (le_max_left cchain 0).trans (Nat.le_ceil (max cchain 0))
  have hreal :
      (oraclePrefixComplexityNat A y σ : ℝ) ≤
        (oracleComplexity A w : ℝ) +
          (oraclePrefixComplexityNat A y x : ℝ) +
          ((coutput + N : ℕ) : ℝ) := by
    push_cast
    linarith only [hchainReal, houtputReal, hceil]
  exact_mod_cast hreal

end Kolmogorov.PointToSet
