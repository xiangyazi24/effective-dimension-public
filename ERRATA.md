# Errata

This document lists errors found in the published papers formalized in this library, and the
corrections that the library proves. Each entry gives the printed statement with its location, what
is wrong, the repair, and the Lean declarations that carry the counterexample or the repaired
theorem. Most Lean declarations are in the namespace `Kolmogorov.PointToSet`, which the text omits; other
namespaces are written out. The index at the end gives each declaration's fully qualified name and module.

Every entry is marked with one of two evidence levels:

- **Proved in Lean.** The counterexample, the repaired statement, or the replacement argument is a
  compiled declaration in this library, checked with the standard axioms only.
- **Argued on paper.** The problem and its repair were worked out by hand and checked on examples;
  no Lean declaration states the failure itself. Where a repaired statement is nevertheless proved in
  Lean, the entry says so.

Entry kinds: **false as printed** (the stated claim is refuted), **gap** (the statement is right,
a step of the printed argument does not go through, and a replacement argument is given),
**hypothesis** (a hypothesis is missing or misstated), **slip** (a typographical or bookkeeping
error with a one-line fix), **remark** (not an error: a simplification or a point that is easy to
misread). Counterexamples are small explicit witnesses; no claim of minimality is made. Unless an
entry says that a main theorem is false as printed, the paper's main results are unaffected.

Editions and quotations: statements were read from the arXiv versions named in each section,
using text extracted from the PDFs, in which minus signs and subscripts are sometimes lost. Before
citing an entry in print, compare the quoted formula with the typeset paper.

Contents: 1 Lutz–Mayordomo; 2 Lutz–Lutz; 3 N. Lutz; 4 Lutz–Qi–Yu; 5 Lutz–Stull; 6 Stull (pinned
distance sets); 7 Stull (optimal oracles); 8 Lutz–Lutz–Mayordomo; 9 Fiedler–Stull (semi-regular
sets); 10 Fiedler–Stull (low dimension); 11 Fiedler–Stull (universal sets); 12 Cholak et al.;
13 Csörnyei–Stull; 14 O'Regan–Shmerkin–Wang; 15 Orponen–Shmerkin (Furstenberg sets); 16
Orponen–Shmerkin (ABC); 17 Orponen; 18 Orponen–Shmerkin–Wang; 19 Ren–Wang; 20 Shmerkin; 21 Lutz–Stull
(points on a line); 22 Stull (dimension spectrum of planar lines); 23 Lutz–Lutz (plane Kakeya).

---

## 1. J. H. Lutz and E. Mayordomo, "Dimensions of points in self-similar fractals" (SIAM J. Comput., 2008)

Theorem 4.1 (Billingsley complexity-rate identities) and Theorem 4.6 (lower and strong point
dimensions of variable-ratio self-similar codings; Theorem 6.6 in the 47-page manuscript) are
formalized. Locators below refer to the 31-page and 47-page author versions.

### 1.1 Bounded-gap paragraph after (4.18) [slip]

- **Printed.** The paragraph after (4.18) (31-page version p. 10; 47-page version pp. 40–41)
  lower-bounds the information increment using the wrong suffix and the constant `c_min`.
- **Problem.** With `w_(r+1) = w_r v` the increment is `I_S(v) ≥ |v| · sdim · log₂(1/c_max)`.
- **Repair.** Use that bound. The bounded-gap conclusion stands.
- **Lean.** `variableRatioCanonicalPrefix_bounded_stopping_gaps`, `variableRatio_limsup_stop_transfer`. Proved in Lean.

### 1.2 Display (4.16) [slip]

- **Printed.** The combined display (4.16) (31-page version p. 10).
- **Problem.** It does not match the two inequalities it combines; the 47-page version's (6.23) has
  the intended denominators.
- **Repair.** Use (6.23). Proved in Lean (the formalized proof follows the corrected form).

### 1.3 Appendix C, telescoping index [slip]

- **Printed.** Appendix C (31-page version p. xvi) factors one extra term at index `i`, and p. xvii
  writes a length where the prefix of that length is meant.
- **Repair.** The index is `i − 1`, as the preceding telescoping shows (the 47-page version, p. 35,
  is correct); read the prefix of that length.
- **Lean.** `variableRatioCoding_pointDimension_eq`, `variableRatioCoding_strongPointDimension_eq`. Proved in Lean.

### 1.4 Hypotheses that Theorem 4.6 needs when stated for a computable IFS [remark]

These are not errors in the paper; they are points where a formal statement has to be explicit.

- The paper's IFS has *computable maps*, not merely computable ratios. With rational ratios and the
  open set condition, `S₀(x) = x/4 + θ`, `S₁(x) = x/4 + 3/4` and `θ = Ω^A/8` give a coding point
  `Ω^A/6` that is `A`-random, while the canonical stopping word has complexity `O(log r)`. So the
  point–prefix comparison fails without computability of the maps.
- The stopping-prefix selector depends on the address; the later-precision word is excluded from
  being a proper prefix of an earlier one in one direction only; the strict information bound needs
  `c_min (1 − 2^(1−m₀)) > 2^(−α/d)`; the lower-direction coding loss is `2 log₂(r+1) + O(1)`, not
  `O(1)`; the precision shift needs `diam G ≤ 2^l`.
- Lemma 4.3 (47-page version Lemma 6.3) holds for arbitrary, possibly infinite, families with the
  constant `((1+2b)/a)ⁿ`: `Kolmogorov.LutzMayordomo.lutzMayordomo_lemma6_3`.
- **Lean.** Theorem 4.1 for arbitrary computable probability vectors retains its intrinsic computability
  hypothesis: `billingsleyDimension_eq_lowerComplexityRate`, `billingsleyStrongDimension_eq_upperComplexityRate`.
  For Theorem 4.6, `variableRatio_ratios_computableIn`, `similarityDimension_computableIn` and
  `variableRatio_similarityProbability_computableIn` derive the required probability computability.
  Both point-dimension identities for represented computable maps satisfying OSC and the Moran root equation
  follow in `variableRatioCoding_pointDimension_eq_computableIFS` and
  `variableRatioCoding_strongPointDimension_eq_computableIFS`. Proved in Lean.

### 1.5 Lemma 4.5 (47-page version Lemma 6.5): singleton domains [false as printed, with recorded ratios]

- **Printed.** For a computable IFS and every `α > sdim(S) log₂(1/c_min)`, there is a decidable
  family of stopping words with the cross-level proper-prefix exclusion, unique prefix on every
  address at each level, and the strict information band `r·sdim(S) < I_S(w) < r·sdim(S)+α`.
- **Problem.** The definition of an IFS allows a nonempty closed singleton domain. Every
  self-map of that singleton satisfies the similarity distance equation for every ratio in
  `(0,1)`. Thus the ratios are not determined by the computable maps, and their computability
  cannot be inferred as in (6.4) of the longer manuscript. Under the recorded-ratio interpretation,
  use two identity generators on the rational singleton with common ratio `2^(−1/d)`, for
  arbitrary `d > 0`. The similarity dimension is `d` and the information of a word is its length.
  A stopping family with the printed band and prefix existence determines at most one such `d`,
  by taking arbitrarily large precisions. There are only countably many decidable families, but
  uncountably many positive real dimensions. Hence some such computable IFS admits no printed
  stopping family. If ratios are instead to be determined uniquely by the maps, the singleton
  case is not well-defined.
- **Repair.** Require that the closed domain contain two distinct points, or assume computability
  of the recorded ratios explicitly. Computable ratio extraction on separated ideal points is
  `ClosedDomainRepresentedIFSIn.ratios_computableIn_of_separated`; the rational stopping test,
  prefix clauses and information bounds remain valid with the computable ratio table and a
  suitable margin. The main theorem with the open set condition is unaffected.
- **Lean.** `CanonicalStoppingFamily`, `LutzMayordomoLemma65Printed`,
  `lutzMayordomo_lemma65_singleton_counterexample`, `lutzMayordomo_lemma65_printed_false`.
  Refuted in Lean under the recorded-ratio definition.
  The repaired lemma is one theorem of the printed shape: `exists_canonicalStoppingFamily_of_computable_ratios`
  (computable ratios) and `exists_canonicalStoppingFamily_of_separated` (a represented closed-domain IFS with two distinct ideal
  points; stated as the proposition `LutzMayordomoLemma65Separated`, proved as `lutzMayordomo_lemma65_separated`;
  `Kolmogorov.PointToSet`, `SelfSimilar/StoppingFamilyExistence.lean`). For every similarity dimension `d` and every
  `α > d log₂(1/c_min)` there is a computable Boolean family `A` with the three clauses of `CanonicalStoppingFamily`
  (no word of a level is a proper prefix of a word of a coarser level; a unique word at each level on every address; the strict band
  `r d < I(w) < r d + α`). It differs from the print only in the added hypothesis. The family is `variableRatioCrossingTest` with the safety margin from
  `exists_stoppingSafetyMargin`; the clauses come from `variableStoppingCrossing_eq_of_prefix`, `variableCanonicalPrefix_cross_level`,
  `existsUnique_variableCanonicalPrefix` and `variableCanonicalPrefix_information_band`, and computability from
  `variableRatioCrossingTest_computable` with the table `exists_variableRatioApproximation_of_computable_ratios`.
  The hypotheses are met by the two half-ratio similarities (`exists_canonicalStoppingFamily_dyadicHalf`); the singleton counterexample
  has no separated pair. Proved in Lean.

### 1.6 Theorem 6.1 and Corollary 6.2 (47-page author version, p. 32) [remark]

- **Printed.** A computable IFS is specified by its computable domain and computable contracting
  similarities. Its attractor is computable, and its constructive and Hausdorff dimensions agree.
  Neither the open set condition nor separate computability of the contraction ratios is required.
- **Formalization.** The earlier interface carried a named domain and computable ratios.
  The computable closed domain supplies the subspace presentation; two distinct ideal points
  determine the ratios from their images under the generators. If there are no such ideal points,
  density makes the domain a singleton, equal to its nonempty attractor. In that case the ratios
  need not be computable.
- **Lean.** `lutzMayordomo_theorem6_1`, `lutzMayordomo_corollary6_2` use the presentation derived
  from the computable domain. More generally, `ClosedDomainRepresentedIFSIn.attractor_computable`
  and `ClosedDomainRepresentedIFSIn.attractor_dimH_eq` work with any compatible represented
  generators and computable domain. Proved in Lean as printed (constructive dimension in
  its point-supremum form).

---

## 2. J. H. Lutz and N. Lutz, "Algorithmically optimal outer measures" (arXiv:2006.08468v2)

### 2.1 Construction 3.3, Lemma 3.4, Lemma 3.5: the enumerated class is too large [false as printed]

- **Printed.** Construction 3.3 with (3.1)–(3.4) (p. 5); Lemma 3.4 (pp. 5–7); Lemma 3.5 (pp. 7–8);
  the mixture in the proof of Theorem 3.6 (p. 8). The construction enumerates machines `M(D, s)`
  with outputs in a bounded range and a per-stage budget over the finite rational sets `Q_s^n`.
- **Problem.** The machine `M(D, s) = 1` if `q_s ∈ D` and `0` otherwise, with `b = 1`, is total
  computable and meets (3.1) and, at every stage, the singleton budget (3.2). The constructed
  function is `θ(E) = 1` if `E` meets `ℚⁿ` and `0` otherwise. It is an outer measure with
  `θ({q}) = 1` for every rational `q`, so it is not strongly finite and not lower semicomputable in
  the paper's sense. The defect is the inference that a per-stage singleton budget bounds the
  accumulated stage maxima (the common-stage selection before (3.9)). Consequently Lemma 3.4 fails
  for the printed construction, the inclusion half of Lemma 3.5 fails, and the displayed mixture in
  Theorem 3.6 is not strongly finite. The existence assertion of Theorem 3.6 is unaffected: Theorem
  3.7 supplies a globally optimal outer measure independently.
- **Repair.** Validate monotone reports with a common eligibility test and accumulated budget.
  `euclideanRationalReportOuterMeasure_sound` proves soundness;
  `range_euclideanRationalReportOuterMeasure_normalized` and
  `range_euclideanRationalReportOuterMeasure_dyadic` identify the exact normalized and dyadic classes.
  `rationalEnumerationMixture_globallyOptimal` and `exists_globallyOptimalOuterMeasure_of_enumeration`
  establish global optimality by the repaired enumeration.
- **Lean.** `movingDiracMass_no_accumulated_budget` proves that no finite budget bounds the accumulated
  singleton sums, strengthening the two-point obstruction. The original enumeration remains invalid.
  The independent direct proof is `rationalAtomicOuterMeasure_globallyOptimal`. Proved in Lean.

### 2.2 Theorem 3.6: the normalizing constant [slip]

- **Printed.** The proof normalizes by `h = ⌈μ(ℝⁿ)⌉` (p. 8).
- **Problem.** `h = 0` for the zero outer measure.
- **Repair.** Use a positive normalization, including for the zero measure. `exists_outerMeasure_dyadic_normalization` supplies a positive dyadic scaling with total mass at most one. Proved in Lean.

### 2.3 Theorem 3.7: `ν/b` is not a subprobability measure [gap]

- **Printed.** The proof calls `ν/b` a subprobability measure (p. 9).
- **Problem.** An outer measure supported on a countable set with finite singleton sum need not be
  additive: with `ν(E) = sup{w(q) : q ∈ E ∩ ℚⁿ}` and two points of weight `a`,
  `ν({q₀, q₁}) = a ≠ 2a`.
- **Repair.** Use the singleton mass function `q ↦ ν({q})/b`, which the universal discrete
  semimeasure dominates, together with countable subadditivity. The domination must also carry the
  support condition `μ(ℝⁿ ∖ ℚⁿ) = 0` that is part of strong finiteness (a Dirac measure at an
  irrational point has zero rational singleton mass).
- **Lean.** `rationalAtomicOuterMeasure_globallyOptimal`, `stronglyFiniteOuterMeasure_singletonDomination`.
  Proved in Lean.

### 2.4 Lemma 4.8: scales and one-sided domination [slip]

- **Printed.** Lemma 4.8, cube-to-ball direction (p. 14), applies Lemma 4.7 at scales `r` and
  `r + ⌈log₂ √n⌉`, and displays the domination hypotheses as equalities.
- **Problem.** Lemma 4.7 does not cover the shifted scale (the offset is zero only for `n = 1`), and
  the hypotheses should be one-sided inequalities with the uniform witness of the definition on p. 12.
- **Repair.** Use a fixed scale offset and one-sided domination. `IsSubexponentialFactor.shift_add`
  preserves the witness under the offset; `cubeDominatesRat_prefixComplexity_iff_ballDominatesRat`
  and `cubeDominatesRat_iff_ballDominatesRat_of_locallyOptimal` give the repaired equivalences.
  Proved in Lean. The fix is routine (Lemma 4.7 with a fixed scale offset costs only a constant), so this is a
  bookkeeping slip rather than a gap. No fault was found in Theorems 4.5–4.7, 4.9, 4.10.

---

## 3. N. Lutz, "Fractal intersections and products via algorithmic dimension" (arXiv:1612.01659v6)

### 3.1 Theorem 3 and inequality (7) of Theorem 10: the empty set [hypothesis]

- **Printed.** The lower product inequality for Hausdorff dimension, without a nonemptiness hypothesis.
- **Problem.** With `dim_H ∅ = 0` it fails for `E = ℝ`, `F = ∅`. Theorem 2 itself holds for `E = ∅`.
- **Repair.** Assume both factors nonempty (or `dim_H E + dim_H F = 0`).
- **Lean.** `nLutz_theorem3_empty_factor_counterexample`;
  `euclideanProduct_dimension_lower_iff` gives the exact condition. Proved in Lean. The library's
  statements always carried the nonemptiness hypothesis.

### 3.2 Lemma 6: the error term cannot be constant [false as printed]

- **Printed.** Lemma 6 (p. 5): "If `x ∈ ℝ^m`, `y ∈ ℝ^n`, and `r ∈ ℕ`, then `K_r^y(x) ≤ K_r(x | y) + O(log n)`, and
  therefore `dim^y(x) ≤ dim(x | y)` and `Dim^y(x) ≤ Dim(x | y)`." The error `O(log n)` depends on the dimension of
  `y` only, so it is constant in the precision; `O(log r)` was probably intended.
- **Problem.** For irrational `x = y`, `K_r(x | x) ≤ c` but `K_r^x(x)` is unbounded, so the
  comparison error must grow with `r`. Concretely, take `x = y = √2` in dimension one. Every legal
  rational condition on `y` is already a legal output for `x`, so one identity program bounds the
  conditional cost at every precision. For any fixed oracle and length bound only finitely many rational
  outputs are produced by programs within that bound; their distances to `√2` are positive, so at
  sufficiently fine precision each output misses `√2`, also with the point oracle for `√2`. The difference
  exceeds any fixed additive constant.
- **Repair.** For `q ≤ r` and a fixed condition `y` the error is `C log₂(r+2) + c`, uniformly in the output point
  and in `q,r`. Set `q = r`; after division by `r` the error tends to zero, giving both dimension comparisons.
- **Lean.** `nLutz_lemma6_finite_counterexample` (the diagonal counterexample for any base oracle);
  `euclideanPointOracle_le_conditionalPrecision` (the corrected bound);
  `euclideanPointOracle_le_conditionalDimension`, `euclideanPointOracle_le_conditionalUpperDimension` and
  `nLutz_lemma6_dimensions` (the dimension conclusions). Proved in Lean.

### 3.3 Lemma 11: sign errors in the random-block estimate [slip]

- **Printed.** Lemma 11 (p. 11), with conclusion `n − δn ≤ d^A(x, y) ≤ D^A(x, y) ≤ n + 2δn`.
- **Problem.** In the proof `n r_j + 2n(1+δ) r_j − 2n r_j = (n + 2δn) r_j`, not with a minus sign;
  a `2δ n r_j` term is dropped in the zero-block induction; the new `x`-suffix is `x[n r_j : n r]`.
- **Lean.** The printed conclusion is proved with the repaired estimate:
  `complementaryPair_pointDimensions_toReal`. Proved in Lean.

### 3.4 Lemma 12: the step `O(j²) = O(log r)` [gap]

- **Printed.** Lemma 12 (pp. 11–12): `K_r(y) ≤ K_r^A(y | x) + O(log r)`. The proof ends with
  `K^{A,x}(y[0:nr]) + O(j²) = K_r^{A,x}(y) + O(log r)`.
- **Problem.** With `j = O(log r)` the accumulated error is `O((log r)²)`. The statement is still
  true, but the printed proof does not give it.
- **Repair.** Choose the random blocks by a Kraft counting argument among the legal words, which
  keeps one logarithmic loss.
- **Lean.** `exists_complementaryLegalPoint_lemmas11_12`
  proves the printed form for a point that also satisfies Lemma 11;
  `exists_complementaryLegalWords_logarithmicRetention` is the counting step. The weaker
  `(log r)²` forms `complementaryWord_oraclePreservation` suffice for Corollaries 13 and 14 and
  Theorem 2, which divide by `r`; `euclideanPackingDimension_eq_iSup_productGain` is Theorem 2.
  Proved in Lean.

### 3.5 Corollary 8, clauses (2) and (4): a nonempty set is required [hypothesis]

- **Printed.** Corollary 8 (p. 6) quantifies over every Euclidean set; clauses (2) and (4) assert, for every
  oracle and every positive tolerance, a point of the set.
- **Problem.** For the empty set and tolerance one there is no such point, so both clauses fail. Clauses (1) and (3)
  hold for the empty set under the convention that its dimensions, and the suprema over empty families in
  the extended nonnegative reals, are zero.
- **Repair.** Require nonemptiness only in clauses (2) and (4). The attaining-oracle equalities (1) and (3) need no change.
- **Lean.** `nLutz_corollary8_empty` (the empty-set counterexample) and `nLutz_corollary8` (the four repaired
  clauses). Proved in Lean.

---

## 4. J. H. Lutz, Qi and Yu, "The point-to-set principle and the dimensions of Hamel bases" (arXiv:2109.10981v4)

### 4.1 Theorem 1: the block schedule is not sparse enough [gap]

- **Printed.** The construction uses block positions `m_k = k · 2^k` and claims `m_k = o(m_{k+1} − m_k)`.
- **Problem.** `m_k/(m_{k+1} − m_k) = k/(k+2) → 1`, so the two alternating digit masks do not get
  lower density zero.
- **Repair.** Use a rapidly growing schedule such as `m_k = 2^(k²) − 1` consistently in the
  compactness and cylinder estimates. The theorem is not affected.
- **Lean.** `exists_hamelBasis_dimension_eq_of_mem_Icc` constructs a Hamel basis of exact Hausdorff
  dimension `s` for every `0 ≤ s ≤ 1`. Proved in Lean.

---

## 5. J. H. Lutz and D. M. Stull, "Projection theorems using effective dimension" (arXiv:1711.02124v2; MFCS 2018)

Numbering follows the expanded arXiv version unless the MFCS version is named.

### 5.1 Lemma 2.2 (arXiv Lemma A.2): sign of the error term [slip]

- **Printed.** "If `K^x_r(z) ≥ K_r(z) − εr`, then for all `s ≤ r`: (i) `|K^x_s(z) − K_s(z)| ≤ εr − O(log r)`;
  (ii) `|K_{s,r}(x | z) − K_s(x)| ≤ εr − O(log r)`."
- **Problem.** The chain rules lose `O(log r)`, so the bound can only be `εr + O(log r)`. If `O(log r)` denotes a
  term bounded in absolute value by `c log r`, the printed sign is harmless and the printed statement is the repaired one;
  read as a nonnegative subtraction it is stronger than the proof gives.
- **Repair.** `εr + b log(r+2)` with `b` independent of `ε` and `r`.
- **Lean.** `lutzStull_lemmaA2`. The repaired
  statement is proved in Lean; the subtractive reading of the printed sign is neither proved nor refuted there. (The same lemma appears in
  Stull's pinned-distance paper; see entry 6.2.)

### 5.2 Lemma 3.3 (arXiv Lemma 7): no domain given [hypothesis]

- **Printed.** "Let `z ∈ ℝⁿ`, `e ∈ Sⁿ⁻¹`, `r ∈ ℕ`, `w` with `e·z = e·w`. Then there are `i, j` with
  `K_r(w) ≥ K_t(z) + K^{e−{e_i,e_j}}_{r−t}(e | z) + O(log r)`, `t = −log‖z−w‖`."
- **Problem.** The formula is meaningless for `w = z`, and the precisions `t` and `r−t` are negative
  when `‖z−w‖ > 2` or `t > r`.
- **Repair.** Take `t = ⌈−log‖z−w‖⌉ ∈ [0, r]`. The repaired statement holds for every unit `e`, with no
  nonzero-coordinate assumption.
- **Lean.** `lutzStull_lemma7`. Proved in Lean.

### 5.3 MFCS Lemma 9 / expanded Lemma 3.3, the normal-information row [hypothesis, slips, gap]

Five points, the first two checked by explicit examples.

1. MFCS Lemma 9 has no separation domain: `t = −log‖z−w‖` is infinite at `w = z`, `r − t < 0` when
   `‖z−w‖ < 2^(−r)`, and `t < 0` when `‖z−w‖ > 1` (`z = 0`, `w = (2,2)`, `e = (1,−1)/√2`). The expanded
   lemma adds `‖z−w‖ ≥ 2^(−r)`.
2. The choice of the index `j` fails when a normal coordinate is zero (`z = 0`, `w = (1/2, 0)`,
   `e = (0, 1)`); the expanded lemma assumes all coordinates nonzero. This premise is not needed for the statement: the
   repaired `lutzStull_lemma7` holds for every unit normal by choosing a suitable pair of coordinates.
3. The quadratic formula is misparenthesized: it should read
   `(Σ_{i≥3}(w_i−z_i)e_i)² + (z_1−w_1)²(Σ_{i≥3}e_i² − 1)`. The printed `c = −1` forces `e₂ = ±2√2`
   at `z = 0`, `w = (1/4, 1/4)`, `e = (1,−1)/√2`. The expanded Appendix A.1 is correct.
4. Expanded Theorem 4.1 (p. 13) writes `K^D_r(z) ≤ εr + O(log r)` from Lemma 3.4(i); it should be
   `ηr + O(log r)` (a dimension-one point with `η = 1/2`, `ε = 1/100` refutes the printed line). The
   intended conclusion `K^D_r(z) ≤ (η+ε)r` still follows.
5. MFCS Lemma 11 writes the cap properties as equalities with a positive `+k log r` term; they hold
   only up to a signed `O(log r)`, and the constant may depend on `η`.

Further, in the derivation of Theorem 4.1 the expanded Lemma 3.3 uses an exact oracle for the
retained coordinates `e'`, while only the finite-precision hypothesis `K_u(e | e')` is available;
the repair is a finite relative grid code of `e'` at scale `r − t` together with the mutual-information
expansion `K(E_u | G_u, Z_r) ≥ K(E_u | G_u) − I(E_u : Z_r) − O(log r)`. MFCS Lemma 8 gives
`|e·p − q| < 2·2^(−r)`, not `< 2^(−r)`. For Theorem 1.3 the witness scales are only cofinal, so the
final `limsup` is taken along them. No counterexample to Theorems 1.2 or 1.3 was found.
The proof slips above are argued on paper. The repaired normal-information estimate is proved in
`lutzStull_lemma7` for every dimension `n ≥ 2` and unit normal, with the logarithmic constant fixed
before the normal, competitor and precisions, an appropriate pair of distinct coordinates, and an
explicit annular separation hypothesis. Proved in Lean.

### 5.4 Lemma 3.1 (arXiv Lemma 6): true as printed [remark]

The printed coefficient `nε/δ` holds for every `n`. The printed proof refines the enumerated point
in all `n` coordinates, which alone gives `nε/δ` only for `n ≤ 2`; the fix is to use the first hit
only at the coarse precision `s = r − ⌈W/δ⌉` and pay the step `s → r` by the growth of `K_r(z) − K_s(z)`.
Lean: `lutzStull_lemma6_printedCoefficient`,
coefficient `nε/δ` for all `n`, with no `K(ε)`, `K(η)` terms and no side condition on `r`. Proved in
Lean.

### 5.5 Theorem 12 (MFCS): a hypothesis that is easy to misstate [remark]

Theorem 12 assumes `K_u(e | e') ≥ u − O(log u)` at every scale `u ≤ r`. Effective dimension one does
not suffice: a counterexample with a `√r` deficiency refutes the dimension-only version.

### 5.6 Theorem 9 (journal Theorem 4.1): the error constant cannot be uniform in `η'` [false as printed]

- **Printed.** Under `K_s(e) ≥ s − log s` for `s ≤ r` and `K^{A,e}_r(z) ≥ K_r(z) − ε'r`, for rational
  `η' < dim z`: `K^{A,e}_r(e·z) ≥ η'r − ε'r − (2nε'/(1−η'))r − K(2ε') − K(η') − O_z(log r)`.
- **Problem.** The planar case with one constant `c` (depending on `A`, `e`, `z`) for all `η'`, `ε'`, `r`
  is false. Take `e` with `K_s(e) ≥ s − log s` at every `s` and `z` with `K_r(z) = 2M(r) ± O(log r)`,
  `M` counting multiples of four that are not four times a square, so `dim z = 1/2` but
  `K_r(z) ≤ r/2 − √r` at `r = 16^{i+1}`. With `η' = 1/2 − 1/(2√r)` and `ε' = O(i)/r` the printed
  bound forces `√r/2 ≤ O(i)`.
- **Repair.** Let the constant depend on `η'`. The proof applies Lemma 8 with `η = η'`, and Lemma 8's
  constant depends on `η`; the print charges only `K(η')`. The paper's applications fix `η'` first,
  so its main theorems are unaffected.
- **Lean.** `not_lutzStullTheorem9PlanarPrinted`;
  repaired: `lutzStull_theorem9_singleScale_allCoords`. Proved in Lean.

### 5.7 Lemma 8 and Lemma 5(ii) (MFCS) [slip]

Lemma 8 (enumeration), as printed with the slack split symmetrically, loses `2nε/δ`, which the stated
bound does not absorb; asymmetric slacks repair it. In Lemma 5(ii) (MFCS p. 71:4) the `O(log r)` terms
of the two-sided estimate carry inconsistent signs; the usable lower bound is unaffected. Argued on paper.

---

## 6. D. M. Stull, "Pinned distance sets using effective dimension" (arXiv:2207.12501v2)

Theorems 1 and 28 are proved in Lean as `stullTheoremOne` and `stullTheorem28`, with the direction-uniform form of Theorem 13,
`stullProjectionUniform_allPoints`, as an ingredient; none of them carries a premise beyond the paper's.
The entries below concern statements and printed proofs.

### 6.1 Theorem 8(1): the range of `s` [hypothesis]

- **Printed.** "Suppose `E ⊆ ℝⁿ` is compact and satisfies `𝓗^s(E) > 0`. Then there is a compact subset
  `F ⊆ E` such that `0 < 𝓗^s(F) < ∞`." The range of `s` is not stated.
- **Problem.** For `s < 0` every point has `𝓗^s = ∞` (in the convention that defines `𝓗^s` for all real
  `s`), so `E = {0}` satisfies the hypotheses and no set has `0 < 𝓗^s < ∞`. Section 2.3 defines `𝓗^s` with no range
  on `s` and remarks that it is a metric outer measure "for every `s`". The paper means `s ≥ 0`.
- **Repair.** Assume `s ≥ 0` (`s = 0` by a single point, `s > 0` by a dyadic flow construction).
- **Lean.** `StullTheorem8Compact.not_stull_theorem8_compact_all_real`, `StullTheorem8Compact.stull_theorem8_compact_not_of_neg` (refutation for
  `s < 0`); `StullTheorem8Compact.stull_theorem8_compact`. Proved in Lean.

### 6.2 Lemma 4: the cited retention lemma [remark]

Lemma 4 restates the lemma of section 5.1 with hypothesis `K_r(z) − O(log r)` and conclusions `K_s^x(z) ≥ K_s(z) − O(log r)` and
`K_{s,r}(x | z) ≥ K_s(x) − O(log r)`; arXiv v2 prints the minus signs (an earlier text extraction lost them). No correction is
needed. Lean: `stull_pinned_lemma4`. Proved in Lean.

### 6.3 Lemma 11(iv): the cap-oracle clause [false as printed]

- **Printed.** For the cap oracle `D = D(r, x, η)`, `η ∈ ℚ⁺`: `K^A_t(u | w) ≤ K^{A,D}_t(u | w) + K^A_r(x) − ηr + O(log r)`.
  The same clause is Lemma 7(4) of Fiedler–Stull, arXiv:2411.16001v2 (section 11).
- **Problem.** It fails when `ηr` exceeds `K^A_r(x)` by more than `O(log r)`: take `u, w` for which `D`
  is useless (for example `u = w`); the inequality then says `0 ≤ K^A_r(x) − ηr + O(log r)`. The clause was
  written for the intended range `η ≤ dim(x)`, which the lemma does not impose.
- **Repair.** Replace `K^A_r(x) − ηr` by its positive part `max{0, K^A_r(x) − ηr}`; it equals the print
  whenever `ηr ≤ K^A_r(x)`.
- **Lean.** The repaired clause, with `D` an actual oracle and constants uniform in `r`, `η` and `D`:
  `stullPinned_lemma11_uniformOracle`, `fiedlerStull_lemma7_uniformOracle`. The shared unrestricted
  signed clause is refuted by `fs2309_lemma14_counterexample`, also applicable to Stull's identical
  clause (see sections 9.7 and 10.11). Proved in Lean.

### 6.4 Lemma 12: printed proof [gap]

The lemma is true. The printed proof (p. 8) fails at several steps, all repaired in the library's
proof, which works in finite-advice conventions:

1. The radius approximation `d_q` is computed from a `2^(−t)`-precision `q` but used as a `2^(−r)` test
   (`x = (0,0)`, `y = (1,0)`, `q = (1 + 2^(−t−1), 0)`, `r > t+3`: a genuine short approximation of `y` fails
   the radial test and the search need not halt).
2. `p₂ ∈ B(q, 2^(−t))` is used as `p₂ ∈ B(y, 2^(−t))` (`R = 2^(−t)`, `y = (0,0)`, `q = (3R/4, 0)`,
   `p₂ = (3R/2, 0)`).
3. The exact-circle correction ball is placed inside `B(y, 2^(−t))` without a boundary margin.
4. `s = −log‖y − w‖` is used without excluding `w = y`.
5. Observation 35's radial formula divides by `‖x − p‖`; the case `p = x` is missing (the observation
   is true; `pinned_exact_radius_nearby`  covers it).
6. The cap advice "of length `ηr + O(log r)`" has length `(K_r(y) − ηr)₊ + O(log r)`.
7. The oracle superscripts `A,e` and `A,x` alternate; the search needs `x`.

Argued on paper (the examples in 1 and 2 are checked by hand).

### 6.5 Theorem 13: range of `t` [false as printed]

- **Printed.** The projection-retention theorem (pp. 9 and 19) for `t, r ∈ ℕ` with `t ≥ r/C`, without `t ≤ r`.
- **Problem.** It is false then, for one fixed direction: `x` random relative to `A`
  (`K^A_r(x) ≤ 2r + O(log r)`), `v` random relative to `A ⊕ x`, `δ = 1/4`, `t = 8r` give
  `K^A_r(x | p_v x, v) ≤ 2r − 9r/2 + r/4 < 0`.
- **Repair.** Assume `t ≤ r` (the proof partitions `[0, r]`), or use the gain `(r + min(t, r))/2`. Theorem 28
  only uses `t < r`. The threshold for `r` must be chosen before the direction `v`.
- **Lean.** `StullProjectionCutoffPrinted` states the printed theorem and
  `stull_theorem13_unbounded_cutoff_counterexample` refutes it with an explicit admissible pin and a fixed unit
  direction. The pin and direction, `stull_theorem13_unbounded_cutoff_witness` and
  `stull_exists_direction_printed_randomness`, satisfy the raw-logarithm randomness hypothesis at every positive
  precision, including precision one, so the failure is not removed by a precision threshold that may depend on
  the direction. The corrected direction-uniform theorem, with `t ≤ r`, is `stullProjectionUniform_allPoints`.
  Proved in Lean.

### 6.6 Theorem 13: printed proof [gap]

Further problems in the printed proof (Section 3.3), all repaired in the library's proof:

1. Lemma 17 (pp. 15–16) sums `K_{r−t}(x | π_v x, v)` while the conclusion is about `K_r`; at `t = r` the
   summed term is `K_0 = O(1)`.
2. Theorem 13 (pp. 20–21) applies Lemma 17 to a partition with at most `10C` intervals, but Lemma 17 is
   stated for at most `3C` (`C = 1`, `t = r`, four yellow intervals). Repair: Lemma 17 for any fixed `M`,
   with tolerance `ε/O(M)`.
3. Lemma 21 (p. 19): the recursive call `Procedure(d, b)` should be `Procedure(d, r)`.
4. Theorem 13 (p. 21): the green contribution `Σ K_{b_i,a_i}(x | x)` is replaced by exactly the green
   length; it equals the length only up to `O(log r)` per interval.
5. Lemmas 14–15: the cap level `ηr = K_t(x) + r − t − 3εr` may be nonpositive; split cases.

Argued on paper.

### 6.7 Lemmas 23–27 and Theorem 22 [slip, gap]

Selected items of a longer list (pp. 23–30), all repaired:

1. Lemmas 23–24 choose `c = log₂‖x − y‖` for the projection error; the correct factor is `1/(2‖x − y‖)`
   (`x = (0,0)`, `y = (1/4, 0)`, `w = (3/20, 1/5)`: the scalar projection error is `1/10 > 2^(−6)`).
2. Corollary 25 (printed as "Lemma 25"): both rounding inequalities have the wrong direction
   (`f(u) = u`, `t = 1/2`, `s = 2` and `r = 3/2`, `s = 1`).
3. The good partition condition (G3) is printed as `a_{i+2} > a_i`, but Lemma 27's proof uses
   `a_{i+2} > 2a_i`; with the weak form the unit partition gives `Σ a_{i+1} = Θ(r²)`.
4. Lemma 24, Eq. (27): subtracts `K(v | q)` from a quantity already conditioned on `v`.
5. Theorem 22, Eq. (32): `min{K_r(x) − B, B}` should be `min{K_r(y) − B, B}`.
6. Theorem 22 partitions `[0, r]` where Lemma 27 supplies `[1, r]`.
7. Lemma 26 needs its standing `D` hypotheses (a counterexample on the rational unit circle).
8. Repeated chain rules cost `O(m log r)`, absorbed only under the strong (G3).

Argued on paper.

### 6.8 Theorem 28: printed proof [gap]

The theorem is true (`stullTheorem28`). Steps of the printed proof (pp. 34–37) that fail:

1. The cap level `η` is chosen with only an upper bound `ηr ≤ ((d+1)/2 − 4ε)r`; `η = 0` satisfies it and
   makes the capped increment `≈ r/2 − 4εr` impossible. `η` must be chosen close from below.
2. Lemma 29's negative term is printed unrelativized, but Theorem 28 uses it with oracle `A, D`; Lemma 29 must
   be reproved relative to `A` with the same finite condition.
3. (C5) gives the diagonal `K^A_{u,u}(e | y) = u − o(u)`; the proof uses the mixed precision
   `K^A_{r−s,r}(e | y)` without the one-dimensional refinement that connects them.
4. `s = −log‖y − z‖` is used at `z = y` and for `‖y − z‖ < 2^(−r)` (`r − s < 0`).
5. The maximal-crossing choice of `t` needs `K_0(y) < ∞` and the slope bound of Lemma 2, not (C4).
6. The fixed-sign chord estimate fails: `x = (0,0)`, `y = (1,0)`, `z = (3/5, 4/5)`, `e = (1,0)`,
   `e' = (1,−2)/√5`; the squared distance from `e'` to the positive quarter-turn `(0,1)` is `2 + 4/√5`, larger
   than the printed `4/5`. Repair: choose the sign of the perpendicular; the smaller squared error is
   `2(1 − √(1 − h²/4)) ≤ h²` with `h = |y − z|/ρ`, at the cost of one bit and a fixed precision shift.
7. Equation (47): the preceding line gives `((d+1)/2 − 3ε)r`, not `((d+1)/2 − 4ε)r`.

Lean: items 1, 6 and 7 are refuted as inferences (not as the theorem) by `pinned_zeroCap_printedGain_counterexample`,
`pinned_constantSignQuarterTurn_chord_counterexample` (`z = (119/169, 120/169)`) and
`pinned_equation47_arithmetic`. The
repair of item 1 takes `η = ⌊ar⌋/r` with `a = (d+1)/2 − 4ε`, which has an `O(log r)`-bit code. Items 1, 6, 7 proved in Lean; the others argued on paper.

### 6.9 Lemma 29 [hypothesis, slip]

The printed proof (pp. 31–32) is sound for `y ≠ z`. The statement omits `y ≠ z` (at `x = y = z`,
`e' = 0/0` and `t = −log 0`); `t = −log‖y − z‖` is real and needs explicit rounding; and the projection term
`K_{r−t}(x | p_{e'}x, e')` is unrelativized while the other terms carry the oracle. In the derivation of
(39), a step bounds a joint endpoint/midpoint centre error by `δ` pointwise; this fails for the product
Euclidean radius (two rational endpoint centres shifted by `3δ/4` in the same coordinate give a joint error
`3√2δ/4 > δ`). The complexity inequality (39) itself holds: `pinnedLemma29_bounded` computes and corrects the final scalar and direction
centre directly. Proved in Lean for the inequality; the other points argued on paper.

### 6.10 Lemma 30 and the limit exponent in the proof of Theorem 1 [false as printed, slip]

- Lemma 30 is stated for any oracle relative to which `E` is effectively compact (p. 37); its proof
  (p. 41) builds a richer oracle, joining the compact-piece oracles and codes for the measures `𝓗^s` restricted
  to `E_i`. The proof supports only an existentially chosen oracle. Fixing the oracle at the outset is
  justified when it computes the relevant measure; effective compactness alone does not suffice. A compact set
  with finite positive Hausdorff measure at an exponent `s > 1` has its finite covers enumerated by the empty
  oracle, yet at every precision `r` a pin saves at least `⌊√r⌋ − 14 log₂(r+2) − C` on the critical fibre, so
  conditioning on the pin violates logarithmic retention. The construction uses a right-computably-enumerable
  parameter with incompressible prefixes, whose digits are carried by the second coordinate of the target
  fibres. Below the critical fibre (C3) fails; the pins violating (C4) on the critical fibre form a set of
  dimension greater than one. Thus every exceptional set allowed by the lemma misses a pin with no witness.
  Lean: `stullPinned_lemmaThirty_compactOracleCounterexample`. The repair `stullPinned_measureOracle_lemmaThirty`
  keeps `A` fixed and assumes uniformly `A`-lower-semicomputable masses for rational open balls of dyadic radius
  under `𝓗^s` restricted to `E`. It gives (C1)–(C5) for all pins outside one set of dimension at most one.
- Theorem 1 is stated for analytic `E`, and its proof uses that hypothesis: compact extraction from `dim_H E > 1`
  alone fails (a planar Bernstein set has
  dimension 2 and no uncountable compact subset).
- The exponent `s − 1/n` in the limit argument is not in `(1, s)` for small `n`; `s − (s−1)/(n+2)` works.

The first point is proved in Lean as stated above; the other two are argued on paper. Theorem 1 itself is proved as
printed (`stullTheoremOne`); only Lemma 30, with the oracle fixed at the outset, is false.

### 6.11 Lemma 31 (C1–C4 ⇒ C5) [gap]

The statement holds (C1, C2, C4 suffice). The first use of Lutz–Stull Theorem 12 in the proof (pp. 38–39) needs
noninterference relative to `e` as a full oracle, which (C2) does not give: with `x` random and the angle of
`e` carrying `x`'s digits at the sparse positions `2^(2j)`, `2^(2j+1)` and digits random relative to `x`
elsewhere, (C1)–(C4) hold and `K_{r,r}(e | y) = r ± O(log r)`, yet `x` is computable from the oracle of `e`.
Repair: replace the full-oracle step by the finite-precision Theorem 13 with `t = r − 1` (projection information
`K^A_{r,r}(e⊥·x | e⊥) = r − o(r)`), then finite symmetry. The implication from C1–C4 is proved by
`pinned28Lemma31_of_projection`, using the unconditional projection estimate
`stullProjectionUniform_allPoints`. Proved in Lean.

### 6.12 Lemmas 33 and 36: the prescribed measure oracle [remark]

- **Lemma 33 (p. 40).** Unlike Lemma 30, this lemma assumes `μ = 𝓗^s` restricted to `E` is computable
  relative to the given `A`. `stullPinned_measureOracle_lemmaThirtyThree` gives `B` of dimension at most one
  and a (C1)–(C5) witness in `E` for every pin outside `B ∪ spt μ`, with that same `A`.
- **Lemma 36 (pp. 44–45).** For each fixed pin `x`, `stullPinned_lemma36_circle` and `stullPinned_lemma36_measure`
  prove the printed null-set assertions with deficits `4 log₂ r` on the circle and `8 log₂ r` on `E`, respectively.
  The retention proof derives the grid estimate from lower semicomputability of the open-ball masses; it does not
  require computability of half-open cell masses. `PinnedBallMassLowerSemicomputable.of_computable` supplies the
  lower cuts from uniformly computable ball masses. `stullPinned_measureDeficit_ae` even allows an arbitrary
  second oracle in place of the join with the pin.

---

## 7. D. M. Stull, "Optimal oracles for point-to-set principles" (arXiv:2101.11152v2)


### 7.1 Lemmas 15 and 17, Corollary 16: false for the empty set [false as printed]

- **Printed.** Lemma 15: "Every analytic set `E` has optimal Hausdorff oracles." Lemma 17: "Suppose that
  `E ⊆ ℝⁿ` satisfies `dim_H(E) = dim_P(E)`. Then `E` has an optimal Hausdorff oracle; moreover the join
  `(A, B)` of the Hausdorff and packing oracles of `E` is one." Corollary 16: under AD every set has optimal
  Hausdorff oracles. Definition 3 asks, for every oracle `B` and `ε > 0`, for a point `x ∈ E` with
  `dim^{A,B}(x) > dim_H(E) − ε` and `K_r^{A,B}(x) ≥ K_r^A(x) − εr` for almost every `r`.
- **Problem.** `E = ∅` is analytic with `dim_H ∅ = dim_P ∅ = 0`, but Definition 3 asks for a point of `E`,
  so `∅` has no optimal Hausdorff oracle. The same set refutes Corollary 16 whether or not AD holds.
- **Repair.** Add "`E` nonempty". Then Lemma 15 holds for every analytic `E ⊆ ℝⁿ` and every `n`, including
  `n = 0`, and Lemma 17 holds with both clauses.
- **Lean.** `stull_lemma15_printed_false`, `stull_lemma17_printed_false`, `not_optimalHausdorffOracle_empty`; repaired: `stull_lemma15`, `stull_lemma17`,
  `stull_lemma17_join`. Proved in Lean.
- **Corollary 16 under its printed hypothesis.** `IntegerGameDeterminacy` is the axiom of determinacy for games on the
  integers, stated as a `Prop` (every payoff on a pair of integer streams is determined for the alternating game in which
  the first player moves first); it is a hypothesis, never an axiom of the library. Under it,
  `stull_corollary16` proves that every *nonempty* `E ⊆ ℝⁿ`, in every ambient dimension `n`, has an optimal Hausdorff
  oracle, and `stull_corollary16_empty_obstruction` shows that the printed universal conclusion fails at `E = ∅` even with
  the hypothesis available. The proof does not assume an analytic core. In a cover game the first player announces finite
  batches of dyadic cylinders and the second player writes an address digit by digit; no winning strategy of the first player
  exists when the target has positive dyadic content, so the second player's winning strategy parametrizes, continuously from
  Baire space, a subset of positive content (`exists_positive_range_of_determinacy`). This gives compact subsets of
  dimension above any `t < dim_H E` (`exists_compact_dimH_gt_of_determinacy`), a Borel subset of the same dimension
  (`exists_borel_subset_dimH_eq_of_determinacy`), and then Lemma 15 with Observation 6
  (`exists_optimalHausdorffOracle_of_analytic_subset_sameDimension`). The hypothesis contradicts the axiom of choice, as
  the paper notes in its footnote 5. Lean's logic includes choice, so `IntegerGameDeterminacy` is refutable there and
  `stull_corollary16` is vacuous as a Lean theorem: it records the AD argument, not a consequence for actual sets. The
  corollary itself belongs to ZF + AD and cannot be stated faithfully in Lean. What holds with choice is the case the
  proof reduces to, a set with an analytic subset of the same dimension
  (`exists_optimalHausdorffOracle_of_analytic_subset_sameDimension`).
- **Lean (Corollary 16).** `IntegerGameDeterminacy`, `EuclideanDyadic.exists_positive_range_of_determinacy`
  (`Optimal/DeterminedCoverGame.lean`), `exists_compact_dimH_gt_of_determinacy`, `exists_borel_subset_dimH_eq_of_determinacy`,
  `stull_corollary16`, `stull_corollary16_empty_obstruction` (`Optimal/StullDeterminacy.lean`), with
  `no_optimalHausdorffOracle_empty_euclidean` (`Optimal/DeterminacyConsequence.lean`).

### 7.2 Lemma 21: the product equivalence for an empty factor [false as printed]

- **Printed.** An equivalence between optimal Hausdorff oracles of a product and of its factors, under hypotheses
  that allow an empty first factor.
- **Problem.** In `ℝ`, `F = ∅` and `G` a singleton: `dim_H F = dim_P F`, the singleton has an optimal oracle, but
  `F × G = ∅` has none.
- **Repair.** Nonempty factors.
- **Lean.** `optimalHausdorffOracle_product_empty_factor_counterexample`; the repaired equivalence for a nonempty first factor and positive ambient dimensions is
  `exists_optimalHausdorffOracle_euclideanProduct_iff_of_pos` (`EffectiveDimension.Projections.OptimalHausdorffProduct`), obtained from
  `exists_optimalHausdorffOracle_product_iff_of_precision` (`EffectiveDimension.Projections.OptimalHausdorffProductRates`);
  the retention step is in `EffectiveDimension.Projections.OptimalOracleProductRetention`. Proved in Lean.

### 7.3 Theorem 1(3): the range of `s` [hypothesis]

- **Printed.** "If `E ⊆ ℝⁿ` is compact and `𝓟^s(E) > 0`, then there is a compact `F ⊆ E` with
  `0 < 𝓟^s(F) < ∞`," for Stull's packing measure; the range of `s` is not stated.
- **Problem.** For `s < 0` the ball of radius 0 has diameter 0 and weight `0^s = ∞`, so every nonempty set has
  measure `∞`; `E = {0}` satisfies the hypothesis and no set has finite positive measure.
- **Repair.** `s ≥ 0` (`s = 0` by a single point; `s > 0` by a Joyce–Preiss construction).
- **Lean.** `stull_optimal_theorem1_part3_false_of_neg`, `stullDiamPackingMeasure_eq_top_of_neg`;
  repaired: `stull_optimal_theorem1_part3`. Proved in Lean.

### 7.4 Theorems 25 and 29 (projection counterexamples under CH): proof-level issues [gap]

Both theorems are proved in Lean under CH as `stull_theorem25_of_CH` (`dim_H E = 1 + s` and `dim_H p_θ E = s` for `θ ∈ (π/4, 3π/4)`) and `stull_theorem29_of_CH`
(`dim_H E = 1`, `dim_H p_θ E = 0`). The printed statements stand;
the problems are in the lemmas and proofs:

1. Lemma 27 prints `dim_H(p_θ E) < s`, which is false for this `E`: Lemma 28 and the fibre inequality
   `dim_H E ≤ dim_H(p_θ E) + 1` (`davies_dimH_le_proj_add_one`) force `dim_H(p_θ E) ≥ s`. The proof gives `≤ s`,
   which Theorem 25 needs (`DaviesData.dimH_proj_upper`).
2. Observation 26 is stated for `θ ∈ (π/8, 3π/8)` but used on `(π/4, 3π/4)`. Only `sin θ ≥ 1/2` is needed.
3. The `o(r)` in Observation 26 is not uniform in `θ, x, y, s`, while Theorem 29 uses it with an exponent `1/n`
   that changes with the block. Repaired uniform statement: `daviesSelectedStream_projection_upper`.
4. The output length of `g_θ` and the bit positions it writes are not specified.
5. Lemma 28's upper bound uses `K(z | x) ≤ K(p_θ(x, z)) + o(r)` without justification.
6. Lemma 30 ends with "`= 1/n`" instead of the limit `0`; Lemmas 28 and 31 have index slips.

Items 1 and 3 and both theorems are proved in Lean; the rest argued on paper.

---

## 8. N. Lutz, J. H. Lutz and E. Mayordomo, "Extending the reach of the point-to-set principle" (Information and Computation 294 (2023); arXiv:2004.07798v3)

Locators are for arXiv v3 unless the journal or STACS 2022 edition is named. The hypotheses on gauge families
(`φ_t(2δ) = O(φ_s(δ))` for `s < t`, "scale doubling"; precision families) are those of the paper. Packing balls
are weighted by their actual diameter and covering numbers use open balls of radius `δ`, as in Section 2.

### 8.1 Theorem 5.1: false without a gauge condition [false as printed]

- **Printed.** For every gauge family `φ`, every separable metric space `X` and every `E ⊆ X`, the jump-gauge
  upper (lower) Minkowski dimension of the hyperspace `𝒦(E)` equals the `φ`-upper (lower) Minkowski dimension of
  `E`; the jump family is `φ̃_s(δ) = 2^(−1/φ_s(δ))`.
- **Problem.** Take `X = ℓ²(ℕ × ℕ)`, the exponential gauge `φ_s(r) = 2^(−s/r)`, and `E` the union of simplex
  blocks: block `m` has `2^{n_m}` vertices `c_m e_{(m,i)}`, `n_m = 2^{m+4}`, `c_m = 11/(10 n_m)`. The base upper
  dimension is at least 1, while the jump upper dimension of the hyperspace is at most 9/10 (every compact
  `K ⊆ E` is within Hausdorff distance `r` of one of at most `2^{2^{n_j+1}+2n_j+2}` explicit sets). The lower-bound
  step takes a maximal `2δ`-separated set `P` and uses `|P| ≤ N(E, δ)` as a lower bound; it only gives
  `|P| ≥ N(E, 2δ)`, and comparing scales `δ` and `2δ` needs exactly the cross-scale condition, which the
  exponential gauge lacks.
- **Repair.** Both identities hold under the cross-scale condition, which the STACS and journal editions add.
- **Lean.** `LutzLutzMayordomoTheorem51.lutzLutzMayordomo_theorem51_withoutGaugeCondition_false`, `LutzLutzMayordomoTheorem51.lutzLutzMayordomo_theorem51_upper_withoutGaugeCondition_false`; repaired: `gaugedHyperspaceMinkowskiDimensions`, for every metric space. Proved in Lean.

### 8.2 Theorem 5.2 and journal Theorem 5.6: hyperspace packing claims [false as printed]

- **Printed.** Theorem 5.2 (p. 11): for a separable metric space `X`, compact `E ⊆ X`, and a gauge family `φ` with
  `φ_t(2δ) = O(φ_s(δ))` and `φ_s(δ) = O(1/log log(1/δ))` for `s < t`, with a precision family, the jump-gauged
  packing dimension of `𝒦(E)` equals its jump-gauged upper Minkowski dimension.
- **Problem.** In an ultrametric space a ball of radius `R` can have diameter much smaller than `R`, so the packing
  and Minkowski conventions are not comparable at the same scale. For `X` a compact factorial ultrametric product,
  `φ_s(r) = r^s` and jump `2^(−r^(−s))`: the actual-diameter jump packing dimension of `𝒦(X)` is 0, the jump upper
  Minkowski dimension is 1, and the jump family has a precision family, is radius compatible and satisfies both
  growth estimates. The power gauge itself meets the printed hypotheses on the base family as well.
  (The underlying phenomenon, packing dimension 0 against 1 on this product, is due to A. Milovanov and is proved in
  the dependency KolmogorovMathlib.)
- **Repair.** With packings by specified centre/radius pairs `(z, R)` (disjoint open balls `B(z, R)`, cutoff
  `R ≤ δ`, cost `g(2R)`) the equality holds and both sides equal the upper Minkowski exponent of the base set:
  for a nonempty compact `E`, `ψ` the jump of a gauge family `φ`, a precision family for `ψ` and
  `ψ_t(2r) = O(ψ_s(r))` for `s < t` (the log-log condition is not needed),
  `dim_P^{ψ,SR} 𝒦(E) = dim̄_M^ψ 𝒦(E) = dim̄_M^φ E`. On the factorial product the specified-radius jump packing
  dimension of `𝒦(X)` is 1, against 0 for actual diameters. Proved in Lean.
- **Consequence for Theorem 5.4.** Its printed proof applies Theorem 5.2 to compact sets, but Theorem 5.4 itself is
  true as stated in v3 and STACS (hypotheses on the base family: precision family and doubling; the log-log
  hypothesis is not needed) by a direct proof avoiding Theorem 5.2.
- **Journal Theorem 5.6 (p. 16): false.** For analytic `E`, the journal asserts
  `dim_P^φ E ≤ dim_P^ψ 𝒦(E)` when `ψ = jump φ` has a precision family and
  `ψ_t(2r) = O(ψ_s(r))` and `ψ_s(r) = O(1/log log(1/r))` for each `0 < s < t`.
  Take the compact sparse cut space (the closure in binary Cantor space of rational threshold codes).
  The first `n` thresholds partition the line into at most `n+1` patterns. The cuts are scheduled
  so every nonempty open ball contains pairwise disjoint balls with diameters at least
  `2^(−(Ak+B))`, for an arithmetic progression with `A > 0`, and radii tending to zero.
  Put `L(r) = 1 + max(0, −log₂ r)` and `φ_s(r) = 1/[L(r)(1+log L(r))^s]` for positive finite radii.
  Its jump satisfies all the journal hypotheses. The base packing dimension is at least 1
  (divergent packing costs at index 1 in every open ball, and Baire's theorem);
  the jump packing dimension of the hyperspace is 0 (at dyadic radius `2^(−n)` there are at most
  `2^(n+1)` subset centers, whereas the jump weights are eventually at most `4^(−n)`).
  Thus the analytic inequality itself fails, not merely its compact-equality proof step.
- **Lean.** `factorialHyperspace_jumpPackingDimension_eq_zero`,
  `factorialHyperspace_jumpUpperMinkowskiDimension_eq_one`,
  `factorialHyperspace_jumpGauge_hypotheses_and_failure`;
  Theorem 5.4: `lutzLutzMayordomo_theorem54`, `lutzLutzMayordomo_theorem54_general`;
  journal Theorem 5.6: `lutzLutzMayordomo_journal_theorem56_counterexample`,
  `lutzLutzMayordomo_journal_theorem56_false`;
  repaired Theorem 5.2: `lutzLutzMayordomo_theorem52_radiusPacking` (jump of any gauge family, with
  `IsJumpOf`), `lutzLutzMayordomo_theorem52_radiusPacking_jumpGauge` (for `jumpGauge φ`, with the printed
  hypotheses); its parts are `radiusPackingDimension_le_gaugedUpperMinkowskiDimension` (shells over precision
  radii), `le_radiusPackingDimension_of_locally_full` (maximal nets and Baire category) and
  `ofReal_le_gaugedUpperMinkowskiDimension_anchored` (delete-and-replace in the anchored hyperspace
  `anchoredHyperspace`); the definition is `radiusPackingDimension`; consistency with the counterexample:
  `factorialHyperspace_radiusPackingDimension_eq_one`.
  Both counterexamples, Theorem 5.4 and the specified-radius correction proved in Lean.

### 8.3 Proof of Theorem 5.2: the stage decoder [gap]

The printed proof (journal pp. 15–16) has a machine that keeps the points within `δ_i/2` of `x`. That filter
deletes the points of the stage set it is meant to reconstruct: with `F = L_i' = {x, p}` and `ρ(x, p) = 2δ_i`, the
output is `{x}`, at Hausdorff distance more than `δ_i` from `L_i'`. A correct decoder needs a controlled annulus
and stage margins. Argued on paper.

### 8.4 Theorem 4.1 and Theorem 4.2 [false as printed]

At the printed conventions (actual diameters for gauge weights, open radius for ideal-point complexity and
Minkowski covers):

- **(a) Theorem 4.1, all-oracle reverse inequality from a precision family alone: false.** A compact decorated
  binary tree has Hausdorff dimension 2 and oracle point dimension 1 at the supremum, for a precision-compatible
  fast family with `φ_s(r) = 2^(−s/r)`; the gap is the factor `φ_t(2r)/φ_s(r)`, which diverges for `s < t < 2s`.
  Repair: assume the radius-compatibility condition. Lean: `decoratedTree_gaugedHausdorff_counterexample`;
  repaired: `gaugedHausdorff_pointToSet_of_radiusCompatible`; the achieving direction is
  `gaugedHausdorff_achieving`. The same holds in the paper's plain convention:
  `plainGaugedHausdorff_pointToSet_of_radiusCompatible`, `decoratedTree_plainGaugedHausdorff_counterexample`.
- **(b) Theorem 4.2(ii), reverse inequality: false** by the same tree. Lean:
  `decoratedTree_gaugedPacking_counterexample`. Repair: assume radius compatibility, as in (a); Lean:
  `actualGaugePackingDimension_le_sup_gaugedStrongPointDimension_of_radiusCompatible`.
- **(c) Theorem 4.2(i), attaining direction under the printed scale assumptions: false** for actual diameters.
  On the factorial product the actual-diameter packing dimension is 0
  (`factorialProduct_actualGaugePackingDimension_eq_zero`), yet for every presentation and oracle some point has
  upper gauged point dimension `≥ 1` (`exists_factorial_point_strongDimension_ge_one`; digit `n` avoids the `n`-th
  digits of the at most `2^{n!−1}` ideal points of complexity `< n!`, by Kraft's inequality). The power gauges
  satisfy both printed hypotheses. Lean: `lutzLutzMayordomo_theorem42i_printed_false`.
  **Repair.** With packings by specified centre/radius pairs (as in 8.2) the statement holds for the power gauge
  family `θ_s(r) = r^s` in every metric space with a presentation: for every `E` there is an oracle `A` with
  `sup_{x ∈ E} Dim^{θ,A}(x) ≤ dim_P^{θ,SR}(E)`. Lean: `lutzLutzMayordomo_theorem42i_powerGauge_radiusPacking`,
  from the classical specified-radius packing point-to-set principle (`packingAchievingOracle`) and
  `gaugedStrongPointDimension_powerGauge_le_static`; on the factorial product it gives
  `factorialProduct_one_le_radiusPackingDimension` (specified-radius packing dimension at least 1, against 0 for
  actual diameters). This is the repair closest to the print: it keeps the print's arbitrary metric space and changes
  only the packing convention that the counterexample violates, whereas the finite-dimensional repair would restrict
  the print to `ℝⁿ`. General gauge families are not covered: the printed argument charges the `O(log r)` description
  of the scale to the information mass, and the printed hypotheses do not make `φ_t/φ_s` absorb it (the power
  gauges do); no repaired general form is proposed.
- **(d)** The compact-hyperspace statement "packing = base upper Minkowski" is false, consistent with 8.2.
- **(e)** The analytic lower bound of STACS 5.4 / journal 5.6 uses in its printed proof the false compact equality;
  the STACS/v3 form is proved directly, while the journal form is refuted by the sparse cut space (8.2).

Proved in Lean.

### 8.5 Lemma 2.3(1) and (2): false for arbitrary metric spaces [false as printed]

- **Printed.** Lemma 2.3, for any metric space `X` (separability is assumed only from Section 3 on): if
  `φ_t(2δ) = O(φ_s(δ))` for `s < t`, then (1) `dim_P^φ(E) ≥ inf` over countable covers `{E_i}` of `E` of
  `sup_i dim̄_M^φ(E_i)`; if there is a precision family for `φ`, then (2) the reverse inequality holds.
- **Problem (1).** Take `ℝ` with the discrete metric and `E = X`. Every admissible packing ball at cut-off `1/2` has
  actual diameter below 1, hence is a singleton of diameter 0, so the packing dimension is 0; every countable cover
  has an uncountable piece, whose covering numbers by balls of radius at most 1 are infinite, so its upper
  Minkowski dimension is `∞`. The proof step `N(F, 2δ) ≤ N_p(F, δ)` needs disjoint balls of diameter comparable to
  `δ` around separated points, which degenerate spaces lack. (With a countable discrete space the intermediate
  claim fails but the final countable-cover statement survives.)
- **Problem (2).** Take the binary ends `E` of the completed decorated tree from 8.4 and the gauge
  `φ_s(r) = 2^(−s/r)`. The reciprocal precision sequence `1/(k+1)` gives a precision family, and the
  actual-diameter packing dimension is at least 2. For each `r > 0`, the depth-`k` vertices,
  where `k = floor(1/r)`, cover the ends by `2^k` open balls of radius `r`: the distance to the prefix
  vertex is `1/(k+1) < r`. Hence `N(E,r)φ_s(r) ≤ 2^((1−s)/r) → 0` for every `s > 1`.
  The upper Minkowski dimension, and therefore the countable-cover index, is at most 1.
  The printed proof's comparison of diameter-`δ` packing counts with radius-`δ` covering counts
  is not valid in arbitrary metric spaces.
- **Repair.** In every nontrivial real normed space part (1) holds for every gauge family, with no growth
  hypothesis; in every nontrivial finite-dimensional real normed space part (2) also holds with the paper's
  precision family, giving equality.
- **Lean.** `lutzLutzMayordomo_lemma23_part1_printed_false`,
  `discreteReal_lemma23_counterexample`, `discreteReal_actualGaugePackingDimension_eq_zero`,
  `discreteReal_gaugedUpperMinkowskiDimension_eq_top`;
  `lutzLutzMayordomo_lemma23_part2_printed_false`, `decoratedTree_lemma23_part2_counterexample`,
  `decoratedTree_openBallCoveringNumber_le`, `decoratedTree_exponentialCoveringMass_tendsto_zero`,
  `decoratedTree_gaugedUpperMinkowskiDimension_le_one`, `decoratedTree_two_le_actualGaugePackingDimension`,
  `exponentialGauge_hasPrecisionFamily`; repaired: `lutzLutzMayordomo_lemma23_part1_normed`,
  `lutzLutzMayordomo_lemma23_finiteDimensional`. Both printed parts refuted in Lean.

### 8.6 Lemma D.6 (Observation D.5(1)): the lower Minkowski clause [false as printed]

- **Printed.** A compact set `E` has a point `x` with the lower gauged Minkowski dimension of `E ∩ B(x, r)` equal
  to that of `E` for every `r > 0`.
- **Problem.** Lower Minkowski dimension is not finitely stable. In Cantor space (distance `2^(−j)` at the first
  differing coordinate) take blocks `[2^(2^j), 2^(2^(j+1)))`, a set `A` supported on even-indexed blocks and a set `B`
  supported on odd-indexed blocks, tagged by a leading bit, `E = A ∪ B`. Each of `A`, `B` has lower Minkowski
  dimension 0 while `E` has lower dimension at least `1/4`, and each open unit ball around a point of `E` meets
  `E` in `A` or `B`. Both clauses also fail for empty `E`.
- **Repair.** The upper clause is true for nonempty compact `E` and every gauge family (finite stability of the
  upper dimension and a finite subcover replace the printed argument). The lower clause holds under an extra hypothesis
  on the covering numbers: every local piece `E ∩ B(x, ρ)` has open-ball covering numbers within a fixed multiple
  (depending on `ρ` and `x`, not on the scale) of those of `E` at all small scales. Equality of the lower and upper Minkowski
  dimensions of `E` is not enough for this argument: the upper clause then gives a point with local *upper* dimension equal to the
  common value, but says nothing about the local lower dimension.
- **Lean.** `lutzLutzMayordomo_lemmaD6_lower_nonempty_counterexample`, `lutzLutzMayordomo_lemmaD6_lower_printed_false`, `lutzLutzMayordomo_localMinkowski_empty_counterexample`;
  upper clause: `lutzLutzMayordomo_exists_local_full_upperMinkowski`. Lower clause under the hypothesis
  `LocallyComparableCoverNumbers E`: `lutzLutzMayordomo_exists_local_full_lowerMinkowski_of_comparable` (nonempty `E`; compactness not needed), from
  `lutzLutzMayordomo_gaugedLowerMinkowski_le_of_comparable` (lower dimension is monotone under covering-number comparison; both in `Hyperspace/LocalLowerMinkowskiComparable.lean`).
  The hypothesis holds for every finite set (`locallyComparableCoverNumbers_of_finite`) and fails for some nonempty compact set, namely the one of the
  counterexample (`lutzLutzMayordomo_comparable_not_automatic`). `lutzLutzMayordomo_exists_local_upper_eq_lower` records the consequence
  of the upper clause when the lower and upper dimensions agree. Proved in Lean.

### 8.7 The general point-to-set converse [gap]

The packing converse argument identifies radius with diameter and uses monotonicity of precision sequences that
the definition does not require. Repairable: radius/diameter bookkeeping, and strict record minima give a
decreasing subsequence. Argued on paper.

---

## 9. J. B. Fiedler and D. M. Stull, "Dimension of pinned distance sets for semi-regular sets" (arXiv:2309.11701v1)

Locators are the printed item labels.

### 9.1 Theorem 16: false when `r/t` is unbounded [false as printed]

- **Printed.** For `r` large, (P1) `1 < d ≤ dim(x) ≤ Dim(x) ≤ D`, (P2) `t ≥ d(2 − D)r/2`, (P3) `e` random up to
  precision `t`: `K_r(x | p_e x, e) ≤ max{(D − 1)/D · (dr − t) + K_r(x) − dr, K_r(x) − r} + εr`.
- **Problem.** Take `D = 2`, so (P2) only says `t ≥ 0`, and `t = 1`. Let `x = (u, v)` with `dim(u) = 0.1` and `v`
  random relative to `u`, so `dim(x) = Dim(x) = 1.1 =: d`, and `e = (1, 0)`. Then `K_r(x | p_e x, e) ≈ K_r(v | u) ≈ r`,
  but the right side is `≈ 0.55r + εr`. The proof bounds the number of red–green–blue sequences by
  `S < 2/(d(2 − D))` using `r ≤ 2t/(d(2 − D))`; at `D = 2` there is no bound on `r/t`.
- **Repair.** Add `r ≤ C t`, with the threshold on `r` depending on `C`. The only use of the theorem (Lemma 31) has
  `t = s`, `r = r_i − s` with `s ≥ d(D − 1)/(D² + D − d − 1) · r_i − ε r_i`, so `r ≤ C t` holds there.
- **Lean.** `fs2309_theorem16_counterexample` fixes an oracle, a point `x` and a unit direction `e` with lower
  dimension at least `5/4` and upper dimension at most `3/2`, takes `d = 5/4`, `D = 2`, `t = 1` and `ε = 1/16`,
  and violates the bound at arbitrarily large `r`; the construction pairs a Cantor coordinate with an independent
  full-dimensional vertical coordinate, and the direction hypothesis holds at the only positive precision it
  requires, `s = 1`. The repaired statement is `fiedlerStullTheorem16`. Proved in Lean.

### 9.2 Partition steps defined by equalities of a step function [gap]

Three places define a precision by an equality of the integer-valued function `f(s) = K^A_s(y)`, which is constant
between integers, so the equality need not be attained:

- **Section 6 partition (exactly green interval).** "Let `r_{i+1}` be the smallest precision such that `[r_{i+1}, r_i]`
  is green, i.e. `f(r_i) = f(r_{i+1}) + r_i − r_{i+1}`; such an `r_{i+1}` exists since `r_i` is the right endpoint of a
  teal interval." Being a teal right endpoint gives `φ ≥ φ(r_i)` to the left, `φ(s) = f(s) − s`, not equality.
  Fix: take `r_{i+1}` least with `φ ≥ φ(r_i)` on `[r_{i+1}, r_i]`; then `[r_{i+1}, r_i]` is teal and green up to `δ r_i`.
  Lean: `fiedlerStull_greenPartition_sum`.
- **Proposition 23: intermediate value theorem on a step function.** Fix: take the leftmost minimiser `m` of
  `K_s(y) − s` on `[⌈r_i/2⌉, r_i]`; the gap `Dim(y) < 2 dim(y) − 1` gives `m < r_i` and `[m, r_i]` is yellow of
  ratio at most two. Lean: `fiedlerStull_yellowPartition_sum`,
  `fiedlerStullProposition23`.
- **Section 4.3 partition, real `t_i`, `t'_i`.** "`t_i` is the maximum of all reals with `f(t) = f(r_i) − (d r_i − (d + 1 − D)t)/D`",
  and "`t'_i` the largest real with `f(r_i) = f(t'_i) + r_i − t'_i`; such a `t'` must exist." Fix: the yellow step goes to
  the leftmost minimiser of `f(s) − s` on `[⌈b/2⌉, b]`, otherwise the teal step goes to the least integer `a` such that
  both defining inequalities hold on `[a, b]`; Lemmas 25–31 only use these inequalities. Lean:
  `fiedlerStull_tealPartition_sum`.

The conclusions are right in all three cases. Proved in Lean. The real-precision versions of the teal-interval
estimates are `fs2309_selectedTeal_exists`, `fs2309_lemma25` and `fs2309_lemma26` (a selected real interval
exists at every sufficiently large right endpoint that meets the pointwise guard; it is not asserted that every
large endpoint is teal), `fs2309_lemma31` and `fs2309_lemma42` (recovery and the mixed distance bound on
every sufficiently late real teal interval) and `fs2309_paid_recovery_transfer`. These are statements about real
intervals; no identification with the integer selector is asserted.

### 9.3 Theorem 32: wrong denominator, bound can exceed 1 [false as printed]

- **Printed.** `dim^{x,A}(|x − y|) ≥ d(1 − (D − 1)(D − d)/(2(D² + D − 1) − 2d(2D − 1)))`.
- **Problem.** The proof ends with (29), with denominator `2D² + (2 − 4d)D + d² + d − 2`; the two differ by
  `d(d − 1) > 0`. The printed denominator vanishes and turns negative between its roots, where the bound exceeds
  `d > 1`: for `d = 1.5`, `D = 1.6` the denominator is `−0.28` and the bound about `1.82`, which no dimension of a
  real number can meet. Where it is positive, the printed bound is weaker than (29) and true.
- **Repair.** The bound of the proof: `β(min{1, ρ})` with `ρ = d(2D − d − 1)/(D² + D − Dd − 1)` and
  `β(ρ) = (d(1 − ρ) + ρ)/(2 − ρ)`; for `ρ < 1` this is (29), for `ρ ≥ 1` it is 1.
- **Lean.** `fs2309_theorem32_counterexample` takes `d = D = 2`: the printed denominator is `−2`, the claimed bound is
  `2`, and the distance has dimension at most `1`; the pair satisfies the paper's hypotheses (`FS2309FullPair`),
  and such pairs exist in every ball by `fs2309_fullPair_every_ball`. The corrected bound is `fiedlerStullTheorem32`,
  with `fiedlerStullTheorem32_eq_one` and `fiedlerStullBeta_closed`. Proved in Lean.

### 9.4 Theorems 1 and 5, Corollary 33: `min{1, ·}` [false as printed]

- **Printed.** Theorem 1/5: `dim_H(Δ_x E) ≥ d(1 − (D − 1)(D − d)/(2D² + (2 − 4d)D + d² + d − 2))` for all `x ∈ F`,
  and `= 1` when `D < ((3 + √5)d − 1 − √5)/2`. Corollary 33: `dim^{x,A}(|x − y|) ≥ d(d − 4)/(d − 5)`.
- **Problem.** Below the threshold the first expression exceeds 1 (for `d = 1.5`, `D = 1.6` it is about `1.31`, while
  `dim_H(Δ_x E) ≤ 1`). For `d ∈ [(5 − √5)/2, 2]` the Corollary 33 expression is at least 1 (at `d = 1.5` it is `15/14`).
  The proofs give the expression only when the teal growth rate `ρ < 1`; otherwise they give 1. Theorem 5 also writes
  `Δ_x E` for `Δ_x Y`.
- **Repair.** Read both as `min{1, ·}`.
- **Lean.** On the whole plane with `d = 3/2`, `D = 2` the uncapped bound is `15/14`, which no subset of `ℝ` can
  attain: `fs2309_theorem1_counterexample`, `fs2309_theorem5_counterexample`, `fs2309_corollary2_counterexample` and
  `fs2309_corollary33_counterexample` verify the hypotheses and refute the asserted conclusions. Corrected:
  `fiedlerStullTheorem5`, `fiedlerStullPinnedTheorem1`, `fiedlerStullTheorem5_eq_one`,
  `fiedlerStullPinnedTheorem1_eq_one`, `fiedlerStullCorollary33`,
  `fiedlerStullPinnedCorollary2`, `fiedlerStullPinnedCorollary3`. Proved in Lean.

### 9.5 Theorem 36 and Theorem 4: the proof of the second case is incomplete [gap]

- **Printed.** Theorem 36 claims `Dim^{x,A,B}(|x − y|) ≥ (3D² − D + 6)/(8D)` for `D = Dim^A(y) ≥ Dim^A(x)`; Theorem 4
  takes the minimum over `D` (at `D = √2`) to get `dim_P(Δ_x E) ≥ (12 − √2)/(8√2) ≈ 0.9357` for some `x ∈ E`.
  Case 1 of the proof (an all-yellow interval `[r₁, r₂] ∋ r` with `r₂ ≥ 4r/3`) is correct: it is (33) of Lemma 35.
- **Problem.** Case 2 (no such interval) asserts "an interval `[a, r₂]` which is the union of green intervals … such
  that `a ≤ r₂/2`"; nothing in the definitions forces green intervals to the left of `r₂`. The last display applies
  Lemma 20 on `[r₂/2, r₂]` "since `[r₁, r₂]` is all yellow", which needs `r₁ ≤ r₂/2`, also not shown. The statements
  of Theorems 36 and 4 are not affected.
- **Repair.** Write `F(a) = K^A_a(y)`, `φ(a) = F(a) − a` and `V(b) = K^Z_b(|x − y|)`. On a yellow interval `[a, b]`
  with `b ≤ 2a`, both bounds of Theorem 32 at `a` gain `b − a`; weighting them by `(D − 1)/(2D)` and `(D + 1)/(2D)`
  eliminates the common yellow length and gives `V(b) ≥ b − (D − 1)(a − φ(a))/(2D) − o(b)`. For `D ≤ 4/3` take `a`
  minimizing `φ` on a sufficiently late tail and put `b = 2a`. For `D > 4/3` choose a near-maximal precision `r` and take
  the last integer `a < r` with `φ(a) ≤ φ(r) − r/3`; monotonicity of `F` keeps the interval yellow up to
  `b = min(2a, ⌊4r/3⌋)`, and the upper bound on the increments of `F` controls the jump at `a + 1` and the size of `a`.
  In both cases there are arbitrarily late such intervals with `(a − φ(a))/b ≤ 3(2 − D)/4 + o(1)`. Taking the limsup gives
  the printed bound. In Theorem 4 the minimum of `(3D² − D + 6)/(8D)` is at `D = √2`, since subtracting its value there
  leaves `3(D − √2)²/(8D)`. A numerical test of the three bounds used by the printed proof (the inequality (35) at any
  precision, Lemma 20 on yellow intervals, monotonicity) looked only at output precisions in `[r, 2r]` for a fixed maximal
  precision `r`; the last-crossing choice above allows `b < r`, outside that window.
  Two points the paper leaves implicit are made explicit: the packing oracle of `Δ_x E` is chosen after the pin, so the
  distance bound is needed relative to `(A, x, B)` (`fiedlerStull_theorem32_pair_oracle`); and "minimal or nearly
  minimal `Dim^A(x)`" means some pin has `Dim^A(x) ≤ Dim^A(y)` on a set of positive measure
  (`exists_pin_le_of_two_measures`).
- **Lean.** `fiedlerStull_yellow_distance_bound`, `fiedlerStull_theorem36_yellow_profile`, `fiedlerStullTheorem36`,
  `fiedlerStullTheorem4` (the printed constant). The earlier weaker form `fiedlerStull_pinnedPacking_ge_sqrt_two_sub_half` (constant
  `√2 − 1/2`, from (32) of Lemma 35) is also proved, with `fiedlerStullLemma35`, `fiedlerStullLemma35_allYellow`,
  `fiedlerStullLemma35_packing`. Proved in Lean.

### 9.6 Smaller points [remark, slip, gap, false as printed]

- **Lemma 42** cites "`1 < d_x = D_x`"; Theorem 43 assumes only `Dim^A(x) − dim^A(x) < ε_x`, which is what
  Proposition 40 needs. Lean: `fiedlerStullTheorem43` assumes `Dim^A x < d + γ`. On every sufficiently late real teal
  interval `fs2309_lemma42` gives empty-advice recovery and the mixed distance lower bound under near-regularity
  alone.
- **Observation 12 and equation (9)** are stated without a separate proof or inside a proof. `fiedlerStull2309_observation12`:
  for `E` effectively compact relative to `A`, `Δ_x E` is effectively compact relative to `(A, x)`.
  `fiedlerStull2309_equation9`: Lemma 22 with (C3) and symmetry of information gives
  `K^{A,x}_r(|x − y|) ≥ K^A_r(y) − Σ_{Bad}(…) − εr` for `r` large, uniformly over good partitions. Proved in Lean.
- **Lemma 41**: the constant `3 + ε` is loose; comparing `d_y r_i − ε r_i − (r_i − s)` with `2s + εs` gives
  `s ≥ (d_y − 1 − ε)/(1 + ε) · r_i`. The printed bound is weaker but true.
- **Theorem 6**: the pin set `X` plays no role; the conclusion holds for every `x ∈ ℝ²` outside a set of dimension at
  most one. Lean: `fiedlerStullTheorem6` states it so, with `dim_P Y + 1 < 2 dim_H Y`.
- **Lemma 25**: the displayed right side `((d + 1)/D) t − ((D − d)/D) r_i` should be
  `((2D − d − 1)/D) t − ((D − d)/D) r_i`, positive for `t ≥ r_i/2`; the printed one need not be positive for
  `D > (3d + 1)/2`. Lean: `fiedlerStull_lemma25_algebra`; for real greatest-crossing intervals `fs2309_lemma25`
  and `fs2309_lemma26` give the geometry and the ratio estimate.
- **Lemma 28 [false at strict saturation, in the target-only form and in the pinned form of Section 4]**: the omitted calculation gives growth at least `g(t) = (d − (d + 1 − D)t)/(D(1 − t))` on a teal interval
  `[a, b]` with `a ≥ tb` (`fiedlerStull_lemma28_algebra`); Lemma 26 only gives `a ≥ (c − ε)b`, so a slack `κ` is kept
  and `κ → 0` at the end (`fiedlerStull_bound_continuousAt`). At saturation the printed (15) reads `min(1, ρ − ε)`;
  the rounded mixed-complexity bound is `min(1, ρ) − ε`. `fs2309_lemma28_eventual` proves this on selected real
  intervals; `fs2309_lemma28_below_saturation` recovers the printed rate whenever `ρ − ε < 1`.
  At strict saturation (`ρ > 1`), `fs2309_lemma28_strict_saturation_profile` proves exact unit gain of the
  interpolated unconditional profile for all sufficiently late selected intervals. The exact mixed-complexity bound
  at `ρ − ε ≥ 1` is false: a nested marker construction gives one target `y` with `dim(y) ≥ 1.41`, `Dim(y) ≤ 2` and
  infinitely many actual selected teal intervals `[a, b]` with `K_{⌈b⌉,⌈a⌉}(y | y) < b − a`
  (`not_FS2309Lemma28SaturatedPrinted`, for the form with dimension bounds `d = 1.41`, `D = 2` and empty oracle, the
  form in which `fs2309_lemma28_below_saturation` is proved). The printed lemma sits in Section 4, which assumes
  (C1)–(C4) for `x, y` with `d = min{d_x, d_y}`, `D = max{D_x, D_y}` the actual dimensions; that form is
  `FS2309Lemma28SaturatedPinned`. For every marker-stage target `y` (`MarkerStageTarget`) the crossing argument is
  uniform in `d ∈ [1.41, 2]` with `D = 2` (`MarkerStageTarget.lowerDimension`, `MarkerStageTarget.upperDimension`,
  `MarkerStageTarget.selected_violation`). The pin is obtained by the Lemma 39 route: a compact family of marker targets
  carrying a Frostman measure of exponent above one with almost-everywhere retention (`MarkerStageFrostmanFamily`)
  gives a pin outside a set of dimension at most `1.41` and a target satisfying (C1)–(C4), and then
  `not_FS2309Lemma28SaturatedPinned_of_family` refutes the pinned statement. The family exists:
  `markerStageFrostmanFamily` takes the tree of all good marker stages, whose weights split each stage into its coarse
  centre, its marker level and its fine block, each uniformly over its good choices (`MarkerTree.tree_valid`), and
  the probability measure of the limit set of the tree (`WeightedTree.Valid.exists_measure`). Every point of the limit
  set is a marker-stage target (`MarkerTree.markerStageTarget_of_mem_limitSet`). The mass of a dyadic cell at precision
  `r` is at most `2^(-(K(w) - pad r))` with `pad r = O(log r)` (`MarkerTree.cell_mass_le`): the good weights of depth
  `d` are at most `8^d` times the weights of all candidate nodes, which are lower semicomputable, and the coding
  theorem for lower semicomputable weights applies at depth `O(log log r)`. This gives retention against every extra
  oracle (`MarkerTree.tree_retention`) and, with the uniform lower profile `1.41 r` on the limit set, the Frostman
  exponent `7/5` (`MarkerTree.tree_frostman`). The printed lemma, in the form of Section 4 with `d = min{d_x, d_y}`,
  `D = max{D_x, D_y}` and (C1)–(C4), is therefore false at strict saturation: `not_FS2309Lemma28SaturatedPinned`. The
  tree measure is not absolutely continuous with respect to the measure of all candidate stages (the good branches are
  null for it), so `MarkerStageComputableFamily` is not used. The paper argument with a fixed target and a random pin
  needs absolute continuity of the direction law for (C2) and is not formalized.
- **Observation 29 [false as printed].** The exact ratio-one assertion fails even on the first teal interval of
  an integer-starting partition: `fs2309_observation29_counterexample` constructs full-dimensional pairs
  satisfying the radial and retention hypotheses, with `d = D = 2`, and actual selected endpoints `a, b`
  where `b` is an integer but `b − a` is not. The mixed complexity at `(b, ceil a)` is an integer. The base oracle
  and pin are fixed, while the target can depend on an arbitrarily large finite precision threshold.
  This refutes the unqualified finite equality, not an eventual fixed-target equality. The corrected
  `fs2309_observation29_eventual` proves that the ratio is within `ε` of one on every sufficiently late selected
  interval for fixed target and oracle and every `ε > 0`.
- **Theorem 44 (= Theorem 7)**: the parameter `d_x` is only a witness for `dim_H X > 1`. Lean:
  `fiedlerStullTheorem7`, with no hypothesis beyond the printed ones.
- **Theorem 43 [missing hypothesis `1 < d_x`; proved with it, with a unit-increment pin, and in a Lipschitz form at every pin dimension at least one]**: the displayed conditions
  do not state `d_x > 1`, which Proposition 40 and Lemma 42 use. Lean:
  `fiedlerStullTheorem43` fixes `d_x, d_y > 1`, chooses `γ > 0` before the points and the error, assumes
  `d_x ≤ dim^A(x) = d` and `Dim^A(x) < d + γ`, and gives the eventual lower rate and the dimension-one conclusion
  with the ambient cap. The printed conditional direction premise forces pin dimension at least one, not a
  strict uniform margin. At exact regularity, the projection estimate in `fiedlerStullProposition38` (slope one)
  can be instantiated separately for each loss to supply the projection row; for a positive gap its tolerance
  depends on the loss, so this argument does not give the printed quantifier order. A paper-level digit-mask
  example at pin dimension one and arbitrarily small positive gap defeats the unrestricted projection row
  with varying directions random to half the terminal precision. It does not supply the same-circle
  competitors of Lemma 42 or a counterexample to Theorem 43.
  A second sufficient condition replaces the margin by a profile hypothesis on the pin: the unit-rate deficits
  `max_{p ≤ q} ((K^A_p(x) − p) − (K^A_q(x) − q))` are `o(q)` (`UnitIncrementProfile`). It allows a positive gap
  `Dim^A(x) − dim^A(x)` and covers every exactly regular pin with `dim^A(x) = Dim^A(x) ≥ 1`, including dimension
  exactly one. Under it, with the printed target, direction and retention conditions, `dim^{A,x}(|x − y|) = 1`:
  `fiedlerStullDistance_of_unitIncrements`, and for regular pins `fiedlerStullDistance_of_regularPin`
  (`EffectiveDimension/Distance/UnitIncrementPinnedDistance.lean`). The projection row then follows from local
  yellow estimates on balanced blocks, without the red/green contradiction that needs `d_x > 1`. The general
  positive-gap case at pin dimension near one, without the margin or the profile hypothesis, is neither proved
  nor refuted. Two proof routes are known to fail there: the finite-window projection estimate for the actual
  same-circle competitors of Lemma 42 (bad windows can be realized by chords of one fixed pair), and a long-chord
  lower bound at every cap height; neither failure is a counterexample to the theorem.
  A third statement needs neither the margin nor a profile hypothesis and is quantitative: there is `c`
  depending only on `d_y` such that `dim^A(x) = d ≥ 1` and `Dim^A(x) < d + γ`, with the printed target,
  direction and retention conditions, give `dim^{A,x}(|x − y|) ≥ 1 − c γ`
  (`fiedlerStullDistance_lower_of_dimensionGap`, `EffectiveDimension/Distance/DimensionGapPinnedDistance.lean`).
  A pin with that gap has unit-rate drawdown at most `θ q` for every `θ > γ`
  (`boundedDrawdownProfile_of_dimensionGap`), which gives the projection row at every loss above `28 C₀ θ`
  (`BoundedDrawdownProfile.projectionRowAt`), and Lemma 42 and the summation are run with the row at that one
  loss (`fiedlerStullTealReconstruction_of_rowAt`, `fiedlerStull_conditional_of_rowAt`). The loss `c γ` is the
  loss of the projection row, which the digit-mask example shows to be of the right order for the row itself;
  whether the distance conclusion `= 1` holds for every small positive gap at pin dimension near one remains
  open.
  **Effect on the paper:** none. Theorem 43 is applied once, in the proof of Theorem 44 (the classical Theorem 7),
  to pins of `X` with `1 < d_x < dim_H X`, where the margin holds; Theorem 7 is proved (`fiedlerStullTheorem7`). The
  case without the margin is a strengthening that (C1) states by omission and the paper neither uses nor proves.
- **Lemma 38**: the measure hypothesis (p. 28) uses `d`, then specifies `d_y > 1`, and restricts the `s`-dimensional
  measure to `Y`; the proof uses the same `s` for positive measure and for the target dimension. Write `s` throughout
  those three places and keep the independent pin cutoff `d_x > 1`.

### 9.7 Lemma 14(iv): the cap-oracle clause [false as printed]

- **Printed.** The cost of removing the cap oracle is charged as the signed excess `K_r(z) − ηr` (the same clause as
  Stull's Lemma 11(iv), entry 6.3).
- **Problem.** Take `z = u = w = 0`, `η = 1`, `t = r`. Conditional preservation bounds the conditional difference
  logarithmically, whereas the unconditional complexity of zero is bounded, so for every `r` the signed charge is
  violated at some larger `r`: no oracle family with two nonnegative logarithmic constants satisfies conditional
  preservation and signed removal together. The constants may depend on the fixed point and the dimension.
- **Repair.** Charge `max{0, K_r(z) − ηr}`.
- **Lean.** `fs2309_lemma14_counterexample`; the corrected clauses are `fiedlerStull_lemma7_uniformOracle` and
  `capOracle_all_clauses`. Proved in Lean.

### 9.8 Lemma 13: the separation precision [hypothesis]

- **Printed.** Lemma 13 quantifies over all competitors `w` with the same projection, with precisions
  `t = −log₂|x − w|` and `r − t`.
- **Problem.** The logarithm is undefined at `w = x`, and both precisions lie in their domain only when
  `2^(−r) ≤ |x − w| ≤ 1`. Reading negative precisions as zero does not repair it: fix `r ≥ 1`, a point `x` of positive
  lower effective dimension and a unit direction `e`, and move `w` along the exact projection fibre at distance `2^(−k)`
  from `x`. One rational approximation to `x` works at precision `r` for all large `k`, so `K_r(w)` stays bounded
  while `K_k(x)` tends to infinity.
- **Repair.** Assume `2^(−r) ≤ |x − w| ≤ 1` (including `t = 0` at unit separation), with the natural dyadic bracket and
  a logarithmic rounding loss. The same applies to Lemma 12 of arXiv:2408.00889v2 (entry 10.12).
- **Lean.** `fiedlerStull2309_lemma13`; `fs2309_lemma13_clamped_counterexample` fixes `x` and `e` and gives, for every
  `C`, a competitor `w` on the exact fibre at distance `2^(−k)`, `k > 1`, with `K₁(w) + C(log₂3 + 1) < K_k(x)`.
  Proved in Lean.

### 9.9 Lemma 15: dependence of the logarithmic constant [gap; proved as printed]

- **Printed.** The premises of Lemma 15 (p. 8) use ordinary complexity, with seed bound
  `K_r(y) ≤ (η + ε/2)r`. Competitors are distinct from `y`, at separation at least `2^(−r)`, inside the
  open `2^(−t)` ball, and on the same distance circle. The conclusion, after "Then for every oracle set
  `A ⊆ N`", uses `(A,x)` and has the error `3εr + K(ε,η) + O(log r)`.
- **Reading.** The paper states no "absolute" or "uniformly in" clause. The `O(log r)` stands inside the quantifier "for
  every oracle set `A`", and the asymptotic variable is `r`. Its use, in the proof of Lemma 31
  ("Let some small rational ε > 0 be given, and assume r_{i+1} is sufficiently large"), fixes a small rational `ε`
  before the precision is taken large. Where the paper needs a quantity independent of `ε` it says so (the sentence
  "the εx we need ... does not depend on ε", after Theorem 36's statement). The constant may therefore depend on the fixed
  `A`, `x` and `ε`; `K(ε,η)` records one description charge of the decoder and is not an outer quantifier on the
  remaining `O`. A coefficient independent of `A`, `x` and `ε` is a stronger, unprinted statement.
- **Lean.** `fs2309_lemma15` has `∃ C` after `A, x, ε` and before `y, η, r, t`, for every `t < r`:
  the printed inequality at all scales. `fs2309_lemma15_ordinary_eventual` gives it for `r ≥ N(ε)` with a
  logarithmic constant independent of `ε` for fixed `A,x`. `fs2309_lemma15_logarithmic`
  (`Distance/PinnedRecoveryLogarithm.lean`) gives the eventual form with the explicit coefficient `13` on
  `log₂ r`, the linear term exactly `3εr`, and the parameter charge `K(ε,η)`; only the onset
  depends on `A`, `x`, `ε`. Every machine-dependent cost (the joined-oracle simulation, the single decoder, the finite
  refinement of the seed) is an additive constant, not a multiple of `log r`.
- **Status.** Proved in Lean as printed. What remains outside the statement is a threshold uniform in `ε`: the first-hit
  argument needs the logarithmic overhead strictly less than `εr/2`, which is a property of `r` relative to `ε`.

### 9.10 Lemma 22: the good-partition bound needs a large endpoint [false as printed]

- **Printed.** A bound on the sum over the intervals of a good partition, for every `r`.
- **Problem.** A flat-profile teal interval `[1, 2]` makes the bad sum empty. At `r = 2` and `ε = 1/4` the asserted
  right side is `1/2`, while the conditional prefix complexity is at least one.
- **Repair.** Sum over genuine interval indices and assume `r` sufficiently large for the fixed data and error,
  uniformly over the partition.
- **Lean.** `fs2309_lemma22_counterexample` (an actual pair satisfying the paper's hypotheses, `FS2309FullPair`, with
  `[1, 2]` teal and conditional complexity at `r = 2` above `1/2`; such pairs exist in every ball by
  `fs2309_fullPair_every_ball`); the corrected form is `fiedlerStull2309_lemma22`. Proved in Lean.

### 9.11 Lemma 27: a sufficiently large right endpoint [false as printed, for the all-scale reading]

- **Printed.** Lemma 27 bounds the information on a union of doubling yellow pieces ending at `r`, invoking Lemma 22.
- **Problem.** The bound needs a sufficiently large right endpoint, for fixed oracle, pin, target and tolerance,
  uniformly over partitions. Without it the statement fails even on the actual selected yellow suffix: for each `r ≥ 2`
  there is a pair, with the pin fixed before the target, whose distance self-complexity at `r` and `⌈a⌉` is strictly
  below `r − a − r/8`, where `a < r` is the least left endpoint of a union of doubling yellow pieces ending at `r`.
  Taking the target within `2^(−r)` of the pin permits a fixed zero-printing program, and a minimum of the tilted
  profile below `3r/4` gives a long yellow suffix. The pair depends on `r`, so the eventual statement for fixed data
  is not refuted: the printed lemma, which has no threshold, is false as an all-scale statement, and its natural eventual
  reading for fixed data is the repaired theorem below.
- **Repair.** State the estimate eventually, for real endpoints.
- **Lean.** `fs2309_lemma27_counterexample`; `fiedlerStull2309_lemma27`. Proved in Lean. The same holds for
  Lemma 25 of arXiv:2408.00889v2 (entry 10.16).

### 9.12 Lemma 30: the chord domain [hypothesis]

Lemma 30 needs distinct equal-distance competitors with `2^(−r) ≤ |y − z| < 1` in the natural-precision form; the
projection penalty is ordinary (relative to the empty oracle), not `A`-relative. Clipping a negative precision to
zero while keeping the other term fails: `fs2309_lemma30_clamped_counterexample` fixes distinct `x, y` and, for every
`C`, gives `z` on the same circle with `|y − z| = 2^(−k)`, `k > 1`, such that at `r = 1` the quantity
`K₁(z)` plus the ordinary projection penalty at precision `(0, 0)` plus `C(log₂3 + 1)` is strictly below `K_k(y)`. The
no-advice bound on the strict subunit domain is `fs2309_lemma30`; the identical unit-separation inequality
at `t = 0` is `fiedlerStull2408_lemma29_unit`. Taking the larger logarithmic constant covers the full
annulus. The same domain applies to Lemma 29 of arXiv:2408.00889v2 (section 10.17). Proved in Lean.

### 9.13 Lemma 35, inequality (33): the scale of the loss [false as printed]

- **Printed.** At a sufficiently large maximal precision `r`, an all-yellow interval `[r₁,r₂]` containing `r`
  gives the distance lower bound `r₂ − (3D − D² − 2)r/(2D) − εr` in the joined oracle.
- **Counterexample.** There is a single base oracle and a fixed pair of planar points satisfying (C1)–(C4),
  both of lower and upper effective dimension two, with the extra oracle empty. The radius distribution
  suppresses 32 binary digits in each of a sequence of exponentially separated blocks; the base oracle codes
  its sparse radial covers before the pin is chosen. The target retains its complexity up to logarithmic
  error in the pin oracle, and its distance has absolute complexity deficit tending to infinity.
  The actual interpolated target profile admits good all-yellow chains of arbitrarily large right endpoint
  starting at a fixed, sufficiently large maximal precision `r₁=r`. Both doubling conditions hold.
  Keeping `r` fixed while increasing `r₂` makes the deficit exceed `εr`, contradicting (33) since `D=2`.
  The same fixed pair works against every eventual threshold, even with natural endpoints and large `r₁`.
- **Repair.** `fs2309_lemma35_allYellow_oracle` proves the bound
  `r₂ − (3D − D² − 2)r/(2D) − εr₂` for natural endpoints and sufficiently large `r₁`, for any retaining
  oracle computing the base and pin, with base-profile maximality `F(r) ≥ (D − ε)r`. The joined-oracle
  form of (32) is `fiedlerStullLemma35_oracle`. The logarithmic deficit in the counterexample is consistent
  with the repaired right-endpoint error.
- **Lean.** `FS2309Lemma35Printed`, `fs2309_lemma35_counterexample`,
  `FS2309GoodAllYellow`, `fs2309_lemma35_deficit_obstruction`, `fs2309_sparseRadius_fullPair`,
  `fs2309_lemma35_allYellow_oracle`, `fiedlerStullLemma35_oracle`. Proved in Lean.

### 9.14 Lemma 39: the proof changes the prescribed oracle [gap]

- **Printed.** Lemma 39 fixes an oracle `A` relative to which `Y` is effectively compact. The proof chooses two compact
  pieces and replaces `A` by a join that also computes their Hausdorff measure data.
- **Problem.** The retention estimate for the join compares two complexities relative to the join; monotonicity
  under oracle extension does not give the comparison between the two original complexities at `A` required in (C3).
  Take a noncomputable right-computably-enumerable `α ∈ (0, 1)`. Rational rectangles with right sides decreasing to
  `α` certify that `Y = [0, α] × [0, 1]` is effectively compact relative to the empty oracle, and the restricted
  two-dimensional Hausdorff mass of a rational ball containing the unit square is a positive computable constant
  times `α`; a lower approximation to this mass would make `α` computable. So a proof that uses the measure as an
  oracle carries an additional hypothesis. The proof also asks for a cover of `Y` by two disjoint compact subsets of
  positive measure; the connected square `[0,1]²` meets the hypotheses. Two disjoint positive-measure compact subsets
  suffice for selecting a support that omits the pin; they need not cover.
- **Repair.** The lemma holds as printed, with the same oracle `A` for effective compactness and in all four
  complexity conditions, under `1 < s`, `1 < d_x`, `0 < 𝓗^s(Y) < ∞` and effective compactness of `Y` relative to `A`.
  The proof uses a rational Frostman exponent strictly between one and `s` (the lemma uses `d = (1 + s)/2`); the
  limiting measure is selected by entropy maximization over finite cumulative-mass polytopes whose caps are decided by
  `A`, and a prefix decoder with logarithmic advice gives the retention estimate against every fixed comparison oracle.
- **Lean.** `fiedlerStull2309_lemma39`; the intermediate form `fiedlerStull2309_lemma39_of_effectivelyCompact`
  (every prescribed subcritical exponent `1 < d < s`); and `fiedlerStull2309_lemma39_of_measureOracle`, which assumes
  lower semicomputable open-ball masses. Proved in Lean (the example above is argued on paper).

### 9.15 Theorem 37: the exceptional set in the positivity clause [false as printed]

- **Printed.** For one Borel `G` with `dim_H G ≤ 2 − dim_H Y`, Theorem 37 (p. 28) requires positive radial length
  for every `x ∉ spt μ`, and absolute continuity for every `x ∉ G`. Only the second clause excludes `G`.
- **Problem.** The exceptional set `G` must also be excluded. Let `Y = {(u, uv) : 1 ≤ u ≤ 2, v ∈ K}`, where `K` is the
  quarter-scale Cantor set of dimension one half; `Y` is a compact slope sector of Hausdorff dimension `3/2`. The same
  supported nonzero probability has finite `d`-energy for every `1 < d < 3/2`. The origin is outside the support, yet
  the radial image has zero `ℋ¹` measure. No choice of `G` can change this. Nor can choosing another measure on
  `Y`: its support is contained in the closed sector, which omits the origin.
- **Repair.** Replace `x ∉ spt μ` in the positivity clause by `x ∉ G`. The absolute-continuity clause holds as
  printed, including for pins in the support outside `G`. Finite positive-exponent energy gives `μ{x} = 0`, so
  removing the pin before pushing forward does not change the measure. Off the same Borel `G`, the deleted radial
  image has positive `ℋ¹` measure.
- **Lean.** `fs2309_theorem37_no_exceptional_set` refutes the conjunction using `fs2309_theorem37_counterexample`
  and its Cantor probability `fs2309_halfCantor_critical_measure`. `fs2309_theorem37_absoluteContinuity` proves the
  printed absolute-continuity clause for the punctured domain; `fiedlerStullTheorem37` proves the joint repair.

### 9.16 Display (28): the rate `ρ` and the yellow length [false as printed without the case `ρ < 1`]

- **Printed.** (p. 24) `K^{A,x}_r(|x − y|) ≥ max{L + ρ(r − L), dr − L} − εr`, with `ρ = d(2D − d − 1)/(D² + D − Dd − 1)` and `L` the
  total length of the yellow intervals of the partition of Section 4.3.
- **Problem.** The chain before (28) gives `L + min{1, ρ}(r − L)`. (28) is stated after "Now assume we are not in the above case" and
  uses `ρ < 1` ("the first term is increasing in `L` since we are considering the case where `ρ < 1`"). The case is not part of the
  displayed inequality. For `1 < d ≤ D ≤ 2` the coefficient can exceed one, for example `d = 1.1`, `D = 1.2` gives `ρ = 33/32`; then
  `L + ρ(r − L) > r` for every `L < r`, while `K^{A,x}_r(|x − y|) ≤ r + O(log r)`.
- **Repair.** `min{1, ρ}` in place of `ρ`, which is the printed inequality in the case `ρ < 1`.
- **Lean.** `fiedlerStull2309_equation28_capped` proves (28) with the exact rate `min{1, ρ}`, the printed `max`, and no slack parameter
  (the slack of `fiedlerStull_theorem32_pair` is removed by letting it tend to zero). `fiedlerStull2309_equation28` proves (28) as
  printed, with the uncapped `ρ`, for an existential yellow length `L` (the partition invariant does not name its partition): for
  `ρ ≤ 1` it is the partition's `L`; for `ρ > 1` the witness `L = r` is used, which is not the partition's length.
  `fiedlerStull2309_equation28_uncapped_obstruction` proves that for `ρ > 1` and any `δ > 0` the uncapped bound fails for every
  `L ≤ (1 − δ)r` and large `r`, for every oracle and every real point; no instance of the hypotheses of Theorem 32 with `ρ > 1`
  and a partition of this kind is constructed. Proved in Lean.

---

## 10. J. B. Fiedler and D. M. Stull, "Pinned distances of planar sets with low dimension" (arXiv:2408.00889v2)

Theorem 11, read with its printed ratio hypothesis `t ≥ r/C`, is proved in Lean as `fiedlerStull2408_theorem11`
(the Lean statement allows separate ratio and direction constants and does not need `dim^A(x) ≤ 1`), together with
Lemma 16 (`fiedlerStull2408_lemma16`, and with independent centres for the projection scalar, the direction and the point
`fiedlerStull2408_lemma16_separateCentres`) and Proposition 17 (`fiedlerStull2408_proposition17`: for fixed `A`, `x`, slope,
direction constant and positive error, both the yellow and the teal conclusions hold for every sufficiently large real
right endpoint). The entries below concern the printed statements and proofs.

### 10.1 Theorem 11, case `S = 0`: wrong quantity [slip]

The case without red–green–blue sequences ends with `≤ (α − σ)r + εr`, but the sum telescopes to
`K^A_r(x) − σr` up to the yellow error, which is what the theorem needs. Read the last line as
`K^A_r(x) − σr + εr`. Argued on paper.

### 10.2 Lemma 27, proof [slip]

The fourth line of the chain ending in (20) reads `(α − σ)σ/D · (r_i − 2r_{i+1})`; it should be `/α`, the coefficient
of (19). With `α` the chain gives (20). The statement is right. Lean: `fs2408_lemma27_algebra`,
`fiedlerStull2408Theorem31` (with `σ ≤ 1` and `σ ≤ dim^A(y)`
in place of strict inequalities). Proved in Lean. The maxima in (17)–(18) (p. 20) should range below the current
endpoint `r_i`, not merely below the original `r`. The integer partition is built by `fs2408_partition_teal_step_exists`
and `fs2408_partition_teal_step_at_endpoint` (with `fs2408_teal_condition_half`); `fiedlerStull2408_lemma27_selected`
gives `(C − ε)b ≤ a` for every sufficiently large integer `b`, and `fiedlerStull2408_partition_sum` with
`fiedlerStull2408_theorem31_slack` use it. For real greatest-crossing intervals, `fiedlerStull2408_lemma27_real` is Lemma 27
(left endpoint at least `R`, conclusion `(C − ε)b ≤ a`), `fiedlerStull2408_equation19` states (19) and the teal property that
Lemma 30 uses, `fiedlerStull2408_lemma28_selected`
(the printed rational lower self-information rate minus `ε`, with the numerator at ceilings and division by `b − a`),
`fiedlerStull2408_lemma30_selected` (empty-advice three-precision recovery and the mixed distance lower bound on the
same real interval) and `fiedlerStull2408_teal_reconstruction_with_deficit` (advice paid, logarithmically relaxed
profiles) are separate statements; no identification of the real and integer selections is asserted.

### 10.3 Lemma 34: exact-slope projection bound [remark]

The statement holds as printed; no larger direction slope is needed. The asymptotic conclusion of
Theorem 11 alone gives an `εt` loss, but the finite-profile deficit estimate gives the logarithmic
bound directly. Since `dim^A(x) > σ`, for a constant `c` one has `K^A_k(x) ≥ σk − c` at every
precision. Apply the one-piece finite-profile bound with target `σt` and deficit `O(log t)`:
`K^A_k(x) + σ(t − k) ≥ σt − c`. Condition (C2) supplies the finite direction bound, also with
logarithmic loss. This gives `K^A_t(x | p_{e⊥} x, e⊥) ≤ K^A_t(x) − σt + O(log t)`.
The mixed-precision chain and (C3) then yield (C4) at the original slope `σ`. The dimension
hypothesis on `y` is not needed for this implication.
Lean: `fiedlerStull2408_projection_exactSlope`, `fiedlerStull2408_lemma34_exactSlope` (stronger
than printed); the earlier `fiedlerStull2408_lemma34` retains its larger-slope hypotheses. Proved in Lean.

### 10.4 Lemma 33: dimension at least `s`, and the prescribed oracle [slip, remark]

"`X₂` has Hausdorff dimension `s`" should read "at least `s`" (the point-to-set principle gives only `≥`). Computability of
`ν` is used only for (C3); a retention lemma gives an enlarged oracle `B ≥ A` for which (C3) holds `ν`-almost surely for every
pin, so the hypothesis can be dropped, at the cost of changing the oracle. Lean: `fiedlerStull2408_lemma33`. At the original
oracle, `fiedlerStull2408_lemma33_fixedOracle` keeps `A` for probability measures with a positive common Frostman exponent
`s ≤ 1`, no common full-mass line, lower semicomputable rational open-ball masses of `ν` relative to `A`, and `0 ≤ σ < s`;
it gives `P ⊆ supp μ` of dimension at least `s` and, for every `x ∈ P`, a distinct `y ∈ supp ν` with
`dim^A(x), dim^A(y) ≥ s`, (C2) at `σ`, and retention under `(A, x)`. No compact-support hypothesis is needed. The comparison
oracle is fixed for each pin, not simultaneously for all oracles. Proved in Lean.

### 10.5 Theorem 2: `0/0` [slip]

For `D = d ≤ 1` the bound has `α = d` and numerator and denominator both vanish; the limit as `σ ↑ d` is `d`, which the proof
gives. Lean: `fiedlerStull2408Theorem2` (case `d < D`), `fiedlerStull2408Theorem2_regular` (case `dim_P E ≤ d`), `fiedlerStull2408Theorem35`,
`fiedlerStull2408Corollary3`, `fiedlerStull2408Corollary36`.

### 10.6 Proposition 38 and Lemma 20 [slip, gap; refuted direction-uniform form; pointwise form proved; Lemma 20 proved as printed]

**Proposition 38** (direction-uniform reading false, proved in Lean; pointwise reading proved in Lean; repaired order proved).
The first displayed strip is misprinted (the proof uses `(d_x − γ)s ≤ K_s^A(x) ≤ (d_x + γ)s`). The
proof does not establish that the near-regularity tolerance `γ` is independent of the requested error and the exponent:
its green-block exclusion needs `2γC < d_x − σ − γ`, and its yellow-block estimate needs a tolerance that depends on the
slope gap and the loss.

- **Counterexample (proved in Lean).** The direction-uniform reading with tolerance depending only on `d_x,C` is false.
  Fix `d_x=1/2` and `C=4`. For every positive tolerance there are a fixed base oracle and a fixed point within that
  dimension gap, and fixed rational `0<σ<d_x`, `ε>0`, with counterexamples at arbitrarily large `r=4t`. The unit
  direction may vary with the scale; its complexity relative to the oracle joined with the point is at least
  `s/2−5` through `t`, and it satisfies the literal (P3) with `C'=5`. The source uses alternating high- and low-density
  digit blocks; deleting a positive proportion of vertical bits and absorbing their contribution into the horizontal
  blocks preserves the projection. The resulting short joint projection-direction name contradicts the claimed
  conditional complexity bound. This refutes a threshold uniform in the direction, as required in Theorem 39;
  it does not refute a pointwise threshold allowed to depend on a fixed direction.
- **Pointwise reading (proved in Lean).** With the direction `e` fixed before the threshold, the proposition holds as
  printed, with any tolerance (`γ = 1`), so the near-regularity hypothesis is not needed. If (P3) fails at some
  precision `s₀`, then for `r ≥ C s₀` the hypothesis (P3) fails and nothing is claimed. Otherwise (P3) holds at every
  precision, and Theorem 11 applied with cutoff `r − 1` (not the given `t`, which may be as small as `r/C`) gives the
  bound up to a loss below one. `fiedlerStullProposition38Pointwise`, from `fiedlerStull_projection_pointwise` and
  `fiedlerStull_projection_of_penultimateProfile` (`EffectiveDimension/Projections/FiedlerStullProposition38Pointwise.lean`).
- **Lean.** `FiedlerStullProposition38DirectionUniformLiteralLog`, `not_fiedlerStullProposition38DirectionUniformLiteralLog` (literal `log s` in (P3));
  `FiedlerStullProposition38DirectionUniform`, `not_fiedlerStullProposition38DirectionUniform` (the library's `log(s+2)` convention).
  `fiedlerStullProposition38` proves the repaired order: choose `γ` after `C`, a positive rational slope and
  `ε > 0`, before `A`, `x` and the direction, uniformly in `d_x` above the slope. This suffices for the repaired Theorem 39.

**Lemma 20** (proof gap; proved as printed). Lemma 20's decoder tests candidates against the coarse distance `d` rather than the supplied approximation `p`, so the final closeness does not follow; a
corrected search is used. The printed seed is `(η + ε/2)r`. The statement (p. 16) reads "Suppose that `B`, `x, y`, ..., `σ`
and `η, ε ∈ Q⁺` satisfy ... Then `K^{B,x}_{r,t}(y | y) ≤ K^{B,x}_{r,t}(|x − y| | y) + 3εr/σ + K(ε,η) + O(log r)`"
with no independence clause. Its proof divides by the fixed slope inside `O(log r)`, takes `r` "sufficiently large" after
comparing the overhead with `εr/2`, and its only use (Lemma 21) fixes a small rational `ε′` first. So the constant of
`O(log r)` may depend on the fixed `B`, `x`, `ε`; `K(ε,η)` is one description charge. With fixed `B,x,ε`, the recovery
bound with the printed linear coefficient `3ε/σ` and an additive `K(ε,η) + C log₂(r+2) + C` holds
for all slopes, targets, `η` and integer `t<r`: `fiedlerStull_lemma20`. A uniform two-coordinate
refinement bound handles small precisions and slopes `σ≤ε`; when `σ>ε`, the old logarithmic slope
denominator is bounded by `1/ε`. `pinnedRecovery_logarithmic_cost` (`Distance/PinnedRecoveryLogarithm.lean`) gives
the eventual form with the explicit coefficient `13/σ` on `log₂ r`, for any oracle `O` computing `(B,x)` on both sides
of the conclusion, with only the onset depending on `B`, `x`, `ε`. This strengthens the fixed-target all-scale theorem
`Cholak.cholak_lemma9_at_points`; `Cholak.cholak_lemma9` instead puts the constant before the error too,
with a threshold depending on `ε`. An all-scale bound with an onset independent of `ε` is not part of the printed
statement: the refined seed search needs logarithmic recoding overhead strictly smaller than `εr/2`. The recovery is proved in Lean.

### 10.7 Theorem 39: the far-chord bound [gap]

- **Printed.** For `s ≤ 2r − log r` the proof ends with `K^{A,G}_r(z) > ηr − 2εr − O(log r)`, `η ≤ σ − 3ε`, called "the second
  condition of Lemma 20"; `t = r/C` with `C = 1/(10ε)`.
- **Problem.** Lemma 20 asks for `ηr + min{εr, σ(r − s) − εr}`, which `ηr − 2εr` does not give. The step
  `K^{A,G}_s(y) > ηr` before it also fails when the cap is saturated at `K^A_s(y) < ηr`. The ratio `t = r/C` is as
  printed; the defect is in the cap and separation estimate.
- **Repair.** Keep the cap's lower bound `min(ηr, K^A_s(y))` with the `σ(r − s) − εr` of Proposition 38. When `ηr` is the
  minimum this is the demand; otherwise `dim^A(y) > σ` gives `K^A_s(y) ≥ σs`, hence at least `σr − εr`, which beats
  `ηr + εr` for `η ≤ σ − 4ε`. Deep chords (`s > (r+1)/2`) go through (C4). The result is
  `K^{A,x}_r(|x − y|) ≥ (σ − ξ)r`, `ξ = ε + 7ε/σ + 2/C + o(1)`, with tolerance depending only on `σ` and `ξ`.
- **Lean.** `fiedlerStull2408CapLong38`, `fiedlerStull2408NearRegularSeparation`, `fiedlerStull2408Theorem39`. Proved in Lean.

### 10.8 Theorem 40: "universal" and the pin's exponent [slip, gap]

- **Printed.** Theorem 40 (p. 33): "`X` is universal for pinned distances", with `dim_H(E) = dim_P(E)` and "the proof of
  Lemma 33 gives some `x` and `y` satisfying (C1)–(C3)". The same result announced as Theorem 4 (p. 4) says "weakly
  universal", which is what the proof gives; the word in Theorem 40 is a slip. The paper defines the two words
  separately (displays (3) and (4), repeated at the start of Section 6): "weakly universal" is the supremum identity,
  "universal" asks for one `x ∈ X` with `dim_H Δ_x Y = min(dim_H Y, 1)`. So the statement as printed is the single-pin
  one; the proof ends with "`sup_{x ∈ X} dim_H Δ_x(Y) ≥ σ`", Corollary 41 drawn from it says "weakly universal", and
  Theorem 6 is introduced as the improvement to "universal".
- **Problem.** The proof bounds `sup_{x ∈ X} dim_H Δ_x Y`, which is weak universality (as in the introduction), not attainment
  at one pin; the displayed hypothesis should say `X`, not `E`. Lemma 33 uses one exponent `s` for both measures, so it only
  gives `dim^A(x) ≥ s`, while Theorem 39 needs `Dim^A(x) − dim^A(x) < δ`, i.e. `dim^A(x) > dim_P X − δ`.
- **Repair (weak form).** For rational `0 < q < min(dim_H X, dim_H Y, 1)` and `ξ > 0`, first take the tolerance `γ > 0` of
  Theorem 39, then a common exponent `q < s < min(dim_H X, dim_H Y, 1)` and a separate pin exponent
  `max(s, dim_P X − γ) < s_X < dim_H X`. Keep `dim^B(x) ≥ s_X` among the almost-sure conditions of Lemma 33; the common
  exponent serves the thin-tube step, and the packing oracle gives `Dim^B(x) ≤ dim_P X = dim_H X`.
- **Lean (weak form).** For analytic `X, Y` with `dim_P X ≤ dim_H X`: `fiedlerStull2408_lemma33_pin`;
  `fiedlerStull2408Theorem40_pin` gives, for each such `q` and `ξ`, a pin `x ∈ X` with `dim_H Δ_x Y ≥ q − ξ` (the pin may
  depend on `q` and `ξ`); `fiedlerStull2408_weaklyRegular_lower` gives `sup_{x ∈ X} dim_H Δ_x Y ≥ min(dim_H Y, 1, dim_H X)`;
  `fiedlerStull2408Theorem40` gives `sup_{x ∈ X} dim_H Δ_x Y = min(dim_H Y, 1)` when `dim_H Y < dim_H X`; and
  `fiedlerStull2408Corollary41` gives the same equality when `dim_H X ≥ 1` (it does not need Theorem 37). Proved in Lean.
  None of these asserts attainment at a single pin.
- **Single-pin form.** Let `X, Y` be nonempty Borel planar sets with `d = dim_H X = dim_P X`, `t = dim_H Y < d` and
  `m = min(t, 1)`. Whether some `x ∈ X` has `dim_H Δ_x Y = m` is open in general. Argued on paper, it holds in the
  following cases. For `t = 0`, every pin works. For `t > 1`, good pins fill `X` up to a set of dimension below `d`
  (`fiedlerStullTheorem7`, proved in Lean). For `0 < t < 1` and `d > 1 + t`, one fixed pin law with a Frostman exponent in
  `(1 + t, d)` gives finite subcritical pinned energies at almost every pin. For `0 < t ≤ 1` and `d > 2t`, the set of
  pins with `dim_H Δ_x Y < m` has dimension at most `2t`, with no packing hypothesis on the pins. It also holds when the
  pin set carries a spread-out probability (for each fixed target, almost every pin for that law attains `m`), when it
  contains a compact Ahlfors–David regular set of dimension above one, or, for `t ≤ 1`, when it contains a subset of a
  line of dimension above `t`. For weakly
  regular targets (and targets approximated by such), the bad pins have dimension at most `t`.
  For the synchronous digit targets `Y_b` at `t = 1`, `1 < b < 2` (sets of finite positive length, purely
  unrectifiable, with `dim_P Y_b = b`), distance-dimension thresholds below `2` are known: there is `P_*(b) < 2`, with
  `P_*(9/5) = 804/595` and `P_*(b) → 1` as `b → 2`, such that every Borel pin set of dimension above `P_*(b)` contains a
  pin attaining `1`, again with no packing hypothesis. For each fixed `b` the endpoint, that the bad pins have dimension at
  most `1`, is open. Several natural strengthenings are obstructed on explicit examples, for instance spread-out pin laws
  need not exist on compact weakly regular pin sets with `t < d ≤ 2t`; these obstruct methods, and no geometric
  counterexample to attainment is known.
- **Lean (single pin under non-coverability).** For measurable `X` with `dim_P X ≤ dim_H X` and analytic `Y`: for every
  `a < min(dim_H Y, 1, dim_H X)` the pins with `dim_H Δ_x Y ≤ a` lie in one Borel subset of `X` of dimension below
  `dim_H X` (`fiedlerStull2408_badPinStratum`; the subset is the pin sublevel of a compact subtarget, which is Borel by
  `measurableSet_compact_pinnedDistance_dimH_lt`; the dimension drop is not uniform in `a`). Hence all pins with
  `dim_H Δ_x Y < min(dim_H Y, 1, dim_H X)` lie in a countable union of Borel subsets of `X` of dimension below
  `dim_H X` (`fiedlerStull2408_badPinCover`), and their set is `H^d`-null for `d = dim_H X`
  (`fiedlerStull2408_badPins_hausdorffNull`). Consequently a pin with `dim_H Δ_x Y = min(dim_H Y, 1)` exists whenever `X`
  is not covered by countably many Borel subsets of dimension below `dim_H X` (`fiedlerStull2408_commonPin_of_noCover`),
  in particular when `H^d(X) > 0` (`fiedlerStull2408_commonPin_of_hausdorffPos`), with `min(dim_H Y, 1) ≤ dim_H X`.
  This is a sufficient condition, not an implication of weak regularity: the exceptional set lies in the sigma-ideal
  generated by Borel sets of dimension below `d`, not in a single such set. The diagonal over exponents does not close:
  the dimension drop of the stratum tends to zero with the threshold.
- **Lean (ranges with one pin).** For `dim_H Y = 0` every pin attains the value
  (`dimH_pinnedDistanceSet_eq_of_dimH_eq_zero`). For analytic `Y` with `dim_H Y > 1` and `dim_P X = dim_H X > 1` a pin
  exists (`fiedlerStull2408_commonPin_of_one_lt`, from `fiedlerStullTheorem7`; no measurability of `X`). A pin exists
  in any `X` containing a Borel `Z` with `dim_P Z ≤ dim_H Z = d'`, `min(dim_H Y, 1) ≤ d'` and `H^{d'}(Z) > 0`
  (`fiedlerStull2408_commonPin_of_subset_hausdorffPos`). Together: for Borel `X` with `dim_P X = dim_H X` and analytic
  `Y` with `dim_H Y < dim_H X`, either one pin has `dim_H Δ_x Y = min(dim_H Y, 1)`, or `0 < dim_H Y ≤ 1` and `X` is
  covered by countably many Borel subsets of dimension below `dim_H X`
  (`fiedlerStull2408Theorem40_commonPin_or_cover`). Proved in Lean.
- **Why the printed proof cannot give one pin in the remaining case.** With the oracle `A` of the proof fixed, a pin
  usable at every accuracy needs `Dim^A(x) − dim^A(x)` below every tolerance. If `X = ∪ B_n` with `dim_H B_n < d`,
  joining to `A` point-to-set oracles for the `B_n` gives `dim^A(x) < d` for every `x ∈ X`, while only
  `Dim^A(x) ≤ d` is available; conversely, if `X` is not such a union, a pin with `dim^A(x) ≥ d` exists. So the
  one-oracle argument reaches exactly the non-coverable case. Changing the oracle with the accuracy does not help: an
  oracle only lowers complexity, so a pin whose complexity is constant along stretches `[r, λr]` of precisions keeps
  `Dim^B(x) ≥ λ dim^B(x)` for every admissible `B`; weakly regular sets all of whose points are of this kind exist
  (countable unions of digit sets with block structure, the ratios tending to one). Argued on paper.
- **Effect on the paper:** none. Section 6 says so itself: "if `Y` has dimension at most 1, we can only achieve weak
  universality. This is the content of the first subsection." Theorem 4, Corollary 5 and Corollary 41 are weak
  universality and are proved (`fiedlerStull2408Theorem4`, `fiedlerStull2408Corollary41`); Theorem 6, the universal
  statement for Ahlfors-David regular sets, has its own proof and is proved (`fiedlerStull2408Theorem6`).
- **Beyond the paper.** The region `0 < t ≤ 1`, `t < d ≤ 2t` is not settled by the cases above, including `t = 1` with
  `1 < d ≤ 2`; so does every weakly regular `X` that is a countable union of Borel sets of dimension below `d` (no
  such `X` with every pin bad is known, and none is excluded). The single-pin form, which the paper's word "universal"
  states but which the paper neither uses nor proves, is neither proved nor refuted there.

### 10.9 Corollary 41, definition (33), Theorem 43 [remark, slip]

- Corollary 41 does not need Theorem 37: the proof of Theorem 40 uses only `σ < dim_H X`, `σ < dim_H Y`, `σ < 1`
  (`fiedlerStull2408_weaklyRegular_lower`, `fiedlerStull2408Corollary41`).
- Definition (33) of AD regularity reads `C⁻¹ r^α ≤ H^α(E ∩ B(x, r)) ≤ C r^α, x ∈ A, 0 < r < diam(A)`; it should read
  `x ∈ E`, `0 < r < diam(E)` (`IsAhlforsDavidRegular`).
- Theorem 43: (C1) (`d_x > 1`, `dim^A(y) ≤ 1`) and (C5) are stronger than used; the proof uses (C5) only through
  `Dim^A(x) = dim^A(x)`. Lean: `fiedlerStull2408Theorem43`.

### 10.10 Theorem 44: one pin for all pieces `Y_i` [gap]

- **Printed.** "There is an `x ∈ X₁` such that for every `i ∈ ℕ` there is `y ∈ Y_i` such that `x, y, e` satisfy (C1)–(C3) and (C5).
  Using Lemma 34, we see that they also satisfy (C5)."
- **Problems.** (1) (C3) for `ν_i`-almost every `y` must hold relative to the one oracle `A` fixed before the pin is chosen, for
  all `i` at once. (2) Corollary 2.18 of Orponen–Shmerkin–Wang gives, for each `i` separately, a set of good pins of measure at
  least `1 − 2^{−2i}`; a single pin good for every `i` is not argued. (3) The normalized `H^{dim_H Y − 1/i}|_{Y_i}` need not
  satisfy a Frostman bound. (4) "(C5)" in the last sentence should be (C4). (5) The proof takes `dim_H Y ≤ 1`, while Theorem 6
  claims every Borel `Y`.
- **Repair.** Frostman's lemma gives compact pieces `K_q ⊆ Y` with Frostman probabilities `ν_q`, one for each rational
  `q < min(dim_H Y, 1)`. The oracle joins a packing oracle for `X`, the countable join of effective-compactness oracles for the
  `K_q`, and retention (C3) for the mixture `Σ_j 2^{−j−1} ν_{q_j}`; each `ν_q` is absolutely continuous with respect to the
  mixture. Pins are chosen by a decreasing sequence of compact sets of positive measure, at each step by thin tubes for `μ`
  restricted to the current set; any point of the intersection is good for every `q`.
- **Lean.** `fiedlerStull2408_goodPins_fixedOracle`, `exists_mem_iInter_of_compact_refinement`, `fiedlerStull2408_commonPin`,
  `fiedlerStull2408Theorem44`, and the introduction's `fiedlerStull2408Theorem4`, `fiedlerStull2408Corollary5`,
  `fiedlerStull2408Theorem6`. Proved in Lean.

### 10.11 Lemma 9(iv): the cap-oracle clause [false as printed]

The cost of removing the cap oracle is charged as the signed excess `K_r(z) − ηr`, the same clause as Stull's Lemma 11(iv)
(entry 6.3) and Lemma 14(iv) of arXiv:2309.11701v1 (entry 9.7). With `z = u = w = 0`, `η = 1` and `t = r`:
conditional preservation makes the conditional difference logarithmic, while the unconditional complexity of zero is
bounded. For every family satisfying the corrected cap clauses and every proposed logarithmic constant and scale
threshold, some larger `r` violates the signed removal. Repair: charge `max{0, K_r(z) − ηr}`. Lean:
`fiedlerStull2408_lemma9_signed_counterexample`; the corrected family and retention are `capOracle_all_clauses` and
`fiedlerStull_lemma7_uniformOracle`. Proved in Lean.

### 10.12 Lemma 12: the separation precision [hypothesis]

With `t = −log₂|x − w|`, the precisions `t` and `r − t` are both valid only for `2^(−r) ≤ |x − w| ≤ 1`.
Clipping a negative fine precision to zero fails even on an exact projection fibre when `t` grows with `r` fixed; see
entry 9.8. Lean: `fiedlerStull2408_lemma12` proves the annular form, including `t = 0` at unit separation, with the
direction precision rounded separately; `fs2309_lemma13_clamped_counterexample` is the shared refutation of the clipping
reading. Proved in Lean.

### 10.13 Lemma 19: the printed colours can leave a unit-slope cell uncovered [false as printed, for an admissible reference machine]

- **Printed.** The definition of the colours compares the slope of a red interval with `1`; a `σ`-green interval requires equal
  endpoint values of `f(u) − σu`, and blue requires a constant profile.
- **Problem.** At `σ = 1/2`, a profile of slope exactly `1` on the whole partition domain has no positive-length piece of
  any of these colours, so the first bullet of Lemma 19 fails. This occurs for the precision complexity of a rational point
  with an allowed universal prefix machine. Let `M` be an optimal prefix machine and let `U` have three disjoint program
  branches: `10` prints the rational vector `(3/8, 0)`, `110` prints the origin, and `1110p` simulates `M(p)`; all other
  inputs diverge. For the origin with the empty oracle the shortest description within distance `1/2` has length `2`; that
  program misses the ball of radius `1/4`, so the shortest description at precision `2` has length `3`. The interpolant
  on `[1, 2]` has slope `1`; with `t = 1` and `r = 2` every interval of the proposed partition lies inside this single
  cell. This refutes the assertion for an arbitrary choice of reference machine; whether the library's particular
  machine realizes the same example is a separate question, and the exact colours cannot be transferred to another optimal
  machine by a bounded additive change. The paper fixes one reference machine without naming it, so the entry refutes the
  lemma as a statement about every admissible machine; for a particular fixed machine it is unresolved.
- **Repair.** Compare the slope of a red interval with `σ`, not with `1`: red means `f(d) − f(c) > σ(d − c)` for all
  `a ≤ c < d ≤ b` (for `σ = 1` this is the print). The other colours are unchanged. A red interval is still `σ`-yellow
  (slope `> σ`), the only property of red that Lemma 18, Theorem 11 and Section 6 use. Every unit cell of an integer
  profile (steps `0` or `≥ 1`) is then red, blue or `σ`-green, and Lemma 19 holds with its four bullets for `t ≥ 1`:
  each piece is red, `σ`-green or blue; a point of `[a, b]` in a `σ`-green interval inside `[a, b]` lies in a green
  piece; no red piece is followed immediately by a blue piece; the green pieces of every red–green–blue sequence have
  total length at least `t`. (`t ≥ 1` is needed: with `t = 0` a red cell next to a blue cell has no green piece
  between them.) The construction is the paper's, with a longest green interval chosen first and the gaps filled by a
  blue then a red interval.
- **Lean.** `fiedlerStull2408_lemma19_counterexample` constructs the machine and proves both precision values.
  `fiedlerStull2408_lemma19_slope_colours` (`F` monotone with steps `0` or at least `σ`) and
  `fiedlerStull2408_lemma19_integer_profile` (an integer profile, `0 < σ ≤ 1`) prove the repaired lemma;
  `red_div_iff`, `green_div_iff` and `blue_div_iff` translate the colours of `f / σ` back to `f`.
  `fiedlerStull2408_lemma19_counterexample_slope_colours` shows that the example above is covered by the single red
  piece `[1, 2]`. The Lean proofs of Theorem 11 and Proposition 17 do not use Lemma 19. Proved in Lean.

### 10.14 Lemmas 21 and 22: mixed subscripts, the finite window and the right endpoint [hypothesis]

The reconstruction in Lemma 21 has precisions `(r, r, t)` on `y`, conditioned on the distance at `r` and on `y` at `t`; the
self-information on the right is `K^A_{(r,t)}(y | y)`, as in (15)–(16) of the proof. The direction hypothesis is the stated
finite window with `e = (x − y)/|x − y|`, not the global (C4). `fiedlerStull2408_lemma21_window` gives both the yellow and the
teal bounds, without advice, for `t < r ≤ 2t`, large `r` and a fixed logarithmic loss in the direction hypothesis for
`s ≤ r − t`. For Lemma 22, `fiedlerStull2408_lemma22_large_right` holds for all `t ≤ r` and sufficiently large `r`
(including bounded `t` and `t = r`) with cost at most `⌊r − t + εr⌋`, which removes the lower-endpoint threshold of
`fiedlerStull2408_lemma22`; the printed large-right-endpoint condition is sufficient. Proved in Lean.

### 10.15 Lemma 23: the indexed sum and the finite endpoint [false as printed]

- **Printed.** The summand (p. 19) contains a free `t`, uses `r − t` as a single subscript on the conditional complexity,
  and does not refer to the summation index.
- **Problem.** On a bad interval with endpoints `a_i, a_{i+1}` and length `ℓ_i = a_{i+1} − a_i` the intended charge is
  `min{K^A_{a_{i+1}, a_i}(y | y) − σℓ_i, ℓ_i}`, as in the projection analogue, Lemma 18. Lemma 21 requires the
  conditional direction bound, which the partition alone does not give; (C4), introduced in Section 4.1, supplies it in
  the application. The resulting estimate holds only at sufficiently large precision: with `A = ∅`, `σ = 1/2`, `r = 2` and
  `ε = 1/4`, a target near a minimum-complexity rational planar vector has a constant profile on `[1, 2]`, the single
  interval is `σ`-teal, the bad sum vanishes, and the conditional complexity is at least one, contradicting the bound.
- **Repair.** Use the indexed charge, assume (C4) and take `r` large.
- **Lean.** `fiedlerStull2408_lemma23_finite_counterexample` (without the global (C4)); the corrected statement is
  `fiedlerStull2408_lemma23`. Proved in Lean.

### 10.16 Lemma 25: a sufficiently large right endpoint [false as printed, for the all-scale reading]

For every absolute scale threshold there is a precision `r` and distinct points of lower and upper dimension `2`, with
`A = ∅`, satisfying (C2), retention and (C4) at `σ = 1/2`, such that for the least left endpoint `a < r` of a union of
yellow intervals ending at `r` the distance self-complexity at `r` and `⌈a⌉` is strictly below `(r − a)/2 − r/16`
(`fiedlerStull2408_lemma25_finite_counterexample`). The pin is fixed first and the target lies within `2^(−r)` of it, with
`K_n(y) ≥ 7n/4` for `r/2 ≤ n ≤ r` and `K_⌊r/2⌋(y) ≤ 9r/8` (`fiedlerStull2408_closePair_profile`); the earliest yellow suffix
starts below `3r/4` while the scalar zero program has bounded cost. The pair depends on `r`, so the eventual statement for
fixed data is not refuted: the printed lemma, which has no threshold, is false as an all-scale statement only. The corrected `fiedlerStull2408_lemma25` holds for a fixed oracle, pin, target, slope and error on
unions of doubling yellow intervals with sufficiently large real right endpoint, retention and (C4). This is the analogue of
entry 9.11. Proved in Lean.

### 10.17 Lemma 29: the chord domain [hypothesis]

Lemma 29 needs distinct chord endpoints and `2^(−r) ≤ |y − z| ≤ 1`, so both precisions are nonnegative.
The standalone no-advice forms are `fiedlerStull2408_lemma29` for strict subunit separation and
`fiedlerStull2408_lemma29_unit` for unit separation. The projection penalty is ordinary, not
`A`-relative. The shared refutation of the clipping convention is in section 9.12. Proved in Lean.

---

## 11. J. B. Fiedler and D. M. Stull, "Universal sets for projections" (arXiv:2411.16001v2)

### 11.1 Theorem 10: false as printed; repaired with a dimension hypothesis [false as printed, repaired]

- **Printed.** (§3) `K^A_r(x | p_e x, e) ≤ max{K^A_r(x) − r, (K^A_r(x) − t)/2, 0} + 10Cεr`, assuming only `t ≥ r/C` and
  `K^A_{s,r}(e | x) ≥ s − εr` for `s ≤ t`, with no hypothesis on `x`.
- **Problem.** Take `x` whose complexity function is flat (dimension 0) up to `T` and grows at rate 2 on `[T, 2T)`, with `e`
  random relative to `A` and `x` random relative to `A ⊕ e`. At `r = t = 2T`, `C = 1`, `ε = 1/100`, for infinitely many `T`,
  the left side is at least `T − O(log T)` and the right side at most `0.2T + o(T)`. Theorem 10 is not invoked elsewhere in the
  text, so the paper's other results do not rest on it. The theorem is credited to Stull's pinned-distance paper (Theorem 13
  there), where the hypothesis `dim(x) > 1` is present and the direction is random relative to `x` up to precision `t`
  (`K^x_s(e) ≥ s − C log s`); the print drops the dimension hypothesis.
- **Repair.** Assume `1 < dim^A(x)` (more precisely, a threshold `s₀` with `u + K^A_1(x) < K^A_u(x)` for all `u ≥ s₀`). Then
  for every `ε > 0`, `C ≥ 1` there is `N`, depending only on `A`, `x`, `ε`, `C`, such that for every unit `e`, every `r ≥ N` and
  every `t` with `r/C ≤ t ≤ r` and `K^A_{s,r}(e | x) ≥ s − εr` for `s ≤ t`:
  `K^A_r(x | p_e x, e) ≤ max{K^A_r(x) − r, (K^A_r(x) − t)/2, 0} + 60Cεr`. The constant 10 of the print is replaced by 60; the
  direction slack `εr` costs `4εr` per piece of a partition with at most `6⌈C⌉' + 2` pieces. The proof follows the partition
  argument of the source: a chain of yellow and teal pieces with non-yellow length at most `s₀` (the dimension hypothesis is used
  only here) or with green length at least `t`, then the score bound and the length bound on the chain
  (`excess ≤ K − r + non-yellow` and `excess ≤ r − non-yellow − green`), whose sum gives `(K − t)/2`.
  The refutation point has `K^∅_u(x) ≤ u` for arbitrarily large `u`, so it violates the hypothesis for every `s₀`. The hypothesis
  holds for every point with `dim^A(x) > 1`, hence for almost every point of the plane; the direction hypothesis is satisfiable
  at every point. The boundary case `dim^A(x) = 1` is not covered.
- **Lean.** Refutation `not_fiedlerStullTheoremTenPrinted`. Repair `fiedlerStullTheoremTen_ofGrowth`,
  `fiedlerStullTheoremTen_ofDimension`, with the conclusion `FiedlerStullTheoremTenBound`. Scope:
  `fiedlerStullTheoremTen_refutationPoint_no_growth`, `exists_growthThreshold_of_dimension`, `fiedlerStullTheoremTen_ae`,
  `exists_fiedlerStullTheoremTen_direction`. Proved in Lean.

### 11.2 Lemma 15: the fine-scale source term [false as printed]

- **Printed.** Let `A` be an oracle, `x, w ∈ ℝ²`, `e ∈ S¹` and `b` with `p_e x = p_e w` up to precision `b`, and `a = −log|x − w|`.
  Then `K_b^A(w) ≥ K_b^A(x) + K^A_{b−a,b}(e | x) + O(log b)`.
- **Problem.** Refuted even for exactly equal projections with a constant depending on all data, for large `b`. Take `A` the oracle
  encoding the origin (so `K_b^A(0) ≤ 2 log b + c`), `x` any point of effective dimension 2 relative to `A`, `w = 0`, `e` the unit
  normal to `x`. Then the printed bound would give `K_b^A(x) = O(log b)`, hence upper dimension 0 against lower dimension 2. The
  source complexity is written at the fine precision `b` instead of the separation precision `a`; points at distance `2^{−a}`
  agree only to precision `a`.
- **Repair.** Replace `K_b^A(x)` by `K_k^A(x)` with `k = ⌈a⌉`, `1 ≤ k ≤ b`, with the printed approximate hypothesis
  `|p_e w − p_e x| < 2^{−b}`.
- **Lean.** `fiedlerStull_lemma15_printed_false`;
  `fiedlerStull_lemma15_approximateProjection`. Proved in Lean.

### 11.3 Lemma 7(4): the cap-oracle clause [false as printed]

Same clause and repair as Stull's Lemma 11(iv), entry 6.3; Lean: `fiedlerStull_lemma7_uniformOracle`.

### 11.4 Proposition 6: the omitted argument does not transfer verbatim [gap]

The paper says Proposition 6 (for every `ε > 0`, a direction set of dimension `ε` that is Bourgain universal for sets with optimal
Hausdorff oracles) follows by an argument very similar to Theorem 26. Theorem 26 rests on Proposition 25, whose short regime uses
an unbounded number of blocks and therefore needs point retention with only logarithmic loss, which Theorem 26 obtains from Frostman
cores of an analytic set. An optimal Hausdorff oracle gives only retention with linear loss `δr`, and with an unbounded block count the
partition cost `4mδr` is not small. Repair: use the positive-`ε` direction family of Lemma 19 (erased blocks of bounded ratio
`K ≈ 1/ε`): fix a block count `M`, so the short regime costs `(4M + 9)δr` and the long regime `8Kr/M`; take `M` large, then `δ` small.
This is why `ε > 0` is needed. For the exact Hausdorff-dimension reading the unrestricted assertion
is false: `fiedlerStullPropositionSix_dimension_obstruction` rules out any planar set of dimension 3.
The circle restricts exact dimension to at most 1.
`fiedlerStullPropositionSix` gives lower box dimension at most `ε`;
`fiedlerStullPropositionSix_exact` gives Hausdorff and lower box dimension exactly `ε` for
`0 < ε ≤ 1`. Proved in Lean.

### 11.5 Proposition 4: proof omitted, notation undefined [gap]

Proposition 4 has no proof; the final remark of §5.2 says a nearly identical argument works because "Lemmas 11 and 12 only require
that the directions have complexity at least `sr`". Left to the reader: (1) the class `C_s` and the sets `D_{ε,s}(A)` are not
defined (read `C_s` as `dim_H E ≤ s`); (2) packing dimension `s` needs an upper bound for every direction of the set and a lower
bound, while the remark cites only the point-to-set principle (here: digits on a Beatty set of density `s` give the upper bound by
covering numbers; the masked-direction lemma and the point-to-set principle give the lower bound); (3) the universality step
reruns Proposition 20 / Theorem 21 (weakly regular) and Proposition 23 / Theorem 24 (AD regular) at slope `s`, which enters only
through the constant `1 + 2/(s − η)` in the long regime.

Lean: `fiedlerStullPropositionFour_ADRegular`, `fiedlerStullPropositionFour_weaklyRegular`; `fiedlerStullPropositionFour_weaklyRegular_exact`,
`fiedlerStullTheoremTwentyOne_exact`. Proved in Lean, for the reading of the undefined notation given above.

### 11.6 Proposition 20: the numerical loss [false as printed with precision `r`; true and vacuous with the printed fixed `s`]

- **Printed.** Hypothesis (3) (p. 19) uses a fixed real `s` as a precision index, and the dimension bound on p. 20
  contains a free `r`. The proof, and the application in Theorem 21, use precision `r` in (3) and a loss `25ε` in the
  dimension.
- **Problem.** Even this reading fails. Take `ε = 1/100`, `α = 201/200` and `s = 1/10000`, and erase the angle digits on
  `(a, 10000a]` at each printed cutoff `a`. Let `φ` be the masked angle and `φ_a` its first `a` digits. Let `u` be random
  relative to the direction, give the planar point first coordinate `u`, and in its second coordinate copy each sufficiently
  late block `(400a, 10000a]` of `u` with multiplier `−cot φ_a`, summing the contributions of the disjoint blocks. At
  precision `r` the first `r + O(1)` bits of `u` and the longest active angle prefix, of length at most `r/400 + O(1)`,
  describe the point; the first coordinate still costs `r − O(log r)` relative to the direction. These estimates give the
  dimension strip and eventual retention of `εr`. At each block endpoint `|φ − φ_a| ≤ 2^(−10000a)`, so the aligned block
  contributes only `O(2^(−10000a))` to the projection. Given the direction and the first `400a` bits of `u`, the projection
  is recovered to precision `10000a − O(1)`; its lower dimension is at most `1/25`, whereas the proposed bound is `3/4`.
- **Literal reading.** If (3) is read with the printed fixed `s` (the ball of radius `2^(−s)`), the left side is one
  finite number `M`, so (3) gives `K_r^A(x) ≤ M + εr` for large `r`; hence `Dim^A(x) ≤ ε`, with (1) `α ≤ 2ε`, and
  `min{α,1} − 25εr ≤ 0` for every positive integer `r`. The statement is then true, with no direction hypothesis, and
  vacuous as a claim about projections. It is not what the proof or Theorem 21 use.
- **Repair.** Let the source tolerance depend on the bound on the ratio of the end to the start of each block and on the
  target dimension. This suffices for the use in Theorem 21.
- **Lean.** `fiedlerStullPropositionTwenty_printedCoefficient_counterexample` constructs oracles `A`, `B`, a point `x` and a
  unit direction in the printed masked class, verifies the dimension strip and the eventual retention relative to the joined
  oracle, and proves the strict failure of the proposed coefficient at `ε = 1/100`.
  `fiedlerStullPropositionTwenty_dimension_strip` chooses a positive tolerance after the projection target and the ratio
  bound and before either oracle, the point or the direction, for the full dimension strip;
  `fiedlerStullPropositionTwenty_qualitative` and `fiedlerStullPropositionTwenty_slope` give the qualitative and slope
  forms. `fiedlerStullPropositionTwenty_constant_precision` (`Projections/FiedlerStullRetentionPrecision.lean`)
  proves the literal fixed-precision reading, for every positive integer `r`. Proved in Lean.


### 11.7 Lemma 14: threshold uniform in the additional oracle [slip; proved in the uniform oracle model]

- **Printed.** The two fibre hypotheses concern the fixed oracle B and sufficiently large b. The conclusion holds for every A:
  `K^{A,B}_{b,b,a}(x | e, x) ≤ K^{A,B}_{b,b,a}(p_e x | e, x) + (4(c₁+1)/σ + C₀) log b + K^B(η,c)`.
  The parameter list has a c versus c₁,c₂ discrepancy; take c₁,c₂ positive.
- **Scope.** The original separate-optimal-machine formalization chooses b₀ after A. In the paper's fixed universal
  oracle machine model, the two-stage decoder uses the joined oracle for the projection and only B for the fibre.
  Its overhead is uniform in A. The fibre hypotheses transfer to the fixed-B enumeration with additive machine
  constants absorbed by the spare logarithmic allowance.
- **Lean.** `fiedlerStullLemma14_uniformOracle`, using `lemma14_uniform_chain_separate`, proves the printed coefficient
  and chooses b₀ depending only on B, x, c₁, c₂ before A, uniformly in the direction, η, σ, and positive a ≤ b.
  C₀ depends only on the fixed B and x; the nonnegative parameter-description term is unnecessary.
  `fiedlerStullLemma14_printed` remains the separate-machine version. Proved in Lean in the uniform oracle model.

### 11.8 Lemma 17: the diagonal direction condition [false as printed]

- **Printed.** (p. 16) For sufficiently large `b`, a `(σ,c)`-teal interval
  `[a,b]` and `K^A_s(e | x) ≥ σs − c log b` for every `s ≤ b−a` imply
  `K^A_{b,b,b,a}(x | p_e x, e, x) ≤ (4c/σ) log b + 3(log b)^2`.
  Section 2.2 defines the single-subscript conditional complexity as `K^A_{s,s}`.
- **Problem.** Even with fixed `A,x,e,c` and `σ=1`, the literal condition permits
  arbitrarily large violations. Let `A` encode all finite rational line configurations
  and choose a unit direction of complexity at least `s−5` relative to `A`.
  At scales `a=3L+40`, `b=a+L`, the candidates are within `2^{−L}` of a
  rational anchor, on short segments whose slopes approximate the perpendicular
  direction. The anchor hides the slope from the coarse diagonal conditions.
  Conditional rank coding on each line gives the teal bound with logarithmic
  error. At least `2^{L−6}` separated candidates on one line share one valid
  projection, direction and coarse point condition. Counting short programs
  gives a candidate ball of fibre complexity greater than `L−7`, exceeding the
  printed logarithmic bound. Such balls exist in every open ball at arbitrarily
  large scales; the Baire category theorem fixes a single point for all scales.
- **Repair.** Replace `K^A_{s,s}(e | x)` by `K^A_{s,b}(e | x)`, as in
  Lemma 16 and the application in Lemma 11. The existing corrected theorem
  retains the numerical bound for `1 ≤ a ≤ b`.
- **Lean.** `not_fiedlerStullLemma17Printed` refutes the literal statement
  `FiedlerStullLemma17Printed`; `fiedlerStull_lemma17_finite` proves the
  mixed-precision repair. Proved in Lean.

### 11.9 Lemma 19: the deficit in condition (2) of `D_s(A)` [false as printed]

- **Printed.** (p. 18) `e ∈ D_s(A)` if (1) `K^A_r(e) ≥ r − c log r_n` for `r ≤ r_n` and (2) `K^A_r(e) ≥ r − ⌊(1 − s)/s⌋ r_n − c log r`
  for `⌊r_n/s⌋ ≤ r ≤ r_{n+1}`. Lemma 19: `D_s` has lower box dimension `s`, and for every countable sequence of oracles `A_i` some
  `e ∈ D_s` lies in every `D_s(A_i)`.
- **Problem.** The erased block of `d^s_θ` is `(r_n, ⌊r_n/s⌋]`, of length `⌊r_n/s⌋ − r_n`, and `K^A_{⌊r_n/s⌋}(e) ≈ r_n` for every
  `e ∈ D_s`. The printed deficit `⌊(1 − s)/s⌋ r_n` equals the block length only if `(1 − s)/s` is an integer. With
  `f = (1 − s)/s − ⌊(1 − s)/s⌋ > 0`, condition (2) at `r = ⌊r_n/s⌋` asks for `K^A_r(e) ≥ r_n(1 + f) − O(log r_n)`, which fails for every
  `e ∈ D_s` relative to an oracle that lists the covers of `D_s` at the scales `⌊r_n/s⌋` (`2^(r_n + 3)` balls at each scale, and a table
  oracle reads the entry from `r_n + 3` bits plus `O(log r_n)`). For `s = 2/5` the printed second sentence fails. The printed proof ends
  with `r − (n − 1) r_n − O(log r)`, the estimate of Lemma 18. The first sentence, the lower box dimension `s`, is true.
- **Repair.** Deficit `⌊r_n/s⌋ − r_n` in condition (2). For `s = 1/K` the two agree, and the printed statement holds.
- **Lean.** `fiedlerStull_lemma19_printed_false` gives an oracle `A` with no `e ∈ D_s` in `D_s(A)` (printed definition
  `FiedlerStullDsMember`); `not_fiedlerStull_lemma19_printed` is the failure of the printed second sentence for every `s` with
  `(1 − s)/s` not an integer, and `not_fiedlerStull_lemma19_printed_twoFifths` the case `s = 2/5`. The repaired second sentence
  (`FiedlerStullDsMemberRepaired`) is `fiedlerStull_lemma19_repaired`, with `HasLowerBoxDimension (fiedlerStullDs s) s`; the printed form for
  `s = 1/K` is `fiedlerStull_lemma19_reciprocal`; `fiedlerStullDs_lowerBox` gives the lower box and Hausdorff dimension `s`. The set `ML` is defined as printed (`FiedlerStullML`, `K^A_r(θ) ≥ r − c log r` for every `r`, relative to an oracle `A`), and `D_0`, `D_s` are the printed sets
  `fiedlerStullD0`, `fiedlerStullDs s`. Lemma 18 holds as printed: `fiedlerStull_lemma18`, and printed membership in `D_0(A)` implies the sparse direction profile used by Propositions 23 and 25 (`FiedlerStullD0Member.profile`). The second sentences of Theorems 21, 24, 26 hold
  for the printed sets: `fiedlerStullTheoremTwentyOne_printedSet` (all `0 < s < 1`, through the repaired profile),
  `fiedlerStullTheoremTwentyFour_printedSet`, `fiedlerStullTheoremTwentySix_printedSet`. Proved in Lean.

---

## 12. P. Cholak, M. Csörnyei, N. Lutz, P. Lutz, E. Mayordomo and D. M. Stull, "Algorithmic information bounds for distances and orthogonal projections" (arXiv:2509.05211v2)


### 12.1 Theorem 3: false as printed [false as printed]

- **Printed.** §4, (15)–(16), p. 7 (MFCS version §4, (13)–(14)): the retention estimate for pinned distances.
- **Problem.** Take the empty oracle, the rational pin `y = (0, 0)`, a Martin-Löf random real `p ∈ (0, 2^{−8})`, and
  `x = (√(1 − p²), p)`. Then `x ≠ y`, the direction `e_{y,x}` is `x`, and the pinned distance is the rational number 1, so
  `K^y_{r,1}(1 | 1) = O(1)` uniformly in `r`. The point `x` has `dim^y(e_{y,x}) = 1`, the retention hypothesis
  `K^y_r(x) ≥ K_r(x) − δr` holds for large `r` with `δ = 1/100 < ε/6`, `ε = 1/8`, and `K_{r,1}(x | x) ≥ K_r(x) − O(1) ≥ r − O(log r)`.
  The printed conclusion would demand `K^y_{r,1}(1 | 1) ≥ 3r/8 − O(log r)`. The paper's incidence argument also fails here: its
  candidate-centre set has size `r^{O(1)}`, so the density parameter `α²|V|/4 < 1`, while reflexivity of the near-neighbour relation
  forces count `≥ 1`. The example does not refute Theorem 11 (the pin and direction fail its (C1)–(C2)) and does not touch Theorem 4.
- **Repair.** Keep the conclusion and the retention premise, and replace the loss budget by
  `0 < δ < (ε/6) · min{dim^A(b), dim^{(A,b)}(e_{(b,a)})}`. Non-computability of the pin or of the direction alone does not suffice
  (a second example places the pin's complexity at rate `c < δ` and keeps the direction dimension 1). The printed statement holds
  whenever the pin also satisfies `6δ/ε < dim^A(y)`. Under the repair, estimate (36) in Theorem 11 is recovered with the printed
  (C1)–(C3).
- **Lean.** `Cholak.cholak_theorem3_origin_counterexample` refutes
  `Cholak.Theorem3` with the origin as pin; the repaired estimate `Cholak.Theorem3Repaired` is proved as
  `Cholak.cholak_theorem3_repaired`; the one-scale trichotomy is `Cholak.theorem3_scale`; `Cholak.cholak_theorem3_of_pin_dimension`. Proved in Lean.

### 12.2 Theorem 13: the oracle-order step [gap]

- **Printed.** (p. 19, then p. 20) The proof fixes `A` and a direction `e` with `dim^A(e) > η`, chooses a Hausdorff oracle `B` for
  the projection `p_e E`, and applies Theorem 4 over `A ⊕ B`.
- **Problem.** `B` may compute `e`, and a Hausdorff oracle stays optimal under extension, so the needed direction dimension relative
  to `A ⊕ B` can be zero. This is a gap in the proof, not a counterexample.
- **Repair.** Apply Theorem 4 over `A` alone with the exact direction oracle, then move to `A ⊕ e ⊕ B` by a finite-precision transfer
  of the retention premise and the chain rule, with `ε`, `δ` below the exceptional gap.
- **Lean.** `Cholak.theorem13_of_theorem4`; unconditional
  `Cholak.cholak_theorem13`. Proved in Lean.

### 12.3 Lemma 1: false for empty families [false as printed]

Lemma 1 (§3, p. 6) asks for an ordered pair `u, v` with strictly more than `α²|X|/2` separated common incidences. With `V = ∅` the
hypotheses hold vacuously and no pair exists; with `X = ∅` the strict inequality `0 < 0` fails. The proof divides by `|X|` and cancels
`|V|²|X|`. Repair: assume `X` and `V` nonempty. Lean: `Cholak.lemma1`, through
`exists_separated_incidence_pair`. The printed implication, with no nonemptiness hypotheses and `0 < α < 1/2`, is
`Cholak.Lemma1Printed`; `Cholak.lemma1_printed_false` refutes it with one point and no vertices. Proved in Lean.

### 12.4 Lemma 2: the centre of a thick annulus [hypothesis]

Lemma 2 (p. 7) allows every `ε > 0`. Take both centres at the origin, both radii `1` and `ε = 2`. The origin lies in both
open neighbourhoods, and the radial direction from the origin to itself is undefined; extending it by the zero vector
projects the origin to itself, outside every arc on the unit circle. With the printed normalization the cover is meaningful
off the first centre. For `ε ≤ ρ₁` the open first annulus already excludes that centre; for all `ε > 0` one may instead assign
any fixed unit direction there (in the example the prescribed arc length is the whole circumference, so the full circle counts
as an arc at that endpoint). Lean: `Cholak.cholak_lemma2` (the 32-arc cover) and `Cholak.cholak_lemma2_zero_direction_counterexample`.
Proved in Lean.

### 12.5 Lemma 5(iv): the removal debit needs the positive part [false as printed]

- **Printed.** In Lemma 5(iv) (p. 15), where the oracle `D` appears on the right, the debit for removing `D` is printed as
  `K_r(z) − ηr` (see entry 6.3).
- **Problem.** Take `z = u = w = (0, 0)`, `t = r` and `η = 1`. The fixed rational origin has bounded complexity, and
  clause (ii) bounds its capped conditional complexity by its ordinary conditional complexity plus `O(log r)`; together the
  two printed clauses would imply `r ≤ O(log r)`.
- **Repair.** Replace the debit by `max{0, K_r(z) − ηr}`, which gives the oracle-removal inequality for all cap heights. The
  oracle constants must be chosen before the moving cap parameters `η` and `r`; the finite-advice construction uses the empty
  word when the fine grid is already below the cap, and otherwise a shortest conditional program for the fine grid given the
  threshold grid, with a fixed tie rule.
- **Lean.** `Cholak.cholak_lemma5` proves the four clauses; `Cholak.cholak_lemma5_printed_fourth_false` is the origin counterexample.
  Proved in Lean.

### 12.6 Observation 6 and Lemma 8: domains for the chord [hypothesis]

Observation 6 (p. 15) uses three normalized vectors. A zero radius makes the first undefined; a zero chord makes the second
undefined and the strict inequality in (2) false even when the radius is positive; antipodal endpoints place the midpoint at
the centre. For `x = (0, 0)` and `y = z = (1, 0)` both radial directions in (2) are defined and equal, giving `0 < 0`. Part (2)
needs a nonzero chord with noncentral midpoint; the projection identity (1) needs only a positive radius. Lemma 8 (p. 16) uses
`t = −log₂|y − z|` as an integer precision as well as `r − t`; a zero chord makes the logarithm undefined, and distances above
one or below `2^(−r)` can put one of the two precisions outside its intended domain. Use `2^(−r) ≤ |y − z| ≤ 1` and the unique
nonnegative integer `k` with `2^(−(k+1)) < |y − z| ≤ 2^(−k)`; the conclusion then uses `k` and `r − k`. At `|y − z| = 1`, `k = 0` and a
quarter-turn of the unit chord gives the required normal direction directly. Lean: `cholak_observation6_projection`,
`cholak_observation6` and `cholak_observation6_zero_chord`; `Cholak.cholak_lemma8` covers the full interval and the empty-oracle
projection term. Proved in Lean.

### 12.7 Lemma 10 and the long-chord use of (34); Theorems 11 and 12 [gap]

On p. 17 the line encoded by `(pₑx, e)` has normal `e` and passes through `x`; the paper describes it as parallel to `e`.
Under the printed hypothesis `d = dim^A(x) ≤ 1` the middle branch `(d + σt/r)/2` is the minimum in (34), since
`σt/r ≤ d ≤ 1`; Theorem 11 also uses pins with `d > 1`, and in that range `σ ≤ 1`, `σ < d` and `t ≤ r` still imply that each of
the three branches dominates `σ(1 + t/r)/2`. The fixed-line asymptotic theorem quoted there does not give a common cutoff for the
chord directions in Theorem 11: the bounded slope and intercept estimate has the cutoff before the line and admits a finite mesh
of truncated exponents. In the last use of Lemma 9 on p. 18 the decoder loss is `3εr/σ`; taking the auxiliary `ε` small after fixing
`σ` absorbs it in the dimension limit. Lemma 9 itself repeats Fiedler–Stull's Lemma 20; see entry 10.6 for the
all-scale fixed-error theorem `fiedlerStull_lemma20` and the remaining strict uniformity issue. The scale-ratio condition in the PDF is `r/C ≤ t < r`, so `C` is positive.
Lean: the bounded-chart estimate is `Cholak.cholak_lemma10_line_grid` (using `renWangIncidence`); the Euclidean estimate
`Cholak.cholak_lemma10_uniform` chooses its cutoff before the direction and both precisions, and its specialization `Cholak.cholak_lemma10`
gives the printed bound; the long-chord application is `Cholak.cholak_long_chord_of_projection`. Theorems 11 and 12 (the `3s/4`
pinned-distance bounds) are then proved: `Cholak.cholak_theorem11` and `Cholak.cholak_theorem12`. Proved in Lean.

---

## 13. M. Csörnyei and D. M. Stull, "Improved bounds for radial projections in the plane" (arXiv:2508.18228v4)

Both clauses of Theorem 1.3, as printed in the body (p. 2, (1)–(2)), are
proved for Borel sets with no extra hypothesis: `csornyeiStull_theorem13_noncollinear`, `csornyeiStull_theorem13_collinear`.
The printed Theorems 1.1 and 1.2 (Orponen–Shmerkin–Wang) are proved as printed: `csornyeiStull_theorem11`, `csornyeiStull_theorem12`.

### 13.1 Abstract, Lemma 4.1 and proof-level repairs [false as printed, gap]

- (1) The abstract states the bound for `X` and `Y` "not contained in the same line" while keeping `dim_H Y` on the right; this is
  false: `X = [0,1] × {0}`, `Y = [2,3] × {0} ∪ {(0,1)}` gives radial projections of `Y` from `X` with at most two points. The
  two-clause Theorem 1.3 of the body is not refuted, and is the repaired statement: `csornyeiStull_theorem13_noncollinear` (clause (1), `X`
  and `Y` not contained in a common line) and `csornyeiStull_theorem13_collinear` (clause (2)), both in
  `EffectiveDimension.Projections.CsornyeiStullTheorem13`, proved in Lean for Borel sets with no extra hypothesis. The refutation of the abstract's
  one-clause claim is on paper only; there is no Lean declaration for it.
- (2) Lemma 4.1 (pp. 9–10) admits `σ_Y < 0` and a zero-dimensional target; `X = [0,1]²`, `Y = {(2, 0)}` refutes (C2). Repair: strictly
  positive and separated exponents, with the zero-dimensional target handled at the headline.
- (3) Frostman measures at exactly the Hausdorff dimension of an arbitrary compact set need not exist (a Cantor set with digits fixed
  at square positions); repair with strict subcritical exponents.
- (4) Measure computability must be uniform over cells and accuracy.
- (5) Empty finite windows for `ε > 1`, precision zero, and the unbound direction `e` in Theorem 3.7.
- (6) The mixed-scale loss `O(L(m) + L(n))` in (18), strict endpoints in Theorem 3.5, and the coefficient of `O(εn)`.
- (7) A common tube cardinality `M` for Theorem 2.1 and uniform enumeration.
- (8) The radial map is undefined at the pin; use the image of `Y ∖ {x}`.

**Lean.** Items 2 and 3: `radial_analytic_subcritical`, `radial_analytic`. Item 5: `lineIncidence_precision_T37` (no direction).
Item 6: `radial_window_elimination`. Item 7: `lineIncidence_count`. Item 8: `pinnedRadialDirection x '' (Y ∖ {x})` throughout.
Item 4 is avoided by `probabilityMeasureRetention_allOracles`. The statements were checked against the printed text; the repaired route is proved in Lean.

The square and singleton witness of item 2 is formalized. `CsornyeiStullLemmaFourOnePrinted` states the printed lemma and
`csornyeiStull_lemma4_1_counterexample` refutes it; `csornyeiStull_square_singleton_hypotheses` and
`csornyeiStull_square_singleton_zero_dimensions` verify that the critical Frostman exponents are `2` and `0`, the
thresholds `1` and `−1`, the supports are the actual ones and a common admissible oracle exists, and that every radial
direction and admissible joining chart has zero lower dimension relative to `(A, x)`. The corrected positive-exponent form at
the prescribed oracle is `csornyeiStull_goodPins_fixedOracle`: for positive Frostman exponents `t_X, t_Y`, compact carrying
sets, strict thresholds below the exponents and no common full-mass line, it gives good pins of dimension at least `t_X` at the
original `A`, with a positive-dimensional joining chart as well as the radial conditions. Almost-sure retention from uniformly
`A`-computable dyadic masses, for each fixed additional oracle, is `cs_dyadicMeasure_retention_ae`.
The same witness refutes the simultaneous positive-dimensional-line existential of Theorem 4.3
in `csornyeiStull_theorem4_3_counterexample`, not the individual inequalities. Proved in Lean.

### 13.2 Equation (8): the radial point-to-set step [gap]

The proof of Theorem 1.3 bounds `dim_H π_x(Y ∖ {x})` from below through the effective point-to-set principle for the radial image
(p. 6, (8)), which needs the radial image of compact annular pieces to be effectively compact relative to `A ⊕ x` and the radial map to
be effectively uniformly continuous on them. Neither is proved. Only the lower bound `dim_H π_x(Y ∖ {x}) ≥ d^J(ℓ)` for the joining line
`ℓ` is used. Repair: choose, after the pin, a Hausdorff oracle `H_x` for the set of joining-line parameters, fold it into
`J = (B ⊕ H_x) ⊕ x`, and compare the line set with the radial image classically. Lean: `exists_radialLineHausdorffOracle`,
`exists_radial_good_pair`, `radial_frostman_bound`. Proved in Lean.

### 13.3 Theorem 4.3, (LI1): the proof applies (C3) to the pin [gap]

The proof of (LI1) (pp. 10–11, (15)) uses `K_m(x) ≈ K_{m,n}(x | y)` and attributes it to (C3), but (C3) is stated for the target:
`K^{A,x}_n(y) ≥ K^A_n(y) − O(L(n))`. The reciprocal statement needs symmetry of information at mixed precisions. Repair: derive (LI1)
from the independence of the target from the pin at the fine precision, `K_n(y) ≤ K_{n,n}(y | x) + O(log n)`. Lean:
`lineInformation_first`, `oracleRetention_conditional`. The full simultaneous existential is refuted
by `csornyeiStull_theorem4_3_counterexample`; `csornyeiStull_theorem4_3_fixedOracle` supplies the same
pin, target, positive-dimensional joining line and both inequalities in the corrected Frostman setting
with a prescribed measure-computing oracle. Proved in Lean.

### 13.4 Theorem 3.5: an unstated advice-uniform form of Proposition 3.4 [gap]

Proposition 3.4 (p. 7) extracts a nonconcentrated subfamily from an enumerable family of point cells, with loss `|w|` for the advice. The
proof of Theorem 3.5 (p. 8) applies it also to the tube family in the dual parameter plane, with the line as unknown and the point data
as advice, and to finite windows (Proposition 3.6). That conditional, advice-uniform form is announced on p. 9 but not stated. Repair:
the conditional finite-window profile with constants uniform in the window fraction and the advice charged in the condition. Lean:
`dyadic_finite_window_complexity_profile_conditional_uniform`, used by `lineIncidence_complexity_gain`. Proved in Lean.
The library states Proposition 3.6 in a uniform form: `dyadic_finite_window_complexity_profile_uniform` chooses `C > 0` and
`c ≥ 0` for fixed `A`, `z` and an enumerable family before `θ ∈ (0, 1]`, so that only the scale threshold depends on `θ`; for a
normalized enumerated family containing the actual cell it produces a retained subfamily with nonconcentration factor
`2^(Cθn + |w| − tm)` and cardinality at least `2^(K_A(cell) − c log₂(n+2) − |w|)`. The logarithmic cardinality loss is
independent of `θ`, which is stronger than the printed `cθ⁻¹ log n` allowance. This is not a printed falsehood.

### 13.5 Theorem 3.7, equation (14): the fixed window and the linear loss [gap]

- **Printed.** The hypothesis of Theorem 3.7 (p. 9) controls the minimum conditional complexity rate over the precisions
  between `εn` and `n`. The conclusion charges an absolute constant times `εn`, plus a logarithmic term whose constant may
  depend on `ε`, `s` and `t`. As in 13.1(5), `e` is a direction of the incident line and the window is nonempty.
- **Problem.** Applying Proposition 3.6 at a cutoff `θ` gives nonconcentration constant `2^(O(θn))`. To apply Theorem 2.1
  at a requested exponent loss `λ`, this constant must be at most `2^(η(λ, s, t)n)`; the theorem gives a positive `η` without a
  lower bound proportional to `λ`, so the argument can choose `θ` only after `λ`. A lower complexity bound known only for
  `m ≥ εn` need not extend to the additional precisions `θn ≤ m < εn`, and the proof following (14) refers to the proof of
  Theorem 3.5 and supplies no estimate for them.
- **Repair.** Prove the fixed-cutoff form directly. For a pin of effective lower dimension above `t` and an incident line, in
  either chart and either orientation, an eventual conditional rate `s` for the direction on the window `εn ≤ m ≤ n` gives the
  line information gain `(Φ(t, s) − 16ε)n`, with `Φ(t, s) = min{t, (s + t)/2, 1}`; the cutoff in the conclusion is the same `ε`
  as in the hypothesis, the linear loss has the absolute constant `16`, and the base oracle is unchanged. The proof rests on a
  point-robust form of Ren–Wang Theorem 4.1: an arbitrary point concentration constant is paid with coefficient one on the
  logarithmic scale, while the tube tolerance and the precision threshold are chosen independently of it, so the
  nonconcentration constant `2^(O(εn))` from Proposition 3.6 costs `O(εn)`. Theorem 1.3 does not depend on this point.
- **Lean.** `csornyeiStull_theorem37_fixedWindow` (the fixed-cutoff form above) with `rw_point_robust`;
  `lineIncidence_precision_T37_graph` (the two-parameter estimate in any fixed slope-intercept graph);
  `csornyeiStull_theorem2_1` and `csornyeiStull_theorem2_1_bounded` (the incidence estimate in the unit chart and in every
  fixed bounded chart, with `η` independent of the chart size and fibre comparison constants); `csornyeiStull_theorem3_5`
  (both coordinate charts, the physical point supplying the relative oracle); `csornyeiStull_theorem3_7` (the oriented unit
  direction in the window hypothesis and the full line in the conclusion, in either chart and orientation; for each requested
  loss `ε` it supplies a cutoff `θ > 0` for the precisions `θn ≤ m ≤ n`). Proved in Lean.

### 13.6 Theorem 5.3: the global dyadic grid [remark]

- **Printed.** Section 2.1 (pp. 3–4) defines the grid in the unit square, Definition (5) refers to bounded sets in Euclidean
  space, and Theorem 5.3 (pp. 13–14) names two subsets of the plane.
- **Scope.** Section 2.1 assumes without loss of generality that the sets lie in `[0,1]²` and defines the grid there, so
  Theorem 5.3 as printed is not refuted; the example below concerns a natural generalization.
- **Problem.** Extending the grid to the whole plane while allowing arbitrary separation makes the assertion false, even when
  each input has diameter at most two. For `N = 2ⁿ`, take as each set `N` points in a vertical column, spaced eight units apart,
  with the two columns separated horizontally by `32N²`, uniform atoms, `s = t = c = σ = 1` and the full product relation
  (Borel, mass one). Its sections satisfy the estimate even for infinite strips of half-width `r` through the pin, yet all
  directions lie in one open `δ`-ball, so every subset fails (5) for `τ > ε`. An example with bounded-diameter inputs that also
  works for uniform area on the occupied cells: for small dyadic `δ`, take the half-open squares `[0,1)²` and
  `(δ⁻², 0) + [0,1)²` with `s = t = 2`, `c = σ = 1` and the full product relation; every direction from a pin in the first
  square to the second lies within `2δ²` of `(1, 0)`, so every nonempty subset of the radial image has its whole occupied-cell
  count in one radius-`δ` ball, and (5) would require `1 ≤ δ^(τ−ε)`. This area example is checked by hand.
- **Repair.** Place both sets in one fixed unit square, use the ambient dyadic grid for the direction set, and specify how the
  probabilities on occupied cells are realized in the plane: one representative atom per occupied cell, or normalized Lebesgue
  measure on the union of the occupied cells. The selected pin must lie in the first set and the direction map is evaluated on
  the second set with the pin removed. The counterexample concerns the global-grid extension only.
- **Lean.** `exists_dyadic_radial_separation_probability_counterexample` (failure at every depth `n > 0`);
  `not_discreteRadialProjection_global_loss` (for every fixed nonnegative constant `C` some `ε > 0` gives failure at
  `τ = 1 − Cε`, for every `η > 0` and every positive dyadic depth); and `csornyeiStull_discrete_radial`, which proves the
  normalized statement, with exponent loss `ε`, for all positive `s` and `t`, with one pin and one finite direction set for
  all the displayed exponents. Proved in Lean (the area example argued on paper).

---

## 14. W. O'Regan, P. Shmerkin and H. Wang, "Simple proofs of discretised projection theorems" (arXiv:2511.21656v1)

Page numbers are not given because the items were
read from the arXiv text; the item label is the locator.

### 14.1 Theorem 1.1: one parameter for summands and factors [remark]

For a `(κ, C)`-measure `μ` the conclusion is stated with a single `N`, giving `|N·K^N − N·K^N| ≳ 1`.
Iteration gives two independent parameters `M` and `P`; the final passage to one parameter needs a padding
argument, not literal monotonicity in the product exponent. Let `q = M + 1` and `N = q + P`.
The ball bound gives a uniform lower bound on the diameter, hence a point `a ∈ K` with
`|a| ≥ (2C)^(-1/κ)/4 > 0`. Multiplication by `a^q` pads every product to exponent `N`; adding
identical summands to the two sums pads their counts to `N`. The resulting scaled inclusion
gives a uniform positive lower bound on `|N·K^N − N·K^N|`. No additional hypothesis is required.
Lean: `sumProduct_expansion` (two independent parameters), `sumProduct_expansion_single_parameter`
(the printed conclusion, in fact for all `κ, C > 0`). Proved in Lean as printed.

### 14.2 Theorem 2.8 cited in the wrong direction [false as printed]

Theorem 2.8 (Marstrand, from Mattila 2015, Theorem 4.3) asserts the sphere integral upper bound
`∫ |π_θ spt μ| dσ(θ) ≲_d 1/I₁(μ)` for Borel probability measures of finite 1-energy.
This is false already in the plane. For `0 < r ≤ 1`, take the equal mixture of normalized Lebesgue measures on the
concentric disks of radii `r` and `1`. Each measure has finite Euclidean 1-energy, at least `1/(8r)`, while all
unit-direction projections of its support have length `2`. Hence no dimension-only upper-bound constant exists.
Theorem 1.1 and Proposition 4.1 instead need a lower bound on projection length in suitable directions;
Theorem 1.1 needs a direction in `[1/2, 1]ⁿ`, not on the sphere.
- **Lean.** `marstrandDiskMixture`, `not_sphereMarstrand_upper_bound` (the printed sphere upper bound refuted for
  Borel probabilities of finite Euclidean 1-energy in dimension two, with the actual surface measure);
  `exists_dirCube_le_volume_image` (the corrected existential lower bound over the cube for compactly supported
  probability measures of finite 1-energy in the sup metric). Refutation and cube lower bound proved in Lean.

### 14.3 Lemma 3.2: the Blichfeldt step is not needed [remark]

A one-parameter lattice family `(k, p_k, 0, …)`, `p_k` the nearest integer to `−v₀k/v₁`, with a pigeonhole on measure, gives the same conclusion:
`le_volume_dirProj_tail_prodDiff`, `exists_translate_overlap`.

### 14.4 Proposition 4.1: the case `w = 1` of the final pigeonhole [gap; proposition proved as printed]

After (4.1) the proof bounds `|t⁻¹A − yA|` (`y = w₁⋯w_N`) by a product over `w ∈ {1, w₁, …, w_N}` and picks `w` with `|t⁻¹A − wA|` large. For
`w = 1` it asserts `|t⁻¹A − w₁A| ≳ |w₁A|^{1/2} |t⁻¹A − A|^{1/2}` "by Corollary 2.3"; Corollary 2.3 bounds `|X − X|` and `|X + X|`, not
`|X − Z|` for `X ≠ Z`. The case `w = w_j` is not concluded, and the displayed factor `δ^{cN}` should be `δ^{−cN}`. Repair: work with ratios `w'/w`
of support points; Ruzsa's triangle inequality with middle set `−A` turns `|A + xA|, |A + x'A| ≤ γ|A|` into `|A − (x'/x)A| ≲ γ²|A|/x`, so no
anchor `w = 1` is needed. The ratio-set estimate permits an arbitrary positive scale `s`; taking `s = t` after dilation by `t`
and restricting the parameter measure away from zero gives the printed mixed-set conclusion for every `t > δ^c`.
In fact the proof works with Frostman constant 2 in place of 1, and with `0 < |A| ≤ δ^{1−σ}` in place of equality.
The printed constant 1, with the stated ball-radius convention, admits no probability measure on `[0,1]` when `κ > 0`:
an interior support point has a ball of radius less than 1 carrying full mass, while the Frostman condition excludes atoms.
The stronger version does not rely on this vacuity. Lean: `mixed_ring_expansion_printed`, `mixed_ring_expansion_delta`,
`ring_expansion_ratioSet_estimate`, `ring_expansion_quant`, `ring_expansion_delta`. Proved as printed in Lean; the stronger
version is also proved.

### 14.5 Theorem 1.2: hypotheses [false as printed; corrected theorem proved]

Theorem 1.2 assumes `0 < κ ≤ σ < 1`, a `(δ, κ, δ^{−ε})`-set `A` with `|A| ≤ δ^{1−σ}`, and a `(κ, δ^{−ε})`-measure on `[0,1]`, and concludes
`|A + xA| > δ^{−c}|A|` for some `x ∈ spt μ`. (a) An empty union of `δ`-balls satisfies the hypotheses and fails the conclusion, so `A` must
be nonempty. For a counterexample with admissible measure, fix `κ = σ = 1/2` and take Lebesgue probability on `[0,1]`.
Its ball masses are at most `min(2r,1) ≤ 2r^(1/2)`; for any proposed positive `ε, δ₀` take `0 < δ < δ₀` with
`δ^(−ε) ≥ 2`. Then `A = ∅` satisfies the set hypotheses, but the required inequality is `0 > 0` for every support point.
(b) `κ ≤ σ` is not used. (c) The localisation at an interval `I₀` needs the case `y = −x₀` (which needs a lower bound on `x₀`), `x₀ = 0` is
not treated, and "(4.2)" is not displayed. Repair: centre the heavy ball at a support point and choose the frame `y ↦ ±(y − p)/R` so that every needed
dilate is a sum of at most three controlled dilates.
Lean: `osw_thm12_empty_instance`, `osw_thm12_printed_false` (`¬ OSWTheorem12Printed`).
The printed assertion is refuted in Lean; the nonempty correction is proved by
`ring_expansion_delta`, with `exists_heavy_ball` and `exists_frame`.

### 14.6 Further items in Sections 2, 4, 5 [gap; Corollary 2.4 false as printed, proved with denominator `|X|_δ |Y|_δ`; Lemma 2.7 false as printed; Proposition 5.2 false only for the empty union, proved for nonempty `E`; Theorem 1.3 proved as printed]

Corollary 2.4 is false with the printed denominator. Let X consist of the n-digit base-seven words on {0,1,3}.
Put m = 7^n, L = m·6^n, and let Y be the union of the integer interval [0,L) and the translates X − im
for 0 ≤ i < m. There are at most 6^n sums of two words and exactly 7^n differences, whose range has width m−1.
Thus |Y| ≥ L, |X+Y| ≤ 3L, and |X−Y| ≥ m², giving
|X−Y||Y|²/|X+Y|³ ≥ (7/6)^n/27. At scale one the integer-cell counts are exactly these cardinalities;
radius-one covering counts are comparable by uniform constants. The triangle inequality and Corollary 2.3
instead give the denominator |X|_δ |Y|_δ, which suffices for sets of comparable size.
Lean: `osw_corollary24_printed_false` (negates the existence of a positive real uniform constant
for nonempty bounded real sets and 0 < δ ≤ 1, with the project’s integer-cell counts).
Corrected corollary, proved in Lean: `osw_corollary24_sub_le_add_cube` states
`|X−Y|_δ |X|_δ |Y|_δ ≤ 256 |X+Y|_δ³` for all bounded `X, Y` and `δ > 0`
(`Geometry/DeltaSumDifferenceInequality.lean`). It follows the printed route: the triangle inequality
`deltaCount_ruzsa_triangle` with `Z = −X` (so that `X − Z = X + X` and `Z − Y = −(X+Y)`, reflection costing a factor 2 in `deltaCount_neg_le`),
then Corollary 2.3 (`deltaCount_add_self_le`). It differs from the print only in the denominator, `|X|_δ |Y|_δ` in place of `|Y|_δ²`.
`osw_corollary24_of_comparable` gives the printed shape `|X−Y|_δ |Y|_δ² ≤ 256 K |X+Y|_δ³` when `|Y|_δ ≤ K |X|_δ`;
the counterexample above has `|Y|_δ` exponentially larger than `|X|_δ`, so it is excluded.

Theorem 2.9 (Kaufman) needs the energy exponent strictly below the Frostman
exponent, while Proposition 5.2 applies it with equal exponents. In Proposition 4.1 the intermediate bound `t ≥ δ^{(1−σ)/4}` is compatible with the printed `t > δ^c` by choosing
`c ≤ (1−σ)/4`; the gap is in the final case analysis (see §14.4). Theorem 1.2's proof applies Proposition 4.1 with mismatched exponents. Lemma 5.1's proof writes `1_{A×A}` for `1_{A+xA}`.
The Plünnecke step does not state its sets and expansion bound `α_i` (`deltaCount_sum_le` takes one `α` for all summands, which is how both uses need it).

In Proposition 5.2:

- **Nonemptiness.** The printed definition of a `(δ, β, K)`-set allows the empty finite union of radius-δ balls.
  For α = β = κ = 1, normalized angular Lebesgue measure on the unit circle satisfies the Frostman hypothesis for all sufficiently small δ.
  Taking E = ∅ then gives F = ∅ for every F ⊆ E, contradicting the strict requirement `|F| > δ^(Cη)|E|`.
  Lean: `osw_prop52_empty_instance`, `osw_prop52_printed_false` (`¬ OSWProposition52Printed`).
  The corrected cell proposition `robust_projection_step` explicitly assumes a nonempty cell family.
  This obstruction does not refute Theorem 1.3, whose conclusion for E = ∅ is vacuous.
  With `E` nonempty the printed statement is true, with the universal constant `C = 1`, the same quantifier order and
  the closed-ball convention: `osw_prop52_nonempty` (`OSWProposition52PrintedNonempty`, `Geometry/RobustProjectionPrintedProp52.lean`).
  It is deduced from the printed Theorem 1.3 below by taking `F = E` (`|F| = |E| > δ^{η}|E|`); a union of `δ`-balls has projection of area
  at least `δ/6` times its `δ`-covering number (`ofReal_mul_covering_le`), and its covering number is at least `|E|/(4δ²)`, so the covering-number conclusion gives
  the area conclusion with `η/2` (`prop52_of_covering`).
- **Kaufman and Markov.** `I_{(κ+β)/2}(μ_E) ≲ δ^{−ε}` with Theorem 2.9 and Markov are said to give `ν(Θ_bad) ≲ δ^{2ε}` for
  `Θ_bad = {θ : I_κ(π_θ μ_E) > δ^{−3ε}}`; but Theorem 2.9 needs `κ < α`, and `∫ I dν ≲ δ^{−2ε}` with threshold `δ^{−3ε}` gives `δ^{ε}` only.
  Repair: `I_{κ/2}` and threshold `δ^{−4ε}`.
- **Application of Theorem 1.2.** Step (k) applies it "to `B₂` and `ν'`" and concludes `|B₁ + xB₁| > δ^{−c}|B₁|`; it must be applied to `B₁`, with hypotheses
  (`|B₁| ≤ δ^{1−σ}`, `B₁` a union of `δ`-balls, `ν'` supported on `[0,1]`) checked, the parameter `x` identified with a direction in `Θ'_bad`, and the final
  display's extra `|E|^{1/2}` removed. Repair: parametrise directions by `p_t(x, y) = x + ty` and treat `x ∈ [0,1]`, `x > 1`, `x < 0` separately.
- **Lemma 2.7 [false as printed].** The asserted `(δ, s/2, O_d(KL))`-set must be contained in `spt μ` and leave mass `≲_s 1/L` outside it.
  Take `d = 1`, `δ = s = 1/2`, and `μ = 2 · Lebesgue|[0,1/2]`. Its ball masses are at most `4r`, so its `1/2`-energy is finite.
  No radius-`1/2` ball fits inside its support; every admissible output set is empty and leaves mass one outside, for arbitrarily large `L`.
  The proof also bounds `μ`-mass rather than the required Lebesgue measure. The corrected bounded-line result keeps one dyadic band of positive-mass mesh cells,
  with mass at least `1/(4J)` for the logarithmic band count `J`, and drops literal support containment.
  Lean: `oswLemma27PrintedOneDimensional`, `osw_lemma27_interval_counterexample`, `osw_lemma27_printed_false`;
  corrected statements: `exists_cell_piece`, `exists_line_piece`.
- **Theorem 1.3 from Proposition 5.2.** The deduction takes thresholds with which `G` can lie in the uncovered part, and arbitrary `G` are not reduced to unions of
  `δ`-balls. Repair: uncovered part `≤ δ^{2ε}|E|`, and replace `G` by the union `G⁺` of grid cells meeting it.
  Lean: Theorem 1.3 is proved as printed, `osw_theorem13_printed` (`OSWTheorem13Printed`, `Geometry/RobustProjectionPrinted.lean`): real closed `δ`-balls, circle measure `μ` with
  `spt μ ⊆ S¹` and `μ(B(x, r)) ≤ δ^{-ε} r^κ`, `E ⊆ B(0, δ^{-ε})` a `(δ, β, δ^{-ε})`-set of area `≤ δ^{2-α}`, arbitrary (not necessarily measurable) `G ⊆ E` with
  `|G| > δ^ε |E|`, `δ`-covering numbers `|·|_δ` by closed balls, and `|π_θ(G)|_δ > δ^{-η} |E|_δ^{1/2}`. The proof does not use the real-set exhaustion: it applies the cell theorem
  `robust_projection` to the squares of side `δ/2` occupied by the centres of `E` (one centre per square, not all squares meeting `E`), dilated into the unit square
  (`cellHyps_ballUnion`), to the two charts of the circle by slopes `θ₁/θ₀`, `θ₀/θ₁` (`slopeChart1`, `slopeChart2`, with the squares reflected for the second one), and returns to `G` by attaching to it
  the squares whose centre has a point of `G` within `2δ` (`assocCells`: `|G| ≤ 16δ²|H|`, and the projection of those squares lies in the `4δ`-neighbourhood of `π_θ(G)`).
- **Projective normalisation.** The transfer of hypotheses under a projective map is called "readily checked". It is not needed: with `p_t(x, y) = x + ty` the
  linear map `(p_{t₁}, p_{t₂})` has determinant `t₂ − t₁` and turns every `p_t` into a multiple of `u + x(t)v`.

Corollary 2.4: refuted as printed in Lean, and proved in Lean with denominator `|X|_δ |Y|_δ` (`osw_corollary24_sub_le_add_cube`). Lemma 2.7: refuted as printed in Lean, with corrected statements. Proposition 5.2: refuted as printed in Lean (empty-set obstruction, `osw_prop52_printed_false`),
and proved in Lean as printed for nonempty `E` (`osw_prop52_nonempty`). Theorem 1.3: proved in Lean as printed (`osw_theorem13_printed`). The corrected cell forms
`robust_projection_step` and `robust_projection` prove the robust conclusions in the unit square with slope measures, and are the engine of both real-ball statements.
The other proof issues above (Kaufman exponent, application of Theorem 1.2, projective normalisation) are argued on paper.

---

## 15. T. Orponen and P. Shmerkin, "On the Hausdorff dimension of Furstenberg sets and orthogonal projections in the plane" (arXiv:2106.03338v3)


### 15.1 Proof of Proposition 4.1: two cutoffs [slip]

The paragraph after (4.4) restricts to `2^j ≥ c|P̄|Δ²`, while (4.5) reads `c|P̄|Δ ≤ 2^j ≤ |P̄|`. The argument given supports the cutoff `c|P̄|Δ²`; either cutoff leaves only
`≲ log(1/Δ)` classes, so nothing downstream changes. The library's thick-cover lemma (module `EffectiveDimension.Geometry.OSThickCover`) pigeonholes over all dyadic classes and pays
`log₂` of the cardinalities.

### 15.2 Proof of Theorem 6.2, (6.3): Corollary 2.14 with `t > 1` [remark]

Corollary 2.14 is stated for `0 < s ≤ t ≤ 1`, but in the proof of Theorem 6.2 it is applied to the `(Δ, t)`-set `P_Δ` with `t ∈ (s, 2]`. Repair: a `(Δ, t, C)`-set is a
`(Δ, min(t, 1), C)`-set, and the argument goes through with `θ = (1 − min(t, 1))/(1 − s)`. Lean: `os_thm_62_Lambda`, `os_thm_62`. Proved in Lean.

### 15.3 Proposition 7.5, case `n = 1` with `1 ∈ G`: varying exponent [gap]

`P` is `(δ, t̄, …)`-regular for some `t̄ ≥ t`, and Theorem 6.2 is applied with "`ε₀ = ε₀(s, t)`". Theorem 6.2 gives `ε = ε(s, t̄)` with `t̄` not fixed, so the smallness of `ε_G, η, λ` "in terms of `s`
and `t` only" needs `ε(s, ·)` and the threshold on `δ` to be uniform on `[t, 2]`. This is true: a `(δ, t̄, δ^{−ε'}, δ^{−ε'})`-regular set with `|t̄ − t'| < ε(s, t')/2` and `ε' ≤ ε(s, t')/4`
is `(δ, t', δ^{−ε(s,t')}, δ^{−ε(s,t')})`-regular, and finitely many such neighbourhoods cover `[t, 2]`. Relatedly, in §9 the "formal consequence" that a good index gives a `(t, …)`-regular set holds only for
`t_j ≤ t`; for `t_j > t` the set is `(t_j, …)`-regular with `t_j ≥ t`, which is what Proposition 7.5 asks for. Lean: `os_thm_62_unif`, used in `os_one_scale_good`. Proved in Lean.

### 15.4 Proof of Proposition 7.5, (7.13): "`t₁ ≥ 1`" [slip]

"If `1 ∈ G`, hence `P` is `(t₁, …)`-regular with `t₁ ≥ 1`" should read `t₁ ≥ t`: the hypothesis is `t_j ≥ t` for good indices and the case chase uses only `t₁ ≥ t`. Lean: `os75_coarse` asks `t ≤ t₁ ≤ 2`. Also, bad blocks are given the gain `Δ_j/Δ_{j−1}` while (7.11) gives gain 0; `os_prop_75` records the stronger form.
Neither point changes a result.

### 15.5 Sections 8–9: Lemmas 8.4 and 8.5 proved as printed; Proposition 8.1 false as printed [false as printed]

Both real-interval statements are proved as printed. Lemma 8.4, cited without proof in the paper, follows by sufficiently fine sampling from the discrete energy-increment theorem `os_rademacher`. The real theorem `os_real_rademacher` allows any fixed Lipschitz constant, with uncovered Lebesgue measure at most ε(b − a). Lemma 8.5 follows by processing the real intervals from right to left and extending low-slope pieces to the last crossing of a line of slope s. The theorem `os_real_branch_decomp` gives the exact chord-slope alternatives and the uncovered measure bound C(s,t)εm, with C(s,t) = 1 + 1/(t − s).

The downstream proof of Proposition 8.1 continues to use the shorter discrete route through the records of `f(x) − sx`. Its output `os_branch_decomp` (`Geometry/OSBranchDecomp.lean`) is the repaired form of
Proposition 8.1: a combinatorial statement on a branching function `f` on `{0, …, m}`, with the input tolerance `ε` chosen after the output tolerance `η` (the printed proposition uses
one `ε` for both; see the counterexample below), not stated for the point sets of the printed proposition; normal blocks in that route need only the one-sided bound `f(x) ≥ f(c) + s(x − c)`. Theorem 1.3 holds at every large scale: `os_thm_91_blockScales`, `os_thm_91`.

Proposition 8.1 is false with the same error exponent in the hypothesis and conclusion. Take
`Δ = 1/2`, `s = 1/5`, `t = 8/25`, `ε = 2/25`, and `m = 100k`. A square array with
`2^{13k}` points per side and spacing `2^{-37k}` has prefix log-count
`f(x) = 2 min(max(x − 24k, 0), 13k)`. It is uniform and satisfies
`f(x) ≥ tx − εm`, hence the printed nonconcentration assumption.
The bad-length bound forces the first structured block to start by level `8k`;
nonconcentration at level `24k` then forces its endpoint to be at least `48k`.
All later blocks are flat and must be bad. Thus there is exactly one structured block,
whose endpoint is at least `92k`. Its midpoint and endpoint both have log-count
`26k`. If its exponent exceeds `s`, midpoint regularity and endpoint nonconcentration
would imply `26k ≤ 3εm = 24k`. If its exponent equals `s`, the weighted product
has log at most `20k < (t − ε)m = 24k`. The contradiction holds for arbitrarily
large `k` and independently of the minimum structured length.
The proof's final replacement of ε by a smaller number changes the input hypothesis,
not just the output bound. The alternate argument for Theorem 1.3 does not use the
false printed assertion.

Lean declarations: `OSProp81Partition`, `OSProp81Statement`, `os_prop81_grid_counterexample`,
`os_prop81_as_printed_false` (`EffectiveDimension.Geometry.OSProp81Counterexample`). Proved in Lean.

**Repair: decoupled tolerances.** The statement is true when the output tolerance `η` is chosen first and
the hypothesis tolerance `ε` afterwards. `os_prop81_decoupled`: for `0 < s < 1`, `s < t ≤ 2` and `η > 0` there are
`0 < ε ≤ η/4`, `0 < τ ≤ η` and `m₀` such that for every `ℓ ≥ 1`, `m ≥ m₀`, every `Δ^m`-uniform
(`Δ = 2^{-ℓ}`) `(δ, t, δ^{-ε})`-set `P` of `δ`-squares, `δ = 2^{-ℓ m}`, satisfies the conclusion of Proposition 8.1
with `η` in place of `ε`: block lengths `≥ τ m`, bad blocks of total length `≤ η m` with no two adjacent, the
`(σ_j, Δ-ratio^η)`-set and (for `σ_j > s`) regularity conditions between the scales, and weighted length
`≥ (t − η) m`. In the shape of `OSProp81Statement` this is `os_prop81_decoupled_statement`
(`OSProp81DecoupledStatement`), where `∀ ε ∃ τ` is replaced by `∀ η ∃ ε ∃ τ`; nothing else changes
(same `OSProp81Partition`, same uniformity and nonconcentration predicates). The grids of the counterexample are
not `(8/25, 2^{ε m})`-nonconcentrated for any `ε ≤ 1/50` (`os_prop81_grid_not_nonconcentrated`), hence not for the
`ε ≤ η/4 = 1/50` produced for `η = 2/25`: they satisfy the printed hypothesis only at tolerance `2/25`.

The decoupled form is **not** a consequence of `os_branch_decomp` alone: its normal blocks are only
`s`-superlinear (a one-sided bound), so they carry no weighted length, while Proposition 8.1 (iii) needs the exact
slope. The proof follows the printed one: the branching function `f` of `P` (`f i ≥ t i − ε m`) is interpolated
piecewise linearly (`osInterp`), the real Lemma 8.5 (`os_real_branch_decomp_lengths`) gives non-overlapping real intervals
with chord slope `≥ s` (linear) or exactly `s` (superlinear), the endpoints are rounded inwards to integers
(`os_round_good`, `os_branch_intervals`; the printed "perturbing the endpoints a little"), the gaps are filled by bad
blocks (`os_blocks_of_intervals`), and Lemma 8.3 (`os_between_of_logf`, `os_regBetween_of_logf`) converts the branching
conditions into the set conditions. Lean: `os_prop81_decoupled` (`EffectiveDimension.Geometry.OSProp81Decoupled`),
`os_branch_intervals` (`EffectiveDimension.Geometry.OSBranchIntervals`), `os_blocks_of_intervals`
(`EffectiveDimension.Geometry.OSIntervalBlocks`), `osInterp` (`EffectiveDimension.Geometry.OSPiecewiseLinear`). Proved in Lean.

---

## 16. T. Orponen and P. Shmerkin, "Projections, Furstenberg sets, and the ABC sum-product problem" (arXiv:2301.10199v5)

Items below are repairs to proofs; the results are unaffected.

### 16.1 Proposition 3.6: seed thin tubes at scales `r < δ` [gap repaired; statement proved as printed]

The hypothesis is `μ_i(T) ≤ δ^{−ε} r^t` for `r`-tubes with `r ∈ [δ, 1]`, but the proof starts from `(t, δ^{−ε}, 1 − δ^ε)`-thin tubes in both orders. Definition 3.5 requires bounds at every positive radius. Below `δ`, the tube hypothesis only gives `δ^{−ε}δ^t`, so the stated seed does not follow by this argument.

The printed proposition nevertheless holds for arbitrary measures satisfying its hypotheses. Put `U = δ^{−ε}` and use the tube bound at radius `R = U^{−3/t} ≥ δ` (take `ε < t/3`). At this radius the mass is at most `U^{−2}`. Quantitative Shmerkin B.1 yields a positive seed exponent depending only on `s`, a constant polynomial in `U`, and loss `1/U`; iterating the polynomial thin-tube improvement then reaches `σ`. No smoothing or all-scale tube assumption is needed. Lean: `os36_seed_poly`, `os36_coarse_tubes`, and `os_prop_36_printed`; the conclusion uses the radial definition, via `os36_radial_of_thin`. The earlier `os_prop_36` and `oswThin_one_of_tube_bound` remain available as seed-based results.

### 16.2 Proposition 3.6: `δ₀` depends on `ε` in the proof [slip repaired; statement proved as printed]

The statement has `δ₀ = δ₀(t, s, σ)` and allows every `ε ∈ (0, ε₀)`. The printed absorption of fixed constants in powers of `δ^{−ε}` requires `δ^ε` to be sufficiently small, not just small `ε`. However, once `Kδ^ε ≥ 1`, the required mass `1 − Kδ^ε` is nonpositive and the empty good relation suffices. Otherwise `U = δ^{−ε} > K`, so all fixed multiplicative constants can be absorbed by enlarging the exponent and loss constant `K`. Thus `δ₀` can be uniform, indeed `δ₀ = 1`. Lean: `os_prop_36_printed` proves the printed quantifier order `∃ K δ₀ ε₀, ∀ δ ∈ (0, δ₀), ∀ ε ∈ (0, ε₀), …`; `os_prop_36_poly` supplies the polynomial bootstrap.

### 16.3 Proposition 3.9: a slope in `spt ν` is not enough [gap repaired; statement proved as printed]

Proposition 3.9 produces one `θ ∈ spt ν` with the projection count estimate. Proposition 3.7 applies it to `λ`, the push-forward of `(ρ₁)_F` under `(a₁, b₁) ↦ (b₁ − b₂)/(a₁ − a₂)`, and concludes
`(b₁ − b₂)/(a₁ − a₂) ∈ spt λ` "(in particular `(a₁, b₁, a₂, b₂) ∈ E`)". A point of `spt λ` need not be the slope of any `(a₁, b₁) ∈ F`: the support is closed and the image of `F` need not be. The needed repair is a positive-measure good set for the original direction measure.

Lean: `os_prop_39_printed` proves the printed statement at the equal exponent `s ∈ (0,1)`, for arbitrary Frostman probability measures on the circle and the half-open dyadic cell count, with lower bound `a² δ^{-s}/(K(s) C₁ C₂ log₂²(1/δ))` at positive dyadic levels. The stronger `os_prop_39_endpoint` gives one measurable good set of direction mass at least half, with the same bound holding for all positive density parameters simultaneously. To obtain the endpoint, take `κ = s − s/(n+1)` at `δ = 2^{-n}`: each subcritical energy constant is `O_s(n)` and `δ^{-κ} ≥ δ^{-s}/2`. Thus no smoothing of the direction measure is needed. The earlier subcritical slope declarations `os_prop_39` and `os_prop_39_count` remain unchanged.

### 16.4 Proposition 3.7: discretisation [gap]

The proof passes from the continuous measures to the finite sets "by a standard discretisation". Three points are left to the reader: (1) Proposition 3.6 needs Frostman measures at every scale `r > 0`, while a
`(δ, s, δ^{−ε})`-set controls only `r ≥ δ`; spreading each point's mass uniformly over `[kδ, (k+1)δ)` gives `(s, 2δ^{−ε})`-Frostman measures at every scale for `s ≤ 1`. (2) The constants of Propositions 3.6
and 3.9 must depend polynomially on the Frostman constant `M`, so that `M = 4δ^{−ε}` costs only `δ^{−Lε}`. (3) A point of the continuous exceptional set lies in the `δ`-cells of a quadruple, and the two forms differ by at most
`20δ`, so the images have `δ`-counts within a factor 41. Lean: `os_prop_37`, `smoothMeasure_ball_le` (point 1), `os_prop_37_measures` (point 2),
`os37_deltaCount_le` (point 3). Proved in Lean.

### 16.5 Lemma 3.14: the exponent [gap in the proof; statement proved as printed]

The statement gives `|A' + (b₁ − b₂)C'|_δ ≥ δ^{−(β+γ−α)/4}|A|`. The proof takes `σ = min{(α+β+γ)/2, (1+α)/2}` and ends with `δ^{−(σ−α)/2}|A|`. When `β + γ > 1`, `σ = (1+α)/2` and
`(σ − α)/2 = (1 − α)/4 < (β + γ − α)/4`, so that argument only gives the capped exponent `min{β + γ − α, 1 − α}/4`. The proof of Theorem 3.1 only uses `δ^{−χ₀}|A|`, so nothing downstream changes.

The printed implication itself holds: the independent proof of Theorem 1.7 (16.6 below) supplies an expansion exponent `τ > 0`. For every sufficiently small `0 < χ < τ` and `0 < δ < 1`, apply it to the full product `A × B`. The nonconcentration hypotheses with `δ^{−χ}` imply those with `δ^{−τ}`, and the absolute bound for nonempty `C` implies the relative one. If `A` is nonempty, some `c ∈ C` has `|A + cB|_δ ≥ δ^{−τ}|A| > δ^{−χ}|A|`, contradicting the small-sum hypothesis. If `A` is empty, take `E = ∅`. Thus the original exponent, including the second lower bound, follows for all sufficiently small `χ, δ`. Lean: `os_lemma_314_printed` (even with relative nonconcentration for `C` and non-strict small-sum bounds); the earlier weaker-exponent result `os_lemma_314` remains available.

### 16.6 Theorem 1.7 follows from Proposition 3.7 by counting [remark]

Apply Proposition 3.7 with `A₁ = A₂ = B`, `B₁ = B₂ = C`, `P = C × B` and `α < σ < min{β + γ, 1}`; a Cauchy–Schwarz count of tuples contradicts the proposition. This proves (1.8) directly for all `G` with the same `β` (no
loss `β̄ < β` as in the weak-to-strong deduction), and no additive energy, Plünnecke inequality or Balog–Szemerédi–Gowers theorem is used. Lean: `os_thm_17`, counting in
`OSABCCount` (module `EffectiveDimension.Distance.OSABCCount`).

### 16.7 Proposition 4.40 for `(δ, t, C)`-regular measures [false as printed, refuted in Lean]

- **Printed.** Proposition 4.40 (quoted from Orponen, section 17 below) for `(δ, t, C_reg)`-regular measures (Definition 4.2: Frostman and covering bounds only).
- **Problem.** Its last term is a `μ`-measure, and the proof needs `μ(B(x, r)) ≳ r^t/C` on `spt μ`; see entry 17.1 for the counterexample, an all-scale `(1, 4)`-regular measure; take `δ = r/2` to satisfy the printed strict inequality `δ < r`. The step "(4.41) with `r = δ`, `R = δ̄/4`,
  hence (4.42)" fails as written for a general `(δ, t, δ^{−ε})`-regular `μ`.
- **Repair.** The counting form of 17.1 replaces the last term of (4.42) by `δ^{t−2ε}` times the number of `δ`-squares of `B(4) ∩ H_θ(K, (δ/δ̄)^{−σ}, [4δ, 4δ̄])`, which is the measure of that set for the uniform weight `δ^t` on the
  `δ`-squares of `K`; that weight is `(δ, t, δ^{−2ε})`-regular when `μ` is `(δ, t, δ^{−ε})`-regular. The argument of (4.43)–(4.47) applies to it with the same hypothesis, so Theorem 4.7 is unaffected.
- **Lean.** `os_prop_440_printed_false` refutes the printed weighted statement for dyadic scales and exponent one; `os440_segment_counterexample` constructs the measure with absolute regularity constant 4 using the actual dyadic-square count. The corrected counting form remains `os_prop_440`.

---

## 17. T. Orponen, "On arithmetic sums of Ahlfors-regular sets" (GAFA 32 (2022); arXiv:2104.07514v2)

### 17.1 Proposition 5.1: needs lower bounds on `μ(B(x, r))` [false as printed, refuted in Lean]

- **Printed.** For a `(γ, C_γ)`-regular measure `μ` (Definition 3.2: Frostman bound `μ(B(x, r)) ≤ C r^γ` and covering bound `N_r(K ∩ B(x, R)) ≤ C(R/r)^γ`, `K = spt μ`):
  `μ₁(H_θ(CN, [r, 1])) ≤ μ₁(H_θ(cM, [4R, 5])) + C C_γ² μ₄(H_θ(cN/M, [4r, 7R]))`.
- **Problem.** Step (5.15) of the proof bounds `π_θ(μ|_{3B_R})([t₁ − 2r, t₁ + 2r])` from below by `(r^γ/C_γ) N_r(B_R ∩ K_r ∩ π_θ⁻¹{t₁})`, i.e. `μ(B(x, r)) ≳ r^γ/C_γ` for `x ∈ K`. Definition 3.2
  gives only upper bounds, and Remark 3.4's converse concerns `H^α|_A`, not every regular measure.
  For any proposed absolute `c,C > 0`, take `M = 1+100/c`, `N = M(1+4/c)`, `R = 1/32`, an integer
  `k > CN`, and a dyadic `r < R` with `3rk < 1/4`. Use the horizontal projection and vertical segments
  `J = {0} × [0,r]` and `I = {0} × [1/2,3/4]`. The measure `μ = H¹|_J + η H¹|_I`,
  `η = r/(1+16C)`, has support `J ∪ I` and is `(1,4)`-regular at all scales: its mass in a ball
  of radius `s` is at most `4s`, and the support in a ball of radius `L ≥ s` is covered by at most
  `2L/s+2 ≤ 4L/s` open `s`-balls or occupied side-`s` squares. Every point of `J` sees the
  `k` points `(0,1/2+3ri)`, `0 ≤ i < k`, in its fine fibre; they cannot share an open `r`-ball
  or a dyadic `r`-square. The coarse multiplicity is at most 9 and the local multiplicity at most 3,
  both strictly below the respective thresholds. Hence the left side is at least `r`, while the
  right side is at most `(1+16C)η/4 = r/4`. The two-segment construction works also for §16.7.
- **Repair.** Without (5.15) the proof gives the bound with the counting measure of `r`-squares in place of `μ` on the right:
  `μ₁(H_θ(CN, [r, 1]) ∖ H_θ(cM, [4R, 5])) ≲ C_γ r^γ · N_r(B(4) ∩ H_θ(cN/M, [4r, 7R]))`. For measures with `μ(B(x, r)) ≳ r^γ/C_γ` on `K` (such as `H^α|_A` for Ahlfors-regular `A`, the products used in the paper) this is the printed
  statement, so the paper's results are not affected.
- **Lean.** `orponen_prop_51_printed_false` refutes the printed weighted inequality using open-ball covering numbers, via `os440_segment_counterexample` at exponent one and regularity constant 4. The corrected cell counting form remains `os_prop_440`.

---

## 18. T. Orponen, P. Shmerkin and H. Wang, "Kaufman and Falconer estimates for radial projections and a continuum version of Beck's theorem" (arXiv:2209.00348)


### 18.1 Theorem 2.7: empty-set obstruction; nonempty metric form proved [false as printed for empty configurations only]

- **As printed.** Theorem 2.7 concerns `(δ, t, δ^{−ε})`-sets of points in the closed unit ball and `(δ, s, δ^{−ε})`-sets of tubes in the metric of `A(2, 1)`, with `ε` uniform on compact sets of `(s, t)`.
- **Counterexample.** Definition 2.5 permits the empty set: its covering number and all local covering numbers are zero. Take `s = 1/2`, `t = 1`, any admissible positive scale, and `X = ∅`. The tube-family hypotheses are vacuous, and the union has covering number zero, contradicting the strictly positive bound `δ^{−2s−ε}`. This works with any fixed ambient tube family. Nonemptiness is needed for both point and tube families in the intended estimate.
- **Lean.** `OSWTheorem27Printed` states the actual-point, actual-line, real-scale assertion (including compact uniformity), with the closed-ball covering numbers and the line metric of Definition 2.6. `osw_thm_27_empty_instance` refutes the estimate at every positive scale cutoff, and `osw_thm_27_printed_false` refutes the printed theorem. Refuted in Lean.
- **Dyadic form.** `osw_thm_27` proves the dyadic form used downstream, with near-incidence at a fixed constant `K` and `ε = ε(s,t)` independent of `K`. `osw_thm_27_unif` provides uniformity in the tube exponent for a fixed point exponent.
- **Nonempty metric form [proved in Lean].** `OSWTheorem27Nonempty` is `OSWTheorem27Printed` with `X` nonempty and every `T_x` nonempty added, and nothing else changed (actual points of the closed unit ball, actual affine lines with the metric `oswLineDist` of Definition 2.6, the closed-ball covering numbers of Section 1.6, all small real `δ`). `osw_thm_27_metric_nonempty` proves the fixed-exponent clause for every `0 < s < 1`, `s < t < 2`, and `osw_thm_27_metric_nonempty_unif` the compact-uniform clause (one `ε` for all `(s, t)` in a compact subset of `{0 < s < 1, s < t < 2}`, `δ₀` depending on `(s, t)` as printed); `osw_thm_27_nonempty` states both for every ambient tube family. Both hold for every ambient family `T`.
- **Deduction.** Points of the ball are placed in `[1/4, 3/4]²` by `x ↦ (x + 2)/4` and cut into squares of side `2^{-N}` with `δ/512 ≤ 2^{-N} < δ/256`. A line is moved by the coordinate exchange, if its direction is closer to the vertical, to a line whose direction is spanned by `(1, m)` with `|m| ≤ 1`, with intercept `b`, `|b| ≤ 4`, when a point of the ball is within `δ` of it; the line metric is then bi-Lipschitz to `(m, b)` (`OSWChart0.oswLineDist_le`, constant `24`, and `OSWChart0.param_le`, constant `10`; the lower bound is shown by the Brahmagupta identity `(U − U')² + (V − V')² = (m − m')² U U'` for the entries `U = 1/(1+m²)`, `V = m/(1+m²)` of the projection, not by the angle estimate). A point within `δ` of a line is near-incident, with the fixed constant `260`, to the cell of the line (`oswLineCell_osNear`). The nonconcentration hypotheses transfer with loss `10^15` from an arbitrary finite cover and cell counts, without choosing a minimizing cover (`oswPointCells_nonconc`, `oswLineCells_nonconc`); the cells at scales between `2^{-N}` and `δ` are covered by applying the hypothesis at radius `δ`, so nonemptiness enters only through the nonemptiness fields of the dyadic families. Each occupied point cell uses one representative point, so that its tubes form a `(δ, s)`-set (a union over the points of a cell would not). The dyadic theorem then gives the estimate with gain `ε/2` (`osw_thm_27_metric_of_dyadic`). Compact uniformity: at `(s₀, t₀)` with dyadic gain `ε₀`, the gain `ε₀/8` works at every `(s, t)` within `ε₀/16` (`OSWDyadicEstimate.of_nearby`, the exponent-change lemmas for both point and tube families), and a finite subcover gives one gain (`osw_thm_27_dyadic_unif`).
- **Not constructed.** A nonempty configuration satisfying all hypotheses at a given `δ` (the hypotheses are not shown to be satisfiable at each small `δ`).

### 18.2 Lemma 2.8, dispersed case: `σ` should be `s` [slip]

From `μ(X₁) ≳ r^η` the proof gets `H^∞_σ(X₁) ≳ C⁻¹r^η` and an `(r, σ, r^{−2η})`-set `P ⊂ X₁`, then applies Theorem 2.7 with `ε(s, σ)` to `P` and the `(r, σ, 2r^{−5η})`-sets of tubes `T'_x`. Theorem 2.7 needs the point exponent
strictly above the tube exponent; with both equal to `σ` it does not apply. The `s`-Frostman bound `μ(B_r) ≤ C r^s` gives `H^∞_s(X₁) ≳ C⁻¹r^η` and an `(r, s, r^{−2η})`-set `P`, and Theorem 2.7 then applies with tube exponent `σ` and
point exponent `s > σ`, i.e. with `ε(σ, s)` in the notation of Theorem 2.7.

- **Lean.** `osw_lemma_28_quant` gives the quantitative gain on normalized square supports; `osw_lemma_28_printed` proves the printed Lemma 2.8 on the unit disc with Definition 2.1, in both orders of the measures, with
  `K′ = max{K^(1/η), 2^((2 − log(ηε))/η), K₀(C, σ, s)}`. The gain is bounded away from zero on compact subsets of the entire range `0 < σ < s ≤ 1`, so the restriction `β(s) ≤ σ` is unnecessary. Proved in Lean (printed statement).

### 18.3 Corollary 2.21: compact supports and the form of Definition 2.1 [remark]

Corollary 2.21 is stated for arbitrary Borel probability measures `μ, ν ∈ P(ℝ²)` with `μ(B(x, r)), ν(B(x, r)) ≲ r^s` and `μ(ℓ)ν(ℓ) < 1` for every line, with conclusion `σ`-thin tubes for every `0 ≤ σ < s` in the sense of Definition 2.1. The proof
restricts to closed balls early on. The library proves the printed statement, without compact supports: `osw_thin_tubes_estimate_general`, and Definition 2.1 itself as `osw_cor_221`, reading an `r`-tube as the closed `r`-neighbourhood of a line (so `K` grows by `4^σ`). Proved in Lean.

---

## 19. K. Ren and H. Wang, "Furstenberg sets estimate in the plane" (arXiv:2308.08819v3)

### 19.1 Lemma 5.1, Step 6: the subset `T''` [gap]

- **Printed.** From `Σ_{T ∈ T_{a,b}} f(T) ≳ S^{1−ε} a |T_{a,b}|` the proof takes a subset `T'' ⊂ T_{a,b}` with `|T''| ≥ |T_{a,b}|/2` on which `f(T) ≳ S^{1−ε} a`.
- **Problem.** Averaging gives this only with an upper bound `f(T) ≲ S^{1−ε} a` for all `T`, which the proof does not have: `f(T)` can be as large as the total weight of the tubelets of one fat tube, so the tubes with large
  `f(T)` can be a small fraction of `T_{a,b}` carrying most of the sum.
- **Repair.** Pigeonhole `f(T)` dyadically: with `β ≈ Sa` and `f(T) < 2^{N_F}β`, the tubes with `f(T) < β` carry at most half of the sum, so one class `{f ≥ θ}`, `θ = 2^iβ ≥ β`, satisfies `β|T_{a,b}| ≤ 2N_Fθ|{f ≥ θ}|`. Running the rest of
  Step 6 on this class gives `a' ≈ θ/k`, and the inductive bound makes the larger `θ` a gain; `N_F = O(log(1/δ))` is absorbed by the gain `S^{−5ε}` like the other logarithmic losses. The result is unchanged.
- **Lean.** `exists_dyadic_class`, `rw51_low`. Proved in Lean.

### 19.2 Theorems 1.1 and 1.2: the deductions from the discretized estimate are omitted [remark]

- **Printed.** Theorem 1.1 is announced to follow from the discretized Theorem 4.1 "(see [30, Section 3.1] or [19, Lemma 3.3])", and Theorem 1.2 from Theorem 4.1 "analogous to [31, Section 6.1], so we omit the details".
  Both are stated for arbitrary `F ⊂ ℝ²` (Theorem 1.1) and arbitrary Borel `K ⊂ ℝ²` (Theorem 1.2), with `s ∈ (0, 1]`, `t ∈ (0, 2]`, and `0 ≤ u ≤ min{dim_H K, 1}`.
- **Remark.** No statement is false as printed: the ranges, the empty set and the endpoints `s = 1`, `t = 2`, `u = 0` need no correction. The Lean proof does not go through a continuous-to-discrete selection lemma. It runs the
  point-to-set argument of Lutz–Stull for generalized Furstenberg sets with the incidence estimate in its pointwise form (Csörnyei–Stull, Theorem 3.5): the pin is the parameter point `q = (m, b)` of a line of effective dimension above `t`,
  and the line through the pin is the dual line of a point `z` of the section whose dimension relative to the pin oracle is above `s`. This gives `dim^A z ≥ s + min{t, (s + t)/2, 1} − ε` for an oracle `A` achieving `dim_H F`, for an
  arbitrary set `F`. The dimension of a family of lines is measured on the unit-normal parameters `(e₀, e₁, r)`, a double cover of `A(2,1)`; nonvertical lines are a `C¹` image of the graph parameters, so no dimension is lost, and
  vertical lines are reduced to graph lines by interchanging the coordinates. Theorem 1.2 is `csornyeiStull_orthogonal_exceptional`, which the library derives from the same incidence estimate through radial projections.
- **Lean.** `RenWangTheorem11Printed`, `renWang_theorem11`, `RenWangTheorem12Printed`, `renWang_theorem12`; the ingredients are `renWang_graph_dimH_lower`, `renWang_vertical_dimH_lower`, `dimH_lineFamilyParameters_le`.
  Proved in Lean (printed statements).

---

## 20. P. Shmerkin, "A non-linear version of Bourgain's projection theorem" (arXiv:2003.01636v2)

Appendix B: Theorem B.1 and Proposition B.2 are formalized in arbitrary dimension (the earlier planar forms are retained), and Lemma B.3 has a counterexample to its literal width.

### 20.1 Proof of Proposition B.2: `δ^{k−2η}` [slip]

"Let `r = δ^{k−2η}`" should read `r = δ^{κ−2η}`: the plates `T_j` of Lemma B.3 have width `≲ C_ν δ^{κ−2η}`, and the estimate that follows uses `(κ − 2η)α`.

### 20.2 Proof of Theorem B.1: three slips [slip]

1. "`ν(E) ≥ 1 − ε` by (B.3)": the set `E` is a set of pins, so this is `μ(E) ≥ 1 − ε`, and it follows from `μ(ℝᵈ ∖ E_n) ≤ δ_n^{κα/2}` summed over `n`.
2. "choosing for each `r < δ₁` the `n` such that `δ_n² = δ_{n−1} < r ≤ δ_n`": with `δ_n = δ₀^{2ⁿ}` one has `δ_n = δ_{n−1}²`. The intended choice is `δ_n < r ≤ δ_{n−1}`; then
   `ν(K(x) ∩ W) ≤ δ_{n−1}^η = δ_n^{η/2} < r^{η/2}`.
3. "`ν(P_n(x)) ≤ ε/(2N)` for all `n ≤ N`": these are `N + 1` scales, so `c = 1/(2N)` gives `(N+1)ε/(2N) > ε/2`. Use `c = 1/(2(N+1))`, or the scales `n < N` only.

None of these changes the result. The passage from pinned plates to (B.2) also accounts for the radial factor 2 on the unit ball and the normalization of the restricted measure. Both factors are absorbed by reducing the positive exponent and cutoff.

**Proved in Lean as printed (in fact stronger).** For every `1 ≤ k < d`, `shm_thm_B1_printed` gives continuous positive choices of the constants, the affine `(k−1)`-plate hypotheses for arbitrary positive exponents, and the one-scale affine `k`-plate hypothesis. It gives a compact graph, pin mass and every fibre mass at least `1 − ε`, and coefficient-one decay for the normalized restriction under radial projection. The radius is uniform even in both exponents and all admissible plate dimensions, with the other parameters fixed. A finite cover of the ball at radius `δ̃` bounds the dyadic index; a common cutoff is chosen for finitely many indices and dimensions. The earlier planar theorem is unchanged.

Lean: `shm_thm_B1_printed`, `shmPlaneTube_transverse_intersection`, `shm_prop_B2_plates`, `shm_B1_plate_iteration`, `shm_b1_compact_refinement`, and `shm_B1_compact_radial`.

### 20.3 Proposition B.2: the ordered sets `E_j` and the compact refinement [proved as printed]

The earlier planar seed `shm_prop_B2` uses a Borel retained relation, which suffices for the downstream thin-tube application. The printed proposition is now proved with its full scope: every `1 ≤ k < d`, the decay assumption on `ν` only at the scale `δ`, and the original exponents and mass bounds. Each excluded set is empty or a single plate of width `δ^{η/2}` containing the pin. The retained relation on the literal support of `ν` is compact; every `δ`-plate meeting both the pin and that retained support has mass at most `δ^η`.

For B.1, an all-scale pinned variant `shm_prop_B2_plates` uses a Borel relation at each scale and performs compact refinement after the iteration, retaining both mass bounds.

The proof uses a maximal family of heavy plates, covers transverse intersections by low-dimensional plates of the **same** width, and refines finitely many candidate-membership classes to compact subsets. When `κ > 1`, a direct covering estimate makes every plate light at small scales.

- **Lean.** `shm_prop_B2_printed` (closed unit ball), `shm_prop_B2_openBall` (open unit ball). The earlier `shm_prop_B2` is unchanged. Proved in Lean.


### 20.4 Lemma B.3: the exact width of the covering plates [false as printed]

- **Printed.** Under the single-scale bound ν(W) ≤ Cν δ^κ on (k−1)-plates, every k-plate of width δ and mass at least δ^η is contained in one of ≲_d Cν δ^(−η) plates of width exactly δ^(κ−2η).
- **Counterexample.** Take d = 2, k = 1, ν = Dirac(0), δ = 1/2, κ = 2, η = 1/4, Cν = 4. The single-scale bound holds since Cν δ^κ = 1. A δ-tube through zero is heavy and its plate contains the open δ-ball. No tube of width δ^(3/2) < δ contains that ball: two antipodal points perpendicular to the candidate tube axis, at radius strictly between the two widths, cannot both lie in the tube. Thus even an unrestricted number of candidate plates does not suffice.
- **Repair.** The proof on the following page uses width ≲_d Cν δ^(κ−2η), not the exact printed width. The general-dimension single-scale statement with that width is proved: for `1 ≤ k < d` there is `D = D(d) ≥ 1` such that if `ν` is a probability measure on the closed unit ball with `ν(W) ≤ Cν δ^κ` for all `(k−1)`-plates of width `δ ≤ 1`, `η > 0` and `κ − 2η ≤ 1`, then at most `2 δ^{−η}` `k`-plates of width `(3 + 16 D Cν) δ^{κ−2η}` contain every `k`-plate of width `δ` and `ν`-mass at least `δ^η` (`shm_lemma_B3_general_exponent`; the mass form with an arbitrary threshold `a` is `shm_lemma_B3_general`, width `3δ + 16 D M / a²` for `ν(W) ≤ M`). The width differs from the printed one by the additive `3δ` and the constant `16 D Cν`; the counterexample (`Cν = 4`, Dirac mass, `δ = 1/2`) is excluded exactly by the constant, since `3 + 16 D Cν > 1`. The proof is the printed one: a maximal family of heavy plates with overlaps `≤ a²/4` (`shm_maximal_heavy_family`) has `≤ 2/a` members; a heavy plate overlaps a member in mass `> a²/4`, so the direction gap is at most `t = 4 D M / a²` by the covering estimate `exists_shmPlate_cover_constant`, and nearly parallel intersecting plates lie in a common plate of width `3δ + 4t` (`shmPlate_transfer`). The planar theorem `shm_lemma_B3` (all-scale Frostman hypothesis, an `L²` argument with the family chosen directly) is retained unchanged.
- **Lean.** `shm_lemma_B3_printed_counterexample` (counterexample), `shm_lemma_B3_general`, `shm_lemma_B3_general_exponent` (general dimension), `shm_lemma_B3` (planar enlarged-width version). Proved in Lean.

---

## 21. J. H. Lutz and D. M. Stull, "Bounding the dimension of points on a line" (arXiv:1612.00143v3; Information and Computation 275 (2020), 104601)

Item numbers are those of arXiv:1612.00143v3.

### 21.1 Theorem 1 (Section 3): the base oracle [false as printed]

- **Printed.** On p. 6 the last relative dimension in the minimum omits the base oracle `A`.
- **Problem.** Write `y = ax + b`. For almost all triples `dim^{a,b}(x) = 1` and `dim^{x,y}(a) = 1`: the first by Fubini, the
  second by Fubini in the coordinates `(x, y, a)` after translating the intercept by `ax` for each fixed `(a, x)`. Choosing the
  point oracle of `(x, y)` as `A` gives `dim^A(x, y) = 0` while `dim^A(a, b) ≥ 1`, and the printed right-hand side is at least one.
- **Repair.** Use `dim^{A,a,b}(x)` in the minimum.
- **Lean.** `lutzStull1612_theorem1_counterexample`; the corrected inequality is `lutzStull1612_theorem1`, and the introduction's
  almost-everywhere equality is `lutzStull1612_theorem1_ae`. Proved in Lean.

### 21.2 Lemma 3(ii): the sign of the pair term [false as printed]

- **Printed.** On p. 4 the second inequality adds `K(t, s) + c`.
- **Problem.** Setting `s = 1` and choosing `t` with `K(t, 1) > n + 2` makes the lower bound strictly greater than
  `K_{r,t}(x | y)`, contradicting the first inequality, which follows from containment of the conditioning balls. Such `t` exist
  because a fixed program-length budget describes only finitely many distinct pairs.
- **Repair.** Subtract `K(t, s) + c` in the lower bound.
- **Lean.** `lutzStull1612_lemma3ii_counterexample` and `lutzStull1612_lemma3ii`. Proved in Lean.

### 21.3 Lemma 6: the dependence on the separation parameter [gap]

- **Printed.** On p. 8 the displayed estimates give `δ(r − t) ≤ 2εr + O_{a,x}(log r)`. Division by `δ` produces a logarithmic
  error with a factor `1/δ`, while the conclusion on p. 7 requires a constant depending only on `a, b, x` (the footnote on p. 4
  makes such dependencies explicit).
- **Repair.** For each fixed separation and observation oracle the enumeration proof gives the claimed logarithmic order
  (`lutzStull1612_lemma6_for_separation`). The proof of `lutzStull1612_lemma6` counts compatible descriptions: if a query
  accepts `N` distinct outputs of programs of length at most `k`, a search through completed dyadic blocks produces an accepted
  output of complexity at most `k − log N + O(log r)`, and the lower bound for competing lines bounds `log N`, the cost of
  specifying the true approximation by its rank. A competing line of fixed rational slope at parameter distance between `1/4`
  and `1/2` handles large `δ`. The additive constant depends only on `a, b, x`, uniformly in the observation oracle and in all
  three rates. Proved in Lean.

### 21.4 Observation A.4(ii): the radius depends on the true slope [false as printed]

- **Printed.** On p. A3 the proposed radius depends on the true slope `a`, while the residual bound allows any candidate slope.
- **Problem.** Set `a = b = x = 0` and `r = 1`. The observation `q = (1/4, 0)` lies in the required ball and the candidate
  `p = (20, −5)` has residual zero. Every line through `(0, 0)` has intercept zero, so its parameter point is at least `5` from
  `p`, while the printed radius is `5/2`.
- **Repair.** Keep the candidate slope `p₁` fixed and replace its intercept by `ax + b − p₁x`; the resulting line passes through
  the exact point, and its distance from `p` is at most `2^(−r)(2|p₁| + |q₁| + 4)`.
- **Lean.** `lutzStull1612_observationA4ii_counterexample`, `lutzStull1612_observationA4ii`, and, for the strict residual
  estimate of part (i), `lutzStull1612_observationA4i`. Proved in Lean.

### 21.5 Observation A.6: the encoding of the oracle prefix [false as printed]

- **Printed.** The encoding on p. A5 uses one-based indices and leaves `τ₀` undefined.
- **Problem.** Assigning either fixed bit to `τ₀` still leaves the marker at `2|τ| + 1` ambiguous when `τ` ends in `1`; padding
  with zeros and appending another `1` can preserve any prescribed finite prefix of the oracle. Take `σ = τ`. The conditional
  description has uniformly bounded length. If the oracle description lengths were also uniformly bounded, the finite set of
  short programs would have to recover every such `τ`; but once one program recovers a word, preserving its queried bits forces
  it to keep returning that word on sufficiently far padded extensions, and repeating this over the finite collection exhausts all
  short programs, contradicting the bound.
- **Repair.** The even address `2i` reports whether `i < |τ|` and the odd address `2i + 1` reports the zero-based data bit at `i`;
  the first absent even address gives the length.
- **Lean.** `lutzStull1612_observationA6_counterexample`; the two-way complexity estimate for the corrected encoding is
  `lutzStull1612_observationA6`. Proved in Lean.

### 21.6 Lemma 8 and its counterpart in Stull's paper: uniformity of the cap constants [false as printed, for the all-point reading]

- **Printed.** Lemma 8 gives logarithmic bounds for a cap oracle (the same lemma, in Stull's arXiv:2102.00134v3, is entry 22.7).
- **Problem.** The `O(log r)` constants can depend on the fixed capped point `z`, the dimensions and the fixed machine and base
  oracle. The reading with one constant and one finite-scale threshold common to all `z` is false, by a finite non-extraction
  argument: take `η = 1`, capped dimension two and output dimension one, and encode a long incompressible word in the integer
  part of a full-dimensional point; any candidate cap satisfying (i) at `t = 2` would yield a short, highly incompressible
  program that the conditional preservation (ii) makes extractable with logarithmic advice.
- **Repair.** Fix the parameters first, as the applications do. This does not settle a universal asymptotic coefficient with a
  `z`-dependent onset.
- **Lean.** `short_conditional_outputs_low_complexity` is the counting ingredient. `capOracle_all_points_uniform_false` is the
  refutation: for every common nonnegative logarithmic constant and common onset there are a planar point of lower dimension two
  and a scale at which every total oracle violates the profile at precision two, or finite conditional preservation at output
  precision two for some output point. It uses the standard mixed-precision conditional complexity (the supremum over conditioning
  centres at precision `r` of the infimum over output centres at precision `t`), not the typographical formulas on p. 3 of
  arXiv:2102.00134v3. The fixed-point cap and retention are `lutzStull_capLemma_uniformOracle` and
  `lutzStull_capRetention_uniformOracle`. Proved in Lean.

---

## 22. D. M. Stull, "The dimension spectrum conjecture for planar lines" (arXiv:2102.00134v3)

Item and page numbers are those of arXiv:2102.00134v3.

### 22.1 Theorem 1 (p. 2): the ambient dimension [slip]

The ambient dimension must be at least two. On the real line there are points of effective dimension one on both sides of zero,
since almost every real has full effective dimension, while the rational zero has dimension zero; the two open half-lines
separate the level set. The same holds relative to any fixed oracle. Turetsky's original statement (his Theorem 1.3) includes the guard, and the paper applies it only in the plane, so this is a
slip in the citation. Lean: `stull2102_theorem1_counterexample`;
the corrected theorem for every ambient dimension at least two is `stull2102_theorem1`. Proved in Lean.

### 22.2 Lemma 11(2) (p. 8): the order of the loss [proof gap; proved with relative Martin-Löf randomness]

The calculation on p. 8 loses `O(log r)`, whereas the statement loses only `O(log h_j)`, even for `r` up to `s h_{j+1}`, where the
construction allows `h_{j+1} ≥ 2^{h_j}`. The weaker estimate is `stull2102_lemma11`. The printed hypothesis in Section 4.2 is that the filler is random relative to
`(a,b)`; the logarithmic estimate following it is a consequence, not the definition of randomness.

- **Counterexample.** The displayed estimate `K_r^{a,b}(y) ≥ r − O(log r)` alone does not imply the claimed sharp bound.
  Starting from a bounded-deficiency filler, erase at most `16 · 2^k` digits at the beginning of each epoch
  `[2^{2^k}, 2^{2^{k+1}})`. The total number erased below precision `r` is logarithmic in `r`, so the resulting single filler
  still satisfies the displayed hypothesis (`exists_stullLogDeficientFiller`). For half-rate copy blocks on any exponentially
  sparse schedule, every sufficiently late fresh interval contains a full such zero run. At its end, the rational prefix at
  the beginning of the run is a valid approximant; `stullZeroRun_precision_upper` bounds its description cost by the prefix
  length plus twice its logarithm and a constant. The resulting deficit grows linearly in `h_j`, defeating every proposed
  `O(log h_j)` loss. The argument uses only the fresh-digit rule (`stull2102_lemma11_log_deficiency_fresh_stream_false`).
  On a dimension-one line with slope `1/4`, rate `1/2`, and actual first-hitting scales,
  `stull2102_lemma11_log_deficiency_printed_counterexample` verifies the original copy instructions at every stage,
  including the initial stages, canonicality, and the failure of the weaker floored lower bound. In this example the original
  blocks do not overlap. The counterexample also holds on the separated-tail construction
  (`stull2102_lemma11_log_deficiency_false`, `stull2102_lemma11_log_deficiency_counterexample`).
- **Printed randomness hypothesis.** Read as Martin-Löf randomness relative to the line oracle, it implies bounded
  precision deficiency: the oracle-enumerable union of balls of radius `2^{−(K^{a,b}(i)+n+1)}` about rational centres
  has measure at most `2^{−n}` by Kraft's inequality. Avoiding a level gives `K_r^{a,b}(y) ≥ r − O(1)`.
  Lean: `IsRelativeMartinLofRandomReal.boundedPrecisionDeficiency` and
  `IsRelativeMartinLofRandomReal.stullRandomBlockFiller` (the latter on the unit interval);
  non-vacuity: `exists_isRelativeMartinLofRandomReal`.
- **Proof and scope.** A decoder uses the approximating centre, the overwritten bits and metadata controlled by `h_j`
  to recover the filler at precision `r − 1`. Both printed clauses, including the unfloored leading term in (2), hold at
  every stage with one constant: `stull2102_lemma11_martinLofRandom`. For actual first-hitting scales,
  `stull2102_lemma11_martinLofRandom_firstHitting` selects a separation threshold for the library's separated-tail
  construction. If the strict separation condition holds from stage zero, the first theorem with threshold zero uses
  all printed copy instructions. The early overlap defect (entry 22.6) is independent.
  The underlying proof is `stull2102_lemma11_all_stages` / `stull2102_lemma11_exact`;
  bounded-deficiency fillers exist for every oracle (`exists_stullRandomBlockFiller`).
  The logarithmic-estimate counterexample does not refute Lemma 11 under the printed ML-random hypothesis.
  Both the sharp bounds with that hypothesis and the counterexample under the weaker estimate are proved in Lean.

### 22.3 Lemma 15, Propositions 17, 18, Lemma 19 (pp. 16–18): the quantifiers, the reciprocal, the near-target selection [gap; Proposition 18 and Lemma 19 false as printed]

The displayed minimum binds `r` on the left and leaves it free on the right. The normalized complexity must be compared with
`1 + s` at one precision in the selected block, and both the word and the precision must work for every extension. The indexed
estimate is `stull2102_lemma15`; the canonical schedule gives the paper's target `1 + s` with strict tolerance `1/j` in
`stull2102_lemma15_stage_tolerance`, the cut being determined by the dyadic copy rate. The reciprocal copied in the rendered
equation (*) on p. 15 is `1/a`. The indexed repair uses a positive normalized `β < 1/8` with `aβ` dyadic, stage-dependent
rational rates decreasing to `s`, floor cuts, and a cofinal schedule satisfying the copy and next-fresh thresholds, not
necessarily first hitting. `stull2102_lemma15_stage_tolerance` also gives the simultaneous lower guard;
`indexedReciprocal_selected_scales` produces upper witnesses and all-copy lower bounds on the selected indexed stream, and
`highDimension_freshRegion_lower_indexed` gives the intervening fresh lower bounds under the schedule and the guard.
Proposition 17 follows from cofinal upper witnesses, but Proposition 18 does not follow from one near-target value per block.
The corrected Propositions 17 and 18 and Lemma 19 originally used the same indexed stream. A fixed-cut improvement is
`stull2102_fixed_cut_full_copy_lower`: separating the cap rate from the annular separation coefficient gives a uniform logarithmic
loss for a full normalized reciprocal word at the exact real cut `floor(s h_j)`, without any extra stage thresholds.
`stull2102_fixed_cut_selection` gives one word and one precision with tolerance at most the printed `1/j`, uniformly for extensions,
and the simultaneous all-copy lower bound, on an exponentially growing separated normalized stream with square-large cuts.
`stull2102_fixed_cut_rate_encoding` realizes the exact real cuts by decreasing rational encodings, and
`stull2102_fixed_cut_selected_stream` performs the causal selection on a single normalized stream.
`stull2102_fixed_cut_fresh_lower` gives the intervening fresh bounds at fixed error allowance, assuming the previous endpoint
guard and eventual good-scale upper bounds; it requires no next-fresh lookahead thresholds.
`exists_stull2102_high_firstHittingSchedule` gives the actual least admissible scales with h₀=2 and tolerance 2⁻ʲ.
`stull2102_firstHitting_fixed_cut_tail` combines these results on that first-hitting schedule: on a sufficiently late tail, it retains
any prescribed finite history, copies the original filler in the subsequent fresh intervals, uses exactly `floor(s h_j)` for every real
0<s<1, chooses the common word and precision with strict `r/j` tolerance in the original stage indexing, and gives both lower
bounds on the same selected stream for every fixed positive γ. This removes the extra schedule thresholds from the normalized
construction. When a>1, `stull2102_reciprocal_word_downshift` identifies each normalized word with an actual shorter raw
reciprocal word of the same total length (dyadic downshift just prepends zeros);
`stull2102_firstHitting_raw_reciprocal_tail_of_one_lt` consequently proves the three estimates with the raw words in that slope range.
For other slope ranges the raw construction with the crossing-rate selection is not claimed (for 0<a<1 the raw points leave the
prefix cell, see 22.5); the three printed estimates are repaired by the normalized construction for every slope.

**Propositions 17, 18 and Lemma 19 as printed.**

- **Printed.** The construction takes, at every sufficiently large stage `j`, "such a binary string" `z` of length `h_j - s h_j`: any
  string with the near-target property of Lemma 15, of the form `(*)`. Proposition 17 concludes `dim(x, ax+b) <= 1+s+γ` from the
  near-target values. Proposition 18 (`h_j s < r <= h_j`) and Lemma 19 (`h_{j-1} < r <= s h_j`) conclude
  `K_r(x, ax+b) >= (1+s-γ) r` at every precision of the range, for every rational `γ > 0` and every sufficiently large `j`; the
  proof of Proposition 18 reads this off inequality (13), which holds at one precision only.
- **Problem.** Proposition 17 needs only one near-target precision per stage and holds for every admissible choice
  (`stull2102_proposition17_of_construction`, from `stull2102_proposition17_of_selected_precisions`). Proposition 18 and Lemma 19 are
  false for an admissible choice. Take the tower `T_0 = 1`, `T_{k+1} = 2^(32 T_k)` and a line whose slope (fractional part) and
  intercept both have binary digits zero on every `[8 T_k, 9 T_k)` (`stull2102_exists_gapped_parameters_shift`; the slope lies in
  `(c, c+1)` for `c = 0` or `c = 1`, so both `a < 1` and `a > 1` occur; slope one itself is excluded in the high-dimensional case,
  `stull2102_high_slope_ne_rational`). Their pair complexity is twice the number of kept digits up to a logarithm, so the pair has
  dimension in `(1, 16/9]`, and every printed scale `h_j` (the least `h >= 2 h_{j-1}` with `K_h(a,b) <= (d + 2^-j) h`) lies within a few
  percent of a gap end `9 T_k`, whence `h_{j+1} >= 2^(h_j)` from some index on
  (`stull2102_printed_schedule_sparse`). With `s = 1/1024` an abscissa that is zero on `[floor(s h_j), h_j)` has the plane point at
  precision `h_j + 1` within `h_j - 20` bits: the abscissa costs at most `s h_j`, the ordinate is a dyadic of `8 T_k + s h_j` digits
  refined to precision `h_j` (`stull2102_gapped_cheap_pair`). The all-zero word is the string `x_0` of `(*)` and it has the near-target
  property of Lemma 15: at the cut the cost is at least `(1+s) floor(s h_j)` up to a logarithm
  (`stull2102_fixed_cut_full_copy_lower` on a full reciprocal copy within `2^-floor(s h_j)`), at `h_j` it is below the line, and the
  cost is nondecreasing in the precision, so the first precision below the line is within a logarithm of it, uniformly over the
  tail of the abscissa (`stull2102_gapped_stage_crossing`); the tolerance `r/j` is met since `j <= log h_j`
  (`stull2102_gapped_zero_stages`). So Proposition 18 fails at `r = h_j` and Lemma 19 at `r = h_{j-1} + 1`, with `γ = s`, at every large
  stage (`stull2102_proposition18_lemma19_false`; the source has bounded deficiency, printed (12)). The selection of Lemma 15 does
  not determine the word: the proof of Lemma 15 (the minimum-rate crossing) and the printed statement differ.
- **Repair.** Select the word by the crossing rate, as in the proof of Lemma 15. For the normalized reciprocal construction this
  is `stull2102_firstHitting_fixed_cut_tail`, which also gives both lower bounds on the same stream, for every slope; on the same
  line it is `stull2102_gapped_line_normalized_repair`. For the raw reciprocal words it is
  `stull2102_firstHitting_raw_reciprocal_tail_of_one_lt` when `a > 1`; the raw words for `a <= 1` with the crossing-rate selection are
  not claimed, and are not a printed statement. Proved in Lean (refutation for slopes in `(0,1)` and `(1,2)`, the repairs, and
  Proposition 17 for every admissible choice).

### 22.4 Proposition 16(2) (pp. 16–17): a finite-scale counterexample [false as printed]

- **Printed.** The lower bound `K_r(x | a, b) ≥ s h_j + r − h_j` for `h_j ≤ r < s h_{j+1}` has no error term, and its proof loses a
  logarithmic term when it identifies finite conditioning with the oracle and applies Corollary 4.
- **Problem.** The printed bound is false for an admissible reference machine, with the same machine used for the precision
  complexities, the scale schedule and the relative randomness (12). The machine `stullReferenceMachine` is an optimal oracle
  prefix machine (`stullReferenceMachine_optimal`), uniformly in the oracle: program `0` prints the scalar `1/32`, programs `100`
  and `101` print two rational vectors in the plane, and `1^15 0` followed by `p` runs the library's optimal machine on `p`. Its
  complexities differ from the library's by a constant (`exists_stullReferencePrecisionNat_comparison`), so effective dimensions
  and bounded-deficiency relative randomness are unchanged. Take `a` slightly above `16` and `b` slightly above `10` with
  `dim(a, b) = 2` (`stull2102_exists_parameters_near`), `s = 1/2`, and a filler satisfying (12) whose first four digits are zero
  (`stull2102_exists_zero_prefix_filler`). The rational pair `(16, 10)` has a three-bit description, so the schedule starts with
  `h_1 = 4` (`stull2102_exists_firstHittingSchedule`). With the all-zero continuation at stages below the paper's unspecified
  threshold, at stage 1 the point `x` lies in `[0, 1/16]` and the program `0` prints a rational within `2^(−4)` of it, whatever
  the later stages are. Hence `K_4(x | a, b) ≤ 1` and `K_4^{a,b}(x) ≤ 1`, while the printed bound at `j = 1`, `r = 4` asks for `2`.
  This is `stull2102_proposition16_two_false`, for every stream with the printed copy structure, half-rate cuts, zero first
  continuation and canonical expansion; such a stream exists.
- **Stronger witness.** `stull2102_proposition16_selected_counterexample` uses a dimension-two pair with logarithmic lower
  deficiency and the exact even first-hitting tower `h₀ = 2`, `h₁ = 4`, `h_{j+1} = 2^{h_j}` (`stull2102_exists_even_firstHitting`),
  and a canonical half-rate stream with early zero continuations which, at every sufficiently late stage, has the strict `1/j`
  near-target tolerance at `h_j` uniformly over extensions of the prefix (`stull2102_halfRate_endpoint_selection`). All cuts are
  exact integers, the relative filler has bounded deficiency, and the violation is at `r = 4`, `j = 1`, with `4 < h₂/2`. This
  removes the floor-cut and later-selection caveats for the natural consistently indexed reading of Lemma 15; it does not
  establish a general fixed-cut all-copy lower guard.
- **Repair.** The lower bound with logarithmic loss is `stull2102_proposition16`; the dimension computation uses only that form.
  Proved in Lean.

### 22.5 Lemma 20 and equation (22) (pp. 22–25): the raw reciprocal shift [false as printed]

- **Printed.** Equation (22) adds a power of two divided by the slope to the left endpoint of a dyadic prefix interval; part (2)
  of Lemma 20 bounds the resulting variation by `n' − n` plus the bare term `log r`, with coefficient one. The reciprocal in the
  rendered text is `1/a`.
- **Problem.** Equation (22) fails for negative slope: adding a positive power of two divided by the slope to the left endpoint of
  a dyadic prefix interval leaves the interval (`stull2102_rawReciprocalShift_not_mem_prefixCell`). It also fails for every slope
  `0 < a < 1`: at the endpoint `n = m = h_j − ⌊s h_j⌋` the point `x_m = x + 2^(−⌊s h_j⌋)/a` lies strictly to the right of the
  dyadic cell of the prefix of length `⌊s h_j⌋` that it is claimed to extend, because `1/a > 1` exceeds one cell width
  (`stull2102_rawReciprocalShift_not_mem_prefixCell_of_lt_one`; with the printed quantifiers over all `n ≤ m`,
  `stull2102_rawReciprocalShift_not_forall_mem_prefixCell_of_lt_one`; the general threshold `a ≤ 2^(−(m−n))` is
  `stull2102_rawReciprocalShift_not_mem_prefixCell_of_le_pow`). Part (2) fails as printed
  already for positive slope: with coefficient one and the bare term `log r` it is false for the reference machine of 22.4, even
  for slope above `16`, where the raw shifts stay inside the prefix cell. Take the base word `00`, `H = 4`, `r = 4`,
  `16 < a < 16 + 1/128` and `10 < b < 10 + 1/128`. The point for `n = 1` has a three-bit description, the rational pair
  `(1/128, 10 + 1/8)`; for `n' = 2` neither short rational pair lies within `2^(−4)`, so every description uses the sixteen-bit
  simulation branch. The difference is at least `13`, while the printed bound is `1 + log₂ 4 = 3`
  (`stull2102_lemma20_two_false`). The argument is uniform in the intercept and needs no randomness or dimension hypothesis.
- **Repair.** Use the normalized truncated word, which fixes sign, size, carry and truncation, with a small positive normalized
  reciprocal increment: `stull2102_lemma20` gives the three estimates with a common logarithmic constant independent of the
  intercept for parts (1) and (3), and for part (2) with `n' − n` plus a logarithmic term. The asymptotic uses of Lemma 20 in
  Section 5 need only the logarithmic form. Proved in Lean.

### 22.6 Section 4.2 and Lemmas 10–13: overlapping copy instructions [gap]

The early intervals with cuts `⌊s h_j⌋` may overlap on the actual first-hitting schedule. `stull2102_low_copy_rule_inconsistent`
produces `a = 1/4`, `dim(a, b) = 1`, `0 < s < 1`, genuine first-hitting scales and a relative random filler, with cuts `0` and `1`
at stages 1 and 2; no single stream obeys every instruction, since zero-based bit `1` is required to be both `1` and `0`. This
refutes the well-definedness of the unguarded construction, not an inequality about an existing stream. The repair is to choose
`J₀` after which the blocks are separated and to copy only in those tail blocks, using the filler elsewhere and canonical indexing.
`stull2102_lemma10_all_stages` and `stull2102_separated_copy_lemmas` give all-stage recovery, both sharp filler bounds and
eventual copy and fresh lower rates on one repaired abscissa; finitely many initial stages are absorbed in constants, and
incompatible bits are not asserted. Theorem 9 is unaffected. Proved in Lean.

### 22.7 Lemma 8: uniformity of the cap constants [false as printed, for the all-point reading]

The constants may depend on the fixed capped point. The reading with common constants over all points is false; see entry 21.6
(`capOracle_all_points_uniform_false`, with the fixed-point forms `lutzStull_capLemma_uniformOracle` and
`lutzStull_capRetention_uniformOracle`). Proved in Lean.

### 22.8 Lemma 6: localized relative enumeration [remark]

The premises on p. 5 are relative to `A` and local to the open `2^(−m)` ball, while the two information
terms on the right are ordinary. `stull2102_lemma6` proves the full localized estimate for arbitrary
natural `m, r`, positive real rates and every base oracle, with logarithmic constant depending only on
the fixed line and point. `stull2102_lemma6_uniform` proves the stronger relative-right-hand-side
version, without a parameter complexity charge or a lower precision threshold. Proved in Lean.

## 23. J. H. Lutz and N. Lutz, "Algorithmic information, plane Kakeya sets, and conditional dimension" (arXiv:1511.00442v4)

### 23.1 Lemma 4: uniformity of the constant [remark; proved as printed]

The constant on p. 9 (also Appendix A.3, p. 20 of the PDF) is fixed before both points and both
precisions. The older per-oracle complexity comparison
`precisionComplexityNat_pointOracle_le_conditional_add_plainScale` permits the constant to depend
on the condition point, but this is a distinction between machine models, not a defect in the paper.
In the uniform-machine point-name model, `lutzStull_lemma5` proves the stronger relative inequality
with the constant fixed even before the base oracle. Specializing the base oracle to the empty set
gives the printed inequality, and setting the two precisions equal gives its final clause.
Proved in Lean; no correction to the paper is needed.

---

## Index of declarations

Every declaration named above, with its fully qualified name and the module that contains it. The
module path is the file path under the repository root with `/` replaced by `.` and `.lean` removed.

| Declaration | Module |
|---|---|
| `Kolmogorov.LutzMayordomo.lutzMayordomo_lemma6_3` | `EffectiveDimension.SelfSimilar.GeometricPackingLemma` |
| `Kolmogorov.PointToSet.BoundedDrawdownProfile` | `EffectiveDimension.Projections.BoundedDrawdownProjection` |
| `Kolmogorov.PointToSet.BoundedDrawdownProfile.projectionRowAt` | `EffectiveDimension.Projections.BoundedDrawdownProjection` |
| `Kolmogorov.PointToSet.CanonicalStoppingFamily` | `EffectiveDimension.SelfSimilar.SingletonStoppingCounterexample` |
| `Kolmogorov.PointToSet.Cholak.Lemma1Printed` | `EffectiveDimension.Distance.CholakLemmaOneCounterexample` |
| `Kolmogorov.PointToSet.Cholak.Theorem3` | `EffectiveDimension.Distance.CholakDefinitions` |
| `Kolmogorov.PointToSet.Cholak.Theorem3Repaired` | `EffectiveDimension.Distance.CholakTheoremThree` |
| `Kolmogorov.PointToSet.Cholak.cholak_lemma10` | `EffectiveDimension.Distance.CholakLemmaTen` |
| `Kolmogorov.PointToSet.Cholak.cholak_lemma10_line_grid` | `EffectiveDimension.Distance.CholakLineProfile` |
| `Kolmogorov.PointToSet.Cholak.cholak_lemma10_uniform` | `EffectiveDimension.Distance.CholakLemmaTen` |
| `Kolmogorov.PointToSet.Cholak.cholak_lemma2` | `EffectiveDimension.Distance.CholakWolff` |
| `Kolmogorov.PointToSet.Cholak.cholak_lemma2_zero_direction_counterexample` | `EffectiveDimension.Distance.CholakWolff` |
| `Kolmogorov.PointToSet.Cholak.cholak_lemma5` | `EffectiveDimension.Distance.CholakLemmaFive` |
| `Kolmogorov.PointToSet.Cholak.cholak_lemma5_printed_fourth_false` | `EffectiveDimension.Distance.CholakLemmaFive` |
| `Kolmogorov.PointToSet.Cholak.cholak_lemma8` | `EffectiveDimension.Distance.CholakLemmaEight` |
| `Kolmogorov.PointToSet.Cholak.cholak_lemma9` | `EffectiveDimension.Distance.CholakLemmaNine` |
| `Kolmogorov.PointToSet.Cholak.cholak_lemma9_at_points` | `EffectiveDimension.Distance.CholakLemmaNine` |
| `Kolmogorov.PointToSet.Cholak.cholak_long_chord_of_projection` | `EffectiveDimension.Distance.CholakLongChord` |
| `Kolmogorov.PointToSet.Cholak.cholak_theorem11` | `EffectiveDimension.Distance.CholakPinnedBounds` |
| `Kolmogorov.PointToSet.Cholak.cholak_theorem12` | `EffectiveDimension.Distance.CholakPinnedBounds` |
| `Kolmogorov.PointToSet.Cholak.cholak_theorem13` | `EffectiveDimension.Distance.CholakTheoremFour` |
| `Kolmogorov.PointToSet.Cholak.cholak_theorem3_of_pin_dimension` | `EffectiveDimension.Distance.CholakTheoremThree` |
| `Kolmogorov.PointToSet.Cholak.cholak_theorem3_origin_counterexample` | `EffectiveDimension.Distance.CholakCircleCounterexample` |
| `Kolmogorov.PointToSet.Cholak.cholak_theorem3_repaired` | `EffectiveDimension.Distance.CholakTheoremThree` |
| `Kolmogorov.PointToSet.Cholak.lemma1` | `EffectiveDimension.Distance.CholakDefinitions` |
| `Kolmogorov.PointToSet.Cholak.lemma1_printed_false` | `EffectiveDimension.Distance.CholakLemmaOneCounterexample` |
| `Kolmogorov.PointToSet.Cholak.theorem13_of_theorem4` | `EffectiveDimension.Distance.CholakExceptionalProjections` |
| `Kolmogorov.PointToSet.Cholak.theorem3_scale` | `EffectiveDimension.Distance.CholakDistanceScale` |
| `Kolmogorov.PointToSet.ClosedDomainRepresentedIFSIn.attractor_computable` | `EffectiveDimension.SelfSimilar.ComputableAttractorWithoutRatios` |
| `Kolmogorov.PointToSet.ClosedDomainRepresentedIFSIn.attractor_dimH_eq` | `EffectiveDimension.SelfSimilar.ComputableAttractorWithoutRatios` |
| `Kolmogorov.PointToSet.ClosedDomainRepresentedIFSIn.ratios_computableIn_of_separated` | `EffectiveDimension.SelfSimilar.ClosedDomainComputable` |
| `Kolmogorov.PointToSet.CsornyeiStullLemmaFourOnePrinted` | `EffectiveDimension.Projections.CsornyeiStullGoodPins` |
| `Kolmogorov.PointToSet.DaviesData.dimH_proj_upper` | `EffectiveDimension.Optimal.DaviesTheorem25` |
| `Kolmogorov.PointToSet.EuclideanDyadic.exists_positive_range_of_determinacy` | `EffectiveDimension.Optimal.DeterminedCoverGame` |
| `Kolmogorov.PointToSet.FS2309FullPair` | `EffectiveDimension.Distance.FiedlerStullFullDimensionPairs` |
| `Kolmogorov.PointToSet.FS2309GoodAllYellow` | `EffectiveDimension.Distance.FiedlerStullLemma35Deficit` |
| `Kolmogorov.PointToSet.FS2309Lemma28SaturatedPinned` | `EffectiveDimension.Distance.FiedlerStullLemma28Pinned` |
| `Kolmogorov.PointToSet.FS2309Lemma28SaturatedPrinted` | `EffectiveDimension.Distance.FiedlerStullLemma28Saturated` |
| `Kolmogorov.PointToSet.FS2309Lemma35Printed` | `EffectiveDimension.Distance.FiedlerStullLemma35Counterexample` |
| `Kolmogorov.PointToSet.FiedlerStullD0Member.profile` | `EffectiveDimension.Projections.FiedlerStullPrintedLemmas` |
| `Kolmogorov.PointToSet.FiedlerStullDsMember` | `EffectiveDimension.Projections.FiedlerStullPrintedSets` |
| `Kolmogorov.PointToSet.FiedlerStullDsMemberRepaired` | `EffectiveDimension.Projections.FiedlerStullPrintedSets` |
| `Kolmogorov.PointToSet.FiedlerStullML` | `EffectiveDimension.Projections.FiedlerStullPrintedSets` |
| `Kolmogorov.PointToSet.FiedlerStullProjectionRowAt` | `EffectiveDimension.Projections.BoundedDrawdownProjection` |
| `Kolmogorov.PointToSet.FiedlerStullProposition38DirectionUniform` | `EffectiveDimension.Projections.FiedlerStullProjectionBlockCounterexample` |
| `Kolmogorov.PointToSet.FiedlerStullProposition38DirectionUniformLiteralLog` | `EffectiveDimension.Projections.FiedlerStullProposition38Counterexample` |
| `Kolmogorov.PointToSet.FiedlerStullTheoremTenBound` | `EffectiveDimension.Projections.FiedlerStullTheoremTenGrowth` |
| `Kolmogorov.PointToSet.IntegerGameDeterminacy` | `EffectiveDimension.Optimal.DeterminedCoverGame` |
| `Kolmogorov.PointToSet.IsAhlforsDavidRegular` | `EffectiveDimension.Distance.FiedlerStull2408ADRegular` |
| `Kolmogorov.PointToSet.IsJumpOf` | `EffectiveDimension.Hyperspace.JumpScaleComparison` |
| `Kolmogorov.PointToSet.IsRelativeMartinLofRandomReal.boundedPrecisionDeficiency` | `EffectiveDimension.Euclidean.RelativeMartinLofRandomReal` |
| `Kolmogorov.PointToSet.IsRelativeMartinLofRandomReal.stullRandomBlockFiller` | `EffectiveDimension.Spectrum.StullMartinLofRandomBlock` |
| `Kolmogorov.PointToSet.IsRenWangFurstenbergSet` | `EffectiveDimension.Distance.RenWangFurstenbergTheorems` |
| `Kolmogorov.PointToSet.IsSubexponentialFactor.shift_add` | `EffectiveDimension.OuterMeasure.BallDominationEquivalence` |
| `Kolmogorov.PointToSet.LocallyComparableCoverNumbers` | `EffectiveDimension.Hyperspace.LocalLowerMinkowskiComparable` |
| `Kolmogorov.PointToSet.LutzLutzMayordomoTheorem51.lutzLutzMayordomo_theorem51_upper_withoutGaugeCondition_false` | `EffectiveDimension.Hyperspace.LutzLutzMayordomoTheorem51WithoutGaugeConditionCounterexample` |
| `Kolmogorov.PointToSet.LutzLutzMayordomoTheorem51.lutzLutzMayordomo_theorem51_withoutGaugeCondition_false` | `EffectiveDimension.Hyperspace.LutzLutzMayordomoTheorem51WithoutGaugeConditionCounterexample` |
| `Kolmogorov.PointToSet.LutzMayordomoLemma65Printed` | `EffectiveDimension.SelfSimilar.SingletonStoppingCounterexample` |
| `Kolmogorov.PointToSet.LutzMayordomoLemma65Separated` | `EffectiveDimension.SelfSimilar.StoppingFamilyExistence` |
| `Kolmogorov.PointToSet.MarkerTree.cell_mass_le` | `EffectiveDimension.Distance.FiedlerStullMarkerTreeCells` |
| `Kolmogorov.PointToSet.MarkerTree.markerStageTarget_of_mem_limitSet` | `EffectiveDimension.Distance.FiedlerStullMarkerTreeBranch` |
| `Kolmogorov.PointToSet.MarkerTree.tree_frostman` | `EffectiveDimension.Distance.FiedlerStullMarkerTreeFamily` |
| `Kolmogorov.PointToSet.MarkerTree.tree_retention` | `EffectiveDimension.Distance.FiedlerStullMarkerTreeRetention` |
| `Kolmogorov.PointToSet.MarkerTree.tree_valid` | `EffectiveDimension.Distance.FiedlerStullMarkerTreeValid` |
| `Kolmogorov.PointToSet.OSProp81DecoupledStatement` | `EffectiveDimension.Geometry.OSProp81Decoupled` |
| `Kolmogorov.PointToSet.OSProp81Partition` | `EffectiveDimension.Geometry.OSProp81Counterexample` |
| `Kolmogorov.PointToSet.OSProp81Statement` | `EffectiveDimension.Geometry.OSProp81Counterexample` |
| `Kolmogorov.PointToSet.OSWDyadicEstimate` | `EffectiveDimension.Geometry.OSWThm27Metric` |
| `Kolmogorov.PointToSet.OSWProposition52PrintedNonempty` | `EffectiveDimension.Geometry.RobustProjectionPrintedProp52` |
| `Kolmogorov.PointToSet.OSWTheorem13Printed` | `EffectiveDimension.Geometry.RobustProjectionPrinted` |
| `Kolmogorov.PointToSet.OSWTheorem27Nonempty` | `EffectiveDimension.Geometry.OSWThm27Metric` |
| `Kolmogorov.PointToSet.OSWTheorem27Printed` | `EffectiveDimension.Geometry.OSWThm27EmptySet` |
| `Kolmogorov.PointToSet.OSWThm27NonemptyEstimate` | `EffectiveDimension.Geometry.OSWThm27Metric` |
| `Kolmogorov.PointToSet.PinnedBallMassLowerSemicomputable.of_computable` | `EffectiveDimension.Distance.StullPinnedMeasureDeficit` |
| `Kolmogorov.PointToSet.RenWangTheorem11Printed` | `EffectiveDimension.Distance.RenWangFurstenbergTheorems` |
| `Kolmogorov.PointToSet.RenWangTheorem12Printed` | `EffectiveDimension.Distance.RenWangFurstenbergTheorems` |
| `Kolmogorov.PointToSet.StullProjectionCutoffPrinted` | `EffectiveDimension.Distance.StullProjectionCutoffCounterexample` |
| `Kolmogorov.PointToSet.UnitIncrementProfile` | `EffectiveDimension.Projections.UnitIncrementProjection` |
| `Kolmogorov.PointToSet.UnitIncrementProfile.projectionRow` | `EffectiveDimension.Projections.UnitIncrementProjection` |
| `Kolmogorov.PointToSet.WeightedTree.Valid.exists_measure` | `EffectiveDimension.Distance.WeightedTreeMeasure` |
| `Kolmogorov.PointToSet.actualGaugePackingDimension_le_sup_gaugedStrongPointDimension_of_radiusCompatible` | `EffectiveDimension.Gauge.GaugedPackingReverse` |
| `Kolmogorov.PointToSet.anchoredHyperspace` | `EffectiveDimension.Hyperspace.AnchoredHyperspace` |
| `Kolmogorov.PointToSet.billingsleyDimension_eq_lowerComplexityRate` | `EffectiveDimension.Dimension.BillingsleyEquality` |
| `Kolmogorov.PointToSet.billingsleyStrongDimension_eq_upperComplexityRate` | `EffectiveDimension.Dimension.BillingsleyEquality` |
| `Kolmogorov.PointToSet.boundedDrawdownProfile_of_dimensionGap` | `EffectiveDimension.Projections.BoundedDrawdownProjection` |
| `Kolmogorov.PointToSet.capOracle_all_clauses` | `EffectiveDimension.UniformOracle.CapOracle` |
| `Kolmogorov.PointToSet.capOracle_all_points_uniform_false` | `EffectiveDimension.UniformOracle.CapOracleUniformityCounterexample` |
| `Kolmogorov.PointToSet.cholak_observation6` | `EffectiveDimension.Distance.CholakCircleObservations` |
| `Kolmogorov.PointToSet.cholak_observation6_projection` | `EffectiveDimension.Distance.CholakCircleObservations` |
| `Kolmogorov.PointToSet.cholak_observation6_zero_chord` | `EffectiveDimension.Distance.CholakCircleObservations` |
| `Kolmogorov.PointToSet.complementaryPair_pointDimensions_toReal` | `EffectiveDimension.Products.ComplementaryPairComplexity` |
| `Kolmogorov.PointToSet.complementaryWord_oraclePreservation` | `EffectiveDimension.Products.ComplementaryConditionalComplexity` |
| `Kolmogorov.PointToSet.cs_dyadicMeasure_retention_ae` | `EffectiveDimension.Projections.CsornyeiStullGoodPins` |
| `Kolmogorov.PointToSet.csornyeiStull_discrete_radial` | `EffectiveDimension.Projections.CsornyeiStullDiscreteRadial` |
| `Kolmogorov.PointToSet.csornyeiStull_goodPins_fixedOracle` | `EffectiveDimension.Projections.CsornyeiStullGoodPins` |
| `Kolmogorov.PointToSet.csornyeiStull_lemma4_1_counterexample` | `EffectiveDimension.Projections.CsornyeiStullGoodPins` |
| `Kolmogorov.PointToSet.csornyeiStull_square_singleton_hypotheses` | `EffectiveDimension.Projections.CsornyeiStullGoodPins` |
| `Kolmogorov.PointToSet.csornyeiStull_square_singleton_zero_dimensions` | `EffectiveDimension.Projections.CsornyeiStullGoodPins` |
| `Kolmogorov.PointToSet.csornyeiStull_theorem11` | `EffectiveDimension.Projections.CsornyeiStullTheorems11And12` |
| `Kolmogorov.PointToSet.csornyeiStull_theorem12` | `EffectiveDimension.Projections.CsornyeiStullTheorems11And12` |
| `Kolmogorov.PointToSet.csornyeiStull_theorem13_collinear` | `EffectiveDimension.Projections.CsornyeiStullTheorem13` |
| `Kolmogorov.PointToSet.csornyeiStull_theorem13_noncollinear` | `EffectiveDimension.Projections.CsornyeiStullTheorem13` |
| `Kolmogorov.PointToSet.csornyeiStull_theorem2_1` | `EffectiveDimension.Projections.CsornyeiStullIncidence` |
| `Kolmogorov.PointToSet.csornyeiStull_theorem2_1_bounded` | `EffectiveDimension.Projections.CsornyeiStullBoundedIncidence` |
| `Kolmogorov.PointToSet.csornyeiStull_theorem37_fixedWindow` | `EffectiveDimension.Projections.CsornyeiStullFixedWindow` |
| `Kolmogorov.PointToSet.csornyeiStull_theorem3_5` | `EffectiveDimension.Projections.CsornyeiStullChartDimensions` |
| `Kolmogorov.PointToSet.csornyeiStull_theorem3_7` | `EffectiveDimension.Projections.CsornyeiStullDirectionWindow` |
| `Kolmogorov.PointToSet.csornyeiStull_theorem4_3_counterexample` | `EffectiveDimension.Projections.CsornyeiStullLineWitness` |
| `Kolmogorov.PointToSet.csornyeiStull_theorem4_3_fixedOracle` | `EffectiveDimension.Projections.CsornyeiStullLineWitness` |
| `Kolmogorov.PointToSet.cubeDominatesRat_iff_ballDominatesRat_of_locallyOptimal` | `EffectiveDimension.OuterMeasure.BallDominationEquivalence` |
| `Kolmogorov.PointToSet.cubeDominatesRat_prefixComplexity_iff_ballDominatesRat` | `EffectiveDimension.OuterMeasure.BallDominationEquivalence` |
| `Kolmogorov.PointToSet.daviesSelectedStream_projection_upper` | `EffectiveDimension.Optimal.DaviesSelector` |
| `Kolmogorov.PointToSet.davies_dimH_le_proj_add_one` | `EffectiveDimension.Optimal.DaviesFibre` |
| `Kolmogorov.PointToSet.decoratedTree_exponentialCoveringMass_tendsto_zero` | `EffectiveDimension.Gauge.GaugedTricotLemma23Counterexample` |
| `Kolmogorov.PointToSet.decoratedTree_gaugedHausdorff_counterexample` | `EffectiveDimension.Gauge.DecoratedTreeCounterexample` |
| `Kolmogorov.PointToSet.decoratedTree_gaugedPacking_counterexample` | `EffectiveDimension.Gauge.DecoratedTreePackingCounterexample` |
| `Kolmogorov.PointToSet.decoratedTree_gaugedUpperMinkowskiDimension_le_one` | `EffectiveDimension.Gauge.GaugedTricotLemma23Counterexample` |
| `Kolmogorov.PointToSet.decoratedTree_lemma23_part2_counterexample` | `EffectiveDimension.Gauge.GaugedTricotLemma23Counterexample` |
| `Kolmogorov.PointToSet.decoratedTree_openBallCoveringNumber_le` | `EffectiveDimension.Gauge.GaugedTricotLemma23Counterexample` |
| `Kolmogorov.PointToSet.decoratedTree_plainGaugedHausdorff_counterexample` | `EffectiveDimension.Gauge.PlainGaugedPointToSet` |
| `Kolmogorov.PointToSet.decoratedTree_two_le_actualGaugePackingDimension` | `EffectiveDimension.Gauge.DecoratedTreePackingCounterexample` |
| `Kolmogorov.PointToSet.deltaCells_neg_subset` | `EffectiveDimension.Geometry.DeltaSumDifferenceInequality` |
| `Kolmogorov.PointToSet.deltaCount_neg_le` | `EffectiveDimension.Geometry.DeltaSumDifferenceInequality` |
| `Kolmogorov.PointToSet.deltaCount_sum_le` | `EffectiveDimension.Geometry.DeltaPluennecke` |
| `Kolmogorov.PointToSet.dimH_lineFamilyParameters_le` | `EffectiveDimension.Distance.RenWangFurstenbergLines` |
| `Kolmogorov.PointToSet.dimH_pinnedDistanceSet_eq_of_dimH_eq_zero` | `EffectiveDimension.Distance.FiedlerStullUniversalPinCases` |
| `Kolmogorov.PointToSet.discreteReal_actualGaugePackingDimension_eq_zero` | `EffectiveDimension.Gauge.GaugedTricotLemma23` |
| `Kolmogorov.PointToSet.discreteReal_gaugedUpperMinkowskiDimension_eq_top` | `EffectiveDimension.Gauge.GaugedTricotLemma23` |
| `Kolmogorov.PointToSet.discreteReal_lemma23_counterexample` | `EffectiveDimension.Gauge.GaugedTricotLemma23` |
| `Kolmogorov.PointToSet.dyadic_finite_window_complexity_profile_conditional_uniform` | `EffectiveDimension.Projections.DyadicConditionalWindowProfile` |
| `Kolmogorov.PointToSet.dyadic_finite_window_complexity_profile_uniform` | `EffectiveDimension.Projections.DyadicFiniteWindowUniform` |
| `Kolmogorov.PointToSet.euclideanPackingDimension_eq_iSup_productGain` | `EffectiveDimension.Products.PackingProductGain` |
| `Kolmogorov.PointToSet.euclideanPointOracle_le_conditionalDimension` | `EffectiveDimension.Products.ConditionalDimension` |
| `Kolmogorov.PointToSet.euclideanPointOracle_le_conditionalPrecision` | `EffectiveDimension.Products.ConditionalDimension` |
| `Kolmogorov.PointToSet.euclideanPointOracle_le_conditionalUpperDimension` | `EffectiveDimension.Intersections.MixedChain` |
| `Kolmogorov.PointToSet.euclideanProduct_dimension_lower_iff` | `EffectiveDimension.Products.ProductEmptyFactor` |
| `Kolmogorov.PointToSet.euclideanRationalReportOuterMeasure_sound` | `EffectiveDimension.OuterMeasure.RationalEnumerationClass` |
| `Kolmogorov.PointToSet.exists_borel_subset_dimH_eq_of_determinacy` | `EffectiveDimension.Optimal.StullDeterminacy` |
| `Kolmogorov.PointToSet.exists_canonicalStoppingFamily_dyadicHalf` | `EffectiveDimension.SelfSimilar.StoppingFamilyExistence` |
| `Kolmogorov.PointToSet.exists_canonicalStoppingFamily_of_computable_ratios` | `EffectiveDimension.SelfSimilar.StoppingFamilyExistence` |
| `Kolmogorov.PointToSet.exists_canonicalStoppingFamily_of_separated` | `EffectiveDimension.SelfSimilar.StoppingFamilyExistence` |
| `Kolmogorov.PointToSet.exists_cell_piece` | `EffectiveDimension.Distance.DeltaSetEnergy` |
| `Kolmogorov.PointToSet.exists_compact_dimH_gt_of_determinacy` | `EffectiveDimension.Optimal.StullDeterminacy` |
| `Kolmogorov.PointToSet.exists_complementaryLegalPoint_lemmas11_12` | `EffectiveDimension.Products.ComplementaryLegalPairComplexity` |
| `Kolmogorov.PointToSet.exists_complementaryLegalWords_logarithmicRetention` | `EffectiveDimension.Products.ComplementaryLegalHistory` |
| `Kolmogorov.PointToSet.exists_dirCube_le_volume_image` | `EffectiveDimension.Distance.CubeMarstrand` |
| `Kolmogorov.PointToSet.exists_dyadic_class` | `EffectiveDimension.Distance.RW51Low` |
| `Kolmogorov.PointToSet.exists_dyadic_radial_separation_probability_counterexample` | `EffectiveDimension.Projections.DiscreteRadialSeparation` |
| `Kolmogorov.PointToSet.exists_factorial_point_strongDimension_ge_one` | `EffectiveDimension.Gauge.LutzLutzMayordomoTheorem42PartOneCounterexample` |
| `Kolmogorov.PointToSet.exists_fiedlerStullTheoremTen_direction` | `EffectiveDimension.Projections.FiedlerStullTheoremTenScope` |
| `Kolmogorov.PointToSet.exists_frame` | `EffectiveDimension.Geometry.RingFrame` |
| `Kolmogorov.PointToSet.exists_globallyOptimalOuterMeasure_of_enumeration` | `EffectiveDimension.OuterMeasure.RationalEnumerationMixture` |
| `Kolmogorov.PointToSet.exists_growthThreshold_of_dimension` | `EffectiveDimension.Projections.FiedlerStullTheoremTenGrowth` |
| `Kolmogorov.PointToSet.exists_hamelBasis_dimension` | `EffectiveDimension.Hamel.HamelBasisOfDimension` |
| `Kolmogorov.PointToSet.exists_hamelBasis_dimension_eq_of_mem_Icc` | `EffectiveDimension.Hamel.HamelBasisExact` |
| `Kolmogorov.PointToSet.exists_hamelBasis_dimension_zero` | `EffectiveDimension.Hamel.HamelBasisOfDimension` |
| `Kolmogorov.PointToSet.exists_heavy_ball` | `EffectiveDimension.Geometry.RingLocalize` |
| `Kolmogorov.PointToSet.exists_isRelativeMartinLofRandomReal` | `EffectiveDimension.Euclidean.RelativeMartinLofRandomExists` |
| `Kolmogorov.PointToSet.exists_line_piece` | `EffectiveDimension.Geometry.RobustProjectionTransfer` |
| `Kolmogorov.PointToSet.exists_mem_iInter_of_compact_refinement` | `EffectiveDimension.Distance.FiedlerStull2408Theorem44` |
| `Kolmogorov.PointToSet.exists_outerMeasure_dyadic_normalization` | `EffectiveDimension.OuterMeasure.RationalEnumerationMixture` |
| `Kolmogorov.PointToSet.exists_pin_le_of_two_measures` | `EffectiveDimension.Distance.FiedlerStullPinnedPackingSqrtTwo` |
| `Kolmogorov.PointToSet.exists_radialLineHausdorffOracle` | `EffectiveDimension.Projections.RadialLineParameters` |
| `Kolmogorov.PointToSet.exists_radial_good_pair` | `EffectiveDimension.Projections.RadialFrostmanPairs` |
| `Kolmogorov.PointToSet.exists_separated_incidence_pair` | `EffectiveDimension.Geometry.FiniteIncidence` |
| `Kolmogorov.PointToSet.exists_stull2102_high_firstHittingSchedule` | `EffectiveDimension.Spectrum.StullFixedCutFirstHitting` |
| `Kolmogorov.PointToSet.exists_stullLogDeficientFiller` | `EffectiveDimension.Spectrum.StullLogDeficientFiller` |
| `Kolmogorov.PointToSet.exists_stullRandomBlockFiller` | `EffectiveDimension.Spectrum.StullRandomBlockTranslation` |
| `Kolmogorov.PointToSet.exists_stullReferencePrecisionNat_comparison` | `EffectiveDimension.Spectrum.StullReferenceMachine` |
| `Kolmogorov.PointToSet.exists_translate_overlap` | `EffectiveDimension.Geometry.SumProductElimination` |
| `Kolmogorov.PointToSet.exponentialGauge_hasPrecisionFamily` | `EffectiveDimension.Gauge.ExponentialGauge` |
| `Kolmogorov.PointToSet.factorialHyperspace_jumpGauge_hypotheses_and_failure` | `EffectiveDimension.Hyperspace.JumpGaugeHypotheses` |
| `Kolmogorov.PointToSet.factorialHyperspace_jumpPackingDimension_eq_zero` | `EffectiveDimension.Hyperspace.FactorialJumpPackingZero` |
| `Kolmogorov.PointToSet.factorialHyperspace_jumpUpperMinkowskiDimension_eq_one` | `EffectiveDimension.Hyperspace.FactorialMinkowskiExact` |
| `Kolmogorov.PointToSet.factorialHyperspace_radiusPackingDimension_eq_one` | `EffectiveDimension.Hyperspace.FactorialRadiusPacking` |
| `Kolmogorov.PointToSet.factorialProduct_actualGaugePackingDimension_eq_zero` | `EffectiveDimension.Gauge.LutzLutzMayordomoTheorem42PartOneCounterexample` |
| `Kolmogorov.PointToSet.factorialProduct_one_le_radiusPackingDimension` | `EffectiveDimension.Gauge.LutzLutzMayordomoTheorem42PartOneRadiusPacking` |
| `Kolmogorov.PointToSet.fiedlerStull2309_equation28` | `EffectiveDimension.Distance.FiedlerStullEquation28` |
| `Kolmogorov.PointToSet.fiedlerStull2309_equation28_capped` | `EffectiveDimension.Distance.FiedlerStullEquation28` |
| `Kolmogorov.PointToSet.fiedlerStull2309_equation28_uncapped_obstruction` | `EffectiveDimension.Distance.FiedlerStullEquation28` |
| `Kolmogorov.PointToSet.fiedlerStull2309_equation9` | `EffectiveDimension.Distance.FiedlerStullPartitionDistanceBound` |
| `Kolmogorov.PointToSet.fiedlerStull2309_lemma13` | `EffectiveDimension.Projections.FiedlerStullInformationLemmas` |
| `Kolmogorov.PointToSet.fiedlerStull2309_lemma22` | `EffectiveDimension.Distance.FiedlerStullDistanceLemmas` |
| `Kolmogorov.PointToSet.fiedlerStull2309_lemma27` | `EffectiveDimension.Distance.FiedlerStullYellowInformation` |
| `Kolmogorov.PointToSet.fiedlerStull2309_lemma39` | `EffectiveDimension.Distance.FiedlerStullLemma39` |
| `Kolmogorov.PointToSet.fiedlerStull2309_lemma39_of_effectivelyCompact` | `EffectiveDimension.Distance.FiedlerStullLemma39` |
| `Kolmogorov.PointToSet.fiedlerStull2309_lemma39_of_measureOracle` | `EffectiveDimension.Distance.FiedlerStullHausdorffWitness` |
| `Kolmogorov.PointToSet.fiedlerStull2309_observation12` | `EffectiveDimension.Distance.FiedlerStullPinnedCompactness` |
| `Kolmogorov.PointToSet.fiedlerStull2408CapLong38` | `EffectiveDimension.Distance.FiedlerStull2408Theorem39` |
| `Kolmogorov.PointToSet.fiedlerStull2408Corollary3` | `EffectiveDimension.Distance.FiedlerStull2408Theorem35` |
| `Kolmogorov.PointToSet.fiedlerStull2408Corollary36` | `EffectiveDimension.Distance.FiedlerStull2408Theorem35` |
| `Kolmogorov.PointToSet.fiedlerStull2408Corollary41` | `EffectiveDimension.Distance.FiedlerStull2408Theorem40` |
| `Kolmogorov.PointToSet.fiedlerStull2408Corollary5` | `EffectiveDimension.Distance.FiedlerStull2408Theorem44` |
| `Kolmogorov.PointToSet.fiedlerStull2408NearRegularSeparation` | `EffectiveDimension.Distance.FiedlerStull2408Theorem39` |
| `Kolmogorov.PointToSet.fiedlerStull2408Theorem2` | `EffectiveDimension.Distance.FiedlerStull2408Theorem35` |
| `Kolmogorov.PointToSet.fiedlerStull2408Theorem2_regular` | `EffectiveDimension.Distance.FiedlerStull2408Theorem35` |
| `Kolmogorov.PointToSet.fiedlerStull2408Theorem31` | `EffectiveDimension.Distance.FiedlerStull2408Theorem31` |
| `Kolmogorov.PointToSet.fiedlerStull2408Theorem35` | `EffectiveDimension.Distance.FiedlerStull2408Theorem35` |
| `Kolmogorov.PointToSet.fiedlerStull2408Theorem39` | `EffectiveDimension.Distance.FiedlerStull2408Theorem39` |
| `Kolmogorov.PointToSet.fiedlerStull2408Theorem4` | `EffectiveDimension.Distance.FiedlerStull2408Theorem44` |
| `Kolmogorov.PointToSet.fiedlerStull2408Theorem40` | `EffectiveDimension.Distance.FiedlerStull2408Theorem40` |
| `Kolmogorov.PointToSet.fiedlerStull2408Theorem40_commonPin_or_cover` | `EffectiveDimension.Distance.FiedlerStullUniversalPinCases` |
| `Kolmogorov.PointToSet.fiedlerStull2408Theorem40_pin` | `EffectiveDimension.Distance.FiedlerStull2408Theorem40` |
| `Kolmogorov.PointToSet.fiedlerStull2408Theorem43` | `EffectiveDimension.Distance.FiedlerStull2408Theorem44` |
| `Kolmogorov.PointToSet.fiedlerStull2408Theorem44` | `EffectiveDimension.Distance.FiedlerStull2408Theorem44` |
| `Kolmogorov.PointToSet.fiedlerStull2408Theorem6` | `EffectiveDimension.Distance.FiedlerStull2408Theorem44` |
| `Kolmogorov.PointToSet.fiedlerStull2408_badPinCover` | `EffectiveDimension.Distance.FiedlerStullPinStrata` |
| `Kolmogorov.PointToSet.fiedlerStull2408_badPinStratum` | `EffectiveDimension.Distance.FiedlerStullPinStrata` |
| `Kolmogorov.PointToSet.fiedlerStull2408_badPins_hausdorffNull` | `EffectiveDimension.Distance.FiedlerStullPinStrata` |
| `Kolmogorov.PointToSet.fiedlerStull2408_closePair_profile` | `EffectiveDimension.Distance.FiedlerStull2408ClosePairWitness` |
| `Kolmogorov.PointToSet.fiedlerStull2408_commonPin` | `EffectiveDimension.Distance.FiedlerStull2408Theorem44` |
| `Kolmogorov.PointToSet.fiedlerStull2408_commonPin_of_hausdorffPos` | `EffectiveDimension.Distance.FiedlerStullPinStrata` |
| `Kolmogorov.PointToSet.fiedlerStull2408_commonPin_of_noCover` | `EffectiveDimension.Distance.FiedlerStullPinStrata` |
| `Kolmogorov.PointToSet.fiedlerStull2408_commonPin_of_one_lt` | `EffectiveDimension.Distance.FiedlerStullUniversalPinCases` |
| `Kolmogorov.PointToSet.fiedlerStull2408_commonPin_of_subset_hausdorffPos` | `EffectiveDimension.Distance.FiedlerStullUniversalPinCases` |
| `Kolmogorov.PointToSet.fiedlerStull2408_equation19` | `EffectiveDimension.Distance.FiedlerStull2408TealDistance` |
| `Kolmogorov.PointToSet.fiedlerStull2408_goodPins_fixedOracle` | `EffectiveDimension.Distance.FiedlerStull2408Theorem44` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma12` | `EffectiveDimension.Projections.FiedlerStull2408Preliminaries` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma16` | `EffectiveDimension.Projections.FiedlerStullNormalLine` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma16_separateCentres` | `EffectiveDimension.Projections.FiedlerStull2408SeparateCentres` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma19_counterexample` | `EffectiveDimension.Distance.FiedlerStull2408ColourPartition` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma19_counterexample_slope_colours` | `EffectiveDimension.Distance.FiedlerStull2408SlopeColoursCounterexample` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma19_integer_profile` | `EffectiveDimension.Distance.FiedlerStull2408SlopeColours` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma19_slope_colours` | `EffectiveDimension.Distance.FiedlerStull2408SlopeColours` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma21_window` | `EffectiveDimension.Distance.FiedlerStull2408LocalDistance` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma22` | `EffectiveDimension.Distance.FiedlerStull2408Lemma22` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma22_large_right` | `EffectiveDimension.Distance.FiedlerStull2408LocalDistance` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma23` | `EffectiveDimension.Distance.FiedlerStull2408GoodPartition` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma23_finite_counterexample` | `EffectiveDimension.Distance.FiedlerStull2408GoodPartitionCounterexample` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma25` | `EffectiveDimension.Distance.FiedlerStull2408YellowGrowth` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma25_finite_counterexample` | `EffectiveDimension.Distance.FiedlerStull2408YellowCounterexample` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma27_real` | `EffectiveDimension.Distance.FiedlerStull2408TealGrowth` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma27_selected` | `EffectiveDimension.Distance.FiedlerStull2408SelectedTeal` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma28_selected` | `EffectiveDimension.Distance.FiedlerStull2408TealGrowth` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma29` | `EffectiveDimension.Distance.FiedlerStull2408ChordDomain` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma29_unit` | `EffectiveDimension.Distance.FiedlerStull2408ChordDomain` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma30_selected` | `EffectiveDimension.Distance.FiedlerStull2408TealDistance` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma33` | `EffectiveDimension.Distance.FiedlerStull2408Lemma33` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma33_fixedOracle` | `EffectiveDimension.Distance.FiedlerStull2408Lemma33FixedOracle` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma33_pin` | `EffectiveDimension.Distance.FiedlerStull2408Lemma33` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma34` | `EffectiveDimension.Distance.FiedlerStull2408Lemma34` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma34_exactSlope` | `EffectiveDimension.Distance.FiedlerStull2408ExactSlope` |
| `Kolmogorov.PointToSet.fiedlerStull2408_lemma9_signed_counterexample` | `EffectiveDimension.UniformOracle.FiedlerStull2408CapCounterexample` |
| `Kolmogorov.PointToSet.fiedlerStull2408_partition_sum` | `EffectiveDimension.Distance.FiedlerStull2408Partition` |
| `Kolmogorov.PointToSet.fiedlerStull2408_projection_exactSlope` | `EffectiveDimension.Distance.FiedlerStull2408ExactSlope` |
| `Kolmogorov.PointToSet.fiedlerStull2408_proposition17` | `EffectiveDimension.Projections.FiedlerStull2408Proposition17` |
| `Kolmogorov.PointToSet.fiedlerStull2408_teal_reconstruction_with_deficit` | `EffectiveDimension.Distance.FiedlerStull2408TealRounded` |
| `Kolmogorov.PointToSet.fiedlerStull2408_theorem11` | `EffectiveDimension.Projections.FiedlerStull2408Theorem11` |
| `Kolmogorov.PointToSet.fiedlerStull2408_theorem31_slack` | `EffectiveDimension.Distance.FiedlerStull2408Theorem31` |
| `Kolmogorov.PointToSet.fiedlerStull2408_weaklyRegular_lower` | `EffectiveDimension.Distance.FiedlerStull2408Theorem40` |
| `Kolmogorov.PointToSet.fiedlerStullBeta_closed` | `EffectiveDimension.Distance.FiedlerStullTheorem32Algebra` |
| `Kolmogorov.PointToSet.fiedlerStullCorollary33` | `EffectiveDimension.Distance.FiedlerStullTheorem32` |
| `Kolmogorov.PointToSet.fiedlerStullD0` | `EffectiveDimension.Projections.FiedlerStullPrintedSets` |
| `Kolmogorov.PointToSet.fiedlerStullDistance_lower_of_dimensionGap` | `EffectiveDimension.Distance.DimensionGapPinnedDistance` |
| `Kolmogorov.PointToSet.fiedlerStullDistance_of_regularPin` | `EffectiveDimension.Distance.UnitIncrementPinnedDistance` |
| `Kolmogorov.PointToSet.fiedlerStullDistance_of_unitIncrements` | `EffectiveDimension.Distance.UnitIncrementPinnedDistance` |
| `Kolmogorov.PointToSet.fiedlerStullDs` | `EffectiveDimension.Projections.FiedlerStullPrintedSets` |
| `Kolmogorov.PointToSet.fiedlerStullDs_lowerBox` | `EffectiveDimension.Projections.FiedlerStullPrintedLemmas` |
| `Kolmogorov.PointToSet.fiedlerStullLemma14_uniformOracle` | `EffectiveDimension.Projections.FiedlerStullLemma14Uniform` |
| `Kolmogorov.PointToSet.fiedlerStullLemma35` | `EffectiveDimension.Distance.FiedlerStullLemma35` |
| `Kolmogorov.PointToSet.fiedlerStullLemma35_allYellow` | `EffectiveDimension.Distance.FiedlerStullLemma35` |
| `Kolmogorov.PointToSet.fiedlerStullLemma35_oracle` | `EffectiveDimension.Distance.FiedlerStullPinnedPackingSqrtTwo` |
| `Kolmogorov.PointToSet.fiedlerStullLemma35_packing` | `EffectiveDimension.Distance.FiedlerStullLemma35` |
| `Kolmogorov.PointToSet.fiedlerStullPinnedCorollary2` | `EffectiveDimension.Distance.FiedlerStullTheorem5` |
| `Kolmogorov.PointToSet.fiedlerStullPinnedCorollary3` | `EffectiveDimension.Distance.FiedlerStullTheorem5` |
| `Kolmogorov.PointToSet.fiedlerStullPinnedTheorem1` | `EffectiveDimension.Distance.FiedlerStullTheorem5` |
| `Kolmogorov.PointToSet.fiedlerStullPinnedTheorem1_eq_one` | `EffectiveDimension.Distance.FiedlerStullTheorem5` |
| `Kolmogorov.PointToSet.fiedlerStullProposition23` | `EffectiveDimension.Distance.FiedlerStullTheorem6` |
| `Kolmogorov.PointToSet.fiedlerStullProposition38` | `EffectiveDimension.Projections.FiedlerStullProposition38` |
| `Kolmogorov.PointToSet.fiedlerStullProposition38Pointwise` | `EffectiveDimension.Projections.FiedlerStullProposition38Pointwise` |
| `Kolmogorov.PointToSet.fiedlerStullPropositionFour_ADRegular` | `EffectiveDimension.Projections.FiedlerStullPropositionFour` |
| `Kolmogorov.PointToSet.fiedlerStullPropositionFour_weaklyRegular` | `EffectiveDimension.Projections.FiedlerStullPropositionFour` |
| `Kolmogorov.PointToSet.fiedlerStullPropositionFour_weaklyRegular_exact` | `EffectiveDimension.Projections.FiedlerStullExactPadding` |
| `Kolmogorov.PointToSet.fiedlerStullPropositionSix` | `EffectiveDimension.Projections.FiedlerStullPropositionSix` |
| `Kolmogorov.PointToSet.fiedlerStullPropositionSix_dimension_obstruction` | `EffectiveDimension.Projections.FiedlerStullRegularFamilies` |
| `Kolmogorov.PointToSet.fiedlerStullPropositionSix_exact` | `EffectiveDimension.Projections.FiedlerStullExactPadding` |
| `Kolmogorov.PointToSet.fiedlerStullPropositionTwenty_constant_precision` | `EffectiveDimension.Projections.FiedlerStullRetentionPrecision` |
| `Kolmogorov.PointToSet.fiedlerStullPropositionTwenty_dimension_strip` | `EffectiveDimension.Projections.FiedlerStullDimensionStrip` |
| `Kolmogorov.PointToSet.fiedlerStullPropositionTwenty_printedCoefficient_counterexample` | `EffectiveDimension.Projections.FiedlerStullCoefficientCounterexample` |
| `Kolmogorov.PointToSet.fiedlerStullPropositionTwenty_qualitative` | `EffectiveDimension.Projections.FiedlerStullWeakSparse` |
| `Kolmogorov.PointToSet.fiedlerStullPropositionTwenty_slope` | `EffectiveDimension.Projections.FiedlerStullPropositionFour` |
| `Kolmogorov.PointToSet.fiedlerStullTealReconstruction_of_rowAt` | `EffectiveDimension.Distance.SingleLossTealReconstruction` |
| `Kolmogorov.PointToSet.fiedlerStullTheorem16` | `EffectiveDimension.Projections.FiedlerStullTheorem16` |
| `Kolmogorov.PointToSet.fiedlerStullTheorem32` | `EffectiveDimension.Distance.FiedlerStullTheorem32` |
| `Kolmogorov.PointToSet.fiedlerStullTheorem32_eq_one` | `EffectiveDimension.Distance.FiedlerStullTheorem32` |
| `Kolmogorov.PointToSet.fiedlerStullTheorem36` | `EffectiveDimension.Distance.FiedlerStullTheorem36` |
| `Kolmogorov.PointToSet.fiedlerStullTheorem37` | `EffectiveDimension.Distance.FiedlerStullTheorem37` |
| `Kolmogorov.PointToSet.fiedlerStullTheorem4` | `EffectiveDimension.Distance.FiedlerStullTheorem4` |
| `Kolmogorov.PointToSet.fiedlerStullTheorem43` | `EffectiveDimension.Distance.FiedlerStullTheorem43` |
| `Kolmogorov.PointToSet.fiedlerStullTheorem5` | `EffectiveDimension.Distance.FiedlerStullTheorem5` |
| `Kolmogorov.PointToSet.fiedlerStullTheorem5_eq_one` | `EffectiveDimension.Distance.FiedlerStullTheorem5` |
| `Kolmogorov.PointToSet.fiedlerStullTheorem6` | `EffectiveDimension.Distance.FiedlerStullTheorem6` |
| `Kolmogorov.PointToSet.fiedlerStullTheorem7` | `EffectiveDimension.Distance.FiedlerStullTheorem7` |
| `Kolmogorov.PointToSet.fiedlerStullTheoremTen_ae` | `EffectiveDimension.Projections.FiedlerStullTheoremTenScope` |
| `Kolmogorov.PointToSet.fiedlerStullTheoremTen_ofDimension` | `EffectiveDimension.Projections.FiedlerStullTheoremTenGrowth` |
| `Kolmogorov.PointToSet.fiedlerStullTheoremTen_ofGrowth` | `EffectiveDimension.Projections.FiedlerStullTheoremTenGrowth` |
| `Kolmogorov.PointToSet.fiedlerStullTheoremTen_partitionInformation` | `EffectiveDimension.Projections.FiedlerStullTheoremTenPartition` |
| `Kolmogorov.PointToSet.fiedlerStullTheoremTen_refutationPoint_no_growth` | `EffectiveDimension.Projections.FiedlerStullTheoremTenScope` |
| `Kolmogorov.PointToSet.fiedlerStullTheoremTen_refutationPoint_not_growth` | `EffectiveDimension.Projections.FiedlerStullTheoremTenScope` |
| `Kolmogorov.PointToSet.fiedlerStullTheoremTwentyFour_printedSet` | `EffectiveDimension.Projections.FiedlerStullPrintedLemmas` |
| `Kolmogorov.PointToSet.fiedlerStullTheoremTwentyOne_exact` | `EffectiveDimension.Projections.FiedlerStullExactPadding` |
| `Kolmogorov.PointToSet.fiedlerStullTheoremTwentyOne_printedSet` | `EffectiveDimension.Projections.FiedlerStullPrintedLemmas` |
| `Kolmogorov.PointToSet.fiedlerStullTheoremTwentySix_printedSet` | `EffectiveDimension.Projections.FiedlerStullPrintedLemmas` |
| `Kolmogorov.PointToSet.fiedlerStull_bound_continuousAt` | `EffectiveDimension.Distance.FiedlerStullTheorem32Algebra` |
| `Kolmogorov.PointToSet.fiedlerStull_conditional_of_rowAt` | `EffectiveDimension.Distance.DimensionGapPinnedDistance` |
| `Kolmogorov.PointToSet.fiedlerStull_greenPartition_sum` | `EffectiveDimension.Distance.FiedlerStullGreenPartition` |
| `Kolmogorov.PointToSet.fiedlerStull_lemma15_approximateProjection` | `EffectiveDimension.Projections.FiedlerStullLemma15ApproximateProjection` |
| `Kolmogorov.PointToSet.fiedlerStull_lemma15_printed_false` | `EffectiveDimension.Projections.FiedlerStullLemma15Printed` |
| `Kolmogorov.PointToSet.fiedlerStull_lemma17_finite` | `EffectiveDimension.Projections.FiedlerStullLemma17Finite` |
| `Kolmogorov.PointToSet.fiedlerStull_lemma18` | `EffectiveDimension.Projections.FiedlerStullPrintedLemmas` |
| `Kolmogorov.PointToSet.fiedlerStull_lemma19_printed_false` | `EffectiveDimension.Projections.FiedlerStullPrintedCounterexample` |
| `Kolmogorov.PointToSet.fiedlerStull_lemma19_reciprocal` | `EffectiveDimension.Projections.FiedlerStullPrintedLemmas` |
| `Kolmogorov.PointToSet.fiedlerStull_lemma19_repaired` | `EffectiveDimension.Projections.FiedlerStullPrintedLemmas` |
| `Kolmogorov.PointToSet.fiedlerStull_lemma20` | `EffectiveDimension.Distance.FiedlerStullLemma20` |
| `Kolmogorov.PointToSet.fiedlerStull_lemma25_algebra` | `EffectiveDimension.Distance.FiedlerStullTheorem32Algebra` |
| `Kolmogorov.PointToSet.fiedlerStull_lemma28_algebra` | `EffectiveDimension.Distance.FiedlerStullTheorem32Algebra` |
| `Kolmogorov.PointToSet.fiedlerStull_lemma7_uniformOracle` | `EffectiveDimension.UniformOracle.CapOracle` |
| `Kolmogorov.PointToSet.fiedlerStull_pinnedPacking_ge_sqrt_two_sub_half` | `EffectiveDimension.Distance.FiedlerStullPinnedPackingSqrtTwo` |
| `Kolmogorov.PointToSet.fiedlerStull_projection_of_penultimateProfile` | `EffectiveDimension.Projections.FiedlerStullProposition38Pointwise` |
| `Kolmogorov.PointToSet.fiedlerStull_projection_pointwise` | `EffectiveDimension.Projections.FiedlerStullProposition38Pointwise` |
| `Kolmogorov.PointToSet.fiedlerStull_tealPartition_sum` | `EffectiveDimension.Distance.FiedlerStullTealPartition` |
| `Kolmogorov.PointToSet.fiedlerStull_theorem32_pair` | `EffectiveDimension.Distance.FiedlerStullTheorem32` |
| `Kolmogorov.PointToSet.fiedlerStull_theorem32_pair_oracle` | `EffectiveDimension.Distance.FiedlerStullTheorem32` |
| `Kolmogorov.PointToSet.fiedlerStull_theorem36_yellow_profile` | `EffectiveDimension.Distance.FiedlerStullTheorem36Profile` |
| `Kolmogorov.PointToSet.fiedlerStull_yellowPartition_sum` | `EffectiveDimension.Distance.FiedlerStullYellowPartition` |
| `Kolmogorov.PointToSet.fiedlerStull_yellow_distance_bound` | `EffectiveDimension.Distance.FiedlerStullTheorem36Yellow` |
| `Kolmogorov.PointToSet.fs2309_corollary2_counterexample` | `EffectiveDimension.Distance.FiedlerStullClassicalCounterexamples` |
| `Kolmogorov.PointToSet.fs2309_corollary33_counterexample` | `EffectiveDimension.Distance.FiedlerStullEffectiveCounterexamples` |
| `Kolmogorov.PointToSet.fs2309_fullPair_every_ball` | `EffectiveDimension.Distance.FiedlerStullFullDimensionPairs` |
| `Kolmogorov.PointToSet.fs2309_halfCantor_critical_measure` | `EffectiveDimension.Distance.FiedlerStullCantorMeasure` |
| `Kolmogorov.PointToSet.fs2309_lemma13_clamped_counterexample` | `EffectiveDimension.Projections.FiedlerStullCloseProjectionCounterexample` |
| `Kolmogorov.PointToSet.fs2309_lemma14_counterexample` | `EffectiveDimension.UniformOracle.FiedlerStullSignedRemovalCounterexample` |
| `Kolmogorov.PointToSet.fs2309_lemma15` | `EffectiveDimension.Distance.FiedlerStullLemma15` |
| `Kolmogorov.PointToSet.fs2309_lemma15_logarithmic` | `EffectiveDimension.Distance.PinnedRecoveryLogarithm` |
| `Kolmogorov.PointToSet.fs2309_lemma15_ordinary_eventual` | `EffectiveDimension.Distance.FiedlerStullLemma15Ordinary` |
| `Kolmogorov.PointToSet.fs2309_lemma22_counterexample` | `EffectiveDimension.Distance.FiedlerStullLemma22Counterexample` |
| `Kolmogorov.PointToSet.fs2309_lemma25` | `EffectiveDimension.Distance.FiedlerStullSelectedTealIntervals` |
| `Kolmogorov.PointToSet.fs2309_lemma26` | `EffectiveDimension.Distance.FiedlerStullSelectedTealIntervals` |
| `Kolmogorov.PointToSet.fs2309_lemma27_counterexample` | `EffectiveDimension.Distance.FiedlerStullLemma27Counterexample` |
| `Kolmogorov.PointToSet.fs2309_lemma28_below_saturation` | `EffectiveDimension.Distance.FiedlerStullTealSaturation` |
| `Kolmogorov.PointToSet.fs2309_lemma28_eventual` | `EffectiveDimension.Distance.FiedlerStullSelectedTealInformation` |
| `Kolmogorov.PointToSet.fs2309_lemma28_strict_saturation_profile` | `EffectiveDimension.Distance.FiedlerStullTealSaturation` |
| `Kolmogorov.PointToSet.fs2309_lemma30` | `EffectiveDimension.Distance.FiedlerStullLemma30` |
| `Kolmogorov.PointToSet.fs2309_lemma30_clamped_counterexample` | `EffectiveDimension.Distance.FiedlerStullCloseChordCounterexample` |
| `Kolmogorov.PointToSet.fs2309_lemma31` | `EffectiveDimension.Distance.FiedlerStullLemma31Selected` |
| `Kolmogorov.PointToSet.fs2309_lemma35_allYellow_oracle` | `EffectiveDimension.Distance.FiedlerStullLemma35Oracle` |
| `Kolmogorov.PointToSet.fs2309_lemma35_counterexample` | `EffectiveDimension.Distance.FiedlerStullLemma35Counterexample` |
| `Kolmogorov.PointToSet.fs2309_lemma35_deficit_obstruction` | `EffectiveDimension.Distance.FiedlerStullLemma35Deficit` |
| `Kolmogorov.PointToSet.fs2309_lemma42` | `EffectiveDimension.Distance.FiedlerStullLemma42Selected` |
| `Kolmogorov.PointToSet.fs2309_observation29_counterexample` | `EffectiveDimension.Distance.FiedlerStullTealSaturation` |
| `Kolmogorov.PointToSet.fs2309_observation29_eventual` | `EffectiveDimension.Distance.FiedlerStullSelectedTealInformation` |
| `Kolmogorov.PointToSet.fs2309_paid_recovery_transfer` | `EffectiveDimension.Distance.FiedlerStullTealDistanceTransfer` |
| `Kolmogorov.PointToSet.fs2309_selectedTeal_exists` | `EffectiveDimension.Distance.FiedlerStullSelectedTealIntervals` |
| `Kolmogorov.PointToSet.fs2309_sparseRadius_fullPair` | `EffectiveDimension.Distance.FiedlerStullSparseRadius` |
| `Kolmogorov.PointToSet.fs2309_theorem16_counterexample` | `EffectiveDimension.Projections.FiedlerStullTheorem16Counterexample` |
| `Kolmogorov.PointToSet.fs2309_theorem1_counterexample` | `EffectiveDimension.Distance.FiedlerStullClassicalCounterexamples` |
| `Kolmogorov.PointToSet.fs2309_theorem32_counterexample` | `EffectiveDimension.Distance.FiedlerStullEffectiveCounterexamples` |
| `Kolmogorov.PointToSet.fs2309_theorem37_absoluteContinuity` | `EffectiveDimension.Distance.FiedlerStullRadialPins` |
| `Kolmogorov.PointToSet.fs2309_theorem37_counterexample` | `EffectiveDimension.Distance.FiedlerStullRadialCounterexample` |
| `Kolmogorov.PointToSet.fs2309_theorem37_no_exceptional_set` | `EffectiveDimension.Distance.FiedlerStullRadialPins` |
| `Kolmogorov.PointToSet.fs2309_theorem5_counterexample` | `EffectiveDimension.Distance.FiedlerStullClassicalCounterexamples` |
| `Kolmogorov.PointToSet.fs2408_lemma27_algebra` | `EffectiveDimension.Distance.FiedlerStull2408Theorem31Algebra` |
| `Kolmogorov.PointToSet.fs2408_partition_teal_step_at_endpoint` | `EffectiveDimension.Distance.FiedlerStull2408Partition` |
| `Kolmogorov.PointToSet.fs2408_partition_teal_step_exists` | `EffectiveDimension.Distance.FiedlerStull2408Partition` |
| `Kolmogorov.PointToSet.fs2408_teal_condition_half` | `EffectiveDimension.Distance.FiedlerStull2408Partition` |
| `Kolmogorov.PointToSet.gaugedHausdorff_achieving` | `EffectiveDimension.Gauge.GaugedCoverStreamExists` |
| `Kolmogorov.PointToSet.gaugedHausdorff_pointToSet_of_radiusCompatible` | `EffectiveDimension.Gauge.GaugedHausdorffPointToSet` |
| `Kolmogorov.PointToSet.gaugedHyperspaceMinkowskiDimensions` | `EffectiveDimension.Hyperspace.HyperspaceGaugedMinkowski` |
| `Kolmogorov.PointToSet.gaugedStrongPointDimension_powerGauge_le_static` | `EffectiveDimension.Gauge.LutzLutzMayordomoTheorem42PartOneRadiusPacking` |
| `Kolmogorov.PointToSet.highDimension_freshRegion_lower_indexed` | `EffectiveDimension.Spectrum.HighDimensionFreshRegion` |
| `Kolmogorov.PointToSet.indexedReciprocal_selected_scales` | `EffectiveDimension.Spectrum.HighDimensionSelectedScales` |
| `Kolmogorov.PointToSet.isBounded_add_set` | `EffectiveDimension.Geometry.DeltaSumDifferenceInequality` |
| `Kolmogorov.PointToSet.isBounded_neg_set` | `EffectiveDimension.Geometry.DeltaSumDifferenceInequality` |
| `Kolmogorov.PointToSet.le_radiusPackingDimension_of_locally_full` | `EffectiveDimension.Hyperspace.RadiusPackingBaire` |
| `Kolmogorov.PointToSet.le_volume_dirProj_tail_prodDiff` | `EffectiveDimension.Geometry.SumProductElimination` |
| `Kolmogorov.PointToSet.lemma14_uniform_chain_separate` | `EffectiveDimension.Projections.FiedlerStullLemma14Uniform` |
| `Kolmogorov.PointToSet.lineIncidence_complexity_gain` | `EffectiveDimension.Projections.LineIncidenceComplexity` |
| `Kolmogorov.PointToSet.lineIncidence_count` | `EffectiveDimension.Projections.LineIncidenceComplexity` |
| `Kolmogorov.PointToSet.lineIncidence_precision_T37` | `EffectiveDimension.Projections.LineIncidencePrecision` |
| `Kolmogorov.PointToSet.lineIncidence_precision_T37_graph` | `EffectiveDimension.Projections.CsornyeiStullLineCharts` |
| `Kolmogorov.PointToSet.lineInformation_first` | `EffectiveDimension.Projections.LineInformationInequalities` |
| `Kolmogorov.PointToSet.localized_line_enumeration_with_advice` | `EffectiveDimension.Line.LocalizedEnumerationTheorem` |
| `Kolmogorov.PointToSet.locallyComparableCoverNumbers_of_finite` | `EffectiveDimension.Hyperspace.LocalLowerMinkowskiComparable` |
| `Kolmogorov.PointToSet.lutzLutzMayordomo_comparable_not_automatic` | `EffectiveDimension.Hyperspace.LocalLowerMinkowskiComparable` |
| `Kolmogorov.PointToSet.lutzLutzMayordomo_exists_local_full_lowerMinkowski_of_comparable` | `EffectiveDimension.Hyperspace.LocalLowerMinkowskiComparable` |
| `Kolmogorov.PointToSet.lutzLutzMayordomo_exists_local_full_upperMinkowski` | `EffectiveDimension.Hyperspace.LocalUpperMinkowski` |
| `Kolmogorov.PointToSet.lutzLutzMayordomo_exists_local_upper_eq_lower` | `EffectiveDimension.Hyperspace.LocalLowerMinkowskiComparable` |
| `Kolmogorov.PointToSet.lutzLutzMayordomo_gaugedLowerMinkowski_le_of_comparable` | `EffectiveDimension.Hyperspace.LocalLowerMinkowskiComparable` |
| `Kolmogorov.PointToSet.lutzLutzMayordomo_journal_theorem56_counterexample` | `EffectiveDimension.Hyperspace.LutzLutzMayordomoTheorem56Counterexample` |
| `Kolmogorov.PointToSet.lutzLutzMayordomo_journal_theorem56_false` | `EffectiveDimension.Hyperspace.LutzLutzMayordomoTheorem56Counterexample` |
| `Kolmogorov.PointToSet.lutzLutzMayordomo_lemma23_finiteDimensional` | `EffectiveDimension.Gauge.GaugedTricotLemma23Upper` |
| `Kolmogorov.PointToSet.lutzLutzMayordomo_lemma23_part1_normed` | `EffectiveDimension.Gauge.GaugedTricotLemma23` |
| `Kolmogorov.PointToSet.lutzLutzMayordomo_lemma23_part1_printed_false` | `EffectiveDimension.Gauge.GaugedTricotLemma23` |
| `Kolmogorov.PointToSet.lutzLutzMayordomo_lemma23_part2_printed_false` | `EffectiveDimension.Gauge.GaugedTricotLemma23Counterexample` |
| `Kolmogorov.PointToSet.lutzLutzMayordomo_lemmaD6_lower_nonempty_counterexample` | `EffectiveDimension.Hyperspace.LocalLowerMinkowskiCounterexample` |
| `Kolmogorov.PointToSet.lutzLutzMayordomo_lemmaD6_lower_printed_false` | `EffectiveDimension.Hyperspace.LocalLowerMinkowskiCounterexample` |
| `Kolmogorov.PointToSet.lutzLutzMayordomo_localMinkowski_empty_counterexample` | `EffectiveDimension.Hyperspace.LocalUpperMinkowski` |
| `Kolmogorov.PointToSet.lutzLutzMayordomo_theorem42i_powerGauge_radiusPacking` | `EffectiveDimension.Gauge.LutzLutzMayordomoTheorem42PartOneRadiusPacking` |
| `Kolmogorov.PointToSet.lutzLutzMayordomo_theorem42i_printed_false` | `EffectiveDimension.Gauge.LutzLutzMayordomoTheorem42PartOneCounterexample` |
| `Kolmogorov.PointToSet.lutzLutzMayordomo_theorem52_radiusPacking` | `EffectiveDimension.Hyperspace.LutzLutzMayordomoTheorem52RadiusPacking` |
| `Kolmogorov.PointToSet.lutzLutzMayordomo_theorem52_radiusPacking_jumpGauge` | `EffectiveDimension.Hyperspace.LutzLutzMayordomoTheorem52RadiusPacking` |
| `Kolmogorov.PointToSet.lutzLutzMayordomo_theorem54` | `EffectiveDimension.Hyperspace.LutzLutzMayordomoTheorem54Hyperspace` |
| `Kolmogorov.PointToSet.lutzLutzMayordomo_theorem54_general` | `EffectiveDimension.Hyperspace.LutzLutzMayordomoTheorem54Hyperspace` |
| `Kolmogorov.PointToSet.lutzMayordomo_corollary6_2` | `EffectiveDimension.SelfSimilar.ComputableAttractorWithoutRatios` |
| `Kolmogorov.PointToSet.lutzMayordomo_lemma65_printed_false` | `EffectiveDimension.SelfSimilar.SingletonStoppingCounterexample` |
| `Kolmogorov.PointToSet.lutzMayordomo_lemma65_separated` | `EffectiveDimension.SelfSimilar.StoppingFamilyExistence` |
| `Kolmogorov.PointToSet.lutzMayordomo_lemma65_singleton_counterexample` | `EffectiveDimension.SelfSimilar.SingletonStoppingCounterexample` |
| `Kolmogorov.PointToSet.lutzMayordomo_theorem6_1` | `EffectiveDimension.SelfSimilar.ComputableAttractorWithoutRatios` |
| `Kolmogorov.PointToSet.lutzStull1612_lemma3ii` | `EffectiveDimension.Line.LutzStullConditionIncrement` |
| `Kolmogorov.PointToSet.lutzStull1612_lemma3ii_counterexample` | `EffectiveDimension.Line.LutzStullConditionIncrement` |
| `Kolmogorov.PointToSet.lutzStull1612_lemma6` | `EffectiveDimension.Line.LutzStullLineEnumeration` |
| `Kolmogorov.PointToSet.lutzStull1612_lemma6_for_separation` | `EffectiveDimension.Line.LineEnumerationOracle` |
| `Kolmogorov.PointToSet.lutzStull1612_observationA4i` | `EffectiveDimension.Line.LutzStullIncidence` |
| `Kolmogorov.PointToSet.lutzStull1612_observationA4ii` | `EffectiveDimension.Line.LutzStullIncidence` |
| `Kolmogorov.PointToSet.lutzStull1612_observationA4ii_counterexample` | `EffectiveDimension.Line.LutzStullIncidence` |
| `Kolmogorov.PointToSet.lutzStull1612_observationA6` | `EffectiveDimension.Line.LutzStullFiniteAdvice` |
| `Kolmogorov.PointToSet.lutzStull1612_observationA6_counterexample` | `EffectiveDimension.Line.LutzStullFiniteAdvice` |
| `Kolmogorov.PointToSet.lutzStull1612_theorem1` | `EffectiveDimension.Line.LutzStullLineDimension` |
| `Kolmogorov.PointToSet.lutzStull1612_theorem1_ae` | `EffectiveDimension.Line.LutzStullLineDimension` |
| `Kolmogorov.PointToSet.lutzStull1612_theorem1_counterexample` | `EffectiveDimension.Line.LutzStullLineDimensionCounterexample` |
| `Kolmogorov.PointToSet.lutzStull_capLemma_uniformOracle` | `EffectiveDimension.UniformOracle.CapOracle` |
| `Kolmogorov.PointToSet.lutzStull_capRetention_uniformOracle` | `EffectiveDimension.UniformOracle.CapOracle` |
| `Kolmogorov.PointToSet.lutzStull_lemma5` | `EffectiveDimension.Euclidean.PointOracleUniformPrecision` |
| `Kolmogorov.PointToSet.lutzStull_lemma6_printedCoefficient` | `EffectiveDimension.Projections.LutzStullLemma6Printed` |
| `Kolmogorov.PointToSet.lutzStull_lemma7` | `EffectiveDimension.Projections.LutzStullLemma7` |
| `Kolmogorov.PointToSet.lutzStull_lemmaA2` | `EffectiveDimension.Projections.LutzStullLemmaA2` |
| `Kolmogorov.PointToSet.lutzStull_theorem9_singleScale_allCoords` | `EffectiveDimension.Projections.LutzStullSingleScaleAllCoords` |
| `Kolmogorov.PointToSet.markerStageFrostmanFamily` | `EffectiveDimension.Distance.FiedlerStullMarkerTreeFamily` |
| `Kolmogorov.PointToSet.marstrandDiskMixture` | `EffectiveDimension.Distance.SphereMarstrandCounterexample` |
| `Kolmogorov.PointToSet.measurableSet_compact_pinnedDistance_dimH_lt` | `EffectiveDimension.Distance.FiedlerStullPinStrata` |
| `Kolmogorov.PointToSet.mixed_ring_expansion_delta` | `EffectiveDimension.Geometry.MixedRingExpansion` |
| `Kolmogorov.PointToSet.mixed_ring_expansion_printed` | `EffectiveDimension.Geometry.MixedRingExpansion` |
| `Kolmogorov.PointToSet.movingDiracMass_no_accumulated_budget` | `EffectiveDimension.OuterMeasure.RationalEnumerationClass` |
| `Kolmogorov.PointToSet.movingDiracMass_sumOfMaxima` | `EffectiveDimension.OuterMeasure.EnumerationBudgetObstruction` |
| `Kolmogorov.PointToSet.movingDiracMass_sumOfMaxima_ne_stageSum` | `EffectiveDimension.OuterMeasure.EnumerationBudgetObstruction` |
| `Kolmogorov.PointToSet.movingDiracMass_twoPointBudget` | `EffectiveDimension.OuterMeasure.EnumerationBudgetObstruction` |
| `Kolmogorov.PointToSet.nLutz_corollary8` | `EffectiveDimension.Intersections.AttainingOracles` |
| `Kolmogorov.PointToSet.nLutz_corollary8_empty` | `EffectiveDimension.Intersections.AttainingOracles` |
| `Kolmogorov.PointToSet.nLutz_lemma6_dimensions` | `EffectiveDimension.Products.ConditionalPrecisionDiagonal` |
| `Kolmogorov.PointToSet.nLutz_lemma6_finite_counterexample` | `EffectiveDimension.Products.ConditionalPrecisionDiagonal` |
| `Kolmogorov.PointToSet.nLutz_theorem3_empty_factor_counterexample` | `EffectiveDimension.Products.ProductEmptyFactor` |
| `Kolmogorov.PointToSet.not_FS2309Lemma28SaturatedPinned` | `EffectiveDimension.Distance.FiedlerStullMarkerTreeFamily` |
| `Kolmogorov.PointToSet.not_FS2309Lemma28SaturatedPinned_of_computableFamily` | `EffectiveDimension.Distance.FiedlerStullLemma28Pinned` |
| `Kolmogorov.PointToSet.not_FS2309Lemma28SaturatedPinned_of_family` | `EffectiveDimension.Distance.FiedlerStullLemma28Pinned` |
| `Kolmogorov.PointToSet.not_FS2309Lemma28SaturatedPrinted` | `EffectiveDimension.Distance.FiedlerStullLemma28Saturated` |
| `Kolmogorov.PointToSet.not_discreteRadialProjection_global_loss` | `EffectiveDimension.Projections.DiscreteRadialProjection` |
| `Kolmogorov.PointToSet.not_fiedlerStullLemma17Printed` | `EffectiveDimension.Projections.FiedlerStullLemma17LineCandidates` |
| `Kolmogorov.PointToSet.not_fiedlerStullProposition38DirectionUniform` | `EffectiveDimension.Projections.FiedlerStullProposition38Counterexample` |
| `Kolmogorov.PointToSet.not_fiedlerStullProposition38DirectionUniformLiteralLog` | `EffectiveDimension.Projections.FiedlerStullProposition38Counterexample` |
| `Kolmogorov.PointToSet.not_fiedlerStullTheoremTenPrinted` | `EffectiveDimension.Projections.FiedlerStullTheoremTenCounterexample` |
| `Kolmogorov.PointToSet.not_fiedlerStull_lemma19_printed` | `EffectiveDimension.Projections.FiedlerStullPrintedCounterexample` |
| `Kolmogorov.PointToSet.not_fiedlerStull_lemma19_printed_twoFifths` | `EffectiveDimension.Projections.FiedlerStullPrintedCounterexample` |
| `Kolmogorov.PointToSet.not_lutzStullTheorem9PlanarPrinted` | `EffectiveDimension.Projections.LutzStullTheorem9UniformCounterexample` |
| `Kolmogorov.PointToSet.not_optimalHausdorffOracle_empty` | `EffectiveDimension.Projections.OptimalHausdorffOracle` |
| `Kolmogorov.PointToSet.not_sphereMarstrand_upper_bound` | `EffectiveDimension.Distance.SphereMarstrandCounterexample` |
| `Kolmogorov.PointToSet.ofReal_le_gaugedUpperMinkowskiDimension_anchored` | `EffectiveDimension.Hyperspace.AnchoredHyperspaceFullness` |
| `Kolmogorov.PointToSet.one_le_openBallCoveringNumber_of_nonempty` | `EffectiveDimension.Hyperspace.LocalLowerMinkowskiComparable` |
| `Kolmogorov.PointToSet.optimalHausdorffOracle_product_empty_factor_counterexample` | `EffectiveDimension.Projections.OptimalOracleEmptyFactor` |
| `Kolmogorov.PointToSet.oracleRetention_conditional` | `EffectiveDimension.Projections.LineInformationInequalities` |
| `Kolmogorov.PointToSet.oracle_frequent_query_short_hit` | `EffectiveDimension.Line.LocalizedOracleHitting` |
| `Kolmogorov.PointToSet.orponen_prop_51_printed_false` | `EffectiveDimension.Distance.OSProp440Counterexample` |
| `Kolmogorov.PointToSet.os36_coarse_tubes` | `EffectiveDimension.Distance.OSProp36CoarseTubes` |
| `Kolmogorov.PointToSet.os36_radial_of_thin` | `EffectiveDimension.Distance.OSProp36Printed` |
| `Kolmogorov.PointToSet.os36_seed_poly` | `EffectiveDimension.Distance.OSProp36Seed` |
| `Kolmogorov.PointToSet.os37_deltaCount_le` | `EffectiveDimension.Distance.OSProp37` |
| `Kolmogorov.PointToSet.os440_segment_counterexample` | `EffectiveDimension.Distance.OSProp440Counterexample` |
| `Kolmogorov.PointToSet.os75_coarse` | `EffectiveDimension.Geometry.OSProp75Block` |
| `Kolmogorov.PointToSet.osInterp` | `EffectiveDimension.Geometry.OSPiecewiseLinear` |
| `Kolmogorov.PointToSet.os_blocks_of_intervals` | `EffectiveDimension.Geometry.OSIntervalBlocks` |
| `Kolmogorov.PointToSet.os_branch_decomp` | `EffectiveDimension.Geometry.OSBranchDecomp` |
| `Kolmogorov.PointToSet.os_branch_intervals` | `EffectiveDimension.Geometry.OSBranchIntervals` |
| `Kolmogorov.PointToSet.os_lemma_314` | `EffectiveDimension.Distance.OSLemma314` |
| `Kolmogorov.PointToSet.os_lemma_314_printed` | `EffectiveDimension.Distance.OSLemma314Printed` |
| `Kolmogorov.PointToSet.os_one_scale_good` | `EffectiveDimension.Geometry.OSProp75Base` |
| `Kolmogorov.PointToSet.os_prop81_as_printed_false` | `EffectiveDimension.Geometry.OSProp81Counterexample` |
| `Kolmogorov.PointToSet.os_prop81_decoupled` | `EffectiveDimension.Geometry.OSProp81Decoupled` |
| `Kolmogorov.PointToSet.os_prop81_decoupled_statement` | `EffectiveDimension.Geometry.OSProp81Decoupled` |
| `Kolmogorov.PointToSet.os_prop81_grid_counterexample` | `EffectiveDimension.Geometry.OSProp81Counterexample` |
| `Kolmogorov.PointToSet.os_prop81_grid_not_nonconcentrated` | `EffectiveDimension.Geometry.OSProp81Decoupled` |
| `Kolmogorov.PointToSet.os_prop_36` | `EffectiveDimension.Distance.OSProp36` |
| `Kolmogorov.PointToSet.os_prop_36_poly` | `EffectiveDimension.Distance.OSProp36` |
| `Kolmogorov.PointToSet.os_prop_36_printed` | `EffectiveDimension.Distance.OSProp36Printed` |
| `Kolmogorov.PointToSet.os_prop_37` | `EffectiveDimension.Distance.OSProp37` |
| `Kolmogorov.PointToSet.os_prop_37_measures` | `EffectiveDimension.Distance.OSProp37Measures` |
| `Kolmogorov.PointToSet.os_prop_39` | `EffectiveDimension.Distance.OSProp39` |
| `Kolmogorov.PointToSet.os_prop_39_count` | `EffectiveDimension.Distance.OSProp39` |
| `Kolmogorov.PointToSet.os_prop_39_endpoint` | `EffectiveDimension.Distance.OSProp39Endpoint` |
| `Kolmogorov.PointToSet.os_prop_39_printed` | `EffectiveDimension.Distance.OSProp39Endpoint` |
| `Kolmogorov.PointToSet.os_prop_440` | `EffectiveDimension.Distance.OSProp440` |
| `Kolmogorov.PointToSet.os_prop_440_printed_false` | `EffectiveDimension.Distance.OSProp440Counterexample` |
| `Kolmogorov.PointToSet.os_prop_75` | `EffectiveDimension.Geometry.OSProp75` |
| `Kolmogorov.PointToSet.os_rademacher` | `EffectiveDimension.Geometry.OSRademacher` |
| `Kolmogorov.PointToSet.os_real_branch_decomp` | `EffectiveDimension.Geometry.OSRealBranchDecomp` |
| `Kolmogorov.PointToSet.os_real_rademacher` | `EffectiveDimension.Geometry.OSRealRademacher` |
| `Kolmogorov.PointToSet.os_thm_17` | `EffectiveDimension.Distance.OSThm17` |
| `Kolmogorov.PointToSet.os_thm_62` | `EffectiveDimension.Geometry.OSThm62` |
| `Kolmogorov.PointToSet.os_thm_62_Lambda` | `EffectiveDimension.Geometry.OSThm62` |
| `Kolmogorov.PointToSet.os_thm_62_unif` | `EffectiveDimension.Geometry.OSThm62Unif` |
| `Kolmogorov.PointToSet.os_thm_91` | `EffectiveDimension.Geometry.OSThm91` |
| `Kolmogorov.PointToSet.os_thm_91_blockScales` | `EffectiveDimension.Geometry.OSThm91BlockScales` |
| `Kolmogorov.PointToSet.oswLemma27PrintedOneDimensional` | `EffectiveDimension.Distance.DeltaSetEnergyCounterexample` |
| `Kolmogorov.PointToSet.oswThin_one_of_tube_bound` | `EffectiveDimension.Distance.OSProp36` |
| `Kolmogorov.PointToSet.osw_cor_221` | `EffectiveDimension.Distance.OSWCor221Paper` |
| `Kolmogorov.PointToSet.osw_corollary24_of_comparable` | `EffectiveDimension.Geometry.DeltaSumDifferenceInequality` |
| `Kolmogorov.PointToSet.osw_corollary24_printed_false` | `EffectiveDimension.Geometry.DeltaSumDifferenceCounterexample` |
| `Kolmogorov.PointToSet.osw_corollary24_sub_le_add_cube` | `EffectiveDimension.Geometry.DeltaSumDifferenceInequality` |
| `Kolmogorov.PointToSet.osw_lemma27_interval_counterexample` | `EffectiveDimension.Distance.DeltaSetEnergyCounterexample` |
| `Kolmogorov.PointToSet.osw_lemma27_printed_false` | `EffectiveDimension.Distance.DeltaSetEnergyCounterexample` |
| `Kolmogorov.PointToSet.osw_lemma_28_printed` | `EffectiveDimension.Distance.OSWLemma28Printed` |
| `Kolmogorov.PointToSet.osw_lemma_28_quant` | `EffectiveDimension.Distance.OSWLemma28` |
| `Kolmogorov.PointToSet.osw_prop52_empty_instance` | `EffectiveDimension.Geometry.RobustProjectionEmptySet` |
| `Kolmogorov.PointToSet.osw_prop52_nonempty` | `EffectiveDimension.Geometry.RobustProjectionPrintedProp52` |
| `Kolmogorov.PointToSet.osw_prop52_printed_false` | `EffectiveDimension.Geometry.RobustProjectionEmptySet` |
| `Kolmogorov.PointToSet.osw_theorem13_core` | `EffectiveDimension.Geometry.RobustProjectionPrinted` |
| `Kolmogorov.PointToSet.osw_theorem13_printed` | `EffectiveDimension.Geometry.RobustProjectionPrinted` |
| `Kolmogorov.PointToSet.osw_thin_tubes_estimate_general` | `EffectiveDimension.Distance.OSWCor221Paper` |
| `Kolmogorov.PointToSet.osw_thm12_empty_instance` | `EffectiveDimension.Geometry.DeltaRingExpansionEmptySet` |
| `Kolmogorov.PointToSet.osw_thm12_printed_false` | `EffectiveDimension.Geometry.DeltaRingExpansionEmptySet` |
| `Kolmogorov.PointToSet.osw_thm_27` | `EffectiveDimension.Geometry.OSWThm27` |
| `Kolmogorov.PointToSet.osw_thm_27_dyadic_unif` | `EffectiveDimension.Geometry.OSWThm27MetricCompact` |
| `Kolmogorov.PointToSet.osw_thm_27_empty_instance` | `EffectiveDimension.Geometry.OSWThm27EmptySet` |
| `Kolmogorov.PointToSet.osw_thm_27_metric_nonempty` | `EffectiveDimension.Geometry.OSWThm27Metric` |
| `Kolmogorov.PointToSet.osw_thm_27_metric_nonempty_unif` | `EffectiveDimension.Geometry.OSWThm27MetricCompact` |
| `Kolmogorov.PointToSet.osw_thm_27_metric_of_dyadic` | `EffectiveDimension.Geometry.OSWThm27Metric` |
| `Kolmogorov.PointToSet.osw_thm_27_nonempty` | `EffectiveDimension.Geometry.OSWThm27MetricCompact` |
| `Kolmogorov.PointToSet.osw_thm_27_printed_false` | `EffectiveDimension.Geometry.OSWThm27EmptySet` |
| `Kolmogorov.PointToSet.osw_thm_27_unif` | `EffectiveDimension.Geometry.OSWThm27Unif` |
| `Kolmogorov.PointToSet.pinned28Lemma31_of_projection` | `EffectiveDimension.Distance.PinnedLemma31Circle` |
| `Kolmogorov.PointToSet.pinnedLemma29_at_points_ordinary` | `EffectiveDimension.Distance.PinnedLemma29Ordinary` |
| `Kolmogorov.PointToSet.pinnedLemma29_bounded` | `EffectiveDimension.Distance.PinnedLemma29Bounded` |
| `Kolmogorov.PointToSet.pinnedRecovery_logarithmic_cost` | `EffectiveDimension.Distance.PinnedRecoveryLogarithm` |
| `Kolmogorov.PointToSet.pinned_constantSignQuarterTurn_chord_counterexample` | `EffectiveDimension.Distance.PinnedTheorem28PrintedProofExamples` |
| `Kolmogorov.PointToSet.pinned_equation47_arithmetic` | `EffectiveDimension.Distance.PinnedTheorem28PrintedProofExamples` |
| `Kolmogorov.PointToSet.pinned_exact_radius_nearby` | `EffectiveDimension.Distance.PinnedGeometry` |
| `Kolmogorov.PointToSet.pinned_zeroCap_printedGain_counterexample` | `EffectiveDimension.Distance.PinnedTheorem28PrintedProofExamples` |
| `Kolmogorov.PointToSet.plainGaugedHausdorff_pointToSet_of_radiusCompatible` | `EffectiveDimension.Gauge.PlainGaugedPointToSet` |
| `Kolmogorov.PointToSet.planar_normal_row_uniform` | `EffectiveDimension.Projections.UniformNormalDecoder` |
| `Kolmogorov.PointToSet.precisionComplexityNat_pointOracle_le_conditional_add_plainScale` | `EffectiveDimension.Line.ConditionalOracleScale` |
| `Kolmogorov.PointToSet.probabilityMeasureRetention_allOracles` | `EffectiveDimension.Projections.RadialOracleRetention` |
| `Kolmogorov.PointToSet.radial_analytic` | `EffectiveDimension.Projections.CsornyeiStullRadialProjection` |
| `Kolmogorov.PointToSet.radial_analytic_subcritical` | `EffectiveDimension.Projections.CsornyeiStullRadialProjection` |
| `Kolmogorov.PointToSet.radial_frostman_bound` | `EffectiveDimension.Projections.RadialCompactBound` |
| `Kolmogorov.PointToSet.radial_window_elimination` | `EffectiveDimension.Projections.RadialComplexityWindow` |
| `Kolmogorov.PointToSet.radiusPackingDimension` | `EffectiveDimension.Hyperspace.RadiusPackingMeasure` |
| `Kolmogorov.PointToSet.radiusPackingDimension_le_gaugedUpperMinkowskiDimension` | `EffectiveDimension.Hyperspace.RadiusPackingUpperMinkowski` |
| `Kolmogorov.PointToSet.range_euclideanRationalReportOuterMeasure_dyadic` | `EffectiveDimension.OuterMeasure.RationalEnumerationClass` |
| `Kolmogorov.PointToSet.range_euclideanRationalReportOuterMeasure_normalized` | `EffectiveDimension.OuterMeasure.RationalEnumerationClass` |
| `Kolmogorov.PointToSet.rationalAtomicOuterMeasure_globallyOptimal` | `EffectiveDimension.OuterMeasure.AtomicGlobalOptimal` |
| `Kolmogorov.PointToSet.rationalEnumerationMixture_globallyOptimal` | `EffectiveDimension.OuterMeasure.RationalEnumerationMixture` |
| `Kolmogorov.PointToSet.renWangIncidence` | `EffectiveDimension.Projections.CsornyeiStullTheorem13` |
| `Kolmogorov.PointToSet.renWang_graph_dimH_lower` | `EffectiveDimension.Distance.RenWangFurstenbergGraph` |
| `Kolmogorov.PointToSet.renWang_theorem11` | `EffectiveDimension.Distance.RenWangFurstenbergTheorems` |
| `Kolmogorov.PointToSet.renWang_theorem12` | `EffectiveDimension.Distance.RenWangFurstenbergTheorems` |
| `Kolmogorov.PointToSet.renWang_vertical_dimH_lower` | `EffectiveDimension.Distance.RenWangFurstenbergLines` |
| `Kolmogorov.PointToSet.ring_expansion_delta` | `EffectiveDimension.Geometry.DeltaRingExpansion` |
| `Kolmogorov.PointToSet.ring_expansion_quant` | `EffectiveDimension.Geometry.RingExpansionQuant` |
| `Kolmogorov.PointToSet.ring_expansion_ratioSet_estimate` | `EffectiveDimension.Geometry.RingExpansionRatioSetEstimate` |
| `Kolmogorov.PointToSet.robust_projection` | `EffectiveDimension.Geometry.RobustProjectionTheorem13` |
| `Kolmogorov.PointToSet.robust_projection_step` | `EffectiveDimension.Geometry.RobustProjection` |
| `Kolmogorov.PointToSet.rw51_low` | `EffectiveDimension.Distance.RW51Low` |
| `Kolmogorov.PointToSet.rw_point_robust` | `EffectiveDimension.Distance.RWPointRobust` |
| `Kolmogorov.PointToSet.shmPlaneTube_transverse_intersection` | `EffectiveDimension.Distance.ShmB1PlateGeometry` |
| `Kolmogorov.PointToSet.shm_B1_compact_radial` | `EffectiveDimension.Distance.ShmB1Spherical` |
| `Kolmogorov.PointToSet.shm_B1_plate_iteration` | `EffectiveDimension.Distance.ShmB1PlateIteration` |
| `Kolmogorov.PointToSet.shm_b1_compact_refinement` | `EffectiveDimension.Distance.ShmB1Compact` |
| `Kolmogorov.PointToSet.shm_lemma_B3` | `EffectiveDimension.Distance.ShmLemmaB3` |
| `Kolmogorov.PointToSet.shm_lemma_B3_general` | `EffectiveDimension.Distance.ShmLemmaB3General` |
| `Kolmogorov.PointToSet.shm_lemma_B3_general_exponent` | `EffectiveDimension.Distance.ShmLemmaB3General` |
| `Kolmogorov.PointToSet.shm_lemma_B3_printed_counterexample` | `EffectiveDimension.Distance.ShmLemmaB3Counterexample` |
| `Kolmogorov.PointToSet.shm_prop_B2` | `EffectiveDimension.Distance.ShmPropB2` |
| `Kolmogorov.PointToSet.shm_prop_B2_openBall` | `EffectiveDimension.Distance.ShmPropB2OpenBall` |
| `Kolmogorov.PointToSet.shm_prop_B2_plates` | `EffectiveDimension.Distance.ShmB1SingleScale` |
| `Kolmogorov.PointToSet.shm_prop_B2_printed` | `EffectiveDimension.Distance.ShmPropB2Printed` |
| `Kolmogorov.PointToSet.shm_thm_B1` | `EffectiveDimension.Distance.ShmThmB1` |
| `Kolmogorov.PointToSet.shm_thm_B1_printed` | `EffectiveDimension.Distance.ShmB1Spherical` |
| `Kolmogorov.PointToSet.short_conditional_outputs_low_complexity` | `EffectiveDimension.UniformOracle.ShortConditionalOutputs` |
| `Kolmogorov.PointToSet.similarityDimension_computableIn` | `EffectiveDimension.SelfSimilar.MoranRootBisection` |
| `Kolmogorov.PointToSet.smoothMeasure_ball_le` | `EffectiveDimension.Distance.OSProp37Smooth` |
| `Kolmogorov.PointToSet.stronglyFiniteOuterMeasure_singletonDomination` | `EffectiveDimension.OuterMeasure.SingletonDomination` |
| `Kolmogorov.PointToSet.stull2102_exists_even_firstHitting` | `EffectiveDimension.Spectrum.StullEvenFirstHitting` |
| `Kolmogorov.PointToSet.stull2102_exists_firstHittingSchedule` | `EffectiveDimension.Spectrum.StullInitialBlock` |
| `Kolmogorov.PointToSet.stull2102_exists_gapped_parameters_shift` | `EffectiveDimension.Spectrum.StullGappedParameters` |
| `Kolmogorov.PointToSet.stull2102_exists_parameters_near` | `EffectiveDimension.Spectrum.StullFirstScaleGeometry` |
| `Kolmogorov.PointToSet.stull2102_exists_zero_prefix_filler` | `EffectiveDimension.Spectrum.StullInitialBlock` |
| `Kolmogorov.PointToSet.stull2102_firstHitting_fixed_cut_tail` | `EffectiveDimension.Spectrum.StullFixedCutFirstHitting` |
| `Kolmogorov.PointToSet.stull2102_firstHitting_raw_reciprocal_tail_of_one_lt` | `EffectiveDimension.Spectrum.StullRawReciprocalSelection` |
| `Kolmogorov.PointToSet.stull2102_fixed_cut_fresh_lower` | `EffectiveDimension.Spectrum.StullFixedCutFresh` |
| `Kolmogorov.PointToSet.stull2102_fixed_cut_full_copy_lower` | `EffectiveDimension.Spectrum.StullFixedCutAnnulus` |
| `Kolmogorov.PointToSet.stull2102_fixed_cut_rate_encoding` | `EffectiveDimension.Spectrum.StullFixedCutStream` |
| `Kolmogorov.PointToSet.stull2102_fixed_cut_selected_stream` | `EffectiveDimension.Spectrum.StullFixedCutStream` |
| `Kolmogorov.PointToSet.stull2102_fixed_cut_selection` | `EffectiveDimension.Spectrum.StullFixedCutSelection` |
| `Kolmogorov.PointToSet.stull2102_gapped_cheap_pair` | `EffectiveDimension.Spectrum.StullGappedOrdinate` |
| `Kolmogorov.PointToSet.stull2102_gapped_line_normalized_repair` | `EffectiveDimension.Spectrum.StullGappedCounterexample` |
| `Kolmogorov.PointToSet.stull2102_gapped_stage_crossing` | `EffectiveDimension.Spectrum.StullGappedCrossing` |
| `Kolmogorov.PointToSet.stull2102_gapped_zero_stages` | `EffectiveDimension.Spectrum.StullGappedStage` |
| `Kolmogorov.PointToSet.stull2102_halfRate_endpoint_selection` | `EffectiveDimension.Spectrum.StullHalfRateSelection` |
| `Kolmogorov.PointToSet.stull2102_high_slope_ne_rational` | `EffectiveDimension.Spectrum.StullGappedParameters` |
| `Kolmogorov.PointToSet.stull2102_lemma10_all_stages` | `EffectiveDimension.Spectrum.StullSeparatedCopyLemmas` |
| `Kolmogorov.PointToSet.stull2102_lemma11` | `EffectiveDimension.Spectrum.StullFreshInformation` |
| `Kolmogorov.PointToSet.stull2102_lemma11_all_stages` | `EffectiveDimension.Spectrum.StullRandomBlockStages` |
| `Kolmogorov.PointToSet.stull2102_lemma11_exact` | `EffectiveDimension.Spectrum.StullRandomBlock` |
| `Kolmogorov.PointToSet.stull2102_lemma11_log_deficiency_counterexample` | `EffectiveDimension.Spectrum.StullLogDeficiencyCounterexample` |
| `Kolmogorov.PointToSet.stull2102_lemma11_log_deficiency_false` | `EffectiveDimension.Spectrum.StullLogDeficiencyCounterexample` |
| `Kolmogorov.PointToSet.stull2102_lemma11_log_deficiency_fresh_stream_false` | `EffectiveDimension.Spectrum.StullLogDeficiencyCounterexample` |
| `Kolmogorov.PointToSet.stull2102_lemma11_log_deficiency_printed_counterexample` | `EffectiveDimension.Spectrum.StullLogDeficiencyCounterexample` |
| `Kolmogorov.PointToSet.stull2102_lemma11_martinLofRandom` | `EffectiveDimension.Spectrum.StullMartinLofRandomBlock` |
| `Kolmogorov.PointToSet.stull2102_lemma11_martinLofRandom_firstHitting` | `EffectiveDimension.Spectrum.StullMartinLofRandomBlock` |
| `Kolmogorov.PointToSet.stull2102_lemma15` | `EffectiveDimension.Spectrum.StullReciprocalSelection` |
| `Kolmogorov.PointToSet.stull2102_lemma15_stage_tolerance` | `EffectiveDimension.Spectrum.StullReciprocalTolerance` |
| `Kolmogorov.PointToSet.stull2102_lemma20` | `EffectiveDimension.Spectrum.StullReciprocalEstimates` |
| `Kolmogorov.PointToSet.stull2102_lemma20_two_false` | `EffectiveDimension.Spectrum.StullFiniteScaleCounterexamples` |
| `Kolmogorov.PointToSet.stull2102_lemma6` | `EffectiveDimension.Line.Stull2102LocalizedEnumeration` |
| `Kolmogorov.PointToSet.stull2102_lemma6_uniform` | `EffectiveDimension.Line.Stull2102LocalizedEnumeration` |
| `Kolmogorov.PointToSet.stull2102_low_copy_rule_inconsistent` | `EffectiveDimension.Spectrum.StullCopyRuleCounterexample` |
| `Kolmogorov.PointToSet.stull2102_printed_schedule_sparse` | `EffectiveDimension.Spectrum.StullGappedWindows` |
| `Kolmogorov.PointToSet.stull2102_proposition16` | `EffectiveDimension.Spectrum.StullFreshInformation` |
| `Kolmogorov.PointToSet.stull2102_proposition16_selected_counterexample` | `EffectiveDimension.Spectrum.StullSelectedFiniteScaleCounterexample` |
| `Kolmogorov.PointToSet.stull2102_proposition16_two_false` | `EffectiveDimension.Spectrum.StullFiniteScaleCounterexamples` |
| `Kolmogorov.PointToSet.stull2102_proposition17_of_construction` | `EffectiveDimension.Spectrum.StullGappedCounterexample` |
| `Kolmogorov.PointToSet.stull2102_proposition17_of_selected_precisions` | `EffectiveDimension.Spectrum.StullSelectedUpperDimension` |
| `Kolmogorov.PointToSet.stull2102_proposition18_lemma19_false` | `EffectiveDimension.Spectrum.StullGappedCounterexample` |
| `Kolmogorov.PointToSet.stull2102_rawReciprocalShift_not_forall_mem_prefixCell_of_lt_one` | `EffectiveDimension.Spectrum.StullRawReciprocalSubunitShift` |
| `Kolmogorov.PointToSet.stull2102_rawReciprocalShift_not_mem_prefixCell` | `EffectiveDimension.Spectrum.StullReciprocalEstimates` |
| `Kolmogorov.PointToSet.stull2102_rawReciprocalShift_not_mem_prefixCell_of_le_pow` | `EffectiveDimension.Spectrum.StullRawReciprocalSubunitShift` |
| `Kolmogorov.PointToSet.stull2102_rawReciprocalShift_not_mem_prefixCell_of_lt_one` | `EffectiveDimension.Spectrum.StullRawReciprocalSubunitShift` |
| `Kolmogorov.PointToSet.stull2102_reciprocal_word_downshift` | `EffectiveDimension.Spectrum.StullReciprocalWordShift` |
| `Kolmogorov.PointToSet.stull2102_separated_copy_lemmas` | `EffectiveDimension.Spectrum.StullSeparatedCopyLemmas` |
| `Kolmogorov.PointToSet.stull2102_theorem1` | `EffectiveDimension.Spectrum.DimensionOneConnected` |
| `Kolmogorov.PointToSet.stull2102_theorem1_counterexample` | `EffectiveDimension.Spectrum.DimensionOneLine` |
| `Kolmogorov.PointToSet.stullDiamPackingMeasure_eq_top_of_neg` | `EffectiveDimension.Projections.StullTheorem1Part3` |
| `Kolmogorov.PointToSet.stullPinned_lemma11_uniformOracle` | `EffectiveDimension.UniformOracle.CapOracle` |
| `Kolmogorov.PointToSet.stullPinned_lemma36_circle` | `EffectiveDimension.Distance.StullPinnedDirectionDeficit` |
| `Kolmogorov.PointToSet.stullPinned_lemma36_measure` | `EffectiveDimension.Distance.StullPinnedMeasureDeficit` |
| `Kolmogorov.PointToSet.stullPinned_lemmaThirty_compactOracleCounterexample` | `EffectiveDimension.Distance.StullPinnedCompactOracleCounterexample` |
| `Kolmogorov.PointToSet.stullPinned_measureDeficit_ae` | `EffectiveDimension.Distance.StullPinnedMeasureDeficit` |
| `Kolmogorov.PointToSet.stullPinned_measureOracle_lemmaThirty` | `EffectiveDimension.Distance.StullPinnedMeasureDeficit` |
| `Kolmogorov.PointToSet.stullPinned_measureOracle_lemmaThirtyThree` | `EffectiveDimension.Distance.StullPinnedMeasureDeficit` |
| `Kolmogorov.PointToSet.stullProjectionUniform_allPoints` | `EffectiveDimension.Projections.UniformProjectionIntegerDichotomy` |
| `Kolmogorov.PointToSet.stullReferenceMachine` | `EffectiveDimension.Spectrum.StullReferenceMachine` |
| `Kolmogorov.PointToSet.stullReferenceMachine_optimal` | `EffectiveDimension.Spectrum.StullReferenceMachine` |
| `Kolmogorov.PointToSet.stullTheorem28` | `EffectiveDimension.Distance.StullPinnedDistance` |
| `Kolmogorov.PointToSet.stullTheoremOne` | `EffectiveDimension.Distance.StullPinnedDistance` |
| `Kolmogorov.PointToSet.stullZeroRun_precision_upper` | `EffectiveDimension.Spectrum.StullZeroRunUpper` |
| `Kolmogorov.PointToSet.stull_corollary16` | `EffectiveDimension.Optimal.StullDeterminacy` |
| `Kolmogorov.PointToSet.stull_corollary16_empty_obstruction` | `EffectiveDimension.Optimal.StullDeterminacy` |
| `Kolmogorov.PointToSet.stull_exists_direction_printed_randomness` | `EffectiveDimension.Distance.StullProjectionCutoffCounterexample` |
| `Kolmogorov.PointToSet.stull_lemma15` | `EffectiveDimension.Projections.StullOptimalHausdorffOracleLemmas15And17` |
| `Kolmogorov.PointToSet.stull_lemma15_printed_false` | `EffectiveDimension.Projections.StullOptimalHausdorffOracleLemmas15And17` |
| `Kolmogorov.PointToSet.stull_lemma17` | `EffectiveDimension.Projections.StullOptimalHausdorffOracleLemmas15And17` |
| `Kolmogorov.PointToSet.stull_lemma17_join` | `EffectiveDimension.Projections.StullOptimalHausdorffOracleLemmas15And17` |
| `Kolmogorov.PointToSet.stull_lemma17_printed_false` | `EffectiveDimension.Projections.StullOptimalHausdorffOracleLemmas15And17` |
| `Kolmogorov.PointToSet.stull_optimal_theorem1_part3` | `EffectiveDimension.Projections.StullTheorem1Part3` |
| `Kolmogorov.PointToSet.stull_optimal_theorem1_part3_false_of_neg` | `EffectiveDimension.Projections.StullTheorem1Part3` |
| `Kolmogorov.PointToSet.stull_pinned_lemma4` | `EffectiveDimension.Projections.StullPinnedLemma4` |
| `Kolmogorov.PointToSet.stull_theorem13_unbounded_cutoff_counterexample` | `EffectiveDimension.Distance.StullProjectionCutoffCounterexample` |
| `Kolmogorov.PointToSet.stull_theorem13_unbounded_cutoff_witness` | `EffectiveDimension.Distance.StullProjectionCutoffCounterexample` |
| `Kolmogorov.PointToSet.stull_theorem25_of_CH` | `EffectiveDimension.Optimal.DaviesTheorem25` |
| `Kolmogorov.PointToSet.stull_theorem29_of_CH` | `EffectiveDimension.Optimal.DaviesTheorem29` |
| `Kolmogorov.PointToSet.sumProduct_expansion` | `EffectiveDimension.Geometry.SumProductExpansion` |
| `Kolmogorov.PointToSet.sumProduct_expansion_single_parameter` | `EffectiveDimension.Geometry.SumProductUniformExponent` |
| `Kolmogorov.PointToSet.unitIncrementProfile_of_regular` | `EffectiveDimension.Projections.UnitIncrementProjection` |
| `Kolmogorov.PointToSet.variableRatioCanonicalPrefix_bounded_stopping_gaps` | `EffectiveDimension.SelfSimilar.VariableRatioLimits` |
| `Kolmogorov.PointToSet.variableRatioCoding_pointDimension_eq` | `EffectiveDimension.SelfSimilar.VariableRatioPointDimension` |
| `Kolmogorov.PointToSet.variableRatioCoding_pointDimension_eq_computableIFS` | `EffectiveDimension.SelfSimilar.VariableRatioPointDimensionComputableIFS` |
| `Kolmogorov.PointToSet.variableRatioCoding_strongPointDimension_eq` | `EffectiveDimension.SelfSimilar.VariableRatioPointDimension` |
| `Kolmogorov.PointToSet.variableRatioCoding_strongPointDimension_eq_computableIFS` | `EffectiveDimension.SelfSimilar.VariableRatioPointDimensionComputableIFS` |
| `Kolmogorov.PointToSet.variableRatio_limsup_stop_transfer` | `EffectiveDimension.SelfSimilar.VariableRatioLimits` |
| `Kolmogorov.PointToSet.variableRatio_ratios_computableIn` | `EffectiveDimension.SelfSimilar.SimilarityProbabilityComputable` |
| `Kolmogorov.PointToSet.variableRatio_similarityProbability_computableIn` | `EffectiveDimension.SelfSimilar.SimilarityProbabilityRealPower` |
| `StullTheorem8Compact.not_stull_theorem8_compact_all_real` | `EffectiveDimension.Projections.StullTheorem8Compact` |
| `StullTheorem8Compact.stull_theorem8_compact` | `EffectiveDimension.Projections.StullTheorem8Compact` |
| `StullTheorem8Compact.stull_theorem8_compact_not_of_neg` | `EffectiveDimension.Projections.StullTheorem8Compact` |
