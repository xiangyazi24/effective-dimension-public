# Effective Dimension and the Point-to-Set Principle in Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24908365.svg)](https://doi.org/10.5281/zenodo.24908365)

A Lean 4 formalization of effective (algorithmic) dimension and of the point-to-set principle, together with
the results in fractal geometry that have been proved with them. The library formalizes:

- **Effective dimension.** Kolmogorov complexity of points in Euclidean space and in metric spaces at a given
  precision, relativized to oracles; the lower and strong (upper) effective dimensions `dim^A(x)` and
  `Dim^A(x)`; conditional and mutual versions; chain rules and their uniform (precision-independent) forms.
- **Gales and measures.** The gale and supergale characterizations of Hausdorff and packing dimension,
  Billingsley dimension, and the complexity characterization of dimension with respect to a measure.
- **The point-to-set principle.** The Hausdorff and packing dimension of an arbitrary set as a minimum over
  oracles of the supremum of the effective dimensions of its points, with attaining oracles, and the
  variants for analytic and effectively closed sets, for gauges, and for hyperspaces.
- **Applications of the principle.** Kakeya sets in the plane; Marstrand-type projection theorems, including
  exceptional sets and universal direction sets; pinned distance sets; radial projections; intersections and
  products of fractals; points on lines and the dimension spectrum of lines; Hamel bases; self-similar
  fractals; optimal oracles and their non-existence under the continuum hypothesis; algorithmically optimal
  outer measures; and the incidence estimates of Orponen–Shmerkin, Ren–Wang, Orponen–Shmerkin–Wang and
  O'Regan–Shmerkin–Wang that the distance and projection theorems use.

The library follows the statements as the papers print them. Where a printed statement is false, ill-formed
or has a gap in its proof, the library proves a repaired statement and, when the printed form is false, a
counterexample to it. Every such case is documented, item by item, in [`ERRATA.md`](ERRATA.md); the status column
below points to it.

## At a glance

- 1,762 Lean modules, about 487,000 lines, all imported by the default target `EffectiveDimension`.
- 23 papers covered (the tables below). Ten foundational papers are audited statement by statement; the later
  papers are covered for their main results and the lemmas those results use.
- No `sorry`, no new axioms, no `native_decide`, no raised `maxHeartbeats` or `maxRecDepth`, and no compiler or
  linter warnings. Every theorem depends only on the standard axioms propext, Classical.choice and
  Quot.sound.
- About seventy printed statements turned out to be false as printed. For each one the library contains a
  counterexample in Lean and a repaired statement proved in Lean. [`ERRATA.md`](ERRATA.md) records every case,
  together with proof gaps, unstated hypotheses and misprints, and an index of the Lean declarations involved.

## Selected findings

A few of the errata, to show what kind of issue the formalization turned up (details and the Lean names are in
[`ERRATA.md`](ERRATA.md)):

- **Fiedler–Stull, pinned distances for semi-regular sets (arXiv:2309.11701), Lemma 28.** In the setting of its
  Section 4 the lemma is false at strict saturation. The counterexample is a target point built by nested marker
  stages, with the pin taken from a Frostman measure on a compact family of such targets. Below saturation the
  printed bound is proved.
- **Fiedler–Stull, low-dimensional pinned distances (arXiv:2408.00889), Proposition 38.** The precision threshold
  cannot be uniform in the direction, which is how the proof of Theorem 39 uses it. With the direction fixed
  first, the proposition holds as printed, for any regularity tolerance.
- **Fiedler–Stull, universal sets for projections (arXiv:2411.16001), Theorem 10.** The statement omits the
  hypothesis `dim(x) > 1` of the theorem it is quoted from, and without it the bound fails. With the hypothesis it
  is proved (with constant 60 in place of 10).
- **Lutz–Lutz–Mayordomo, extending the reach of the point-to-set principle (arXiv:2004.07798), Theorem 5.2.**
  For a compact hyperspace with the factorial gauge, the jump packing dimension is 0 while the jump upper
  Minkowski dimension is 1. With packings by specified centres and radii the identity holds.
- **Orponen–Shmerkin, Furstenberg sets and orthogonal projections in the plane (arXiv:2106.03338), Proposition 8.1.**
  With the hypothesis tolerance chosen first, a family of grids violates the conclusion. Choosing it after the
  output tolerance repairs the statement, and the main theorem of the paper is proved.

## Layout

The modules are grouped by subject under `EffectiveDimension/`:

| Directory | Contents |
|---|---|
| `Dimension`, `Complexity`, `FiniteState` | gales, capital and Billingsley dimension, finite-state dimension |
| `Oracle`, `UniformOracle` | computability with oracles, uniform machines, cap oracles |
| `Metric`, `Euclidean`, `OuterMeasure`, `Gauge`, `Hyperspace` | the point-to-set principle in metric spaces, Euclidean spaces, gauges and hyperspaces; optimal outer measures |
| `Products`, `Intersections`, `Kakeya`, `Hamel`, `SelfSimilar`, `Optimal`, `SetTheory` | products and intersections, plane Kakeya sets, Hamel bases, self-similar fractals, optimal oracles |
| `Projections`, `Distance`, `Line`, `Spectrum` | projection theorems, pinned distances and radial projections, points on lines, dimension spectra of lines |
| `Geometry` | discretized incidence and projection estimates (Furstenberg sets, radial projections, Bourgain-type projections) |

## Dependencies and building

The library depends on

- **KolmogorovMathlib** (Alexey Milovanov et al.,
  [github.com/AlexeyMilovanov/kolmogorov-complexity-lean](https://github.com/AlexeyMilovanov/kolmogorov-complexity-lean),
  Apache-2.0), pinned in `lakefile.toml` at revision `7e7111685355e3e7925c32621788e977ca53108f`. It provides
  plain and prefix complexity, the presentation of metric spaces by names, the static point dimensions
  `staticPointDimensions`, and the classical point-to-set principle.
- **Mathlib** `v4.35.0` (reached through KolmogorovMathlib; the exact revision is in `lake-manifest.json`).
- **Lean** `v4.35.0` (see `lean-toolchain`).

To build, install [elan](https://github.com/leanprover/elan) and run

```sh
lake exe cache get   # download the prebuilt Mathlib
lake build           # build the default target EffectiveDimension
```

The default target `EffectiveDimension` (the file `EffectiveDimension.lean`) imports every module of the
library. A full build compiles over 1,700 modules: with the Mathlib cache it took 18 to 35 minutes on 12 cores,
and it needs a machine with ample memory. After a build, a single file can be checked with `lake env lean <file>`.

To confirm that a theorem uses no axioms beyond the standard ones, check a file such as

```lean
import EffectiveDimension
#print axioms Kolmogorov.PointToSet.not_FS2309Lemma28SaturatedPinned
#print axioms Kolmogorov.PointToSet.fiedlerStullProposition38Pointwise
```

with `lake env lean`; each line should report only propext, Classical.choice and Quot.sound.

## Reading the tables

All declarations are in the namespace `Kolmogorov.PointToSet` unless the name is written with a longer
prefix (for example `Cholak.lemma1` is `Kolmogorov.PointToSet.Cholak.lemma1`). Statements are given in words;
the Lean statement is authoritative. The status column uses these terms:

- **proved**: the printed statement, with its printed hypotheses, up to notation.
- **proved, repaired**: the printed statement or its proof had a defect; the declaration is the repaired
  statement (see `ERRATA.md`).
- **variant**: a counterpart with a different form of the hypotheses or of the conclusion (stated in the row).
- **weaker**: a statement that implies less than the printed one (stated in the row).
- **refuted as printed**: the printed statement is false; the library contains a counterexample, and the
  repaired statement is listed separately.

Hypotheses that the library keeps explicit, and that the paper treats implicitly, are named in the row.
The Kolmogorov-complexity point-to-set theorems used throughout come from the dependency and are cited as
`classicalPointToSet` (Hausdorff), `classicalPointToSet_upper` (packing) and `classicalPointToSet_attained`
(attaining oracle).

## Coverage by paper

Ten foundational papers have been audited statement by statement against their texts (178 numbered theorems,
lemmas, propositions and corollaries). Every one of them has a counterpart in the library; 168 are proved in
the printed form or with a documented repair, and ten are variants, weaker forms, or refuted as printed
(listed below). The papers in the second group were added later and are covered for their headline results;
every item in their tables is settled (proved, repaired, or refuted as printed with a repair).

### Foundational papers

#### J. H. Lutz and N. Lutz, *Algorithmic information, plane Kakeya sets, and conditional dimension* (arXiv:1511.00442; ACM Trans. Comput. Theory 2018)

| Result | Lean declaration | Status |
|---|---|---|
| Theorems 1, 2: point-to-set principles for Hausdorff and packing dimension | `classicalPointToSet`, `classicalPointToSet_upper`, `classicalPointToSet_attained` | proved (dependency) |
| Theorem 3: chain rule for points | `euclideanPointChain` | proved |
| Theorem 5: every plane Kakeya set has Hausdorff dimension 2 | `planeKakeya_dimH_eq_two` | proved |
| Lemma 6: almost-everywhere incidence inequality | `kakeyaIncidence_printed_ae` | proved |
| Theorem 10: conditional dimension chain, all four inequalities | `euclideanProduct_pointwise_chain` | proved |
| Lemma 4: full oracle versus finite conditioning | `lutzStull_lemma5` (empty base oracle, uniform machine) | proved as printed |
| Theorem 7, Lemma 8, Theorem 9, Lemma A.5 | the modules `Euclidean.ConditionalDimensionRobustness`, `Euclidean.MutualLemmaEight`, `Euclidean.MutualDimensions`, `Euclidean.PrecisionOutputSensitivity` | proved |

#### J. H. Lutz and D. M. Stull, *Projection theorems using effective dimension* (arXiv:1711.02124; MFCS 2018)

| Result | Lean declaration | Status |
|---|---|---|
| Theorem 1.1: Marstrand projection theorem for analytic sets | `lutzStullTheorem11` | proved |
| Theorem 1.2: equal Hausdorff and packing dimension | `lutzStullTheorem12` | proved, repaired |
| Theorem 1.3: packing dimension of projections | `lutzStullTheorem13` | proved, repaired |
| Lemma 2.1: chain rules (uniform) | `euclideanPointChain_uniform`, `euclideanSelfChain_uniform` | proved |
| Lemma 3.1: annular projection recovery | `lutzStull_lemma6_printedCoefficient` | proved |
| Lemma 3.3: information carried by the normal coordinate | `lutzStull_lemma7` | proved, repaired |
| Lemmas 3.4, 3.5: capping oracle and retention | `lutzStull_capLemma_uniformOracle`, `lutzStull_capRetention_uniformOracle` | proved (uniform-oracle form) |
| Theorem 4.1: pointwise projection lower bound | `lutzStull_theorem9_singleScale_allCoords` | proved, repaired |
| Lemma 4.2: analytic sets contain an equal-dimension `F_sigma` set | `lutzStull_lemma42` | proved |
| Theorem 4.4: independence of almost every direction | `sphericalDirectionIndependence_ae` | proved |

#### D. M. Stull, *Pinned distance sets using effective dimension* (arXiv:2207.12501)

| Result | Lean declaration | Status |
|---|---|---|
| Theorem 1: pinned distance sets of analytic sets of dimension above 1 | `stullTheoremOne` | proved, repaired |
| Theorem 28: effective pinned-distance bound for a point | `stullTheorem28` | proved, repaired |
| Theorem 8: compact and analytic sets contain compact subsets of equal dimension | `StullTheorem8Compact.stull_theorem8_compact`, `stull_analytic_compactUnion_dimH` | proved, repaired |
| Theorem 22 and Corollary 25 | `stull_pinned_theorem22`, `stull_pinned_corollary25` | proved under the printed approximate hypotheses |
| Lemma 30 | `stullPinned_lemmaThirty_compactOracleCounterexample`, `stullPinned_measureOracle_lemmaThirty` | refuted for a prescribed compact-cover oracle; proved if the same oracle computes the restricted Hausdorff measure |
| Lemma 33 | `stullPinned_measureOracle_lemmaThirtyThree` | proved for the prescribed measure oracle |
| Lemma 36 | `stullPinned_lemma36_circle`, `stullPinned_lemma36_measure` | proved with the printed coefficients 4 and 8; no extra grid hypothesis |
| Theorem 32 (Orponen's radial projection theorem, quoted in the paper): finite-energy form | `orponen_radial_exceptional_energy` | proved |

#### D. M. Stull, *Optimal oracles for point-to-set principles* (arXiv:2101.11152; STACS 2022)

| Result | Lean declaration | Status |
|---|---|---|
| Proposition 4: characterization of optimal Hausdorff oracles | `optimalHausdorffOracle_iff_retention` | proved |
| Lemmas 15 and 17: analytic sets, and sets with equal Hausdorff and packing dimension, have optimal Hausdorff oracles | `stull_lemma15`, `stull_lemma17`, `stull_lemma17_join` | proved, repaired (the printed lemmas fail for the empty set) |
| Theorem 13, Corollary 14: existence for sets carrying a metric outer measure, and for `s`-sets | `exists_optimalHausdorffOracle_of_metricOuterMeasure`, `exists_optimalHausdorffOracle_of_hausdorff_sSet` | proved |
| Lemma 21: products | `exists_optimalHausdorffOracle_euclideanProduct_iff` | proved, repaired (the printed statement fails when a factor is empty) |
| Theorem 24 (Theorem 22 in the conference version): Marstrand-type projection theorem | `stullOptimalOraclesTheorem22` | proved |
| Theorem 25 and Theorem 29 (Davies-type constructions) | `stull_theorem25_of_CH`, `exists_euclideanPlaneSet_centralProjections_null_of_CH` | proved under the continuum hypothesis, as printed |
| Lemma 18, Theorem 22 (non-existence in every dimension), Theorems 41-43 | `exists_stullSet_withoutOptimalOracle_of_CH`, `exists_euclideanSet_withoutOptimalOracle_of_CH`, `exists_set_without_optimalOracles_of_CH`, `exists_set_optimalHausdorff_without_optimalPacking_of_CH`, `exists_set_optimalPacking_without_optimalHausdorff_of_CH` | proved under the continuum hypothesis |
| Theorem 39: optimal packing oracles | `exists_optimalPackingOracle_of_metricOuterMeasure` | proved |
| Corollary 16: under AD every set `E ⊆ ℝⁿ` has optimal Hausdorff oracles | `exists_optimalHausdorffOracle_of_analytic_subset_sameDimension`; `stull_corollary16_empty_obstruction`; `stull_corollary16` | refuted as printed at `E = ∅`. AD contradicts the axiom of choice built into Lean, so the printed corollary cannot be stated faithfully; the content provable with choice (sets with an analytic subset of the same dimension) is proved, and the AD argument for nonempty sets is formalized under an explicit determinacy hypothesis that is refutable in Lean (see ERRATA 7.1) |

#### N. Lutz, *Fractal intersections and products via algorithmic dimension* (arXiv:1612.01659; MFCS 2017)

| Result | Lean declaration | Status |
|---|---|---|
| Theorem 1: Hausdorff dimension of translated intersections | `euclideanIntersection_dimH_ae` | proved |
| Theorem 9: packing dimension of translated intersections | `euclideanIntersection_metricPacking_ae` | proved |
| Theorem 2: packing dimension as a product gain | `euclideanPackingDimension_eq_iSup_productGain` | proved |
| Theorems 3, 10: product inequalities | `euclideanProduct_dimension_lower`, `euclideanProduct_dimension_chain` | proved, repaired |
| Lemma 6 | `nLutz_lemma6_finite_counterexample`, `euclideanPointOracle_le_conditionalPrecision`, `nLutz_lemma6_dimensions` | fixed-`n` precision bound refuted; proved with `O(log r)` in place of `O(log n)`; both dimension conclusions hold |
| Corollary 8 | `nLutz_corollary8_empty`, `nLutz_corollary8` | clauses 1 and 3 proved for all sets; clauses 2 and 4 refuted for the empty set and proved for every nonempty set |

#### J. H. Lutz, N. Lutz and E. Mayordomo, *Extending the reach of the point-to-set principle* (arXiv:2004.07798; Inform. and Comput. 2023)

| Result | Lean declaration | Status |
|---|---|---|
| Theorem 3.7: characterization of gauged point dimensions for jump gauges | `jump_lowerDimension_plain_characterization` | proved |
| Theorem 4.1: gauged Hausdorff point-to-set principle | `plainGaugedHausdorff_pointToSet_of_radiusCompatible` | proved (plain-complexity form) |
| Theorem 4.2(i) | `lutzLutzMayordomo_theorem42i_printed_false`; `lutzLutzMayordomo_theorem42i_powerGauge_radiusPacking` | refuted as printed; proved for the power gauge with specified-radius packings |
| Theorem 4.2(ii): reverse packing inequality | `decoratedTree_gaugedPacking_counterexample`; `actualGaugePackingDimension_le_sup_gaugedStrongPointDimension_of_radiusCompatible` | refuted as printed; proved under radius compatibility |
| Theorem 5.1: Minkowski dimensions of hyperspaces | `gaugedHyperspaceMinkowskiDimensions` | proved (journal form); the version-3 form is refuted |
| Theorem 5.2: hyperspace packing dimension | `factorialHyperspace_jumpPackingDimension_eq_zero`; `lutzLutzMayordomo_theorem52_radiusPacking` | refuted as printed (the identity fails for the factorial gauge); proved with specified-radius packings |
| Theorem 5.4: lower bound for the packing dimension of analytic hyperspaces | `lutzLutzMayordomo_theorem54`, `lutzLutzMayordomo_theorem54_general` | proved |
| Corollary D.4: dimensions of the interval hyperspace | `intervalHyperspace_corollaryD4` | proved |

#### J. H. Lutz and E. Mayordomo, *Dimensions of points in self-similar fractals* (SIAM J. Comput. 38 (2008))

| Result | Lean declaration | Status |
|---|---|---|
| Theorem 3.6: classical gale characterizations of dimension | `Kolmogorov.LutzMayordomo.StronglyPositiveMeasure.lutzMayordomo_theorem3_6` | proved |
| Theorem 3.7: constructive gales and supergales | `Kolmogorov.LutzMayordomo.lutzMayordomo_theorem3_7` | proved |
| Theorem 3.8: correspondence for computably closed sets | `Kolmogorov.LutzMayordomo.lutzMayordomo_theorem3_8` | proved |
| Theorem 4.1: complexity characterization of dimension with respect to a measure | `Kolmogorov.LutzMayordomo.lutzMayordomo_theorem4_1` | proved |
| Theorem 4.5: Euclidean precision characterization | `Kolmogorov.LutzMayordomo.lutzMayordomo_theorem4_5` | proved |
| Main identities: point dimensions of a coded point equal the Billingsley dimensions of its address | `variableRatioCoding_pointDimension_eq_computableIFS`, `variableRatioCoding_pointDimension_eq_of_similarityDimension`, `closedDomainCoding_pointDimensions_eq_representedIFS_relative` | proved, with the represented-iterated-function-system data kept explicit |
| Moran-Falconer formula for attractors | `closedDomainAttractor_moranFalconer` | proved |

The numbering follows the author manuscript; the crosswalk to the journal numbering has not been checked.

#### J. H. Lutz and N. Lutz, *Algorithmically optimal outer measures* (arXiv:2006.08468)

| Result | Lean declaration | Status |
|---|---|---|
| Theorem 3.7: globally optimal outer measure from a universal semimeasure | `rationalAtomicOuterMeasure_globallyOptimal` | proved, repaired |
| Theorem 4.5: the prefix-complexity outer measure is locally optimal | `prefixComplexityOuterMeasure_locallyOptimal` | proved |
| Lemma 4.4: it is not globally optimal | `prefixComplexityOuterMeasure_not_globallyOptimal` | proved |
| Corollary 4.9: cube and ball domination | `locallyOptimal_iff_ballDomination` | proved |
| Theorem 4.10: local dimensions equal point dimensions | `locallyOptimal_localDimension_eq`, `locallyOptimal_upperLocalDimension_eq` | proved |
| Theorem 5.2: weak duality | `cutler_weakDuality` | proved |

#### J. H. Lutz, X. Qi and L. Yu, *The point-to-set principle and the dimensions of Hamel bases* (arXiv:2109.10981)

| Result | Lean declaration | Status |
|---|---|---|
| Theorem 1: for every `s` in `[0,1]` there is a Hamel basis of Hausdorff dimension `s` | `exists_hamelBasis_dimension_eq_of_mem_Icc` | proved |
| Upper-bound and zero-dimensional forms | `exists_hamelBasis_dimension`, `exists_hamelBasis_dimension_zero` | proved |

#### J. B. Fiedler and D. M. Stull, *Universal sets for projections* (arXiv:2411.16001)

| Result | Lean declaration | Status |
|---|---|---|
| Theorem 1 (= 27): exceptional set of directions has dimension at most `s` | `fiedlerStullTheorem1`, `fiedlerStullTheorem27` | proved |
| Corollary 28: universal direction sets, both cases | `fiedlerStullCorollary28_one`, `fiedlerStullCorollary28_two` | proved |
| Theorem 2 (= 24), Theorem 5 (= 26): direction sets of small box dimension | `fiedlerStullTheoremTwentyFour`, `fiedlerStullTheoremTwentySix` | proved |
| Lemma 18: the printed set `D_0` (Martin-Löf angles, erased blocks `(r_n, n r_n]`), lower box dimension zero, and a common direction in `D_0(A_i)` for countably many oracles | `fiedlerStull_lemma18`, with `FiedlerStullML`, `fiedlerStullD0`, `FiedlerStullD0Member` | proved as printed |
| Lemma 19: the printed set `D_s`, lower box dimension `s`, and a common direction in `D_s(A_i)` | `fiedlerStullDs_lowerBox`, `fiedlerStull_lemma19_repaired`, `fiedlerStull_lemma19_reciprocal`, `not_fiedlerStull_lemma19_printed`, `not_fiedlerStull_lemma19_printed_twoFifths` | first sentence proved; the second sentence is false as printed unless `(1-s)/s` is an integer (ERRATA 11.9); repaired form proved |
| Theorem 21, 24, 26, second sentences: `D_s` is universal for weakly regular sets; `D_0` is universal for AD-regular sets and Bourgain universal for analytic sets | `fiedlerStullTheoremTwentyOne_printedSet`, `fiedlerStullTheoremTwentyFour_printedSet`, `fiedlerStullTheoremTwentySix_printedSet` | proved for the printed sets |
| Theorem 3 (= 21), Proposition 4, Proposition 6 | `fiedlerStullTheoremTwentyOne_exact`, `fiedlerStullPropositionFour_ADRegular`, `fiedlerStullPropositionSix_exact` | proved (range of the parameter repaired) |
| Theorem 10 | `not_fiedlerStullTheoremTenPrinted`; `fiedlerStullTheoremTen_ofDimension` | refuted as printed; proved under `dim^A(x) > 1` (the hypothesis of its source) with constant 60 |
| Lemma 15 | `fiedlerStull_lemma15_approximateProjection` | proved, repaired (the printed fine-scale term is false) |
| Proposition 20 | `fiedlerStullPropositionTwenty_printedCoefficient_counterexample`, `fiedlerStullPropositionTwenty_constant_precision`; `fiedlerStullPropositionTwenty_dimension_strip`, `fiedlerStullPropositionTwenty_qualitative`, `fiedlerStullPropositionTwenty_slope` | refuted as printed with the precision `r` in (3) (counterexample at `epsilon = 1/100`, the proposed bound `3/4`, the true lower dimension at most `1/25`); with the printed fixed index `K_s` the statement is true because the hypotheses force `alpha <= 2 epsilon`; repaired forms: the tolerance chosen after the target and the block-ratio bound |

### Later papers

#### P. Cholak, M. Csörnyei, N. Lutz, P. Lutz, E. Mayordomo and D. M. Stull, *Algorithmic information bounds for distances and orthogonal projections* (arXiv:2509.05211)

| Result | Lean declaration | Status |
|---|---|---|
| Lemma 1: finite incidence counting | `Cholak.lemma1` | proved |
| Theorem 3: relative pinned-distance complexity | `Cholak.cholak_theorem3_repaired`, `Cholak.cholak_theorem3_origin_counterexample` | refuted as printed; repaired form proved |
| Theorem 4: half-information for scalar projections | `Cholak.cholak_theorem4` | proved |
| Theorem 13: exceptional projection directions | `Cholak.cholak_theorem13` | proved |
| Theorem 11: pointwise pinned lower bound `3s/4` | `Cholak.cholak_theorem11` | proved |
| Theorem 12: `sup_x dim_H(Delta_x E) >= 3 dim_H(E)/4` for analytic `E` with `dim_H E <= 1` | `Cholak.cholak_theorem12` | proved |
| Lemmas 2, 5, 8, 9, 10; Observations 6, 7 | `Cholak.cholak_lemma2`, `Cholak.cholak_lemma5`, `Cholak.cholak_lemma8`, `Cholak.cholak_lemma9`, `Cholak.cholak_lemma10`, `cholak_observation6`, `cholak_observation7` | proved; Lemma 2, Lemma 5 and Observation 6 repaired (see ERRATA) |

#### M. Csörnyei and D. M. Stull, *Improved bounds for radial projections in the plane* (arXiv:2508.18228)

| Result | Lean declaration | Status |
|---|---|---|
| Theorem 1.3(1): non-collinear case, `sup_x dim_H pi_x(Y) >= min{(dim_H X + dim_H Y)/2, dim_H Y, 1}` | `csornyeiStull_theorem13_noncollinear` | proved, no further hypothesis |
| Theorem 1.3(2): collinear case | `csornyeiStull_theorem13_collinear` | proved, no further hypothesis |
| Theorem 3.7 at precision level | `lineIncidence_precision_T37` | proved |
| Theorem 1.4: exceptional set of orthogonal projections (Ren-Wang) | `csornyeiStull_orthogonal_exceptional` | proved |
| Theorem 5.3: discretized analogue | `csornyeiStull_discrete_radial` | proved for sets in the unit square, as in Section 2.1 (the whole-plane grid variant is false; ERRATA 13.6) |
| Theorems 1.1, 1.2 (Orponen–Shmerkin–Wang; corollaries of 1.3) | `csornyeiStull_theorem11`, `csornyeiStull_theorem12` | proved (printed statements; Theorem 1.2 for a nonempty pin set, the case of a zero-dimensional pin set by the one-point radial fibre bound) |
| Theorem 2.1: incidence estimate for cells and tubes in the unit square, with the exponent `η` independent of the comparison constants and of the fixed coefficient | `csornyeiStull_theorem2_1`, `csornyeiStull_theorem2_1_bounded` | proved (also in every fixed bounded chart, with the same `η`) |
| Theorem 3.5: information gain in both graph charts, any slope and intercept | `csornyeiStull_theorem3_5` | proved |
| Theorem 3.7: fixed window `εn ≤ m ≤ n`, both orientations of the direction | `csornyeiStull_theorem3_7`, `csornyeiStull_theorem37_fixedWindow` | proved (the gain is `(Φ(t, s) − 16ε)n`; ERRATA 13.5) |

#### J. B. Fiedler and D. M. Stull, *Dimension of pinned distance sets for semi-regular sets* (arXiv:2309.11701)

| Result | Lean declaration | Status |
|---|---|---|
| Theorem 1, Corollaries 2, 3: pinned distance bound for analytic sets | `fiedlerStullPinnedTheorem1`, `fiedlerStullPinnedCorollary2`, `fiedlerStullPinnedCorollary3` | proved, repaired (a `min{1, .}` is needed) |
| Theorem 5: pinned distances between two sets | `fiedlerStullTheorem5` | proved, repaired |
| Theorem 6, Theorem 7: full dimension of pinned distance sets | `fiedlerStullTheorem6`, `fiedlerStullTheorem7` | proved |
| Theorem 16, Theorem 32, Corollaries 33, 34 | `fiedlerStullTheorem16`, `fiedlerStullTheorem32`, `fiedlerStullCorollary33`, `fiedlerStullCorollary34` | proved, repaired |
| Theorem 43 | `fiedlerStullTheorem43`, `fiedlerStullDistance_of_unitIncrements`, `fiedlerStullDistance_lower_of_dimensionGap` | proved, repaired: (C1) omits `1 < d_x`, which the proof of Lemma 42 assumes and the application in Theorem 44 (Theorem 7) supplies. Without that hypothesis, proved for pins with sublinear unit-rate deficits, and in general the bound `1 - c (Dim - dim)` at every pin dimension at least one; the equality without it is proved neither in the paper nor here (ERRATA) |
| Theorem 4: some pin has pinned distance set of packing dimension at least `(12 - sqrt 2)/(8 sqrt 2)` | `fiedlerStullTheorem4` | proved |
| Theorem 36 | `fiedlerStullTheorem36` | proved (the second case of the printed proof is replaced; see ERRATA) |
| Theorem 37 (Orponen-type form) | `fs2309_theorem37_no_exceptional_set`, `fs2309_theorem37_absoluteContinuity`, `fiedlerStullTheorem37` | refuted as printed: exteriority alone does not imply positivity; absolute continuity holds as printed, and both conclusions hold off the same exceptional set (ERRATA 9.15) |
| Observation 12: `Δ_x E` is effectively compact relative to `(A, x)`; equation (9): lower bound on the complexity of the distance over a good partition | `fiedlerStull2309_observation12`, `fiedlerStull2309_equation9` | proved |
| Lemma 15 | `fs2309_lemma15`, `fs2309_lemma15_logarithmic` | proved with the constant of `O(log r)` depending on the fixed `A`, `x`, `epsilon` (the printed order); the eventual form has the absolute coefficient 13 on `log r`, with only the onset depending on `A`, `x`, `epsilon` |
| Display (28) in the proof of Theorem 32 | `fiedlerStull2309_equation28`, `fiedlerStull2309_equation28_capped`, `fiedlerStull2309_equation28_uncapped_obstruction` | proved with the exact rate `min{1, ρ}` and with the printed rate for an existential yellow length; the uncapped bound is impossible for a prescribed yellow length when `ρ > 1` (ERRATA 9.16) |

#### J. B. Fiedler and D. M. Stull, *Pinned distances of planar sets with low dimension* (arXiv:2408.00889)

| Result | Lean declaration | Status |
|---|---|---|
| Theorem 2: `sup_x dim_H(Delta_x E)` for `dim_H E <= 1` in terms of `dim_P E` | `fiedlerStull2408Theorem2`, `fiedlerStull2408Theorem2_sigma` | proved (the formula is degenerate when `dim_P E = dim_H E`; see ERRATA) |
| Theorem 4, Corollary 5, Theorem 6: sets with equal Hausdorff and packing dimension, Ahlfors-David regular sets | `fiedlerStull2408Theorem4`, `fiedlerStull2408Corollary5`, `fiedlerStull2408Theorem6` | proved |
| Theorem 11 | `fiedlerStull2408_theorem11` | proved with an added hypothesis `r <= M t` (the printed statement is false without it) |
| Theorems 31, 35, 39, 43, 44 | `fiedlerStull2408Theorem31`, `fiedlerStull2408Theorem35`, `fiedlerStull2408Theorem39`, `fiedlerStull2408Theorem43`, `fiedlerStull2408Theorem44` | proved (Theorems 39 and 44 repaired) |
| Theorem 40 and Corollary 41: weakly regular sets are weakly universal for pinned distances | `fiedlerStull2408Theorem40`, `fiedlerStull2408Corollary41`, `fiedlerStull2408Theorem40_pin` | proved, repaired: the printed word "universal" should read "weakly universal", as in Theorem 4, Corollary 41 and the opening of Section 6 ("if `Y` has dimension at most 1, we can only achieve weak universality"); that supremum form is what the proof gives and is proved. The single-pin form (display (4)) is a strengthening the paper does not prove; here one pin is proved when `dim_H Y = 0` or `dim_H Y > 1` (`dimH_pinnedDistanceSet_eq_of_dimH_eq_zero`, `fiedlerStull2408_commonPin_of_one_lt`), and when the pin set is not covered by countably many Borel subsets of smaller dimension, e.g. `H^d(X) > 0`, or contains a weakly regular Borel piece of positive measure in its dimension (`fiedlerStull2408_commonPin_of_noCover`, `fiedlerStull2408_commonPin_of_hausdorffPos`, `fiedlerStull2408_commonPin_of_subset_hausdorffPos`); so either one pin exists or `0 < dim_H Y ≤ 1` and `X` is such a countable union (`fiedlerStull2408Theorem40_commonPin_or_cover`); the bad pins lie in a countable union of Borel subsets of dimension `< dim_H X` and are `H^d`-null (`fiedlerStull2408_badPinCover`, `fiedlerStull2408_badPins_hausdorffNull`) |
| Lemma 16 with independent centres for the projection scalar, the direction and the point; Lemma 27 and display (19) for the real partition | `fiedlerStull2408_lemma16_separateCentres`, `fiedlerStull2408_lemma27_real`, `fiedlerStull2408_equation19` | proved |
| Lemma 20 | `fiedlerStull_lemma20`, `pinnedRecovery_logarithmic_cost` | proved with the constant of `O(log r)` depending on the fixed `B`, `x`, `epsilon` (the printed order); the eventual form has the coefficient `13/sigma` on `log r`, with only the onset depending on `B`, `x`, `epsilon` |

#### K. Ren and H. Wang, *Furstenberg sets estimate in the plane* (arXiv:2308.08819)

| Result | Lean declaration | Status |
|---|---|---|
| Theorem 4.1: sharp discretized Furstenberg estimate | `rw_thm_41_os` (given Theorem 6.1), `renWangIncidence` (no hypothesis) | proved |
| Theorem 6.1: almost Ahlfors-David regular case | `rw_thm_61` | proved |
| Theorem 1.1: every `(s, t)`-Furstenberg set (arbitrary `F`, lines measured in `A(2,1)`) has `dim_H >= min{s + t, (3s + t)/2, s + 1}` | `RenWangTheorem11Printed`, `renWang_theorem11` | proved (printed statement; point-to-set argument with the incidence estimate in the pointwise form of Csörnyei–Stull, Theorem 3.5) |
| Theorem 1.2: exceptional set of directions for orthogonal projections of a Borel set | `RenWangTheorem12Printed`, `renWang_theorem12` | proved (printed statement; from `csornyeiStull_orthogonal_exceptional`) |

#### T. Orponen and P. Shmerkin, *On the Hausdorff dimension of Furstenberg sets and orthogonal projections in the plane* (arXiv:2106.03338)

| Result | Lean declaration | Status |
|---|---|---|
| Theorem 1.3 (= 9.1): discretized Furstenberg estimate `delta^{-2s-epsilon}` | `os_thm_91` | proved |
| Theorem 6.2, Theorem A.1: regular sets, the two-ends argument | `os_thm_62`, `os_thm_A1_Lambda` | proved |

#### T. Orponen and P. Shmerkin, *Projections, Furstenberg sets, and the ABC sum-product problem* (arXiv:2301.10199)

| Result | Lean declaration | Status |
|---|---|---|
| Theorem 1.7: the discretized ABC sum-product theorem | `os_thm_17` | proved (different proof from the paper) |
| Theorem 4.7: projections of regular measures | `os_thm_47` | proved |
| Theorem 4.21, Proposition 4.34, Corollary 4.9 | `os_thm_421`, `os_prop_434`, `os_cor_49` | proved |
| Theorem 5.2 (= 5.7 of earlier versions): regular Furstenberg estimate | `os_thm_52` | proved |

#### T. Orponen, *On arithmetic sums of Ahlfors-regular sets* (arXiv:2104.07514)

| Result | Lean declaration | Status |
|---|---|---|
| Proposition 5.1 (as Orponen-Shmerkin Proposition 4.40) | `os_prop_440` | proved in counting form (the printed measure form needs a lower bound on the measure of small discs) |

#### T. Orponen, P. Shmerkin and H. Wang, *Kaufman and Falconer estimates for radial projections and a continuum version of Beck's theorem* (arXiv:2209.00348)

| Result | Lean declaration | Status |
|---|---|---|
| Theorem 2.7: discrete Furstenberg power gain | `osw_thm_27_printed_false`, `osw_thm_27_nonempty`; dyadic form `osw_thm_27` | false only for empty configurations; nonempty metric form proved, with compact uniformity |
| Lemma 2.8, Corollary 2.18: exponent improvement and iteration | `osw_lemma_28_quant`, `osw_cor_218` | proved |
| Lemma 2.22: pins on a line | `osw_lemma_222` | proved |
| Corollary 2.21: thin tubes for every exponent below `s` | `osw_thin_tubes_estimate`, `osw_cor_221` | proved (the second is the form without compact supports) |

#### P. Shmerkin, *A nonlinear version of Bourgain's projection theorem* (arXiv:2003.01636)

| Result | Lean declaration | Status |
|---|---|---|
| Appendix B, Theorem B.1 (all dimensions) | `shm_thm_B1_printed` | proved as printed (stronger cutoff uniformity) |
| Appendix B, Proposition B.2 (all dimensions) | `shm_prop_B2_printed`, `shm_prop_B2_openBall` | proved as printed |
| Appendix B, Lemma B.3 (literal width) | `shm_lemma_B3_printed_counterexample`; `shm_lemma_B3_general_exponent` | false as printed; proved in every dimension with width `(3 + 16 D C) δ^(κ−2η)` |
| Appendix B, planar thin tubes and pinned plate variant | `shm_thm_B1`, `shm_prop_B2`, `shm_prop_B2_plates` | proved |

#### W. O'Regan, P. Shmerkin and H. Wang, *Simple proofs of discretised projection theorems* (arXiv:2511.21656)

| Result | Lean declaration | Status |
|---|---|---|
| Theorem 1.1: sum-product expansion | `sumProduct_expansion_single_parameter` | proved as printed |
| Theorem 1.2 (`|A + xA|` expansion) | `ring_expansion_delta` | refuted as printed; corrected theorem proved (ERRATA 14.5) |
| Theorem 1.3 (robust projection) | `osw_theorem13_printed`; cell form `robust_projection` | proved as printed |
| Proposition 5.2 | `osw_prop52_printed_false`, `osw_prop52_nonempty` | false only for the empty union; proved for nonempty `E` |

#### Lines and spectra

Both papers were compared statement by statement with their texts. Every labelled item has a Lean declaration of the
printed statement, a stronger one, or a repaired one with an errata entry (sections 21 and 22). Two printed items of the
second paper are false: Proposition 18 and Lemma 19 conclude a rate bound at every precision of a stage from one near-target
precision, but the construction may take any word with that near-target property, and the all-zero word violates both bounds
for lines with slope in `(0, 1)` and in `(1, 2)` (`stull2102_proposition18_lemma19_false`; ERRATA 22.3). Proposition 17 holds
for every admissible choice (`stull2102_proposition17_of_construction`). The rate bounds hold when the word is selected by the
crossing rate: for the normalized construction in general, and for the raw reciprocal construction when `a > 1`.
Lemma 7 of both papers is `lutzStull1612_lemma7`, the printed statement with rounded-up precisions (it follows from the version with an arbitrary finite advice string,
`lineAlternative_complexity_with_advice`), and Observation A.5 of the first paper is `lutzStull1612_observationA5`, the printed
quotient estimate with its domain `r >= t + |x| + 2` (it follows from `lineIntersection_perturbation_separated`).

| Result | Lean declaration | Status |
|---|---|---|
| J. H. Lutz and D. M. Stull, *Bounding the dimension of points on a line* (arXiv:1612.00143; Inform. and Comput. 2020), Theorem 1.1: lower bound for `dim(x, ax + b)` | `linePoint_dimension_lower`, `linePoint_dimension_lower_unrelativized`, `lutzStull1612_theorem1` | proved; the relativized form is repaired (ERRATA 21.1) |
| the same paper: generalized Furstenberg sets have Hausdorff dimension at least the stated bound | `generalizedFurstenberg_dimH_lower` | proved |
| D. M. Stull, *The dimension spectrum conjecture for planar lines* (ICALP 2022; J. London Math. Soc.), Theorem 9: lines with `dim(a, b) <= 1` | `lowDimension_lineSpectrum` | proved |
| the same paper, Theorem 14: lines with `dim(a, b) > 1` | `highDimension_lineSpectrum` | proved |
| the same paper, Propositions 17, 18 and Lemma 19 (the construction for lines with `dim(a, b) > 1`) | `stull2102_proposition17_of_construction`, `stull2102_proposition18_lemma19_false`, `stull2102_gapped_line_normalized_repair` | Proposition 17 proved for every admissible choice of words; Proposition 18 and Lemma 19 false as printed (slopes in `(0,1)` and `(1,2)`), proved for the crossing-rate selection (ERRATA 22.3) |
| the same paper, the spectrum interval `[min(dim(a,b),1), min(dim(a,b),1) + 1]` | `lineSpectrum_contains_unit_interval` | proved |

## Two printed statements stronger than their proofs

Two theorems print a stronger statement than their own proofs give. In both, the library proves what the proof gives,
the paper's later results use only that, and the stronger printed form goes beyond the paper; neither affects the
papers' main results.

- Fiedler-Stull (2309.11701), Theorem 43: condition (C1) omits `1 < d_x`, which the proof assumes and its one
  application, Theorem 44 (Theorem 7), supplies. Proved with it; without it, proved for unit-increment pins and
  with the lower bound `1 - c (Dim - dim)`.
- Fiedler-Stull (2408.00889), Theorem 40: "universal" should read "weakly universal", as the paper says in Theorem 4,
  Corollary 41 and Section 6. The weak form is proved; one common pin is proved except for targets of dimension at
  most one and pin sets that are countable unions of Borel sets of smaller dimension.

## Citing

The library is archived on Zenodo: [doi:10.5281/zenodo.24908365](https://doi.org/10.5281/zenodo.24908365)
(this DOI always resolves to the latest release; version 1.0.0 is
[doi:10.5281/zenodo.24908366](https://doi.org/10.5281/zenodo.24908366)). [CITATION.cff](CITATION.cff) gives the citation
metadata.

## License

Apache License 2.0; see [`LICENSE`](LICENSE). Copyright (c) 2026 Xiang Huang. Every Lean file carries a
copyright header. `EffectiveDimension/Distance/ChoquetCapacity.lean` is by Dhruv Gupta (Apache-2.0) and keeps
its own header. `EffectiveDimension/UniformOracle/Machine.lean` and `Invariance.lean` contain constructions and
proofs adapted from KolmogorovMathlib (Copyright (c) 2024 Alexey Milovanov, Apache-2.0); their module
docstrings say which. The dependency KolmogorovMathlib is distributed under Apache-2.0 by its authors.

## Errata

[`ERRATA.md`](ERRATA.md) lists, per paper, the printed statements that are false or have gaps, the repairs, and
the Lean declarations of the counterexamples and the repaired theorems. It separates what is proved in Lean
from what is argued on paper only.
