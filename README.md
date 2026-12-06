# Effective Dimension and the Point-to-Set Principle in Lean 4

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

- 1,735 Lean modules, about 482,000 lines, all imported by the default target `EffectiveDimension`.
- 23 papers covered (the tables below). Ten foundational papers are audited statement by statement; the later
  papers are covered for their main results and the lemmas those results use.
- No `sorry`, no new axioms, no `native_decide`, no raised `maxHeartbeats` or `maxRecDepth`, and no compiler or
  linter warnings. Every theorem depends only on the standard axioms propext, Classical.choice and
  Quot.sound.
- About sixty-five printed statements turned out to be false as printed. For each one the library contains a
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
library. A full build compiles over 1,700 modules: with the Mathlib cache it took about 18 minutes on 12 cores,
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
- **open**: not proved in this library.

Hypotheses that the library keeps explicit, and that the paper treats implicitly, are named in the row.
The Kolmogorov-complexity point-to-set theorems used throughout come from the dependency and are cited as
`classicalPointToSet` (Hausdorff), `classicalPointToSet_upper` (packing) and `classicalPointToSet_attained`
(attaining oracle).

## Coverage by paper

Ten foundational papers have been audited statement by statement against their texts (178 numbered theorems,
lemmas, propositions and corollaries). Every one of them has a counterpart in the library; 168 are proved in
the printed form or with a documented repair, and ten are variants, weaker forms, or refuted as printed
(listed below). The papers in the second group were added later and are covered for their headline results;
their open items are marked in the tables.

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
| Lemma 30 | `pinnedCompactWitness_of_frostman` | variant: a sufficiently rich oracle is chosen existentially rather than every oracle achieving the dimension |
| Lemma 33 | `pinnedCompactWitness_of_frostman` | weaker: existential rich oracle in place of the printed fixed oracle |
| Lemma 36 | `pinnedCircle_lowerPrecision_ae` | variant: stronger constant-deficit circle part; the fixed-oracle retention part carries a grid-domination hypothesis |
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
| Corollary 16 | `exists_optimalHausdorffOracle_of_analytic_subset_sameDimension` | variant: the hypothesis of determinacy is replaced by the consequence the proof uses |

#### N. Lutz, *Fractal intersections and products via algorithmic dimension* (arXiv:1612.01659; MFCS 2017)

| Result | Lean declaration | Status |
|---|---|---|
| Theorem 1: Hausdorff dimension of translated intersections | `euclideanIntersection_dimH_ae` | proved |
| Theorem 9: packing dimension of translated intersections | `euclideanIntersection_metricPacking_ae` | proved |
| Theorem 2: packing dimension as a product gain | `euclideanPackingDimension_eq_iSup_productGain` | proved |
| Theorems 3, 10: product inequalities | `euclideanProduct_dimension_lower`, `euclideanProduct_dimension_chain` | proved, repaired |
| Lemma 6 | `euclideanPointOracle_le_conditionalDimension` | variant: the fixed-`n` form is open |
| Corollary 8 | `classicalPointToSet_attained` | variant: the four-part form is open |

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
| Theorem 3 (= 21), Proposition 4, Proposition 6 | `fiedlerStullTheoremTwentyOne_exact`, `fiedlerStullPropositionFour_ADRegular`, `fiedlerStullPropositionSix_exact` | proved (range of the parameter repaired) |
| Theorem 10 | `not_fiedlerStullTheoremTenPrinted`; `fiedlerStullTheoremTen_ofDimension` | refuted as printed; proved under `dim^A(x) > 1` (the hypothesis of its source) with constant 60 |
| Lemma 15 | `fiedlerStull_lemma15_approximateProjection` | proved, repaired (the printed fine-scale term is false) |
| Proposition 20 | `fiedlerStullPropositionTwenty_qualitative`, `fiedlerStullPropositionTwenty_slope` | variant: qualitative and slope forms; the printed coefficient of the loss term is open |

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
| Theorem 2.1 with a constant uniform in every chart; Theorems 3.5 and 3.7 for every slope | `renWangIncidence`, `lineIncidence_precision_T37` | weaker: unit chart, and slope chart only |

#### J. B. Fiedler and D. M. Stull, *Dimension of pinned distance sets for semi-regular sets* (arXiv:2309.11701)

| Result | Lean declaration | Status |
|---|---|---|
| Theorem 1, Corollaries 2, 3: pinned distance bound for analytic sets | `fiedlerStullPinnedTheorem1`, `fiedlerStullPinnedCorollary2`, `fiedlerStullPinnedCorollary3` | proved, repaired (a `min{1, .}` is needed) |
| Theorem 5: pinned distances between two sets | `fiedlerStullTheorem5` | proved, repaired |
| Theorem 6, Theorem 7: full dimension of pinned distance sets | `fiedlerStullTheorem6`, `fiedlerStullTheorem7` | proved |
| Theorem 16, Theorem 32, Corollaries 33, 34 | `fiedlerStullTheorem16`, `fiedlerStullTheorem32`, `fiedlerStullCorollary33`, `fiedlerStullCorollary34` | proved, repaired |
| Theorem 43 | `fiedlerStullTheorem43` | proved with the margin `d_x > 1` that the proof uses; the printed form without it is open |
| Theorem 4: some pin has pinned distance set of packing dimension at least `(12 - sqrt 2)/(8 sqrt 2)` | `fiedlerStullTheorem4` | proved |
| Theorem 36 | `fiedlerStullTheorem36` | proved (the second case of the printed proof is replaced; see ERRATA) |
| Theorem 37 (Orponen-type form) | none | open at printed strength |

#### J. B. Fiedler and D. M. Stull, *Pinned distances of planar sets with low dimension* (arXiv:2408.00889)

| Result | Lean declaration | Status |
|---|---|---|
| Theorem 2: `sup_x dim_H(Delta_x E)` for `dim_H E <= 1` in terms of `dim_P E` | `fiedlerStull2408Theorem2`, `fiedlerStull2408Theorem2_sigma` | proved (the formula is degenerate when `dim_P E = dim_H E`; see ERRATA) |
| Theorem 4, Corollary 5, Theorem 6: sets with equal Hausdorff and packing dimension, Ahlfors-David regular sets | `fiedlerStull2408Theorem4`, `fiedlerStull2408Corollary5`, `fiedlerStull2408Theorem6` | proved |
| Theorem 11 | `fiedlerStull2408_theorem11` | proved with an added hypothesis `r <= M t` (the printed statement is false without it) |
| Theorems 31, 35, 39, 43, 44 | `fiedlerStull2408Theorem31`, `fiedlerStull2408Theorem35`, `fiedlerStull2408Theorem39`, `fiedlerStull2408Theorem43`, `fiedlerStull2408Theorem44` | proved (Theorems 39 and 44 repaired) |
| Theorem 40 and Corollary 41: weakly regular sets are weakly universal for pinned distances | `fiedlerStull2408Theorem40`, `fiedlerStull2408Corollary41`, `fiedlerStull2408Theorem40_pin` | weaker: the supremum form is proved; one pin that works for all exponents (as printed) is open |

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
printed statement, a stronger one, or a repaired one with an errata entry (sections 21 and 22), with this exception:
Propositions 17, 18 and Lemma 19 of the second paper hold for the raw reciprocal construction only when `a > 1`, and for a
normalized construction in general (ERRATA 22.3, 22.5). Lemma 7 of both papers is `lutzStull1612_lemma7`, the printed
statement with rounded-up precisions (it follows from the version with an arbitrary finite advice string,
`lineAlternative_complexity_with_advice`), and Observation A.5 of the first paper is `lutzStull1612_observationA5`, the printed
quotient estimate with its domain `r >= t + |x| + 2` (it follows from `lineIntersection_perturbation_separated`).

| Result | Lean declaration | Status |
|---|---|---|
| J. H. Lutz and D. M. Stull, *Bounding the dimension of points on a line* (arXiv:1612.00143; Inform. and Comput. 2020), Theorem 1.1: lower bound for `dim(x, ax + b)` | `linePoint_dimension_lower`, `linePoint_dimension_lower_unrelativized`, `lutzStull1612_theorem1` | proved; the relativized form is repaired (ERRATA 21.1) |
| the same paper: generalized Furstenberg sets have Hausdorff dimension at least the stated bound | `generalizedFurstenberg_dimH_lower` | proved |
| D. M. Stull, *The dimension spectrum conjecture for planar lines* (ICALP 2022; J. London Math. Soc.), Theorem 9: lines with `dim(a, b) <= 1` | `lowDimension_lineSpectrum` | proved |
| the same paper, Theorem 14: lines with `dim(a, b) > 1` | `highDimension_lineSpectrum` | proved |
| the same paper, the spectrum interval `[min(dim(a,b),1), min(dim(a,b),1) + 1]` | `lineSpectrum_contains_unit_interval` | proved |

## Open items, in one list

- Fiedler-Stull (2309.11701): Theorem 37 at printed strength;
  Theorem 43 without the margin `d_x > 1` (proved for pins with sublinear unit-rate deficits, including regular pins of
  dimension one); Lemma 15 with a logarithmic coefficient independent of `ε`.
- Fiedler-Stull (2408.00889): Theorem 40 with a single pin for all exponents; Lemma 20 with a constant uniform in `ε`.
- Csörnyei-Stull: Theorem 2.1 with a uniform constant on every chart;
  Theorems 3.5 and 3.7 for every slope.
- Stull (pinned distances): the fixed-oracle forms of Lemmas 30, 33, 36. N. Lutz: the fixed-`n` form of Lemma 6
  and the four-part form of Corollary 8. Fiedler-Stull (2411.16001): the printed coefficient in Proposition 20.
- Stull (line spectrum): the raw reciprocal construction for slopes `a <= 1`.
- Many proof-internal lemmas of the Fiedler-Stull papers are proved inside larger theorems and are not stated as
  separate declarations.
- Stull, optimal oracles, Corollary 16: the library states the consequence of determinacy that the proof uses.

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
