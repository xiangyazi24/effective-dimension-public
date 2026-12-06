/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Dimension.Mayordomo
import EffectiveDimension.Dimension.MayordomoLower

/-!
# Mayordomo's theorem and its packing-dimension analogue

For an optimal prefix machine `U`, the constructive dimension of a sequence `S` is the lower
asymptotic prefix-complexity rate of `S`, and its constructive strong (packing) dimension is the
upper asymptotic prefix-complexity rate.

* `cdim_eq_lowerComplexityRate`: Mayordomo (2002), "A Kolmogorov complexity characterization of
  constructive Hausdorff dimension"; see also Lutz (2003), Corollary 6.3.
* `cDim_eq_upperComplexityRate`: Athreya, Hitchcock, Lutz and Mayordomo (2007), "Effective
  strong dimension in algorithmic information and computational complexity", Corollary 6.2.

Each is obtained by combining the upper bound of `Mayordomo` with the lower bound of
`MayordomoLower`.
-/

namespace Kolmogorov.Gale

open Kolmogorov

/-- Mayordomo's theorem: constructive dimension equals the lower complexity rate.
See Mayordomo (2002); Lutz (2003), Corollary 6.3. -/
theorem cdim_eq_lowerComplexityRate
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (S : CantorSeq) :
    cdim S = lowerComplexityRate U S :=
  le_antisymm (cdim_le_lowerComplexityRate U hU S) (lowerComplexityRate_le_cdim U hU S)

/-- Constructive strong dimension equals the upper complexity rate.
See Athreya, Hitchcock, Lutz and Mayordomo (2007), Corollary 6.2. -/
theorem cDim_eq_upperComplexityRate
    (U : Map) (hU : IsOptimalPrefixConditional U)
    (S : CantorSeq) :
    cDim S = upperComplexityRate U S :=
  le_antisymm (cDim_le_upperComplexityRate U hU S) (upperComplexityRate_le_cDim U hU S)

end Kolmogorov.Gale
