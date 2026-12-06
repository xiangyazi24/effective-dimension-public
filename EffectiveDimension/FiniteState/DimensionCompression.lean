/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.FiniteState.CompressorToGale
import EffectiveDimension.FiniteState.GaleToCompressor

/-!
# Finite-state dimension is finite-state compressibility

The main theorem of Dai, Lathrop, Lutz and Mayordomo: the finite-state dimension of a binary
sequence equals the infimum, over information-lossless finite-state compressors, of the
lower compression ratio `liminf |C(S↾n)| / n` (`finiteStateDimension_eq_compressionRatio`).
The strong counterpart, with strong success and the upper compression ratio
`limsup |C(S↾n)| / n`, is due to Athreya, Hitchcock, Lutz and Mayordomo
(`finiteStateStrongDimension_eq_strongCompressionRatio`).

The inequality `dim_FS ≤ ρ_FS` turns a compressor into a gambler betting by a rational
potential of the compressor's output weights (`CompressorToGale`); the inequality
`ρ_FS ≤ dim_FS` codes blocks with Shannon codes of the gambler's block distribution
(`GaleToCompressor`).

References: J. J. Dai, J. I. Lathrop, J. H. Lutz, E. Mayordomo, Finite-state dimension,
Theoret. Comput. Sci. 310 (2004) 1–33; K. B. Athreya, J. M. Hitchcock, J. H. Lutz,
E. Mayordomo, Effective strong dimension in algorithmic information and computational
complexity, SIAM J. Comput. 37 (2007) 671–705, Section 6.
-/

namespace Kolmogorov.Gale

/-- Dai–Lathrop–Lutz–Mayordomo (2004): the finite-state dimension of a binary sequence
equals its finite-state compression ratio, the infimum over information-lossless
finite-state compressors of `liminf |C(S↾n)| / n`. -/
theorem finiteStateDimension_eq_compressionRatio (S : CantorSeq) :
    finiteStateDimension S = finiteStateCompressionRatio S :=
  le_antisymm (finiteStateDimension_le_finiteStateCompressionRatio S)
    (finiteStateCompressionRatio_le_finiteStateDimension S)

/-- Athreya–Hitchcock–Lutz–Mayordomo (2007), Section 6: the finite-state strong dimension
of a binary sequence equals the infimum over information-lossless finite-state compressors
of `limsup |C(S↾n)| / n`. -/
theorem finiteStateStrongDimension_eq_strongCompressionRatio (S : CantorSeq) :
    finiteStateStrongDimension S = finiteStateStrongCompressionRatio S :=
  le_antisymm (finiteStateStrongDimension_le_finiteStateStrongCompressionRatio S)
    (finiteStateStrongCompressionRatio_le_finiteStateStrongDimension S)

end Kolmogorov.Gale
