/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.EffectiveCompactCovers
import EffectiveDimension.Distance.EffectiveCompactImage
import EffectiveDimension.Distance.CompactPointToSet
import EffectiveDimension.Euclidean.RationalTranslation
import KolmogorovMathlib.AlgorithmicRandomness.RatComputable
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rational certificates for pinned-distance preimage balls

A finite rational certificate verifies, without evaluating a real
square root, that a planar rational ball lies in the preimage of
one member of a one-dimensional rational-ball cover.

D. M. Stull, "Pinned distance sets using effective dimension",
Proposition 7.
-/

namespace Kolmogorov.PointToSet

open Kolmogorov
open scoped Computability Topology

noncomputable section

/-- A planar rational ball, nonnegative rational lower and upper
distance bounds, and an index in a rational interval list.
The inequalities themselves are checked, rather than imposed
in the type; Stull, Proposition 7. -/
abbrev PinnedBallCertificate :=
  ((CompactRationalBall 2 × (ℚ × ℚ)) × ℕ)

/-- A rational formula for the squared distance between planar
rational centres, in the setting of Stull, Proposition 7. -/
def pinnedSquaredDistance (c q : Fin 2 → ℚ) : ℚ :=
  (c 0 - q 0) ^ 2 + (c 1 - q 1) ^ 2

/-- The exact rational dyadic error at precision p, used in
Stull, Proposition 7. -/
def pinnedDyadicRational (p : ℕ) : ℚ :=
  ((2 : ℚ)⁻¹) ^ p

/-- The eight rational inequalities verifying that a planar
ball maps into one indexed target interval at dyadic pin error.
They also require positive source and target radii.
Stull, Proposition 7. -/
def pinnedCertificateConditions
    (q : Fin 2 → ℚ) (p : ℕ)
    (cert : PinnedBallCertificate)
    (target : CompactRationalBall 1) : Prop :=
  0 < cert.1.1.2 ∧
  0 ≤ cert.1.2.1 ∧
  cert.1.2.1 ≤ cert.1.2.2 ∧
  cert.1.2.1 ^ 2 ≤ pinnedSquaredDistance cert.1.1.1 q ∧
  pinnedSquaredDistance cert.1.1.1 q ≤ cert.1.2.2 ^ 2 ∧
  0 < target.2 ∧
  target.1 0 - target.2 <
    cert.1.2.1 - cert.1.1.2 - pinnedDyadicRational p ∧
  cert.1.2.2 + cert.1.1.2 + pinnedDyadicRational p <
    target.1 0 + target.2

/-- The Boolean evaluation of the eight rational inequalities in
Stull, Proposition 7. Each comparison is decided separately over ℚ. -/
def pinnedCertificateConditionsCheck
    (q : Fin 2 → ℚ) (p : ℕ)
    (cert : PinnedBallCertificate)
    (target : CompactRationalBall 1) : Bool :=
  decide (0 < cert.1.1.2) &&
  decide (0 ≤ cert.1.2.1) &&
  decide (cert.1.2.1 ≤ cert.1.2.2) &&
  decide (cert.1.2.1 ^ 2 ≤ pinnedSquaredDistance cert.1.1.1 q) &&
  decide (pinnedSquaredDistance cert.1.1.1 q ≤ cert.1.2.2 ^ 2) &&
  decide (0 < target.2) &&
  decide (target.1 0 - target.2 <
    cert.1.2.1 - cert.1.1.2 - pinnedDyadicRational p) &&
  decide (cert.1.2.2 + cert.1.1.2 + pinnedDyadicRational p <
    target.1 0 + target.2)

/-- The Boolean certificate test accepts exactly the rational
inequalities of Stull, Proposition 7. -/
theorem pinnedCertificateConditionsCheck_eq_true_iff
    (q : Fin 2 → ℚ) (p : ℕ)
    (cert : PinnedBallCertificate)
    (target : CompactRationalBall 1) :
    pinnedCertificateConditionsCheck q p cert target = true ↔
      pinnedCertificateConditions q p cert target := by
  simp only [pinnedCertificateConditionsCheck, pinnedCertificateConditions,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- A rational Boolean certificate test. Missing interval indices
are rejected; no irrational norm is computed.
Stull, Proposition 7. -/
def pinnedCertificateCheck
    (I : List (CompactRationalBall 1))
    (q : Fin 2 → ℚ) (p : ℕ)
    (cert : PinnedBallCertificate) : Bool :=
  match I[cert.2]? with
  | none => false
  | some target => pinnedCertificateConditionsCheck q p cert target

/-- For a specified interval-list entry, a passing test is
equivalent to the eight rational inequalities in Stull, Proposition 7. -/
theorem pinnedCertificateCheck_eq_true_iff_of_get
    (I : List (CompactRationalBall 1))
    (q : Fin 2 → ℚ) (p : ℕ)
    (cert : PinnedBallCertificate)
    (target : CompactRationalBall 1)
    (hget : I[cert.2]? = some target) :
    pinnedCertificateCheck I q p cert = true ↔
      pinnedCertificateConditions q p cert target := by
  simp only [pinnedCertificateCheck, hget]
  exact pinnedCertificateConditionsCheck_eq_true_iff q p cert target

/-- The finite conjunction of rational certificate tests.
Stull, Proposition 7. -/
def pinnedCertificateCheckList
    (I : List (CompactRationalBall 1))
    (q : Fin 2 → ℚ) (p : ℕ)
    (certs : List PinnedBallCertificate) : Bool :=
  certs.all (pinnedCertificateCheck I q p)

private def pinnedDyadicPowerRec : ℕ → ℚ
  | 0 => 1
  | p + 1 => pinnedDyadicPowerRec p * (2 : ℚ)⁻¹

private theorem pinnedDyadicPowerRec_eq_pow (p : ℕ) :
    pinnedDyadicPowerRec p = pinnedDyadicRational p := by
  induction p with
  | zero => simp [pinnedDyadicPowerRec, pinnedDyadicRational]
  | succ p ih =>
      simp [pinnedDyadicPowerRec, pinnedDyadicRational, ih, pow_succ]

private theorem pinnedDyadicPowerRec_eq_natRec (p : ℕ) :
    pinnedDyadicPowerRec p =
      Nat.rec (motive := fun _ => ℚ) 1
        (fun _ t => t * (2 : ℚ)⁻¹) p := by
  induction p with
  | zero => rfl
  | succ p ih =>
      simp [pinnedDyadicPowerRec, ih]

private theorem pinnedDyadicRational_computable :
    Computable pinnedDyadicRational := by
  have htail :
      Computable (fun t : ℕ × (ℕ × ℚ) => t.2.2) := by
    have h :=
      (Computable.snd :
        Computable (fun t : ℕ × ℚ => t.2)).comp
      (Computable.snd :
        Computable (fun t : ℕ × (ℕ × ℚ) => t.2))
    exact h
  have hmul := Kolmogorov.computable₂_ratMul.comp
    htail (Computable.const ((2 : ℚ)⁻¹))
  have hstep := hmul.to₂
  have hrec := Computable.nat_rec Computable.id
    (Computable.const (1 : ℚ)) hstep
  exact hrec.of_eq (fun p => by
    simpa only [id_eq] using
      (pinnedDyadicPowerRec_eq_natRec p).symm.trans
        (pinnedDyadicPowerRec_eq_pow p))

private theorem pinnedRatAddComputable {α : Type*} [Primcodable α]
    {f g : α → ℚ} (hf : Computable f) (hg : Computable g) :
    Computable (fun t => f t + g t) := by
  have h := Kolmogorov.computable₂_ratAdd.comp hf hg
  exact h

private theorem pinnedRatSubComputable {α : Type*} [Primcodable α]
    {f g : α → ℚ} (hf : Computable f) (hg : Computable g) :
    Computable (fun t => f t - g t) := by
  have h := Kolmogorov.computable₂_ratSub.comp hf hg
  exact h

private theorem pinnedRatSquareComputable {α : Type*} [Primcodable α]
    {f : α → ℚ} (hf : Computable f) :
    Computable (fun t => f t ^ 2) := by
  have h := Kolmogorov.computable₂_ratMul.comp hf hf
  exact h.of_eq (fun t => by simp only [pow_two])

private theorem pinnedRatLeComputable {α : Type*} [Primcodable α]
    {f g : α → ℚ} (hf : Computable f) (hg : Computable g) :
    Computable (fun t => decide (f t ≤ g t)) := by
  have h := ComputableReals.primrec_ratLe.decide.to_comp.comp hf hg
  exact h

private theorem pinnedRatLtComputable {α : Type*} [Primcodable α]
    {f g : α → ℚ} (hf : Computable f) (hg : Computable g) :
    Computable (fun t => decide (f t < g t)) := by
  have h := ComputableReals.primrec_ratLt.decide.to_comp.comp hf hg
  exact h

private theorem pinnedBoolAndComputable {α : Type*} [Primcodable α]
    {f g : α → Bool} (hf : Computable f) (hg : Computable g) :
    Computable (fun t => f t && g t) := by
  have h : Computable (fun t : Bool × Bool => t.1 && t.2) :=
    Primrec.and.to_comp
  exact h.comp (hf.pair hg)

private theorem pinnedSquaredDistance_computable :
    Computable
      (fun z : (Fin 2 → ℚ) × (Fin 2 → ℚ) =>
        pinnedSquaredDistance z.1 z.2) := by
  have hc : Computable
      (fun z : (Fin 2 → ℚ) × (Fin 2 → ℚ) => z.1) :=
    Computable.fst
  have hq : Computable
      (fun z : (Fin 2 → ℚ) × (Fin 2 → ℚ) => z.2) :=
    Computable.snd
  have hc0 := Computable.fin_app.comp hc
    (Computable.const (0 : Fin 2))
  have hc1 := Computable.fin_app.comp hc
    (Computable.const (1 : Fin 2))
  have hq0 := Computable.fin_app.comp hq
    (Computable.const (0 : Fin 2))
  have hq1 := Computable.fin_app.comp hq
    (Computable.const (1 : Fin 2))
  have hd0 := Kolmogorov.computable₂_ratSub.comp hc0 hq0
  have hd1 := Kolmogorov.computable₂_ratSub.comp hc1 hq1
  have hs0 := Kolmogorov.computable₂_ratMul.comp hd0 hd0
  have hs1 := Kolmogorov.computable₂_ratMul.comp hd1 hd1
  have hsum := Kolmogorov.computable₂_ratAdd.comp hs0 hs1
  exact hsum.of_eq (fun z => by
    simp only [pinnedSquaredDistance, pow_two, id_eq])

private abbrev PinnedCertificateTestData :=
  (((Fin 2 → ℚ) × ℕ) × PinnedBallCertificate) ×
    CompactRationalBall 1

private theorem pinnedCertificateConditionsCheck_computable :
    Computable (fun z : PinnedCertificateTestData =>
      pinnedCertificateConditionsCheck
        z.1.1.1 z.1.1.2 z.1.2 z.2) := by
  have hleft : Computable
      (fun z : PinnedCertificateTestData => z.1) :=
    Computable.fst
  have htarget : Computable
      (fun z : PinnedCertificateTestData => z.2) :=
    Computable.snd
  have hqp : Computable
      (fun z : PinnedCertificateTestData => z.1.1) :=
    (Computable.fst :
      Computable
        (fun z : ((Fin 2 → ℚ) × ℕ) × PinnedBallCertificate =>
          z.1)).comp hleft
  have hcert : Computable
      (fun z : PinnedCertificateTestData => z.1.2) :=
    (Computable.snd :
      Computable
        (fun z : ((Fin 2 → ℚ) × ℕ) × PinnedBallCertificate =>
          z.2)).comp hleft
  have hq : Computable
      (fun z : PinnedCertificateTestData => z.1.1.1) := by
    have h := Computable.fst.comp hqp
    exact h.of_eq (fun _ => by simp)
  have hp : Computable
      (fun z : PinnedCertificateTestData => z.1.1.2) :=
    (Computable.snd :
      Computable (fun z : (Fin 2 → ℚ) × ℕ => z.2)).comp hqp
  have hcertBody : Computable
      (fun z : PinnedCertificateTestData => z.1.2.1) :=
    (Computable.fst :
      Computable (fun z : PinnedBallCertificate => z.1)).comp hcert
  have hball : Computable
      (fun z : PinnedCertificateTestData => z.1.2.1.1) :=
    (Computable.fst :
      Computable (fun z : CompactRationalBall 2 × (ℚ × ℚ) =>
        z.1)).comp hcertBody
  have hbounds : Computable
      (fun z : PinnedCertificateTestData => z.1.2.1.2) :=
    (Computable.snd :
      Computable (fun z : CompactRationalBall 2 × (ℚ × ℚ) =>
        z.2)).comp hcertBody
  have hcenter : Computable
      (fun z : PinnedCertificateTestData => z.1.2.1.1.1) :=
    (Computable.fst :
      Computable (fun z : CompactRationalBall 2 => z.1)).comp hball
  have hrho : Computable
      (fun z : PinnedCertificateTestData => z.1.2.1.1.2) :=
    (Computable.snd :
      Computable (fun z : CompactRationalBall 2 => z.2)).comp hball
  have hl : Computable
      (fun z : PinnedCertificateTestData => z.1.2.1.2.1) :=
    (Computable.fst :
      Computable (fun z : ℚ × ℚ => z.1)).comp hbounds
  have hu : Computable
      (fun z : PinnedCertificateTestData => z.1.2.1.2.2) :=
    (Computable.snd :
      Computable (fun z : ℚ × ℚ => z.2)).comp hbounds
  have htargetCenter : Computable
      (fun z : PinnedCertificateTestData => z.2.1) :=
    (Computable.fst :
      Computable (fun z : CompactRationalBall 1 => z.1)).comp
        htarget
  have ha := Computable.fin_app.comp htargetCenter
    (Computable.const (0 : Fin 1))
  have hrad : Computable
      (fun z : PinnedCertificateTestData => z.2.2) :=
    (Computable.snd :
      Computable (fun z : CompactRationalBall 1 => z.2)).comp
        htarget
  have hzero : Computable
      (fun _ : PinnedCertificateTestData => (0 : ℚ)) :=
    Computable.const 0
  have hdelta := pinnedDyadicRational_computable.comp hp
  have hsq := pinnedSquaredDistance_computable.comp
    (hcenter.pair hq)
  have hlSq := pinnedRatSquareComputable hl
  have huSq := pinnedRatSquareComputable hu
  have hsource := pinnedRatLtComputable hzero hrho
  have hnonneg := pinnedRatLeComputable hzero hl
  have horder := pinnedRatLeComputable hl hu
  have hsqLow := pinnedRatLeComputable hlSq hsq
  have hsqHigh := pinnedRatLeComputable hsq huSq
  have htargetPositive := pinnedRatLtComputable hzero hrad
  have hleftMargin := pinnedRatSubComputable ha hrad
  have hrightMargin := pinnedRatSubComputable
    (pinnedRatSubComputable hl hrho) hdelta
  have hleftTest := pinnedRatLtComputable
    hleftMargin hrightMargin
  have htargetEnd := pinnedRatAddComputable ha hrad
  have hrightEnd := pinnedRatAddComputable
    (pinnedRatAddComputable hu hrho) hdelta
  have hrightTest := pinnedRatLtComputable
    hrightEnd htargetEnd
  have h78 := pinnedBoolAndComputable hleftTest hrightTest
  have h678 := pinnedBoolAndComputable htargetPositive h78
  have h5678 := pinnedBoolAndComputable hsqHigh h678
  have h45678 := pinnedBoolAndComputable hsqLow h5678
  have h345678 := pinnedBoolAndComputable horder h45678
  have h2345678 := pinnedBoolAndComputable hnonneg h345678
  have h := pinnedBoolAndComputable hsource h2345678
  exact h.of_eq (fun z => by
    simp only [pinnedCertificateConditionsCheck, id_eq, Bool.and_assoc])

/-- The rational certificate test is computable jointly in the
interval list, pin approximation, precision, and certificate.
Stull, Proposition 7. The conclusion is Computable, rather than
the stronger Primrec property. -/
theorem pinnedCertificateCheck_primrec :
    Computable
      (fun z :
        (List (CompactRationalBall 1) × (Fin 2 → ℚ)) ×
          (ℕ × PinnedBallCertificate) =>
        pinnedCertificateCheck z.1.1 z.1.2 z.2.1 z.2.2) := by
  let Data :=
    (List (CompactRationalBall 1) × (Fin 2 → ℚ)) ×
      (ℕ × PinnedBallCertificate)
  have hleft : Computable (fun z : Data => z.1) :=
    Computable.fst
  have hright : Computable (fun z : Data => z.2) :=
    Computable.snd
  have hI : Computable (fun z : Data => z.1.1) :=
    (Computable.fst :
      Computable
        (fun z : List (CompactRationalBall 1) × (Fin 2 → ℚ) =>
          z.1)).comp hleft
  have hq : Computable (fun z : Data => z.1.2) :=
    (Computable.snd :
      Computable
        (fun z : List (CompactRationalBall 1) × (Fin 2 → ℚ) =>
          z.2)).comp hleft
  have hp : Computable (fun z : Data => z.2.1) :=
    (Computable.fst :
      Computable (fun z : ℕ × PinnedBallCertificate => z.1)).comp
        hright
  have hcert : Computable (fun z : Data => z.2.2) :=
    (Computable.snd :
      Computable (fun z : ℕ × PinnedBallCertificate => z.2)).comp
        hright
  have hindex : Computable (fun z : Data => z.2.2.2) :=
    (Computable.snd :
      Computable (fun z : PinnedBallCertificate => z.2)).comp
        hcert
  have hget := Computable.list_getElem?.comp hI hindex
  have hargs := (hq.pair hp).pair hcert
  have hfirst : Computable
      (fun z : Data × CompactRationalBall 1 => z.1) :=
    Computable.fst
  have hsecond : Computable
      (fun z : Data × CompactRationalBall 1 => z.2) :=
    Computable.snd
  have hconditions :=
    pinnedCertificateConditionsCheck_computable.comp
      ((hargs.comp hfirst).pair hsecond)
  have htest := hconditions.to₂
  have h := Computable.option_casesOn hget
    (Computable.const false) htest
  exact h.of_eq (fun z => by
    cases hz : z.1.1[z.2.2.2]? <;>
      simp [pinnedCertificateCheck, hz])

private theorem pinnedRationalDistance_square
    (c q : Fin 2 → ℚ) :
    dist (rationalTranslationVector c)
      (rationalTranslationVector q) ^ 2 =
        (pinnedSquaredDistance c q : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [pinnedSquaredDistance, rationalTranslationVector,
    Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- A passing certificate, and a rational pin within the prescribed
dyadic error of the real pin, give a sound planar preimage ball.
The target interval is the actual list entry indicated by the
certificate index. Stull, Proposition 7. -/
theorem pinnedCertificateCheck_sound
    (I : List (CompactRationalBall 1))
    (q : Fin 2 → ℚ) (p : ℕ)
    (cert : PinnedBallCertificate)
    (x : EuclideanSpace ℝ (Fin 2))
    (target : CompactRationalBall 1)
    (hget : I[cert.2]? = some target)
    (hcheck : pinnedCertificateCheck I q p cert = true)
    (hq : dist (rationalTranslationVector q) x ≤
      (pinnedDyadicRational p : ℝ)) :
    pinnedBall 2 cert.1.1 ⊆
      (fun y : EuclideanSpace ℝ (Fin 2) =>
        euclideanOne (dist x y)) ⁻¹' pinnedBall 1 target := by
  have hconditions :
      pinnedCertificateConditions q p cert target :=
    (pinnedCertificateCheck_eq_true_iff_of_get
      I q p cert target hget).mp hcheck
  obtain ⟨hrho, hl0, hlu, hsqlo, hsqhi, htarget,
      hmarginlo, hmarginhi⟩ := hconditions
  have hl0R : (0 : ℝ) ≤ (cert.1.2.1 : ℝ) := by
    exact_mod_cast hl0
  have hu0R : (0 : ℝ) ≤ (cert.1.2.2 : ℝ) := by
    exact_mod_cast (hl0.trans hlu)
  have hsqloR :
      (cert.1.2.1 : ℝ) ^ 2 ≤
        dist (rationalTranslationVector cert.1.1.1)
          (rationalTranslationVector q) ^ 2 := by
    rw [pinnedRationalDistance_square]
    exact_mod_cast hsqlo
  have hsqhiR :
      dist (rationalTranslationVector cert.1.1.1)
        (rationalTranslationVector q) ^ 2 ≤
          (cert.1.2.2 : ℝ) ^ 2 := by
    rw [pinnedRationalDistance_square]
    exact_mod_cast hsqhi
  have hdistanceLower :
      (cert.1.2.1 : ℝ) ≤
        dist (rationalTranslationVector cert.1.1.1)
          (rationalTranslationVector q) :=
    (sq_le_sq₀ hl0R dist_nonneg).mp hsqloR
  have hdistanceUpper :
      dist (rationalTranslationVector cert.1.1.1)
        (rationalTranslationVector q) ≤
          (cert.1.2.2 : ℝ) :=
    (sq_le_sq₀ dist_nonneg hu0R).mp hsqhiR
  have hmarginloR :
      (target.1 0 : ℝ) - (target.2 : ℝ) <
        (cert.1.2.1 : ℝ) - (cert.1.1.2 : ℝ) -
          (pinnedDyadicRational p : ℝ) := by
    exact_mod_cast hmarginlo
  have hmarginhiR :
      (cert.1.2.2 : ℝ) + (cert.1.1.2 : ℝ) +
          (pinnedDyadicRational p : ℝ) <
        (target.1 0 : ℝ) + (target.2 : ℝ) := by
    exact_mod_cast hmarginhi
  intro y hy
  have hball :
      dist (rationalTranslationVector cert.1.1.1) y <
        (cert.1.1.2 : ℝ) := by
    rw [pinnedBall, Metric.mem_ball, dist_comm] at hy
    simpa only [rationalTranslationVector] using hy
  have htriLower :=
    dist_triangle4
      (rationalTranslationVector cert.1.1.1) y x
      (rationalTranslationVector q)
  rw [dist_comm y x, dist_comm x (rationalTranslationVector q)]
    at htriLower
  have hpinLower :
      (cert.1.2.1 : ℝ) - (cert.1.1.2 : ℝ) -
        (pinnedDyadicRational p : ℝ) < dist x y := by
    linarith only [hdistanceLower, hball, hq, htriLower]
  have htriUpper :=
    dist_triangle4 x (rationalTranslationVector q)
      (rationalTranslationVector cert.1.1.1) y
  rw [dist_comm x (rationalTranslationVector q),
    dist_comm (rationalTranslationVector q)
      (rationalTranslationVector cert.1.1.1)] at htriUpper
  have hpinUpper :
      dist x y <
        (cert.1.2.2 : ℝ) + (cert.1.1.2 : ℝ) +
          (pinnedDyadicRational p : ℝ) := by
    linarith only [hdistanceUpper, hball, hq, htriUpper]
  have hinside :
      |(target.1 0 : ℝ) - dist x y| < (target.2 : ℝ) := by
    apply abs_lt.mpr
    constructor
    · linarith only [hpinUpper, hmarginhiR]
    · linarith only [hpinLower, hmarginloR]
  have hcenter :
      ((EuclideanSpace.equiv (Fin 1) ℝ).symm
        (fun i : Fin 1 => (target.1 i : ℝ))) =
          euclideanOne (target.1 0 : ℝ) := by
    apply PiLp.ext
    intro i
    fin_cases i
    simp [euclideanOne]
  rw [Set.mem_preimage, pinnedBall, Metric.mem_ball, dist_comm]
  rw [hcenter, pinnedEuclideanOne_dist, Real.dist_eq]
  exact hinside

/-- The desired uniform finite-certificate compactness property for
the preimage of a finite rational target cover, stated separately
from the checker and soundness theorem. Stull, Proposition 7. -/
def PinnedCertificateCompactCoverProperty
    (x : EuclideanSpace ℝ (Fin 2))
    (I : List (CompactRationalBall 1))
    (E : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p →
    ∀ q : Fin 2 → ℚ,
      dist (rationalTranslationVector q) x ≤
        (pinnedDyadicRational p : ℝ) →
      ∃ certs : List PinnedBallCertificate,
        pinnedCertificateCheckList I q p certs = true ∧
        E ⊆ pinnedUnion 2 (certs.map fun cert => cert.1.1)

/-- Empty compact sets have a finite (empty) passing certificate
cover at every pin precision. Stull, Proposition 7. -/
theorem pinnedCertificateCompactCoverProperty_empty
    (x : EuclideanSpace ℝ (Fin 2))
    (I : List (CompactRationalBall 1)) :
    PinnedCertificateCompactCoverProperty x I ∅ := by
  refine ⟨0, ?_⟩
  intro p hp q hq
  refine ⟨[], ?_, ?_⟩
  · simp [pinnedCertificateCheckList]
  · exact Set.empty_subset _

end

end Kolmogorov.PointToSet
