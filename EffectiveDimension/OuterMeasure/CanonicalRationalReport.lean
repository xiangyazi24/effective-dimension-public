/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.OuterMeasure.ComputableFiniteSearch
import EffectiveDimension.OuterMeasure.RationalReportCompilation
/-! # A computable normalizer for finite rational reports

Canonical ascending name lists erase order and repetitions. The maximum
over their sublists preserves the represented-set supremum of a report
approximating a monotone set function.
-/

namespace Kolmogorov.PointToSet

open scoped ENNReal BigOperators

variable {Q : Type*} [Primcodable Q]

private def reportName (q : Q) : ℕ :=
  @Encodable.encode Q (@Primcodable.toEncodable Q _) q

private def reportPoint (n : ℕ) : Option Q :=
  @Encodable.decode Q (@Primcodable.toEncodable Q _) n

private theorem reportPoint_name (q : Q) : reportPoint (reportName q) = some q :=
  Encodable.encodek q

/-- Canonical finite names are sorted, duplicate-free lists of points,
ordered by their computational codes. -/
def canonicalReportNames (L : List Q) : List Q :=
  (canonicalNatNames (L.map reportName)).filterMap reportPoint

/-- Canonical finite point names are uniformly primitive recursive. -/
theorem primrec_canonicalReportNames : Primrec (canonicalReportNames : List Q → List Q) := by
  have hmap : Primrec (fun L : List Q => L.map reportName) :=
    Primrec.list_map Primrec.id (Primrec.encode.comp Primrec.snd).to₂
  have hdec : Primrec (reportPoint : ℕ → Option Q) := Primrec.decode
  exact Primrec.listFilterMap (primrec_canonicalNatNames.comp hmap)
    (hdec.comp Primrec.snd).to₂

/-- The canonical list represents exactly the same finite set. -/
theorem mem_canonicalReportNames {L : List Q} {q : Q} :
    q ∈ canonicalReportNames L ↔ q ∈ L := by
  constructor
  · intro h
    obtain ⟨n, hn, hd⟩ := List.mem_filterMap.1 h
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 (mem_canonicalNatNames.1 hn)
    rw [reportPoint_name] at hd
    cases hd
    exact hq'
  · intro h
    exact List.mem_filterMap.2 ⟨reportName q,
      mem_canonicalNatNames.2 (List.mem_map.2 ⟨q,h,rfl⟩), reportPoint_name q⟩

/-- Inclusion of represented point sets induces a sublist relation on
their canonical names. -/
theorem canonicalReportNames_sublist {L M : List Q} (h : L ⊆ M) :
    (canonicalReportNames L).Sublist (canonicalReportNames M) := by
  have hc : L.map reportName ⊆ M.map reportName := by
    intro n hn
    obtain ⟨q,hq,rfl⟩ := List.mem_map.1 hn
    exact List.mem_map.2 ⟨q,h hq,rfl⟩
  exact (canonicalNatNames_sublist hc).filterMap reportPoint

/-- The canonical list depends on membership, not on order or repetitions. -/
theorem canonicalReportNames_ext {L M : List Q} (h : ∀ q, q ∈ L ↔ q ∈ M) :
    canonicalReportNames L = canonicalReportNames M :=
  (canonicalReportNames_sublist (fun _ hq => (h _).1 hq)).antisymm
    (canonicalReportNames_sublist (fun _ hq => (h _).2 hq))

private def reportMaximum (L : List ℚ) : ℚ := L.foldl max 0

private def reportMaxStep (_ : List ℚ) (p : ℚ × ℚ) : ℚ := max p.1 p.2

private theorem computable_reportMaxStep : Computable₂ reportMaxStep := by
  have hp : Computable (fun p : ℚ × ℚ => max p.1 p.2) := computable_ratMax
  have hs : Computable (Prod.snd : List ℚ × (ℚ × ℚ) → ℚ × ℚ) := Computable.snd
  exact hp.comp hs

private theorem computable_reportMaximum : Computable reportMaximum := by
  have hi : Computable (id : List ℚ → List ℚ) := Computable.id
  have hz : Computable (fun _ : List ℚ => (0 : ℚ)) := Computable.const 0
  exact @Computable.list_foldl (List ℚ) ℚ ℚ _ _ _ id (fun _ => 0) reportMaxStep hi hz computable_reportMaxStep

/-- Normalize by taking the nonnegative maximum over all canonical sublists.
This is an executable list computation without effective tests on real numbers. -/
def normalizeRationalReport (r : ℕ → List Q → ℚ) (s : ℕ) (L : List Q) : ℚ :=
  reportMaximum ((canonicalReportNames L).sublists'.map (r s))

/-- Normalizing a computable typed report still yields a computable typed report. -/
theorem computable_normalizeRationalReport (r : ℕ → List Q → ℚ)
    (hr : Computable₂ r) : Computable₂ (normalizeRationalReport r) := by
  let cand (a : ℕ × List Q) := (canonicalReportNames a.2).sublists'
  have hc : Computable cand :=
    ((primrec_listSublists.comp (primrec_canonicalReportNames.comp Primrec.snd)).to_comp)
  have hv : Computable₂ (fun (a : ℕ × List Q) (l : List Q) => r a.1 l) :=
    (hr.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂
  have hm := Computable.list_map (α := ℕ × List Q) (β := List Q) (γ := ℚ) hc hv
  exact (computable_reportMaximum.comp hm).to₂

private theorem reportFold_le (L : List ℚ) (a b : ℚ) (hab : a ≤ b)
    (h : ∀ x ∈ L, x ≤ b) : L.foldl max a ≤ b := by
  induction L generalizing a with
  | nil => exact hab
  | cons x L ih =>
    exact ih (max a x) (max_le hab (h x (by simp)))
      (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem reportFold_ge_init (L : List ℚ) (a : ℚ) : a ≤ L.foldl max a := by
  induction L generalizing a with
  | nil => exact le_rfl
  | cons x L ih => exact (le_max_left a x).trans (ih (max a x))

private theorem reportFold_ge_mem {L : List ℚ} (a : ℚ) {x : ℚ} (hx : x ∈ L) :
    x ≤ L.foldl max a := by
  induction L generalizing a with
  | nil => contradiction
  | cons y L ih =>
    rcases List.mem_cons.1 hx with he | hL
    · subst y
      exact (le_max_right a x).trans (reportFold_ge_init L (max a x))
    · exact ih (max a y) hL

/-- Every candidate sublist contributes a lower bound to the normalized value. -/
theorem le_normalizeRationalReport_of_sublist (r : ℕ → List Q → ℚ)
    (s : ℕ) {L S : List Q} (hS : S.Sublist (canonicalReportNames L)) :
    r s S ≤ normalizeRationalReport r s L :=
  reportFold_ge_mem 0 (List.mem_map.2 ⟨S, List.mem_sublists'.2 hS,rfl⟩)

/-- The normalized report is nonnegative, even for a raw signed report. -/
theorem normalizeRationalReport_nonneg (r : ℕ → List Q → ℚ)
    (s : ℕ) (L : List Q) : 0 ≤ normalizeRationalReport r s L :=
  reportFold_ge_init _ 0

/-- The normalized report depends only on the represented point set. -/
theorem normalizeRationalReport_ext (r : ℕ → List Q → ℚ)
    (s : ℕ) {L M : List Q} (h : ∀ q, q ∈ L ↔ q ∈ M) :
    normalizeRationalReport r s L = normalizeRationalReport r s M := by
  unfold normalizeRationalReport
  rw [canonicalReportNames_ext h]

/-- Monotonicity in both stage and represented set follows from monotonicity
of the raw report in the stage alone. -/
theorem normalizeRationalReport_mono (r : ℕ → List Q → ℚ)
    (hr : ∀ S, Monotone (fun s => r s S)) {s t : ℕ} (hst : s ≤ t)
    {L M : List Q} (hLM : L ⊆ M) :
    normalizeRationalReport r s L ≤ normalizeRationalReport r t M := by
  apply reportFold_le _ _ _ (normalizeRationalReport_nonneg r t M)
  intro x hx
  obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hx
  exact (hr S hst).trans (le_normalizeRationalReport_of_sublist r t
    ((List.mem_sublists'.1 hS).trans (canonicalReportNames_sublist hLM)))

/-- If the raw empty-list report is zero, its normalized version is zero. -/
theorem normalizeRationalReport_nil (r : ℕ → List Q → ℚ)
    (s : ℕ) (h : r s [] = 0) : normalizeRationalReport r s [] = 0 := by
  simp [normalizeRationalReport, reportMaximum, canonicalReportNames, canonicalNatNames, h]

private theorem reportFold_ofReal_le (L : List ℚ) (a : ℚ) (b : ℝ≥0∞)
    (ha : ENNReal.ofReal (a : ℝ) ≤ b) (h : ∀ x ∈ L, ENNReal.ofReal (x : ℝ) ≤ b) :
    ENNReal.ofReal ((L.foldl max a : ℚ) : ℝ) ≤ b := by
  induction L generalizing a with
  | nil => exact ha
  | cons x L ih =>
    apply ih (max a x)
    · rcases le_total a x with hax | hxa
      · rw [max_eq_right hax]
        exact h x (by simp)
      · rwa [max_eq_left hxa]
    · exact fun y hy => h y (List.mem_cons_of_mem x hy)

/-- A raw approximation of a monotone set functional is preserved by
canonical finite-stage normalization, despite a possible lack of stagewise
set monotonicity in the raw report. -/
theorem iSup_normalizeRationalReport_eq (r : ℕ → List Q → ℚ)
    (m : List Q → ℝ≥0∞) (hm : ∀ {L M}, L ⊆ M → m L ≤ m M)
    (hr : ∀ L, (⨆ s, ENNReal.ofReal (r s L : ℝ)) = m L) (L : List Q) :
    (⨆ s, ENNReal.ofReal (normalizeRationalReport r s L : ℝ)) = m L := by
  apply le_antisymm
  · refine iSup_le fun s => ?_
    apply reportFold_ofReal_le _ _ _ (by simp)
    intro v hv
    obtain ⟨S,hS,rfl⟩ := List.mem_map.1 hv
    exact (le_iSup (fun t => ENNReal.ofReal (r t S : ℝ)) s).trans
      ((hr S).le.trans (hm (fun _ hx => mem_canonicalReportNames.1
        ((List.mem_sublists'.1 hS).subset hx))))
  · let C := canonicalReportNames L
    have hm' : m L ≤ m C := hm (fun _ h => mem_canonicalReportNames.2 h)
    rw [← hr C] at hm'
    refine hm'.trans (iSup_le fun s => ?_)
    exact (ENNReal.ofReal_le_ofReal (by exact_mod_cast
      le_normalizeRationalReport_of_sublist r s (List.Sublist.refl C))).trans
      (le_iSup (fun t => ENNReal.ofReal (normalizeRationalReport r t L : ℝ)) s)

section Recovery

open MeasureTheory

/-- Encode a stage and the canonical list of points of an extensional finite set. -/
noncomputable def canonicalReportInput (s : ℕ) (A : Finset Q) : ℕ :=
  Encodable.encode (s, canonicalReportNames A.toList)

/-- An extensional normalized witness compiled into the checked bounded-table
construction recovers the given normalized strongly finite supported outer
measure. This is the coverage inclusion for the checked enumerator. -/
theorem exists_normalizedReport_recovery {X : Type*} [DecidableEq Q]
    (r : ℕ → List Q → ℚ) (hcomp : Computable₂ r)
    (hraw : ∀ L, Monotone (fun s => r s L))
    (window : ℕ → Finset Q) (hw : Monotone window)
    (hexhaust : ∀ A, ∃ s, A ⊆ window s)
    (point : Q → X) (hp : Function.Injective point)
    (μ : OuterMeasure X) (hunit : μ Set.univ ≤ 1)
    (hsupport : μ (Set.range point)ᶜ = 0)
    (hfinite : (∑' q, μ {point q}) ≠ ⊤)
    (hlim : ∀ L, (⨆ s, ENNReal.ofReal (r s L : ℝ)) =
      μ (point '' (L.toFinset : Set Q))) :
    ∃ (b : ℕ) (code : Nat.Partrec.Code),
      ((boundedPrimRationalTableOfCode code canonicalReportInput).validated
        window hw b).toOuterMeasure point = μ := by
  classical
  have : Countable Q := Encodable.countable
  let names (A : Finset Q) := canonicalReportNames A.toList
  have hnames (A : Finset Q) : (names A).toFinset = A := by
    ext q
    simp [names, mem_canonicalReportNames]
  let a (s : ℕ) (A : Finset Q) := normalizeRationalReport r s (names A)
  obtain ⟨code, hcode⟩ := exists_boundedRationalTable_of_computable names
    (computable_normalizeRationalReport r hcomp)
  obtain ⟨b, hb⟩ := ENNReal.exists_nat_gt hfinite
  refine ⟨b, code, ?_⟩
  have hfull (A : Finset Q) : (⨆ s, ENNReal.ofReal (a s A : ℝ)) =
      μ (point '' (A : Set Q)) := by
    have hmono : ∀ {L M : List Q}, L ⊆ M →
        μ (point '' (L.toFinset : Set Q)) ≤ μ (point '' (M.toFinset : Set Q)) := by
      intro L M h
      exact measure_mono (Set.image_mono (fun q hq => List.mem_toFinset.2 (h (List.mem_toFinset.1 hq))))
    change (⨆ s, ENNReal.ofReal (normalizeRationalReport r s (names A) : ℝ)) = _
    rw [iSup_normalizeRationalReport_eq r _ hmono hlim, hnames]
  have hbound (s : ℕ) (A : Finset Q) :
      ENNReal.ofReal (a s A : ℝ) ≤ μ (point '' (A : Set Q)) :=
    (le_iSup (fun t => ENNReal.ofReal (a t A : ℝ)) s).trans_eq (hfull A)
  apply BoundedRationalTable.toOuterMeasure_eq_of_total _ window hw hexhaust b a
    point hp μ hsupport hfinite hcode _ _ _ _ hfull
  · intro s
    have hent : ENNReal.ofReal (a s ∅ : ℝ) ≤ 0 := by
      simpa using hbound s ∅
    have hz : (a s ∅ : ℝ) ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm hent zero_le)
    exact le_antisymm (by exact_mod_cast hz) (normalizeRationalReport_nonneg _ _ _)
  · intro s A
    refine ⟨normalizeRationalReport_nonneg _ _ _, ?_⟩
    have h := (hbound s A).trans ((measure_mono (Set.subset_univ _)).trans hunit)
    have h' : ENNReal.ofReal (a s A : ℝ) ≤ ENNReal.ofReal 1 := by simpa using h
    exact_mod_cast (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).1 h'
  · intro s t hst A B hAB
    apply normalizeRationalReport_mono r hraw hst
    intro q hq
    apply List.mem_toFinset.1
    rw [hnames]
    exact hAB (by rw [← hnames A]; exact List.mem_toFinset.2 hq)
  · intro s
    have hsum : ENNReal.ofReal (∑ q ∈ window s, (a s {q} : ℝ)) ≤ (b : ℝ≥0∞) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun q _ => by
        exact_mod_cast normalizeRationalReport_nonneg r s (names {q}))]
      refine (Finset.sum_le_sum fun q _ => ?_).trans
        ((ENNReal.sum_le_tsum (f := fun q => μ {point q}) (window s)).trans hb.le)
      simpa using hbound s {q}
    have hh : ENNReal.ofReal (∑ q ∈ window s, (a s {q} : ℝ)) ≤ ENNReal.ofReal (b : ℝ) := by
      simpa using hsum
    exact_mod_cast (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg b)).1 hh

end Recovery

end Kolmogorov.PointToSet
