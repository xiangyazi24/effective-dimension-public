/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.CholakProjectionRelations

/-!
# Rows, nominations and the per-parent cap

Cholak–Csörnyei–Lutz–Lutz–Mayordomo–Stull, Theorem 4, §5, steps 4 and 5.

* A finite family of true-row targets is admitted by one finite prefix of the
  joined oracle, whose centre is the precision-`r` name of `e`
  (`exists_prefix_trueRow_subset`).
* Enumeration prefixes and finite sections compare in size in both directions.
* A kept nomination is a nomination, each parent keeps at most `2^b` cells,
  and a dropped nomination makes its parent overloaded.
-/

namespace Kolmogorov.PointToSet.Cholak

open Kolmogorov
open scoped Computability

noncomputable section

/-! ## Enumeration prefixes and finite sections -/

theorem enumSection_stage_injective (A : Set ℕ) (P : BitString → BitString → Prop)
    (hP : UniformlyREIn A P) (k : BitString) :
    ∀ s t w, enumSection A P hP k s = some w → enumSection A P hP k t = some w → s = t :=
  fun s t w hs ht => enumSection_injective A P hP k s t w hs ht

theorem enumerationPrefix_nodup_section (A : Set ℕ) (P : BitString → BitString → Prop)
    (hP : UniformlyREIn A P) (k : BitString) (n : ℕ) :
    (enumerationPrefix (enumSection A P hP k) n).Nodup :=
  enumerationPrefix_nodup _ (enumSection_stage_injective A P hP k) n

theorem mem_enumerationPrefix_section (A : Set ℕ) (P : BitString → BitString → Prop)
    (hP : UniformlyREIn A P) (k : BitString) (n : ℕ) {z : BitString}
    (hz : z ∈ enumerationPrefix (enumSection A P hP k) n) : P k z := by
  obtain ⟨s, -, hs⟩ := (enumerationPrefix_mem _ n z).mp hz
  exact (enumSection_range A P hP k z).mpr ⟨s, hs⟩

/-- An enumeration prefix is no longer than any finite superset of the section. -/
theorem enumerationPrefix_length_le (A : Set ℕ) (P : BitString → BitString → Prop)
    (hP : UniformlyREIn A P) (k : BitString) (S : Finset BitString)
    (hS : ∀ z, P k z → z ∈ S) (n : ℕ) :
    (enumerationPrefix (enumSection A P hP k) n).length ≤ S.card := by
  classical
  rw [← List.toFinset_card_of_nodup (enumerationPrefix_nodup_section A P hP k n)]
  exact Finset.card_le_card fun z hz =>
    hS z (mem_enumerationPrefix_section A P hP k n (List.mem_toFinset.mp hz))

/-- A finite part of a section is enumerated by some stage. -/
theorem exists_enumerationPrefix_card_le (A : Set ℕ) (P : BitString → BitString → Prop)
    (hP : UniformlyREIn A P) (k : BitString) (T : Finset BitString)
    (hT : ∀ z ∈ T, P k z) :
    ∃ n, T.card ≤ (enumerationPrefix (enumSection A P hP k) n).length := by
  classical
  have hst : ∀ z ∈ T, ∃ t, enumSection A P hP k t = some z :=
    fun z hz => (enumSection_range A P hP k z).mp (hT z hz)
  choose! st hst using hst
  refine ⟨T.sup (fun z => st z + 1), ?_⟩
  calc
    T.card ≤ (enumerationPrefix (enumSection A P hP k) (T.sup (fun z => st z + 1))).toFinset.card :=
      Finset.card_le_card fun z hz => by
        refine List.mem_toFinset.mpr ((enumerationPrefix_mem _ _ z).mpr ⟨st z, ?_, hst z hz⟩)
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (Finset.le_sup (f := fun z => st z + 1) hz)
    _ ≤ _ := List.toFinset_card_le _

/-! ## The true row inside the row of a true prefix -/

/-- The centre named by the true joined oracle at precision `r`. -/
def trueCentre {d : ℕ} (e : EuclideanSpace ℝ (Fin d)) (r : ℕ) : Q2 :=
  grid (indexVector (euclideanPointIndex e r)) r

theorem trueCentre_computableIn (A : Set ℕ) (e : EuclideanSpace ℝ (Fin 2)) :
    ComputableIn {charOracle (oracleJoin A (pointOracle e))} (trueCentre e) := by
  have hidx : ComputableIn {charOracle (oracleJoin A (pointOracle e))}
      (euclideanPointIndex e) :=
    computableIn_mono_reducible (euclideanPointIndex_computableIn e)
      (oracle_joins_right A (pointOracle e))
  have hv : ComputableIn {charOracle (oracleJoin A (pointOracle e))}
      (fun r => (indexVector (euclideanPointIndex e r), r)) :=
    (indexVector_computable.computableIn.comp hidx).pair ComputableIn.id
  exact ComputableIn.comp (f := fun p : Q2 × ℕ => grid p.1 p.2)
    (g := fun r => (indexVector (euclideanPointIndex e r), r))
    (grid_computable Computable.fst Computable.snd).computableIn hv

theorem centreOf_oraclePrefix (A : Set ℕ) (e : EuclideanSpace ℝ (Fin 2)) (r u : ℕ)
    (hu : centreBitPosition r (euclideanPointIndex e r) < u) :
    centreOf r (oraclePrefix (oracleIndicator (oracleJoin A (pointOracle e))) u) =
      trueCentre e r := by
  unfold centreOf trueCentre
  rw [readCentreIndex_oraclePrefix A e r u hu]

theorem mem_stringOp_of_mem (Φ : List ℕ × ℕ →. ℕ) (w : List ℕ) (π c out : BitString)
    (h : Encodable.encode out ∈ Φ (w, Encodable.encode (π, c))) : out ∈ stringOp Φ w π c := by
  unfold stringOp
  exact Part.mem_bind_iff.mpr ⟨_, h, by simp⟩

theorem mem_mapToNatFun_of_mem (D : BitString × BitString →. BitString) (π c out : BitString)
    (h : out ∈ D (π, c)) :
    Encodable.encode out ∈ mapToNatFun D (Encodable.encode (π, c)) := by
  unfold mapToNatFun
  rw [Encodable.encodek]
  exact Part.mem_bind_iff.mpr ⟨(π, c), by simp, Part.mem_map _ h⟩

/-- Some finite prefix of the true joined oracle admits every target of a
finite part of the true row, and its centre is the true centre. -/
theorem exists_prefix_trueRow_subset (A : Set ℕ) (e : EuclideanSpace ℝ (Fin 2))
    (Φ : List ℕ × ℕ →. ℕ)
    (hmono : ∀ w w' : List ℕ, w <+: w' → ∀ n v, v ∈ Φ (w, n) → v ∈ Φ (w', n))
    (huse : ∀ n v, v ∈ mapToNatFun (optimalOraclePrefix (oracleJoin A (pointOracle e))) n →
      ∃ u, v ∈ Φ (oraclePrefix (oracleIndicator (oracleJoin A (pointOracle e))) u, n))
    (K₀ B : ℕ) (a : BitString) (T : Finset BitString)
    (hT : ∀ z ∈ T, TrueRowRel A (oracleJoin A (pointOracle e)) (trueCentre e) K₀ B a z) :
    ∃ u, centreOf (param a 0)
        (oraclePrefix (oracleIndicator (oracleJoin A (pointOracle e))) u) =
          trueCentre e (param a 0) ∧
      ∀ z ∈ T, RowRel A Φ K₀ B
        (rowKey a (oraclePrefix (oracleIndicator (oracleJoin A (pointOracle e))) u)) z := by
  classical
  set O := oracleJoin A (pointOracle e)
  set r := param a 0
  have hwit : ∀ z ∈ T, ∃ i : ℕ, ∃ π : BitString, (i ≤ 2 * K₀ ∧ π.length ≤ param a 5) ∧
      ∃ out ∈ optimalOraclePrefix O (π, condCode (param a 1) K₀ (trueCentre e r) (vdec z) i),
        |outValue out - dot (trueCentre e r) (vdec z)| ≤ (B : ℚ) / (2 : ℚ) ^ r :=
    fun z hz => (hT z hz).2
  choose! I PI hIPI OUT hOUT hclose using hwit
  let code : BitString → ℕ × ℕ := fun z =>
    (Encodable.encode (PI z, condCode (param a 1) K₀ (trueCentre e r) (vdec z) (I z)),
      Encodable.encode (OUT z))
  have hF : ∀ y ∈ T.image code, ∃ u, y.2 ∈ Φ (oraclePrefix (oracleIndicator O) u, y.1) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact huse _ _ (mem_mapToNatFun_of_mem _ _ _ _ (hOUT z hz))
  obtain ⟨u, hu₀, hu⟩ := exists_common_prefix Φ hmono (T.image code) hF
    (centreBitPosition r (euclideanPointIndex e r) + 1)
  have hcentre : centreOf r (oraclePrefix (oracleIndicator O) u) = trueCentre e r :=
    centreOf_oraclePrefix A e r u (by omega)
  refine ⟨u, hcentre, fun z hz => ?_⟩
  rw [RowRel_rowKey]
  refine ⟨(hT z hz).1, I z, PI z, hIPI z hz, OUT z, ?_, ?_⟩
  · rw [hcentre]
    exact mem_stringOp_of_mem Φ _ _ _ _ (hu (code z) (Finset.mem_image_of_mem code hz))
  · rw [hcentre]
    exact hclose z hz

/-! ## Nominations and the cap -/

section Caps

variable (A : Set ℕ) (Φ : List ℕ × ℕ →. ℕ) (hΦ : Partrec Φ) (K₀ B : ℕ) (e₀ : Q2)

theorem KeptRel.nom {a z : BitString} (h : KeptRel A Φ hΦ K₀ B e₀ a z) :
    NomRel A Φ hΦ K₀ B e₀ a z := by
  obtain ⟨t, ht, -⟩ := h
  exact (enumSection_range A _ _ a z).mpr ⟨t, ht⟩

/-- A dropped nomination makes its parent overloaded. -/
theorem overloaded_of_not_kept {a z : BitString} (hn : NomRel A Φ hΦ K₀ B e₀ a z)
    (hk : ¬ KeptRel A Φ hΦ K₀ B e₀ a z) :
    OverloadedParent A (NomRel A Φ hΦ K₀ B e₀) (uniformlyREIn_NomRel A Φ hΦ K₀ B e₀)
      parentOf capOf a (parentOf a z) := by
  obtain ⟨t, ht⟩ := (enumSection_range A _ _ a z).mp hn
  refine ⟨t, ?_⟩
  unfold OverloadedParentAt
  by_contra hlt
  exact hk ⟨t, ht, Nat.lt_of_not_le hlt⟩

/-- Each parent keeps at most `2^b` cells. -/
theorem kept_parent_card_le (a : BitString) (V : Finset BitString)
    (hV : ∀ z ∈ V, KeptRel A Φ hΦ K₀ B e₀ a z) (c : BitString) :
    (V.filter (fun z => parentOf a z = c)).card ≤ capOf a := by
  classical
  set F := V.filter (fun z => parentOf a z = c)
  rcases F.eq_empty_or_nonempty with hF | hF
  · rw [hF]; exact Nat.zero_le _
  have hst : ∀ z ∈ F, ∃ t, nomEnum A Φ hΦ K₀ B e₀ a t = some z ∧
      (enumerationPrefix (nomEnum A Φ hΦ K₀ B e₀ a) t).countP
        (fun y => decide (parentOf a y = parentOf a z)) < capOf a :=
    fun z hz => hV z (Finset.mem_filter.mp hz).1
  choose! st hst hcount using hst
  obtain ⟨z₁, hz₁, hmax⟩ := F.exists_max_image st hF
  have hpar₁ : parentOf a z₁ = c := (Finset.mem_filter.mp hz₁).2
  set L := enumerationPrefix (nomEnum A Φ hΦ K₀ B e₀ a) (st z₁)
  have hnodup : L.Nodup := enumerationPrefix_nodup_section A _ _ a _
  have hsub : F.erase z₁ ⊆ (L.filter (fun y => decide (parentOf a y = c))).toFinset := by
    intro z hz
    obtain ⟨hne, hzF⟩ := Finset.mem_erase.mp hz
    have hlt : st z < st z₁ := by
      rcases (hmax z hzF).lt_or_eq with h | h
      · exact h
      · exfalso
        apply hne
        have h1 := hst z hzF
        have h2 := hst z₁ hz₁
        rw [h] at h1
        rw [h1] at h2
        exact Option.some_injective _ h2
    refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_, ?_⟩)
    · exact (enumerationPrefix_mem _ _ z).mpr ⟨st z, hlt, hst z hzF⟩
    · simpa using (Finset.mem_filter.mp hzF).2
  have hcard : (F.erase z₁).card ≤ L.countP (fun y => decide (parentOf a y = c)) := by
    calc
      (F.erase z₁).card ≤ (L.filter (fun y => decide (parentOf a y = c))).toFinset.card :=
        Finset.card_le_card hsub
      _ ≤ (L.filter (fun y => decide (parentOf a y = c))).length := List.toFinset_card_le _
      _ = _ := (List.countP_eq_length_filter).symm
  have hc : L.countP (fun y => decide (parentOf a y = c)) < capOf a := by
    have h := hcount z₁ hz₁
    rw [hpar₁] at h
    exact h
  have := Finset.card_erase_of_mem hz₁
  omega

theorem KeptRel_finite (a : BitString) : {z | KeptRel A Φ hΦ K₀ B e₀ a z}.Finite :=
  (oracleSublevel_finite A [] (param a 7)).subset (fun _ hz => (KeptRel.nom A Φ hΦ K₀ B e₀ hz).2.2.1)

end Caps

end

end Kolmogorov.PointToSet.Cholak
