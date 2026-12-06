/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedShortProgram
import EffectiveDimension.Distance.PinnedRadialOracle

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability
open EffectiveDimension.StullLemma12 (Plane)

/-- The rational condition codes, finite advice, and natural decoder
parameters.  The coarse location and the scalar radius are separate. -/
abbrev StullRecoveryCondition := BitString × BitString × BitString

abbrev StullRecoveryData := (ℕ × ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

abbrev StullRecoveryInput := StullRecoveryCondition × StullRecoveryData

/-- Build the search input using the spatial and scalar menus on their
respective condition centers. -/
def stullRecoverySearch (a : StullRecoveryInput) : StullProgramSearchInput :=
  let (q, v, σ) := a.1
  let ((r,t,cap), (jc,jv), _) := a.2
  let c := stullVectorDecode 2 (stullDyadicOffsetCode q (t+6) 64 jc)
  let ρ := stullScalarOffset (stullVectorDecode 1 v 0) r jv
  ((c,ρ,r,t),cap,σ)

private theorem stullRecoverySearch_computable :
    Computable stullRecoverySearch := by
  have hI : Computable (fun a : StullRecoveryInput => a.1) := Computable.fst
  have hD : Computable (fun a : StullRecoveryInput => a.2) := Computable.snd
  have hP : Computable (fun a : StullRecoveryInput => a.2.1) := Computable.fst.comp hD
  have hJ : Computable (fun a : StullRecoveryInput => a.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp hD)
  have hr : Computable (fun a : StullRecoveryInput => a.2.1.1) := Computable.fst.comp hP
  have ht : Computable (fun a : StullRecoveryInput => a.2.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp hP)
  have hcap : Computable (fun a : StullRecoveryInput => a.2.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp hP)
  have hq : Computable (fun a : StullRecoveryInput => a.1.1) := Computable.fst.comp hI
  have hv : Computable (fun a : StullRecoveryInput => a.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp hI)
  have hσ : Computable (fun a : StullRecoveryInput => a.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp hI)
  have hjc : Computable (fun a : StullRecoveryInput => a.2.2.1.1) := Computable.fst.comp hJ
  have hjv : Computable (fun a : StullRecoveryInput => a.2.2.1.2) := Computable.snd.comp hJ
  have ht6 := Computable₂.comp Primrec.nat_add.to_comp ht (Computable.const 6)
  have hc := (stullVectorDecode_computable 2).comp
    (stullDyadicOffsetCode_computable.comp (((hq.pair ht6).pair (Computable.const 64)).pair hjc))
  have hv0 : Computable (fun a : StullRecoveryInput => stullVectorDecode 1 a.1.2.1 0) :=
    Computable.fin_app.comp ((stullVectorDecode_computable 1).comp hv)
      (Computable.const (0 : Fin 1))
  have hρ := stullScalarOffset_computable.comp ((hv0.pair hr).pair hjv)
  exact ((hc.pair (hρ.pair (hr.pair ht))).pair (hcap.pair hσ)).of_eq (fun _ => rfl)

/-- All choices in recovery are finite data; the observer only supplies
its oracle name of the pin and access to the source machine. -/
theorem stull_recoveryDecoder (A : Set ℕ) (x : Plane) :
    ∃ (F : StullProgramSearchInput →. BitString) (D : StullRecoveryInput →. BitString),
      (∀ a, D a = (F (stullRecoverySearch a)).map (fun p =>
        stullLocalGridCode p a.2.1.1 a.2.2.2.1 a.2.2.2.2)) ∧
      (∀ a p, p ∈ F a → stullProgramAccept A x a p) ∧
      (∀ a, (F a).Dom ↔ ∃ p, stullProgramAccept A x a p) ∧
      PartrecIn {charOracle (oracleJoin A (pointOracle x))} D ∧
      (∀ a w, w ∈ D a → ∃ p, stullProgramAccept A x (stullRecoverySearch a) p ∧
        w = stullLocalGridCode p a.2.1.1 a.2.2.2.1 a.2.2.2.2) ∧
      (∀ a, (D a).Dom ↔ ∃ p, stullProgramAccept A x (stullRecoverySearch a) p) := by
  obtain ⟨F,hF,hSound,hDom⟩ := stull_firstHit_optimal A _ x
    (oracle_joins A (pointOracle x)) (stullAccept_isREIn_pointOracleJoin A x)
  let grid (a : StullRecoveryInput) (p : BitString) :=
    stullLocalGridCode p a.2.1.1 a.2.2.2.1 a.2.2.2.2
  let D (a : StullRecoveryInput) := (F (stullRecoverySearch a)).map (grid a)
  have hD : PartrecIn {charOracle (oracleJoin A (pointOracle x))} D := by
    have hdata : Computable (fun ap : StullRecoveryInput × BitString => ap.1.2) :=
      Computable.snd.comp Computable.fst
    have hru : Computable (fun ap : StullRecoveryInput × BitString => ap.1.2.1.1) :=
      Computable.fst.comp (Computable.fst.comp hdata)
    have hmu : Computable (fun ap : StullRecoveryInput × BitString => ap.1.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp hdata)
    have hgrid : Computable₂ grid := by
      have hg := stullLocalGridCode_computable.comp
        (((Computable.snd.pair hru).pair (Computable.fst.comp hmu)).pair
          (Computable.snd.comp hmu))
      exact (hg.of_eq fun _ => rfl).to₂
    exact (hF.comp stullRecoverySearch_computable.computableIn).map hgrid.computableIn₂
  refine ⟨F,D,fun _ => rfl,hSound,hDom,hD,?_,?_⟩
  · intro a w hw
    obtain ⟨p,hp,he⟩ := (Part.mem_map_iff _).mp hw
    exact ⟨p,hSound _ _ hp,he.symm⟩
  · intro a
    change (F (stullRecoverySearch a)).Dom ↔ _
    exact hDom _

end Kolmogorov.PointToSet
