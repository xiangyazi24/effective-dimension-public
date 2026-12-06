/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RWFixedWindowSplit
import EffectiveDimension.Geometry.OSBetweenScaleRegularity
import EffectiveDimension.Geometry.OSBranchDict

/-!
# Reference trees under dyadic rescaling

For the point-robust multiscale argument toward Csörnyei–Stull,
Theorem 3.7 (14), retain the original uniform reference tree in the
selected coarse square. Its translated tail has exactly the old
branching counts and between-scale concentration constants.
-/

namespace Kolmogorov.PointToSet
noncomputable section
open Finset
open scoped BigOperators

/-- The first coarse family of a nonempty unit-square reference tree
has the between-scale concentration bound at the root, with no loss.
This is the root case of Orponen–Shmerkin, Definition 7.1 (arXiv:2106.03338v3),
used in Ren–Wang, Proposition 6.7, and the fixed-window argument for
Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7, (14). -/
theorem fw_reference_root_nonconc
    {m N : ℕ} (hmN : m ≤ N) {U : Finset DyadicCellAddress}
    (hne : U.Nonempty) (hunit : ∀ p ∈ U, OSUnitCell N p)
    {v C : ℝ} (hv : 0 ≤ v) (hC : 0 ≤ C)
    (h : OSBetween 0 m N v C U) :
    IsDyadicNonconcentrated m v C (U.image (osAnc m N)) := by
  classical
  have hroot : ∀ p ∈ U, osAnc 0 N p = (0, 0) := by
    intro p hp
    rw [← osAnc_comp (Nat.zero_le m) hmN p]
    exact osAnc_zero_of_unitCell (OSUnitCell_ancestor hmN (hunit p hp))
  have hnc := h.nonconc_resc (Nat.zero_le m) hv hC hroot hne
  have hres : osResc 0 m (0, 0) = id := by
    funext p
    rcases p with ⟨u, w⟩
    simp [osResc]
  have himage : ((U.image (osAnc m N)).image (osResc 0 m (0, 0))) =
      U.image (osAnc m N) := by
    rw [hres]
    simp
  simpa only [Nat.sub_zero, himage] using hnc

/-- All occupied first-level cells of an exactly uniform reference
tree have the same positive terminal mass, namely the product of the
remaining branching numbers. Orponen–Shmerkin, Definition 7.2
(arXiv:2106.03338v3); Ren–Wang, Proposition 6.7; Csörnyei–Stull,
Theorem 3.7, (14). -/
theorem fw_reference_equal_first_mass
    {B N : ℕ} (hB : 0 < B) (a Bf : ℕ → ℕ)
    (ha : Monotone a) (haB : a B = N)
    {U : Finset DyadicCellAddress} (hne : U.Nonempty)
    (hU : OSUniformOn a Bf 0 B N U) :
    ∃ F : ℕ, 0 < F ∧ ∀ Q ∈ U.image (osAnc (a 1) N),
      fwFineMass (a 1) N U Q = F := by
  classical
  let F : ℕ := ∏ i ∈ Ico 1 B, Bf i
  have htail : OSUniformOn a Bf 1 B N U :=
    hU.mono_lo (Nat.zero_le 1)
  have hmass (Q : DyadicCellAddress) (hQ : Q ∈ U.image (osAnc (a 1) N)) :
      fwFineMass (a 1) N U Q = F := by
    unfold fwFineMass osFib
    exact card_filter_of_uniform ha haB (B-1) 1 (by omega) htail Q hQ
  obtain ⟨p, hp⟩ := hne
  have hQ : osAnc (a 1) N p ∈ U.image (osAnc (a 1) N) :=
    mem_image_of_mem _ hp
  refine ⟨F, ?_, hmass⟩
  rw [← hmass _ hQ]
  unfold fwFineMass
  exact Nat.pos_of_ne_zero (osFib_ne_zero hQ)

-- Express ancestor commutation with the original, absolute level.
private theorem reference_ancestor_resc {m l N : ℕ}
    (hml : m ≤ l) (hlN : l ≤ N) (R p : DyadicCellAddress) :
    osAnc (l-m) (N-m) (osResc m N R p) =
      osResc m l R (osAnc l N p) := by
  have he : m+(l-m) = l := by omega
  have h := osAnc_osResc (m := m) (a' := l-m) (N := N)
    (by omega) R p
  simpa only [he] using h

-- A block of occupied children is transported by the homothety at its
-- terminal level. This identity holds for arbitrary finite cell sets.
private theorem reference_children_resc {m a b N : ℕ}
    (hma : m ≤ a) (hab : a ≤ b) (hbN : b ≤ N)
    (P : Finset DyadicCellAddress) (R Q : DyadicCellAddress) :
    osChildren (a-m) (b-m) (N-m) (P.image (osResc m N R))
        (osResc m a R Q) =
      (osChildren a b N P Q).image (osResc m b R) := by
  classical
  have haN : a ≤ N := hab.trans hbN
  have hmb : m ≤ b := hma.trans hab
  unfold osChildren
  ext z
  constructor
  · intro hz
    obtain ⟨u, hu, huz⟩ := mem_image.mp hz
    obtain ⟨huP, huQ⟩ := mem_filter.mp hu
    obtain ⟨p, hp, rfl⟩ := mem_image.mp huP
    rw [reference_ancestor_resc hma haN R p] at huQ
    rw [reference_ancestor_resc hmb hbN R p] at huz
    have hpQ : osAnc a N p = Q :=
      (osResc_injective m a R) huQ
    refine mem_image.mpr ⟨osAnc b N p, ?_, huz⟩
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hp, hpQ⟩)
  · intro hz
    obtain ⟨u, hu, huz⟩ := mem_image.mp hz
    obtain ⟨p, hp, hpu⟩ := mem_image.mp hu
    obtain ⟨hpP, hpQ⟩ := mem_filter.mp hp
    refine mem_image.mpr ⟨osResc m N R p, ?_, ?_⟩
    · apply mem_filter.mpr
      refine ⟨mem_image_of_mem _ hpP, ?_⟩
      rw [reference_ancestor_resc hma haN R p, hpQ]
    · rw [reference_ancestor_resc hmb hbN R p, hpu, huz]

-- Transport the entire between-level test, including unoccupied
-- test cells. Translation is injective and every test address has
-- an inverse translation, so no sign or positivity assumption on
-- the rate or constant is needed.
private theorem reference_between_resc {m a b N : ℕ}
    (hma : m ≤ a) (hab : a ≤ b) (hbN : b ≤ N)
    (P : Finset DyadicCellAddress) (R : DyadicCellAddress)
    {s C : ℝ} (h : OSBetween a b N s C P) :
    OSBetween (a-m) (b-m) (N-m) s C
      (P.image (osResc m N R)) := by
  classical
  intro Q hQ l hl₀ hl₁ T
  have haN : a ≤ N := hab.trans hbN
  obtain ⟨u, hu, huQ⟩ := mem_image.mp hQ
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
  have hQeq : Q = osResc m a R (osAnc a N p) :=
    huQ.symm.trans (reference_ancestor_resc hma haN R p)
  let S := osChildren a b N P (osAnc a N p)
  let T' := osUnresc l R T
  have hT : osResc m (m+l) R T' = T :=
    osResc_osUnresc m l R T
  have hmlb : m+l ≤ b := by omega
  have haml : a ≤ m+l := by omega
  have hcount :
      ((S.image (osResc m b R)).filter
        (fun x => osAnc l (b-m) x = T)).card =
      (S.filter (fun x => osAnc (m+l) b x = T')).card := by
    rw [filter_image, card_image_of_injective _ (osResc_injective m b R)]
    apply congrArg Finset.card
    apply filter_congr
    intro x _
    rw [osAnc_osResc hmlb R x, ← hT]
    exact (osResc_injective m (m+l) R).eq_iff
  have hbound := h (osAnc a N p) (mem_image_of_mem _ hp)
    (m+l) haml hmlb T'
  rw [hQeq, reference_children_resc hma hab hbN P R (osAnc a N p)]
  change (((S.image (osResc m b R)).filter
    (fun x => osAnc l (b-m) x = T)).card : ℝ) ≤
      C * FrostmanDyadic.side (l-(a-m)) ^ s *
        ((S.image (osResc m b R)).card : ℝ)
  rw [hcount, card_image_of_injective _ (osResc_injective m b R),
    show l-(a-m) = m+l-a by omega]
  exact hbound

/-- The original occupied reference subtree in a first-block cell,
rescaled to the unit square, is nonempty and exactly uniform at the
shifted tail levels. Its branching counts are the original remaining
counts, and every remaining between-scale concentration bound is
preserved with the same exponent and constant. No refinement of the
reference tree is used. Orponen–Shmerkin, Definition 7.1 and
Proposition 5.2 (arXiv:2106.03338v3); Ren–Wang, Proposition 6.7;
Csörnyei–Stull, arXiv:2508.18228v4, Theorem 3.7, (14). -/
theorem fw_reference_tail
    {B N : ℕ} (hB : 1 < B) (a Bf : ℕ → ℕ) (v : ℕ → ℝ)
    (ha : Monotone a) (ha0 : a 0 = 0) (haB : a B = N)
    (hstep : ∀ i < B, a i < a (i+1))
    {U : Finset DyadicCellAddress}
    (hunit : ∀ p ∈ U, OSUnitCell N p)
    (hU : OSUniformOn a Bf 0 B N U)
    {C : ℝ} (hbetween : ∀ i < B, OSBetween
      (a i) (a (i+1)) N (v i) C U)
    {Q : DyadicCellAddress} (hQ : Q ∈ U.image (osAnc (a 1) N)) :
    let W := fwReferenceChild (a 1) N U Q
    W.Nonempty ∧ (∀ p ∈ W, OSUnitCell (N-a 1) p) ∧
    OSUniformOn (fun i => a (i+1)-a 1) (fun i => Bf (i+1))
      0 (B-1) (N-a 1) W ∧
    (∀ i < B-1, OSBetween (a (i+1)-a 1) (a (i+2)-a 1)
      (N-a 1) (v (i+1)) C W) := by
  classical
  let m := a 1
  let P := U.filter (fun p => osAnc m N p = Q)
  let W := P.image (osResc m N Q)
  have hmN : m ≤ N := by
    have hnext : a 1 < a 2 := hstep 1 hB
    have hlast : a 2 ≤ a B := ha (by omega)
    rw [haB] at hlast
    exact hnext.le.trans hlast
  have hroot : ∀ p ∈ U, osAnc (a 0) N p = (0, 0) := by
    intro p hp
    rw [ha0, ← osAnc_comp (Nat.zero_le m) hmN p]
    exact osAnc_zero_of_unitCell (OSUnitCell_ancestor hmN (hunit p hp))
  have hPne : P.Nonempty := by
    have hc : Q ∈ osChildren (a 0) m N U (0, 0) := by
      rw [osChildren_root hroot]
      exact hQ
    obtain ⟨p, hp, hpQ⟩ := mem_image.mp hc
    exact ⟨p, mem_filter.mpr ⟨(mem_filter.mp hp).1, hpQ⟩⟩
  have hUf : OSUniformOn a Bf 1 B N P :=
    OSUniformOn.filter ha haB hU (r' := 1) (Nat.zero_le 1) Q
  change W.Nonempty ∧ (∀ p ∈ W, OSUnitCell (N-m) p) ∧
    OSUniformOn (fun i => a (i+1)-m) (fun i => Bf (i+1))
      0 (B-1) (N-m) W ∧
    (∀ i < B-1, OSBetween (a (i+1)-m) (a (i+2)-m)
      (N-m) (v (i+1)) C W)
  refine ⟨hPne.image _, ?_, ?_, ?_⟩
  · intro z hz
    change z ∈ P.image (osResc m N Q) at hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    have hpQ : osAnc m N p = Q := (mem_filter.mp hp).2
    exact osResc_unitCell hpQ
  · intro i _ hi R hR
    have hiB : i+1 < B := by omega
    have hma : m ≤ a (i+1) := ha (by omega)
    have hab : a (i+1) ≤ a (i+2) := (hstep (i+1) hiB).le
    have hbN : a (i+2) ≤ N := by
      rw [← haB]
      exact ha (by omega)
    change R ∈ (P.image (osResc m N Q)).image
      (osAnc (a (i+1)-m) (N-m)) at hR
    obtain ⟨u, hu, huR⟩ := mem_image.mp hR
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    have hReq : R = osResc m (a (i+1)) Q (osAnc (a (i+1)) N p) :=
      huR.symm.trans (reference_ancestor_resc hma (hab.trans hbN) Q p)
    change (osChildren (a (i+1)-m) (a (i+2)-m) (N-m)
      (P.image (osResc m N Q)) R).card = Bf (i+1)
    rw [hReq, reference_children_resc hma hab hbN P Q (osAnc (a (i+1)) N p),
      card_image_of_injective _ (osResc_injective m (a (i+2)) Q)]
    exact hUf (i+1) (by omega) hiB _ (mem_image_of_mem _ hp)
  · intro i hi
    have hiB : i+1 < B := by omega
    have hma : m ≤ a (i+1) := ha (by omega)
    have hab : a (i+1) ≤ a (i+2) := (hstep (i+1) hiB).le
    have hbN : a (i+2) ≤ N := by
      rw [← haB]
      exact ha (by omega)
    have hf : OSBetween (a (i+1)) (a (i+2)) N (v (i+1)) C P :=
      (hbetween (i+1) hiB).filter hma (hab.trans hbN) Q
    exact reference_between_resc hma hab hbN P Q hf

end
end Kolmogorov.PointToSet
