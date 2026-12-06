/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.OSProjFrame

/-!
# Orponen–Shmerkin 2301.10199, Remark 4.3 and Lemma 4.6 in cell form

Source: T. Orponen, P. Shmerkin, arXiv:2301.10199, Remark 4.3, Lemma 4.6 and the renormalisation step
of the proof of Theorem 4.21 (text l. 1111–1120, 1144–1150, 1340–1366).

Fix levels `j ≤ b ≤ n` and a level-`(b - j)` cell `B` (side `R = 2^{j-b}`). The renormalisation
`osRenP n b j B P` takes the level-`b` cells of `P` and translates them by `-2^j B`; read at level `j`,
the cell `B` becomes the unit cell and level-`b` cells become level-`j` cells, so the map is the
homothety `T_B` of Remark 4.3. The weight `osRenW t n b j B P w` of a renormalised cell is
`R^{-t}` times the weight of the level-`b` cell it comes from.
* `OSFrostW.renorm`, `OSRegW.renorm` (Remark 4.3): Frostman and regularity constants are kept.
* `osMult_le_renorm` (Lemma 4.6): multiplicities at `[2^{-b}, 2^{j-b}]` of width `ω` become multiplicities of width `ω + 1` at
  `[2^{-j}, 1]`; the width grows from `3` to `4` when the slope moves by at most `2^{-j}`.
* `osUnitMass_renorm_ge`: the renormalised unit cell carries `R^{-t}` times the weight of `B`.
-/

namespace Kolmogorov.PointToSet

noncomputable section

open Finset

/-- The translation `2^j B`. -/
def osShift (j : ℕ) (B : ℤ × ℤ) : ℤ × ℤ := ((2 : ℤ) ^ j * B.1, (2 : ℤ) ^ j * B.2)

/-- The renormalised cells: level-`b` cells of `P` translated by `-2^j B`. -/
def osRenP (n b j : ℕ) (B : ℤ × ℤ) (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (P.image (osAnc b n)).image fun q => q - osShift j B

/-- The renormalised weight `R^{-t} w(Q)`, `R = 2^{j-b}`. -/
def osRenW (t : ℝ) (n b j : ℕ) (B : ℤ × ℤ) (P : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) (q : ℤ × ℤ) : ℝ :=
  (2 : ℝ) ^ (t * ((b - j : ℕ) : ℝ)) * ∑ p ∈ P.filter (fun p => osAnc b n p = q + osShift j B), w p

theorem osAnc_sub_osShift {a j : ℕ} (ha : a ≤ j) (B q : ℤ × ℤ) :
    osAnc a j (q - osShift j B) = osAnc a j q - osShift a B := by
  have e : (2 : ℤ) ^ j = 2 ^ a * 2 ^ (j - a) := by rw [← pow_add]; congr 1; omega
  have hne : (2 : ℤ) ^ (j - a) ≠ 0 := by positivity
  simp only [osAnc_eq, osShift, Prod.fst_sub, Prod.snd_sub, Prod.ext_iff, Prod.mk_sub_mk]
  constructor
  · rw [e, show q.1 - 2 ^ a * 2 ^ (j - a) * B.1 = q.1 + (-(2 ^ a * B.1)) * 2 ^ (j - a) by ring,
      Int.add_mul_ediv_right _ _ hne]; ring
  · rw [e, show q.2 - 2 ^ a * 2 ^ (j - a) * B.2 = q.2 + (-(2 ^ a * B.2)) * 2 ^ (j - a) by ring,
      Int.add_mul_ediv_right _ _ hne]; ring

theorem osAnc_osAnc_renorm {a j b n : ℕ} (ha : a ≤ j) (hjb : j ≤ b) (hbn : b ≤ n) (p : ℤ × ℤ) :
    osAnc a j (osAnc b n p) = osAnc (a + (b - j)) n p := by
  simp only [osAnc_eq]
  have e : n - (a + (b - j)) = (n - b) + (j - a) := by omega
  rw [e, pow_add, Int.ediv_ediv_of_nonneg (by positivity), Int.ediv_ediv_of_nonneg (by positivity)]

/-- The renormalised cell of `p`. -/
theorem osAnc_renorm_cell {a j b n : ℕ} (ha : a ≤ j) (hjb : j ≤ b) (hbn : b ≤ n) (B p : ℤ × ℤ) :
    osAnc a j (osAnc b n p - osShift j B) = osAnc (a + (b - j)) n p - osShift a B := by
  rw [osAnc_sub_osShift ha, osAnc_osAnc_renorm ha hjb hbn]

theorem osInWin_sub (c q x : ℤ × ℤ) (j : ℕ) : osInWin c j (q - x) ↔ osInWin (c + x) j q := by
  simp only [osInWin, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  rw [show q.1 - x.1 - c.1 = q.1 - (c.1 + x.1) by ring,
    show q.2 - x.2 - c.2 = q.2 - (c.2 + x.2) by ring]

theorem osRenW_nonneg {t : ℝ} {n b j : ℕ} {B : ℤ × ℤ} {P : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ}
    (hw : ∀ p, 0 ≤ w p) (q : ℤ × ℤ) : 0 ≤ osRenW t n b j B P w q :=
  mul_nonneg (by positivity) (sum_nonneg fun p _ => hw p)

/-- Sums of renormalised weights are sums of the original weights. -/
theorem sum_osRenW {t : ℝ} {n b j : ℕ} {B : ℤ × ℤ} {P : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ}
    (φ : ℤ × ℤ → Prop) [DecidablePred φ] :
    ∑ q ∈ (osRenP n b j B P).filter φ, osRenW t n b j B P w q =
      (2 : ℝ) ^ (t * ((b - j : ℕ) : ℝ)) *
        ∑ p ∈ P.filter (fun p => φ (osAnc b n p - osShift j B)), w p := by
  classical
  simp only [osRenW]
  rw [← mul_sum]
  congr 1
  set g : ℤ × ℤ → ℤ × ℤ := fun p => osAnc b n p - osShift j B
  have hmaps : ∀ p ∈ P.filter (fun p => φ (g p)), g p ∈ (osRenP n b j B P).filter φ := by
    intro p hp
    rw [mem_filter] at hp ⊢
    exact ⟨mem_image.2 ⟨osAnc b n p, mem_image_of_mem _ hp.1, rfl⟩, hp.2⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun q hq => ?_
  rw [mem_filter] at hq
  congr 1
  ext p
  simp only [mem_filter, g]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨⟨hp, ?_⟩, ?_⟩
    · rw [show osAnc b n p - osShift j B = q by rw [h]; abel]; exact hq.2
    · rw [h]; abel
  · rintro ⟨⟨hp, -⟩, h⟩
    exact ⟨hp, by rw [← h]; abel⟩

/-- **Remark 4.3**: renormalised weights are Frostman with the same constant. -/
theorem OSFrostW.renorm {n b j : ℕ} (hjb : j ≤ b) (hbn : b ≤ n) {t C : ℝ} {P : Finset (ℤ × ℤ)}
    {w : ℤ × ℤ → ℝ} (h : OSFrostW n t C P w) (B : ℤ × ℤ) :
    OSFrostW j t C (osRenP n b j B P) (osRenW t n b j B P w) := by
  classical
  refine ⟨osRenW_nonneg h.1, fun a ha c j' => ?_⟩
  rw [osWinMass, sum_osRenW]
  have e : (P.filter fun p => osInWin c j' (osAnc a j (osAnc b n p - osShift j B))) =
      P.filter fun p => osInWin (c + osShift a B) j' (osAnc (a + (b - j)) n p) := by
    refine filter_congr fun p _ => ?_
    rw [osAnc_renorm_cell ha hjb hbn, osInWin_sub]
  rw [e]
  have h1 := h.2 (a + (b - j)) (by omega) (c + osShift a B) j'
  rw [osWinMass] at h1
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (t * ((b - j : ℕ) : ℝ)) := by positivity
  calc (2 : ℝ) ^ (t * ((b - j : ℕ) : ℝ)) * _ ≤
      (2 : ℝ) ^ (t * ((b - j : ℕ) : ℝ)) * (C * (2 : ℝ) ^ (t * ((j' : ℝ) - ((a + (b - j) : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_left h1 hpos.le
    _ = C * (2 : ℝ) ^ (t * ((b - j : ℕ) : ℝ) + t * ((j' : ℝ) - ((a + (b - j) : ℕ) : ℝ))) := by
        rw [Real.rpow_add (by norm_num)]; ring
    _ = C * (2 : ℝ) ^ (t * ((j' : ℝ) - a)) := by congr 2; push_cast; ring

theorem image_osAnc_osRenP {a j b n : ℕ} (ha : a ≤ j) (hjb : j ≤ b) (hbn : b ≤ n) (B : ℤ × ℤ)
    (P : Finset (ℤ × ℤ)) :
    (osRenP n b j B P).image (osAnc a j) =
      (P.image (osAnc (a + (b - j)) n)).image fun q => q - osShift a B := by
  classical
  simp only [osRenP, image_image]
  refine image_congr fun p _ => ?_
  simp only [Function.comp_apply]
  exact osAnc_renorm_cell ha hjb hbn B p

/-- **Remark 4.3**: renormalised cells are regular with the same constant. -/
theorem OSRegW.renorm {n b j : ℕ} (hjb : j ≤ b) (hbn : b ≤ n) {t C : ℝ} {P : Finset (ℤ × ℤ)}
    (h : OSRegW n t C P) (B : ℤ × ℤ) : OSRegW j t C (osRenP n b j B P) := by
  classical
  intro a ha c j'
  refine le_trans ?_ (h (a + (b - j)) (by omega) (c + osShift a B) j')
  rw [osWin, osWin, image_osAnc_osRenP ha hjb hbn]
  have : ((P.image (osAnc (a + (b - j)) n)).image fun q => q - osShift a B).filter (osInWin c j') =
      (((P.image (osAnc (a + (b - j)) n)).filter (osInWin (c + osShift a B) j')).image
        fun q => q - osShift a B) := by
    rw [filter_image]
    congr 1
    exact filter_congr fun q _ => osInWin_sub c q _ j'
  rw [this]
  exact_mod_cast card_image_le

/-- **Lemma 4.6**: multiplicity transfers to the renormalised configuration. -/
theorem osMult_le_renorm {ω : ℝ} {n b j : ℕ} {l l' : ℝ}
    (hl : |l - l'| ≤ (2 : ℝ) ^ (-(j : ℝ))) (B : ℤ × ℤ) {P : Finset (ℤ × ℤ)} (p : ℤ × ℤ) :
    osMult ω n b j l P p ≤ osMult (ω + 1) j j j l' (osRenP n b j B P) (osAnc b n p - osShift j B) := by
  classical
  unfold osMult
  rw [osAnc_self]
  set c := osAnc b n p
  set x := osShift j B
  refine card_le_card_of_injOn (fun q => q - x) ?_ (fun q _ q' _ h => sub_left_injective h)
  intro q hq
  rw [coe_filter, Set.mem_ofPred_eq, osWin, mem_filter, mem_image] at hq
  obtain ⟨⟨⟨p', hp', rfl⟩, hwin⟩, hline⟩ := hq
  rw [coe_filter, Set.mem_ofPred_eq, osWin, image_osAnc_self, mem_filter]
  have hw1 : |(osAnc b n p').1 - c.1| ≤ 2 ^ j := hwin.1
  have hw2 : |(osAnc b n p').2 - c.2| ≤ 2 ^ j := hwin.2
  refine ⟨⟨mem_image.2 ⟨osAnc b n p', mem_image_of_mem _ hp', rfl⟩, ?_, ?_⟩, ?_⟩
  · simp only [Prod.fst_sub]; rw [show (osAnc b n p').1 - x.1 - (c.1 - x.1) =
      (osAnc b n p').1 - c.1 by ring]; exact hw1
  · simp only [Prod.snd_sub]; rw [show (osAnc b n p').2 - x.2 - (c.2 - x.2) =
      (osAnc b n p').2 - c.2 by ring]; exact hw2
  · have hl3 : |(((osAnc b n p').1 - c.1 : ℤ) : ℝ) + l * (((osAnc b n p').2 - c.2 : ℤ) : ℝ)| ≤ ω :=
      hline
    change |((((osAnc b n p' - x).1 - (c - x).1 : ℤ)) : ℝ) +
      l' * ((((osAnc b n p' - x).2 - (c - x).2 : ℤ)) : ℝ)| ≤ ω + 1
    simp only [Prod.fst_sub, Prod.snd_sub]
    rw [show (osAnc b n p').1 - x.1 - (c.1 - x.1) = (osAnc b n p').1 - c.1 by ring,
      show (osAnc b n p').2 - x.2 - (c.2 - x.2) = (osAnc b n p').2 - c.2 by ring]
    set d1 : ℝ := (((osAnc b n p').1 - c.1 : ℤ) : ℝ)
    set d2 : ℝ := (((osAnc b n p').2 - c.2 : ℤ) : ℝ)
    have hd2 : |d2| ≤ (2 : ℝ) ^ j := by
      simp only [d2]; rw [← Int.cast_abs]; exact_mod_cast hw2
    have hj : (2 : ℝ) ^ (-(j : ℝ)) * 2 ^ j = 1 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]
    have h2 : |(l' - l) * d2| ≤ 1 := by
      rw [abs_mul, abs_sub_comm]
      calc |l - l'| * |d2| ≤ (2 : ℝ) ^ (-(j : ℝ)) * 2 ^ j :=
            mul_le_mul hl hd2 (abs_nonneg _) (by positivity)
        _ = 1 := hj
    calc |d1 + l' * d2| = |(d1 + l * d2) + (l' - l) * d2| := by ring_nf
      _ ≤ |d1 + l * d2| + |(l' - l) * d2| := abs_add_le _ _
      _ ≤ ω + 1 := add_le_add hl3 h2

/-- The renormalised unit cell carries `R^{-t}` times the weight of `B`. -/
theorem osUnitMass_renorm_ge {n b j : ℕ} (hjb : j ≤ b) (hbn : b ≤ n) {t : ℝ} {P : Finset (ℤ × ℤ)}
    {w : ℤ × ℤ → ℝ} (hw : ∀ p, 0 ≤ w p) (B : ℤ × ℤ) {G : Finset (ℤ × ℤ)} (hGP : G ⊆ P)
    (hGB : ∀ p ∈ G, osAnc (b - j) n p = B) {S : Finset (ℤ × ℤ)}
    (hS : ∀ p ∈ G, osAnc b n p - osShift j B ∈ S) :
    (2 : ℝ) ^ (t * ((b - j : ℕ) : ℝ)) * ∑ p ∈ G, w p ≤ osUnitMass j S (osRenW t n b j B P w) := by
  classical
  set g : ℤ × ℤ → ℤ × ℤ := fun p => osAnc b n p - osShift j B
  have hunit : ∀ p ∈ G, osAnc 0 j (g p) = (0, 0) := fun p hp => by
    simp only [g]
    rw [osAnc_renorm_cell (Nat.zero_le j) hjb hbn, zero_add, hGB p hp]
    simp [osShift]; rfl
  have hsub : G.image g ⊆ S.filter fun q => osAnc 0 j q = (0, 0) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact mem_filter.2 ⟨hS p hp, hunit p hp⟩
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (t * ((b - j : ℕ) : ℝ)) := by positivity
  calc (2 : ℝ) ^ (t * ((b - j : ℕ) : ℝ)) * ∑ p ∈ G, w p
      = (2 : ℝ) ^ (t * ((b - j : ℕ) : ℝ)) *
          ∑ q ∈ G.image g, ∑ p ∈ G.filter (fun p => g p = q), w p := by
        rw [sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem g hp)]
    _ ≤ ∑ q ∈ G.image g, osRenW t n b j B P w q := by
        rw [mul_sum]
        refine sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ hpos
        refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => hw p
        intro p hp
        rw [mem_filter] at hp ⊢
        refine ⟨hGP hp.1, ?_⟩
        rw [← hp.2]; simp only [g]; abel
    _ ≤ osUnitMass j S (osRenW t n b j B P w) :=
        sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => osRenW_nonneg hw q

end

end Kolmogorov.PointToSet
