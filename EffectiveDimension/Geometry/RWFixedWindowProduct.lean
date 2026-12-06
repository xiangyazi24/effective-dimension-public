/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Geometry.RWFixedWindowTail
import EffectiveDimension.Geometry.RWFixedWindowSplit

namespace Kolmogorov.PointToSet
noncomputable section
open Finset
open scoped BigOperators

private theorem fw_loss_one_le (N : ℕ) : 1 ≤ fwSplitLoss N := by
  unfold fwSplitLoss
  have hx : (1 : ℝ) ≤ (N : ℝ) + 2 := by
    have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    linarith only [hn]
  calc
    1 = ((N : ℝ) + 2)^0 := by simp
    _ ≤ ((N : ℝ) + 2)^100 := pow_le_pow_right₀ hx (by decide)

private theorem fw_loss_monotone {n N : ℕ} (hn : n ≤ N) :
    fwSplitLoss n ≤ fwSplitLoss N := by
  unfold fwSplitLoss
  have h : (n : ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
  have hsum : (n : ℝ) + 2 ≤ (N : ℝ) + 2 := by
    linarith only [h]
  exact pow_le_pow_left₀ hn0 hsum 100

private theorem fw_nice_mono_const {n M : ℕ} {s C D : ℝ}
    {P T : Finset DyadicCellAddress} (h : OSNice n s C M P T)
    (hCD : C ≤ D) : OSNice n s D M P T := by
  intro p hp
  obtain ⟨F, hFT, hnc, hc, hg⟩ := h p hp
  exact ⟨F, hFT, hnc.mono_const hCD, hc, hg⟩

-- Cross-multiplied composition of the two-scale and tail ratio bounds.
-- Only the intermediate fibre size needs to be cancelled.
private theorem fw_ratio_mul
    {l k x y z p q m m₀ m₁ : ℝ}
    (hx : 0 ≤ x) (hm : 0 ≤ m) (hk : 0 ≤ k) (hq : 0 ≤ q)
    (hm₁ : 0 < m₁)
    (hsplit : x * y * m ≤ l * z * m₀ * m₁)
    (htail : m₁ * p ≤ k * y * q) :
    m * (x * p) ≤ l * k * z * (m₀ * q) := by
  have h : m * (x * p) * m₁ ≤
      (l * k * z * (m₀ * q)) * m₁ := calc
    _ = (m₁ * p) * (x * m) := by ring
    _ ≤ (k * y * q) * (x * m) :=
      mul_le_mul_of_nonneg_right htail (mul_nonneg hx hm)
    _ = (x * y * m) * (k * q) := by ring
    _ ≤ (l * z * m₀ * m₁) * (k * q) :=
      mul_le_mul_of_nonneg_right hsplit (mul_nonneg hk hq)
    _ = _ := by ring
  exact le_of_mul_le_mul_right h hm₁

/-- A dense subset of an exactly uniform reference tree admits one nonempty
local nice configuration with positive fibre size for each prescribed block,
at the resolution of that block. Writing `L = fwSplitLoss N`, the local
normalized point and tube concentration constants are bounded by
`CR * R * L ^ B` and `CT * L ^ B`, respectively. The product of the local
tube-to-fibre ratios is at most `L ^ B` times the original ratio.

The proof recursively selects an occupied reference child and transports
its original reference subtree. The conclusion records only the indexed
local configurations and their bounds, not the chosen ancestor path or
geometric compatibility relations between the configurations.

This is the recursive consequence of Orponen–Shmerkin, Proposition 5.2
(arXiv:2106.03338v3), underlying Ren–Wang, Proposition 6.7, used in the
fixed-window argument for Csörnyei–Stull, arXiv:2508.18228v4,
Theorem 3.7, equation (14). -/
theorem fw_multiscale_product
    {B N M : ℕ} (hB : 0 < B) (hM : 0 < M)
    (a Bf : ℕ → ℕ) (v : ℕ → ℝ)
    (ha : Monotone a) (ha0 : a 0 = 0) (haB : a B = N)
    (hstep : ∀ i < B, a i < a (i+1))
    (hv : ∀ i < B, 0 ≤ v i ∧ v i ≤ 2)
    {s CT CR R : ℝ} (hs : s ≤ 1)
    (hCT : 1 ≤ CT) (hCR : 1 ≤ CR) (hR : 1 ≤ R)
    (U V T : Finset DyadicCellAddress)
    (hne : U.Nonempty) (hunit : ∀ p ∈ U, OSUnitCell N p)
    (hsub : V ⊆ U) (hd : (U.card : ℝ) ≤ R * V.card)
    (hU : OSUniformOn a Bf 0 B N U)
    (hbetween : ∀ i < B, OSBetween (a i) (a (i+1)) N (v i) CR U)
    (hT : OSNice N s CT M V T) :
    ∃ (Pi Ti : ℕ → Finset DyadicCellAddress) (Mi : ℕ → ℕ),
      (∀ i < B,
        (Pi i).Nonempty ∧ 0 < Mi i ∧
        (∀ p ∈ Pi i, OSUnitCell (a (i+1)-a i) p) ∧
        IsDyadicNonconcentrated (a (i+1)-a i) (v i)
          (CR * R * fwSplitLoss N ^ B) (Pi i) ∧
        OSNice (a (i+1)-a i) s (CT * fwSplitLoss N ^ B)
          (Mi i) (Pi i) (Ti i)) ∧
      (M : ℝ) * (∏ i ∈ range B, ((Ti i).card : ℝ)) ≤
        fwSplitLoss N ^ B * (T.card : ℝ) *
          (∏ i ∈ range B, (Mi i : ℝ)) := by
  classical
  induction B generalizing N M a Bf v s CT CR R U V T with
  | zero => omega
  | succ b ih =>
    have hCT0 : 0 ≤ CT := zero_le_one.trans hCT
    have hCR0 : 0 ≤ CR := zero_le_one.trans hCR
    have hR0 : 0 ≤ R := zero_le_one.trans hR
    let L := fwSplitLoss N
    have hL : 1 ≤ L := fw_loss_one_le N
    have hL0 : 0 ≤ L := zero_le_one.trans hL
    by_cases hb : b = 0
    · subst b
      -- The last block uses the current configuration, without a split.
      have hN : a 1 = N := haB
      have hVne : V.Nonempty := by
        by_contra hvne
        have hz : V.card = 0 :=
          Nat.eq_zero_of_not_pos (fun h => hvne (card_pos.mp h))
        rw [hz, Nat.cast_zero, mul_zero] at hd
        have hp : (0 : ℝ) < U.card := by exact_mod_cast hne.card_pos
        exact (not_le_of_gt hp) hd
      have hfirst : OSBetween 0 N N (v 0) CR U := by
        have h := hbetween 0 (by omega)
        change OSBetween (a 0) (a 1) N (v 0) CR U at h
        rwa [ha0, hN] at h
      have hncU : IsDyadicNonconcentrated N (v 0) CR U := by
        have h := fw_reference_root_nonconc (le_refl N) hne hunit
          (hv 0 (by omega)).1 hCR0 hfirst
        have hid : osAnc N N = id := funext (fun p => osAnc_self N p)
        rw [hid] at h
        simpa using h
      have hncV : IsDyadicNonconcentrated N (v 0) (CR * R * L) V :=
        (hncU.of_subset hsub hVne hd).mono_const (by
          calc
            R * CR = CR * R := mul_comm _ _
            _ ≤ CR * R * L := le_mul_of_one_le_right
              (mul_nonneg hCR0 hR0) hL)
      have hNiceV : OSNice N s (CT * L) M V T :=
        fw_nice_mono_const hT (le_mul_of_one_le_right hCT0 hL)
      refine ⟨fun _ => V, fun _ => T, fun _ => M, ?_, ?_⟩
      · intro i hi
        have hi0 : i = 0 := by omega
        subst i
        change V.Nonempty ∧ 0 < M ∧
          (∀ p ∈ V, OSUnitCell (a 1-a 0) p) ∧
          IsDyadicNonconcentrated (a 1-a 0) (v 0)
            (CR * R * L ^ 1) V ∧
          OSNice (a 1-a 0) s (CT * L ^ 1) M V T
        rw [hN, ha0, Nat.sub_zero, pow_one]
        exact ⟨hVne, hM, fun p hp => hunit p (hsub hp), hncV, hNiceV⟩
      · change (M : ℝ) * (∏ _i ∈ range 1, (T.card : ℝ)) ≤
          L ^ 1 * (T.card : ℝ) * (∏ _i ∈ range 1, (M : ℝ))
        rw [Finset.prod_range_one, Finset.prod_range_one, pow_one]
        calc
          (M : ℝ) * T.card = (T.card : ℝ) * M := by ring
          _ ≤ L * ((T.card : ℝ) * M) :=
            le_mul_of_one_le_left (by positivity) hL
          _ = _ := by ring
    · have hbpos : 0 < b := Nat.pos_of_ne_zero hb
      let m := a 1
      have hm : 0 < m := by
        have h := hstep 0 (by omega)
        rw [ha0] at h
        exact h
      have hmN : m < N := calc
        m < a 2 := hstep 1 (by omega)
        _ ≤ N := by
          rw [← haB]
          exact ha (by omega)
      -- Prune by density in the original reference children, then split.
      have hmass := fw_reference_equal_first_mass hB a Bf ha haB hne hU
      obtain ⟨Q, P0, T0, V1, T1, M0, M1, hPsub, hQ, hVsub, hVne,
          hPunit, -, hM0, hM1, hdP, hdV, hNice0, hNice1, hsplit⟩ :=
        fw_dense_incidence_split hm hmN hM hs hCT hR
          U V T hne hunit hsub hd hmass hT
      have hPne : P0.Nonempty := ⟨Q, hQ⟩
      have hfirst : OSBetween 0 m N (v 0) CR U := by
        have h := hbetween 0 (by omega)
        change OSBetween (a 0) m N (v 0) CR U at h
        rwa [ha0] at h
      have hnc0 := (fw_reference_root_nonconc hmN.le hne hunit
        (hv 0 (by omega)).1 hCR0 hfirst).of_subset hPsub hPne hdP
      have hLpow : L ≤ L ^ (b+1) := calc
        L = L^1 := by rw [pow_one]
        _ ≤ L ^ (b+1) := pow_le_pow_right₀ hL (by omega)
      have hnc0' : IsDyadicNonconcentrated m (v 0)
          (CR * R * L^(b+1)) P0 :=
        hnc0.mono_const (by
          calc
            (R * L) * CR = (CR * R) * L := by ring
            _ ≤ (CR * R) * L^(b+1) :=
              mul_le_mul_of_nonneg_left hLpow (mul_nonneg hCR0 hR0))
      have hNice0' : OSNice m s (CT * L^(b+1)) M0 P0 T0 :=
        fw_nice_mono_const hNice0 (mul_le_mul_of_nonneg_left hLpow hCT0)
      -- Transport the original reference subtree, rather than replacing
      -- it by the refined fine family V1.
      let W := fwReferenceChild m N U Q
      let a' : ℕ → ℕ := fun i => a (i+1)-m
      let Bf' : ℕ → ℕ := fun i => Bf (i+1)
      let v' : ℕ → ℝ := fun i => v (i+1)
      obtain ⟨hWne, hWunit, hWU, hWbetween⟩ :=
        fw_reference_tail (B := b+1) (N := N) (by omega)
          a Bf v ha ha0 haB hstep hunit hU hbetween (hPsub hQ)
      have ha' : Monotone a' := by
        intro i j hij
        change a (i+1)-m ≤ a (j+1)-m
        exact Nat.sub_le_sub_right (ha (Nat.add_le_add_right hij 1)) m
      have ha0' : a' 0 = 0 := Nat.sub_self m
      have haB' : a' b = N-m := by
        change a (b+1)-m = N-m
        rw [haB]
      have hstep' : ∀ i < b, a' i < a' (i+1) := by
        intro i hi
        change a (i+1)-m < a (i+1+1)-m
        have h := hstep (i+1) (by omega)
        have hmi : m ≤ a (i+1) := ha (by omega)
        omega
      have hv' : ∀ i < b, 0 ≤ v' i ∧ v' i ≤ 2 :=
        fun i hi => hv (i+1) (by omega)
      have hCT' : 1 ≤ CT * L :=
        hCT.trans (le_mul_of_one_le_right hCT0 hL)
      have hR' : 1 ≤ R * L :=
        hR.trans (le_mul_of_one_le_right hR0 hL)
      have hWU' : OSUniformOn a' Bf' 0 b (N-m) W := by
        simpa only [Nat.add_sub_cancel] using hWU
      have hWbetween' : ∀ i < b,
          OSBetween (a' i) (a' (i+1)) (N-m) (v' i) CR W := by
        intro i hi
        exact hWbetween i (by omega)
      obtain ⟨Pj, Tj, Mj, hlocal, htail⟩ :=
        ih (N := N-m) (M := M1) (a := a') (Bf := Bf') (v := v')
          (s := s) (CT := CT * L) (CR := CR) (R := R * L)
          (U := W) (V := V1) (T := T1)
          hbpos hM1 ha' ha0' haB' hstep' hv' hs hCT' hCR hR'
          hWne hWunit hVsub hdV hWU' hWbetween' hNice1
      -- The smaller remaining resolution never has a larger split loss.
      have hsmall0 : 0 ≤ fwSplitLoss (N-m) :=
        zero_le_one.trans (fw_loss_one_le _)
      have hpow : fwSplitLoss (N-m)^b ≤ L^b :=
        pow_le_pow_left₀ hsmall0 (fw_loss_monotone (Nat.sub_le N m)) b
      have hpointConst :
          CR * (R * L) * fwSplitLoss (N-m)^b ≤ CR * R * L^(b+1) := calc
        _ ≤ CR * (R * L) * L^b :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hCR0 (mul_nonneg hR0 hL0))
        _ = _ := by rw [pow_succ]; ring
      have htubeConst :
          CT * L * fwSplitLoss (N-m)^b ≤ CT * L^(b+1) := calc
        _ ≤ CT * L * L^b :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hCT0 hL0)
        _ = _ := by rw [pow_succ]; ring
      let Pi : ℕ → Finset DyadicCellAddress := fun
        | 0 => P0
        | i+1 => Pj i
      let Ti : ℕ → Finset DyadicCellAddress := fun
        | 0 => T0
        | i+1 => Tj i
      let Mi : ℕ → ℕ := fun
        | 0 => M0
        | i+1 => Mj i
      refine ⟨Pi, Ti, Mi, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
          change P0.Nonempty ∧ 0 < M0 ∧
            (∀ p ∈ P0, OSUnitCell (a 1-a 0) p) ∧
            IsDyadicNonconcentrated (a 1-a 0) (v 0)
              (CR * R * L^(b+1)) P0 ∧
            OSNice (a 1-a 0) s (CT * L^(b+1)) M0 P0 T0
          rw [ha0, Nat.sub_zero]
          exact ⟨hPne, hM0, hPunit, hnc0', hNice0'⟩
        | succ i =>
          have hi' : i < b := by omega
          obtain ⟨hne', hM', hu', hc', ht'⟩ := hlocal i hi'
          have hgap : a' (i+1)-a' i = a (i+1+1)-a (i+1) := by
            change (a (i+1+1)-m)-(a (i+1)-m) =
              a (i+1+1)-a (i+1)
            have hmi : m ≤ a (i+1) := ha (by omega)
            have hinc : a (i+1) ≤ a (i+1+1) := ha (by omega)
            omega
          rw [hgap] at hu' hc' ht'
          change (Pj i).Nonempty ∧ 0 < Mj i ∧
            (∀ p ∈ Pj i, OSUnitCell (a (i+1+1)-a (i+1)) p) ∧
            IsDyadicNonconcentrated (a (i+1+1)-a (i+1)) (v (i+1))
              (CR * R * L^(b+1)) (Pj i) ∧
            OSNice (a (i+1+1)-a (i+1)) s (CT * L^(b+1))
              (Mj i) (Pj i) (Tj i)
          exact ⟨hne', hM', hu', hc'.mono_const hpointConst,
            fw_nice_mono_const ht' htubeConst⟩
      · have hTiProd :
            (∏ i ∈ range (b+1), ((Ti i).card : ℝ)) =
              (T0.card : ℝ) * (∏ i ∈ range b, ((Tj i).card : ℝ)) := by
          rw [Finset.prod_range_succ']
          exact mul_comm _ _
        have hMiProd :
            (∏ i ∈ range (b+1), (Mi i : ℝ)) =
              (M0 : ℝ) * (∏ i ∈ range b, (Mj i : ℝ)) := by
          rw [Finset.prod_range_succ']
          exact mul_comm _ _
        rw [hTiProd, hMiProd]
        have hq0 : 0 ≤ (∏ i ∈ range b, (Mj i : ℝ)) :=
          Finset.prod_nonneg (fun i _ => Nat.cast_nonneg (Mj i))
        have htail' :
            (M1 : ℝ) * (∏ i ∈ range b, ((Tj i).card : ℝ)) ≤
              L^b * (T1.card : ℝ) * (∏ i ∈ range b, (Mj i : ℝ)) :=
          htail.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)) hq0)
        have hM1r : (0 : ℝ) < M1 := by exact_mod_cast hM1
        have hprod := fw_ratio_mul (Nat.cast_nonneg T0.card) (Nat.cast_nonneg M)
          (pow_nonneg hL0 b) hq0 hM1r hsplit htail'
        change (M : ℝ) * ((T0.card : ℝ) *
            (∏ i ∈ range b, ((Tj i).card : ℝ))) ≤
          L^(b+1) * (T.card : ℝ) *
            ((M0 : ℝ) * (∏ i ∈ range b, (Mj i : ℝ)))
        calc
          _ ≤ L * L^b * (T.card : ℝ) *
              ((M0 : ℝ) * (∏ i ∈ range b, (Mj i : ℝ))) := hprod
          _ = _ := by rw [pow_succ]; ring

end
end Kolmogorov.PointToSet
