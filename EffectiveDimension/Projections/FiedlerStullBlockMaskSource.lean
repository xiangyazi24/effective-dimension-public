/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Optimal.MaskedPointSupply
import EffectiveDimension.Optimal.EpochMaskCount
import EffectiveDimension.Optimal.DilutionDimensions
import EffectiveDimension.Distance.PinnedTheorem28Limit
import EffectiveDimension.Euclidean.PointChainTranslation
import EffectiveDimension.Euclidean.PointChainComparison
import EffectiveDimension.Kakeya.SegmentGeometry
import EffectiveDimension.Kakeya.FiniteConditionTransfer
import EffectiveDimension.Distance.PinnedIntervals

/-! # Fiedler–Stull Proposition 38: aligned source masks -/

namespace Kolmogorov.PointToSet

open Filter
open scoped Topology ENNReal Computability

/-- Width of a digit block in the dyadic stages for Proposition 38. -/
def fs38StageWidth (L j : ℕ) : ℕ := 2 ^ (L+j)

/-- Initial precision of a stage for Proposition 38. -/
def fs38StageStart (M L j : ℕ) : ℕ := 2 ^ (M+L+1+j)

/-- The first-coordinate mask for the aligned digit blocks of Proposition 38. -/
def fs38SourceMaskX (M L n : ℕ) : Bool :=
  let q := n.log2
  let h := 2 ^ (q-M-1)
  let k := h / 2 ^ L
  let w := h / 2
  let p := n - 2 ^ q
  decide (M+L+1 ≤ q) &&
    (cond (decide (p / h < 2^M)) (decide (p % h < w+k))
      (decide (p % h < w-2*k)))

/-- The second-coordinate mask for the aligned digit blocks of Proposition 38. -/
def fs38SourceMaskY (M L n : ℕ) : Bool :=
  let q := n.log2
  let h := 2 ^ (q-M-1)
  let k := h / 2 ^ L
  let p := n - 2 ^ q
  (decide (M+L+1 ≤ q) && decide (p / h < 2^M)) && decide (p % h < k)

/-- Number of retained source digits in the two coordinates for Proposition 38. -/
def fs38SourceCount (M L r : ℕ) : ℕ :=
  maskOnCount (fs38SourceMaskX M L) r + maskOnCount (fs38SourceMaskY M L) r

/-- Each stage consists of two equal collections of blocks for Proposition 38. -/
theorem fs38StageStart_eq (M L j : ℕ) :
    fs38StageStart M L j = 2 * 2^M * fs38StageWidth L j := by
  unfold fs38StageStart fs38StageWidth
  rw [show M+L+1+j = (1+M)+(L+j) by omega, pow_add, pow_add]
  norm_num

/-- Consecutive stages double in length in Proposition 38. -/
theorem fs38StageStart_succ (M L j : ℕ) :
    fs38StageStart M L (j+1) = 2 * fs38StageStart M L j := by
  unfold fs38StageStart
  rw [show M+L+1+(j+1) = (M+L+1+j)+1 by omega, pow_succ]
  omega

private theorem fs38_stage_log2 (M L j i b : ℕ)
    (hi : i < 2*2^M) (hb : b < fs38StageWidth L j) :
    (fs38StageStart M L j + i*fs38StageWidth L j+b).log2 = M+L+1+j := by
  let S := fs38StageStart M L j
  let h := fs38StageWidth L j
  have hs : S = 2 * 2^M * h := fs38StageStart_eq M L j
  have hpos : 0 < h := by unfold h fs38StageWidth; positivity
  have hloc : i*h+b < S := by
    have hmul := Nat.mul_le_mul_right h (show i+1 ≤ 2*2^M by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hlo : S ≤ S+i*h+b := by omega
  have hne : S+i*h+b ≠ 0 := by unfold S fs38StageStart; positivity
  change (S+i*h+b).log2 = M+L+1+j
  apply le_antisymm
  · have hhi : S+i*h+b < fs38StageStart M L (j+1) := by
      rw [fs38StageStart_succ]
      change S+i*h+b < 2*S
      omega
    have hh := (Nat.log2_lt hne).2 hhi
    change (S+i*h+b).log2 < M+L+1+(j+1) at hh
    omega
  · exact (Nat.le_log2 hne).2 hlo

/-- Both source masks inside a block have the advertised retained widths
in the counterexample to Proposition 38. -/
theorem fs38SourceMask_block (M L j i b : ℕ)
    (hi : i < 2*2^M) (hb : b < fs38StageWidth L j) :
    let h := fs38StageWidth L j
    let k := h / 2^L
    let w := h / 2
    let n := fs38StageStart M L j + i*h+b
    fs38SourceMaskX M L n = decide (b < (if i < 2^M then w+k else w-2*k)) ∧
    fs38SourceMaskY M L n = decide (b < (if i < 2^M then k else 0)) := by
  dsimp only
  let h := fs38StageWidth L j
  let S := fs38StageStart M L j
  have hq := fs38_stage_log2 M L j i b hi hb
  have hpos : 0 < h := by unfold h fs38StageWidth; positivity
  have hhexp : (2:ℕ) ^ ((M+L+1+j)-M-1) = h := by
    unfold h fs38StageWidth
    congr 1
    omega
  have hp : S+i*h+b - 2^(M+L+1+j) = i*h+b := by
    change S+i*h+b-S = i*h+b
    omega
  have hd : (i*h+b)/h = i := by
    rw [Nat.mul_comm i h, Nat.mul_add_div hpos, Nat.div_eq_of_lt hb, Nat.add_zero]
  have hm : (i*h+b)%h = b := by
    rw [Nat.mul_comm i h, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  change fs38SourceMaskX M L (S+i*h+b) = _ ∧
    fs38SourceMaskY M L (S+i*h+b) = _
  unfold fs38SourceMaskX fs38SourceMaskY
  change (decide (M+L+1 ≤ (S+i*h+b).log2) && _) = _ ∧
    ((decide (M+L+1 ≤ (S+i*h+b).log2) && _) && _) = _
  rw [show (S+i*h+b).log2 = M+L+1+j from hq, hhexp, hp, hd, hm]
  by_cases hin : i < 2^M <;> simp [hin,h]

private theorem fs38SourceMaskX_primrec (M L : ℕ) : Primrec (fs38SourceMaskX M L) := by
  have hlog : Primrec Nat.log2 := Kolmogorov.NatLog.nat_log2_primrec
  have hpow : Primrec (fun n : ℕ => 2^n) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id
  have hh : Primrec (fun n : ℕ => 2^(n.log2-M-1)) :=
    hpow.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hlog (Primrec.const M))
      (Primrec.const 1))
  have hk : Primrec (fun n : ℕ => 2^(n.log2-M-1) / 2^L) :=
    Primrec.nat_div.comp hh (Primrec.const (2^L))
  have hw : Primrec (fun n : ℕ => 2^(n.log2-M-1) / 2) :=
    Primrec.nat_div.comp hh (Primrec.const 2)
  have hp : Primrec (fun n : ℕ => n-2^n.log2) :=
    Primrec.nat_sub.comp Primrec.id (hpow.comp hlog)
  have hb := Primrec.nat_mod.comp hp hh
  have hi := (Primrec.nat_lt.comp (Primrec.nat_div.comp hp hh) (Primrec.const (2^M))).decide
  have ha := (Primrec.nat_le.comp (Primrec.const (M+L+1)) hlog).decide
  have h1 := (Primrec.nat_lt.comp hb (Primrec.nat_add.comp hw hk)).decide
  have h2 := (Primrec.nat_lt.comp hb (Primrec.nat_sub.comp hw
    (Primrec.nat_mul.comp (Primrec.const 2) hk))).decide
  exact Primrec.and.comp ha (Primrec.cond hi h1 h2)

private theorem fs38SourceMaskY_primrec (M L : ℕ) : Primrec (fs38SourceMaskY M L) := by
  have hlog : Primrec Nat.log2 := Kolmogorov.NatLog.nat_log2_primrec
  have hpow : Primrec (fun n : ℕ => 2^n) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id
  have hh : Primrec (fun n : ℕ => 2^(n.log2-M-1)) :=
    hpow.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hlog (Primrec.const M))
      (Primrec.const 1))
  have hk : Primrec (fun n : ℕ => 2^(n.log2-M-1) / 2^L) :=
    Primrec.nat_div.comp hh (Primrec.const (2^L))
  have hp : Primrec (fun n : ℕ => n-2^n.log2) :=
    Primrec.nat_sub.comp Primrec.id (hpow.comp hlog)
  have hb := Primrec.nat_mod.comp hp hh
  have hi := (Primrec.nat_lt.comp (Primrec.nat_div.comp hp hh) (Primrec.const (2^M))).decide
  have ha := (Primrec.nat_le.comp (Primrec.const (M+L+1)) hlog).decide
  have h1 := (Primrec.nat_lt.comp hb hk).decide
  exact Primrec.and.comp (Primrec.and.comp ha hi) h1

private theorem fs38_maskCount_block {m : ℕ → Bool} {s h c : ℕ}
    (hm : ∀ b < h, m (s+b) = decide (b<c)) :
    ∀ b ≤ h, maskOnCount m (s+b) = maskOnCount m s + min b c := by
  intro b
  induction b with
  | zero => simp
  | succ b ih =>
    intro hb
    have hlt : b < h := by omega
    have hprev := ih (by omega)
    rw [show s+(b+1) = (s+b)+1 by omega, maskOnCount_succ, hprev, hm b hlt]
    by_cases hbc : b < c
    · rw [min_eq_left (show b≤c by omega),min_eq_left (show b+1≤c by omega)]
      simp [hbc, Nat.add_assoc]
    · rw [min_eq_right (show c≤b by omega),min_eq_right (show c≤b+1 by omega)]
      simp [hbc]

/-- Local count formula for source digits of an aligned block, Proposition 38. -/
theorem fs38SourceCount_block (M L j i b : ℕ)
    (hi : i < 2*2^M) (hb : b ≤ fs38StageWidth L j) :
    let h := fs38StageWidth L j
    let k := h / 2^L
    let w := h / 2
    let s := fs38StageStart M L j+i*h
    fs38SourceCount M L (s+b) = fs38SourceCount M L s +
      min b (if i < 2^M then w+k else w-2*k) +
      min b (if i < 2^M then k else 0) := by
  dsimp only
  unfold fs38SourceCount
  rw [fs38_maskCount_block (fun a ha => (fs38SourceMask_block M L j i a hi ha).1) b hb,
    fs38_maskCount_block (fun a ha => (fs38SourceMask_block M L j i a hi ha).2) b hb]
  omega

/-- Block width arithmetic for the aligned masks of Proposition 38. -/
theorem fs38_width_facts (L j : ℕ) (hL : 3 ≤ L) :
    let h := fs38StageWidth L j
    let k := h/2^L
    let w := h/2
    h = 2*w ∧ h = 2^L*k ∧ 4*k ≤ w := by
  dsimp only
  let h := fs38StageWidth L j
  have hfac : h = 2^L*2^j := by unfold h fs38StageWidth; rw [pow_add]
  have hk : h / 2^L = 2^j := by
    rw [hfac, Nat.mul_div_cancel_left _ (by positivity)]
  have hLfac : (2:ℕ)^L = 2 * 2^(L-1) := by
    calc
      2^L = 2^(1+(L-1)) := by congr 1; omega
      _ = _ := by rw [pow_add]; norm_num
  have hwfac : h = 2*(2^(L-1)*2^j) := by
    rw [hfac, hLfac]
    ring
  have hw : h/2 = 2^(L-1)*2^j := by rw [hwfac, Nat.mul_div_cancel_left _ (by norm_num)]
  have h4 : 4 ≤ (2:ℕ)^(L-1) := by
    exact (show 4 = (2:ℕ)^2 by norm_num).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  change h=2*(h/2) ∧ h=2^L*(h/2^L) ∧ 4*(h/2^L) ≤ h/2
  rw [hk, hw]
  refine ⟨by rw [hwfac], hfac, ?_⟩
  exact Nat.mul_le_mul_right _ h4

/-- The deleted block width grows dyadically in the construction for Proposition 38. -/
theorem fs38StageWidth_div (L j : ℕ) :
    fs38StageWidth L j / 2^L = 2^j := by
  unfold fs38StageWidth
  rw [pow_add, Nat.mul_div_cancel_left _ (by positivity)]

/-- Stage precisions are unbounded in the construction for Proposition 38. -/
theorem fs38StageStart_ge_index (M L j : ℕ) : j ≤ fs38StageStart M L j := by
  unfold fs38StageStart
  exact (show j≤M+L+1+j by omega).trans (Nat.lt_two_pow_self).le

private theorem fs38_count_high (M L j : ℕ) (hL : 3 ≤ L) :
    ∀ i ≤ 2^M,
    let h := fs38StageWidth L j
    let S := fs38StageStart M L j
    let k := h/2^L
    let w := h/2
    fs38SourceCount M L (S+i*h) = fs38SourceCount M L S+i*(w+2*k) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    dsimp only
    let h := fs38StageWidth L j
    let S := fs38StageStart M L j
    let k := h/2^L
    let w := h/2
    obtain ⟨hh, _, hk⟩ := fs38_width_facts L j hL
    change h=2*w at hh
    change 4*k≤w at hk
    have hin : i < (2:ℕ)^M := by omega
    have hlocal := fs38SourceCount_block M L j i h (by omega) le_rfl
    change fs38SourceCount M L ((S+i*h)+h) =
      fs38SourceCount M L (S+i*h) + min h (if i<2^M then w+k else w-2*k) +
      min h (if i<2^M then k else 0) at hlocal
    simp only [ite_eq_left hin, min_eq_right (show w+k ≤ h by omega),
      min_eq_right (show k ≤ h by omega)] at hlocal
    have hprev := ih (by omega)
    change fs38SourceCount M L (S+i*h) = fs38SourceCount M L S+i*(w+2*k) at hprev
    change fs38SourceCount M L (S+(i+1)*h) = fs38SourceCount M L S+(i+1)*(w+2*k)
    rw [show S+(i+1)*h=(S+i*h)+h by ring, hlocal, hprev]
    ring

private theorem fs38_count_low (M L j : ℕ) (hL : 3 ≤ L) :
    ∀ i ≤ 2^M,
    let h := fs38StageWidth L j
    let S := fs38StageStart M L j
    let k := h/2^L
    let w := h/2
    fs38SourceCount M L (S+(2^M+i)*h) =
      fs38SourceCount M L S+2^M*(w+2*k)+i*(w-2*k) := by
  intro i
  induction i with
  | zero =>
    intro _
    simpa using fs38_count_high M L j hL (2^M) le_rfl
  | succ i ih =>
    intro hi
    dsimp only
    let h := fs38StageWidth L j
    let S := fs38StageStart M L j
    let k := h/2^L
    let w := h/2
    let m : ℕ := 2^M
    obtain ⟨hh, _, _⟩ := fs38_width_facts L j hL
    change h=2*w at hh
    have hin : ¬ m+i < m := by omega
    have hi' : m+i<2*2^M := by change m+i<2*m; change i+1≤m at hi; omega
    have hlocal := fs38SourceCount_block M L j (m+i) h hi' le_rfl
    change fs38SourceCount M L ((S+(m+i)*h)+h) =
      fs38SourceCount M L (S+(m+i)*h) +
      min h (if m+i<m then w+k else w-2*k) +
      min h (if m+i<m then k else 0) at hlocal
    simp only [ite_eq_right hin, min_eq_right (show w-2*k ≤ h by omega), min_eq_right (Nat.zero_le _), add_zero] at hlocal
    have hprev := ih (by omega)
    change fs38SourceCount M L (S+(m+i)*h) =
      fs38SourceCount M L S+m*(w+2*k)+i*(w-2*k) at hprev
    change fs38SourceCount M L (S+(m+(i+1))*h) =
      fs38SourceCount M L S+m*(w+2*k)+(i+1)*(w-2*k)
    rw [show S+(m+(i+1))*h=(S+(m+i)*h)+h by ring, hlocal, hprev]
    ring

private theorem fs38_count_initial (M L : ℕ) :
    fs38SourceCount M L (fs38StageStart M L 0) = 0 := by
  have hfalse (n : ℕ) (hn : n < fs38StageStart M L 0) :
      fs38SourceMaskX M L n = false ∧ fs38SourceMaskY M L n = false := by
    have hq : n.log2 < M+L+1 := by
      by_cases hn0 : n=0
      · subst n; simp
      · exact (Nat.log2_lt hn0).2 (by simpa [fs38StageStart] using hn)
    simp [fs38SourceMaskX, fs38SourceMaskY, show ¬ M+L+1≤n.log2 by omega]
  unfold fs38SourceCount
  have hX := fs38_maskCount_block (s := 0) (h := fs38StageStart M L 0) (c := 0)
    (m := fs38SourceMaskX M L) (fun b hb => by simpa using (hfalse b hb).1)
    (fs38StageStart M L 0) le_rfl
  have hY := fs38_maskCount_block (s := 0) (h := fs38StageStart M L 0) (c := 0)
    (m := fs38SourceMaskY M L) (fun b hb => by simpa using (hfalse b hb).2)
    (fs38StageStart M L 0) le_rfl
  have hZ (m : ℕ→Bool) : maskOnCount m 0=0 := by simp [maskOnCount]
  simp only [Nat.zero_add, min_eq_right (Nat.zero_le _), hZ, add_zero] at hX hY
  omega

/-- At the stage endpoints the total count has exact slope one half,
in the aligned-mask construction for Proposition 38. -/
theorem fs38SourceCount_stage (M L j : ℕ) (hL : 3 ≤ L) :
    (fs38SourceCount M L (fs38StageStart M L j):ℝ) =
      ((fs38StageStart M L j:ℝ) - fs38StageStart M L 0)/2 := by
  induction j with
  | zero => rw [fs38_count_initial]; simp
  | succ j ih =>
    let h := fs38StageWidth L j
    let S := fs38StageStart M L j
    let k := h / 2^L
    let w := h / 2
    let m : ℕ := 2^M
    obtain ⟨hh, _, hk⟩ := fs38_width_facts L j hL
    change h=2*w at hh
    change 4*k≤w at hk
    have hs : S=2*m*h := fs38StageStart_eq M L j
    have hlow := fs38_count_low M L j hL m le_rfl
    change fs38SourceCount M L (S+(m+m)*h) =
      fs38SourceCount M L S+m*(w+2*k)+m*(w-2*k) at hlow
    have heq : S+(m+m)*h=2*S := by rw [hs]; ring
    rw [heq] at hlow
    rw [fs38StageStart_succ]
    have hlowR := congrArg (fun n : ℕ => (n:ℝ)) hlow
    push_cast [Nat.cast_sub (show 2*k≤w by omega)] at hlowR
    have hSR : (S:ℝ)=2*(m:ℝ)*h := by exact_mod_cast hs
    have hhR : (h:ℝ)=2*(w:ℝ) := by exact_mod_cast hh
    change (fs38SourceCount M L (2*S):ℝ) = (((2*S:ℕ):ℝ)-(fs38StageStart M L 0:ℝ))/2
    push_cast
    change (fs38SourceCount M L S:ℝ) = ((S:ℝ)-fs38StageStart M L 0)/2 at ih
    linarith only [hlowR,ih,hSR,show (m:ℝ)*h=2*(m:ℝ)*w by rw [hhR]; ring]

/-- Away from the finite initial segment, the aligned masks for Proposition 38
stay in a narrow strip above slope one half. -/
theorem fs38SourceCount_strip (M L r : ℕ) (hL : 3 ≤ L)
    (hr : fs38StageStart M L 0 ≤ r) :
    let d := (1/2 : ℝ)
    let γ := (1:ℝ)/2^L + (1:ℝ)/2^M
    let c := (fs38StageStart M L 0 : ℝ)/2
    d*r-c ≤ (fs38SourceCount M L r:ℝ) ∧
    (fs38SourceCount M L r:ℝ) ≤ (d+γ)*r := by
  dsimp only
  let j := r.log2-(M+L+1)
  let S := fs38StageStart M L j
  let h := fs38StageWidth L j
  let k := h/2^L
  let w := h/2
  let m : ℕ := 2^M
  let i := (r-S)/h
  let b := (r-S)%h
  have hr0 : r ≠ 0 := by
    have hinit : 0 < fs38StageStart M L 0 := by unfold fs38StageStart; positivity
    omega
  have hq := (Nat.le_log2 hr0).2 (show 2^(M+L+1) ≤ r by
    simpa [fs38StageStart] using hr)
  have hq' : M+L+1+j = r.log2 := by unfold j; omega
  have hsle : S ≤ r := (Nat.le_log2 hr0).1 (by omega)
  have hslt : r < 2*S := by
    rw [← fs38StageStart_succ M L j]
    exact (Nat.log2_lt hr0).1 (by omega)
  have hs := fs38StageStart_eq M L j
  change S=2*m*h at hs
  have hpos : 0 < h := by unfold h fs38StageWidth; positivity
  have hi : i<2*m := (Nat.div_lt_iff_lt_mul hpos).2 (by rw [← hs]; omega)
  have hb : b<h := Nat.mod_lt _ hpos
  have hdecomp : r=S+i*h+b := by
    have hmod := Nat.mod_add_div (r-S) h
    change b+h*i=r-S at hmod
    rw [mul_comm h i] at hmod
    omega
  obtain ⟨hh, hk, hkw⟩ := fs38_width_facts L j hL
  change h=2*w at hh
  change h=2^L*k at hk
  change 4*k≤w at hkw
  have hstage := fs38SourceCount_stage M L j hL
  change (fs38SourceCount M L S:ℝ) = ((S:ℝ)-fs38StageStart M L 0)/2 at hstage
  have hsR : (S:ℝ)=2*(m:ℝ)*h := by exact_mod_cast hs
  have hhR : (h:ℝ)=2*(w:ℝ) := by exact_mod_cast hh
  have hkR : (h:ℝ)=2^L*(k:ℝ) := by exact_mod_cast hk
  have hrR : (r:ℝ)=(S:ℝ)+(i:ℝ)*h+b := by exact_mod_cast hdecomp
  have hrSR : (S:ℝ) ≤ r := by exact_mod_cast hsle
  have hbR : (b:ℝ) ≤ h := by exact_mod_cast hb.le
  have hmR : (m:ℝ)=2^M := by unfold m; push_cast; rfl
  have hmax : 2*(m:ℝ)*k+2*h = ((1:ℝ)/2^L+1/2^M)*(S:ℝ) := by
    rw [hsR]
    have h2L : (2:ℝ)^L ≠ 0 := by positivity
    rw [← hmR]
    have hm0 : (m:ℝ) ≠ 0 := by unfold m; positivity
    field_simp [h2L,hm0]
    rw [hkR]
    ring
  have hmul : ((1:ℝ)/2^L+1/2^M)*(S:ℝ) ≤ ((1:ℝ)/2^L+1/2^M)*r :=
    mul_le_mul_of_nonneg_left hrSR (by positivity)
  have hinit : (0:ℝ) ≤ fs38StageStart M L 0 := Nat.cast_nonneg _
  have hlocal := fs38SourceCount_block M L j i b hi hb.le
  change fs38SourceCount M L (S+i*h+b) = fs38SourceCount M L (S+i*h)+
    min b (if i<m then w+k else w-2*k)+min b (if i<m then k else 0) at hlocal
  rw [← hdecomp] at hlocal
  rw [show (1/2:ℝ)*r = r/2 by ring]
  by_cases hin : i<m
  · have hhigh := fs38_count_high M L j hL i hin.le
    change fs38SourceCount M L (S+i*h)=fs38SourceCount M L S+i*(w+2*k) at hhigh
    rw [ite_eq_left hin, ite_eq_left hin, hhigh] at hlocal
    have hN : (fs38SourceCount M L r:ℝ) =
      (fs38SourceCount M L S:ℝ)+(i:ℝ)*(w+2*(k:ℝ))+
      (min b (w+k):ℕ)+(min b k:ℕ) := by exact_mod_cast hlocal
    push_cast at hN
    have h1 : (b:ℝ)/2 ≤ min (b:ℝ) ((w:ℝ)+k) := by
      apply le_min
      · linarith only [Nat.cast_nonneg (α:=ℝ) b]
      · linarith only [hbR,hhR,Nat.cast_nonneg (α:=ℝ) k]
    have h2 : min (b:ℝ) ((w:ℝ)+k) ≤ b := min_le_left _ _
    have h3 : min (b:ℝ) k ≤ b := min_le_left _ _
    have h3' : 0 ≤ min (b:ℝ) k := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hiR : (i:ℝ) ≤ m := by exact_mod_cast hin.le
    have hiah : (i:ℝ)*h=2*(i:ℝ)*w := by rw [hhR]; ring
    have hki := mul_le_mul_of_nonneg_right hiR (Nat.cast_nonneg (α:=ℝ) k)
    constructor
    · linarith only [hN,hstage,hrR,hiah,h1,h3',show 0≤(i:ℝ)*k by positivity]
    · linarith only [hN,hstage,hrR,hiah,h2,h3,hki,hmax,hmul,hinit,hbR,
        Nat.cast_nonneg (α:=ℝ) b]
  · let a := i-m
    have hia : i=m+a := by unfold a; omega
    have ham : a<m := by omega
    have hlow := fs38_count_low M L j hL a ham.le
    rw [ite_eq_right hin, ite_eq_right hin, min_eq_right (Nat.zero_le _), add_zero, hia] at hlocal
    change fs38SourceCount M L (S+(m+a)*h)=
      fs38SourceCount M L S+m*(w+2*k)+a*(w-2*k) at hlow
    rw [hlow] at hlocal
    have hN0 := congrArg (fun n : ℕ => (n:ℝ)) hlocal
    push_cast [Nat.cast_sub (show 2*k≤w by omega)] at hN0
    have hN : (fs38SourceCount M L r:ℝ) =
      (fs38SourceCount M L S:ℝ)+(m:ℝ)*(w+2*(k:ℝ))+
      (a:ℝ)*(w-2*(k:ℝ))+min (b:ℝ) ((w:ℝ)-2*k) := hN0
    have h1 : (b:ℝ)/2-2*k ≤ min (b:ℝ) ((w:ℝ)-2*k) := by
      apply le_min
      · linarith only [Nat.cast_nonneg (α:=ℝ) b,Nat.cast_nonneg (α:=ℝ) k]
      · linarith only [hbR,hhR]
    have h2 : min (b:ℝ) ((w:ℝ)-2*k) ≤ b := min_le_left _ _
    have haR : (a:ℝ)+1 ≤ m := by exact_mod_cast (show a+1≤m by omega)
    have hiR : (i:ℝ)=m+a := by exact_mod_cast hia
    rw [hiR] at hrR
    have hiah : ((m:ℝ)+a)*h=2*(m:ℝ)*w+2*(a:ℝ)*w := by rw [hhR]; ring
    have hka := mul_le_mul_of_nonneg_right haR (Nat.cast_nonneg (α:=ℝ) k)
    constructor
    · linarith only [hN,hstage,hrR,hiah,h1,hka]
    · linarith only [hN,hstage,hrR,hiah,h2,hmax,hmul,hinit,hbR,
        show 0≤(a:ℝ)*k by positivity,Nat.cast_nonneg (α:=ℝ) b]

private theorem fs38_log_nonneg (r : ℕ) : 0 ≤ Real.logb 2 ((r:ℝ)+2) :=
  Real.logb_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α:=ℝ) r])

private theorem fs38_masked_scalar (A B : Set ℕ) (m : ℕ → Bool) (hm : Primrec m) :
    ∃ u : ℕ → Bool, HasCanonicalBinaryExpansion u ∧
      ∃ D : ℝ, 0 ≤ D ∧
      ∀ r, eucPrecision A (binaryReal (maskedBits m u)) r ≤
          maskOnCount m r+D*Real.logb 2 ((r:ℝ)+2)+D ∧
        (maskOnCount m r:ℝ)-D*Real.logb 2 ((r:ℝ)+2)-D ≤
          eucPrecision B (binaryReal (maskedBits m u)) r := by
  obtain ⟨y,hy0,hy1,Cy,hCy0,hCy⟩ := exists_relative_prefix_random B
  let mk : ℕ → ℕ → Bool := fun _ n => m n
  have hmk : Primrec (fun z : ℕ × ℕ => mk z.1 z.2) := hm.comp Primrec.snd
  obtain ⟨Cu,hCu0,hCu⟩ := masked_precision_upper A mk hmk
  obtain ⟨Cl,hCl0,hCl⟩ := masked_precision_lower B mk hmk
  have hw := signedBinaryBit_canonical (y 0)
  have hwr := binaryReal_signedBinaryBit (y 0) hy0 hy1
  have hyone : euclideanOne (y 0) = y := by
    ext i
    have : i=0 := Subsingleton.elim _ _
    subst i
    simp [euclideanOne]
  refine ⟨signedBinaryBit (y 0),hw,2*Cu+Cy+2*Cl,by positivity,fun r => ?_⟩
  have hu := hCu m (signedBinaryBit (y 0)) 0 r hw (fun _ _ => rfl)
  have hl := hCl m (signedBinaryBit (y 0)) 0 r hw (fun _ _ => rfl)
  rw [hwr,hyone] at hl
  have hlog' : Real.logb 2 (((0:ℕ):ℝ)+2)=1 := by
    simp only [Nat.cast_zero,zero_add,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
  rw [hlog'] at hu hl
  have hr := hCy r
  have hcnt := maskOnCount_add_maskOffCount m r
  have hcR : (maskOnCount m r:ℝ)+maskOffCount m r=r := by exact_mod_cast hcnt
  have h1 := mul_nonneg hCu0 (fs38_log_nonneg r)
  have h2 := mul_nonneg hCl0 (fs38_log_nonneg r)
  have h3 := mul_nonneg hCy0 (fs38_log_nonneg r)
  unfold eucPrecision
  constructor <;> linarith only [hu,hl,hr,hcR,h1,h2,h3,hCu0,hCl0,hCy0]

/-- A plane point supported on the aligned source masks of Proposition 38
has the total retained digit count as its complexity profile. -/
theorem fs38_source_profile (A : Set ℕ) (M L : ℕ) :
    ∃ u v : ℕ → Bool, HasCanonicalBinaryExpansion u ∧
      HasCanonicalBinaryExpansion v ∧ ∃ D : ℝ, 0 ≤ D ∧
      let x := kakeyaPlanePoint (binaryReal (maskedBits (fs38SourceMaskX M L) u))
        (binaryReal (maskedBits (fs38SourceMaskY M L) v))
      ∀ r, |pinnedDistancePrecisionProfile A x r-(fs38SourceCount M L r:ℝ)| ≤
        D*Real.logb 2 ((r:ℝ)+2)+D := by
  obtain ⟨v,hv,Cv,hCv,hV⟩ := fs38_masked_scalar A A
    (fs38SourceMaskY M L) (fs38SourceMaskY_primrec M L)
  let b := binaryReal (maskedBits (fs38SourceMaskY M L) v)
  obtain ⟨u,hu,Cu,hCu,hU⟩ := fs38_masked_scalar A (oracleJoin A (pointOracle (euclideanOne b)))
    (fs38SourceMaskX M L) (fs38SourceMaskX_primrec M L)
  let a := binaryReal (maskedBits (fs38SourceMaskX M L) u)
  obtain ⟨c1,hc1⟩ := euclideanPointChain 1 1 (by decide) (by decide) A
    (euclideanOne a) (euclideanOne b)
  obtain ⟨C2,c2,hC2,hc2,h2⟩ := conditionalPrecisionComplexityNat_pointOracle_lower
    1 1 (by decide) (by decide) A (euclideanOne b)
  obtain ⟨cU,hcU⟩ := conditionalPrecisionComplexityNat_le_precisionComplexityNat 1 1
    (by decide) (by decide) A
  refine ⟨u,v,hu,hv,Cu+Cv+C2+c2+|c1|+cU+18,by positivity,fun r => ?_⟩
  let x : PlanePoint := kakeyaPlanePoint a b
  have ha := hU r
  have hb := hV r
  change eucPrecision A a r ≤ _ ∧ _ ≤ eucPrecision (oracleJoin A (pointOracle (euclideanOne b))) a r at ha
  change eucPrecision A b r ≤ _ ∧ _ ≤ eucPrecision A b r at hb
  unfold eucPrecision at ha hb
  have hlow := (hc1 r).2
  have hup := (hc1 r).1
  change (precisionComplexityNat (euclideanPresentation 1) A (euclideanOne b)
        (dyadicRadius r):ℝ)+
      (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide) A
        (euclideanOne a) (euclideanOne b) r r:ℝ) ≤
      pinnedDistancePrecisionProfile A x r+18*Real.logb 2 ((r:ℝ)+2)+c1 at hlow
  change pinnedDistancePrecisionProfile A x r ≤
      (precisionComplexityNat (euclideanPresentation 1) A (euclideanOne b)
        (dyadicRadius r):ℝ)+
      (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide) A
        (euclideanOne a) (euclideanOne b) r r:ℝ)+18*Real.logb 2 ((r:ℝ)+2)+c1 at hup
  have hpo := h2 (euclideanOne a) r
  have huc : (conditionalPrecisionComplexityNat 1 1 (by decide) (by decide) A
        (euclideanOne a) (euclideanOne b) r r:ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) A (euclideanOne a)
        (dyadicRadius r):ℝ)+cU := by exact_mod_cast hcU _ _ r
  let Z := Real.logb 2 ((r:ℝ)+2)
  have hz : 0 ≤ Z := fs38_log_nonneg r
  have hcU0 : (0:ℝ) ≤ cU := Nat.cast_nonneg _
  change |pinnedDistancePrecisionProfile A x r-(fs38SourceCount M L r:ℝ)| ≤
    (Cu+Cv+C2+c2+|c1|+cU+18)*Z+(Cu+Cv+C2+c2+|c1|+cU+18)
  have heq : (fs38SourceCount M L r:ℝ) =
      (maskOnCount (fs38SourceMaskX M L) r:ℝ)+
        maskOnCount (fs38SourceMaskY M L) r := by unfold fs38SourceCount; push_cast; rfl
  rw [heq,abs_le]
  dsimp only [Z] at *
  constructor <;> nlinarith only [ha.1,ha.2,hb.1,hb.2,hpo,huc,hlow,hup,
    hCu,hCv,hC2,hc2,hcU0,le_abs_self c1,mul_nonneg hCu hz,mul_nonneg hCv hz,
    mul_nonneg hC2 hz,mul_nonneg hc2 hz,mul_nonneg (abs_nonneg c1) hz,mul_nonneg hcU0 hz]

/-- The near-regular dimension and complexity profile of the aligned source
for Proposition 38, relative to every prescribed base oracle. -/
theorem fs38_source (A : Set ℕ) (M L : ℕ) (hL : 3 ≤ L) :
    ∃ u v : ℕ → Bool, HasCanonicalBinaryExpansion u ∧
      HasCanonicalBinaryExpansion v ∧ ∃ D : ℝ, 0 ≤ D ∧
      let x := kakeyaPlanePoint (binaryReal (maskedBits (fs38SourceMaskX M L) u))
        (binaryReal (maskedBits (fs38SourceMaskY M L) v))
      (∀ r, |pinnedDistancePrecisionProfile A x r-(fs38SourceCount M L r:ℝ)| ≤
        D*Real.logb 2 ((r:ℝ)+2)+D) ∧
      (staticPointDimensions (euclideanPresentation 2) A x).1=ENNReal.ofReal (1/2) ∧
      (staticPointDimensions (euclideanPresentation 2) A x).2 ≤
        ENNReal.ofReal (1/2+1/(2:ℝ)^L+1/(2:ℝ)^M) := by
  obtain ⟨u,v,hu,hv,D,hD,hK⟩ := fs38_source_profile A M L
  let x := kakeyaPlanePoint (binaryReal (maskedBits (fs38SourceMaskX M L) u))
    (binaryReal (maskedBits (fs38SourceMaskY M L) v))
  let d : ℝ := 1/2
  let b : ℝ := d+1/(2:ℝ)^L+1/(2:ℝ)^M
  let c : ℝ := (fs38StageStart M L 0:ℝ)/2
  have hc : 0 ≤ c := by unfold c; positivity
  have hs : ∀ j, j ≤ fs38StageStart M L j := fun j => by
    unfold fs38StageStart
    exact (show j≤M+L+1+j by omega).trans (Nat.lt_two_pow_self).le
  have hErr (ε : ℝ) (hε : 0<ε) : ∀ᶠ r : ℕ in atTop,
      D*Real.logb 2 ((r:ℝ)+2)+D+c≤ε*r := by
    have hdc := dilution_logError_eventually (D+c) ε hε
    filter_upwards [hdc] with r hr
    have hz := mul_nonneg hc (fs38_log_nonneg r)
    linarith only [hr,hz]
  have hlo (ε : ℝ) (hε : 0<ε) : ∀ᶠ r : ℕ in atTop,
      (d-ε)*r ≤ pinnedDistancePrecisionProfile A x r := by
    filter_upwards [eventually_ge_atTop (fs38StageStart M L 0),hErr ε hε] with r hr herr
    have hcnt := (fs38SourceCount_strip M L r hL hr).1
    have hk := (abs_le.mp (hK r)).1
    dsimp only [d,c] at *
    change -(D*Real.logb 2 ((r:ℝ)+2)+D) ≤ pinnedDistancePrecisionProfile A x r - _ at hk
    linarith only [hcnt,hk,herr]
  have hupp (ε : ℝ) (hε : 0<ε) : ∀ᶠ r : ℕ in atTop,
      pinnedDistancePrecisionProfile A x r ≤ (b+ε)*r := by
    filter_upwards [eventually_ge_atTop (fs38StageStart M L 0),hErr ε hε] with r hr herr
    have hcnt := (fs38SourceCount_strip M L r hL hr).2
    have hk := (abs_le.mp (hK r)).2
    dsimp only [b,d] at *
    change pinnedDistancePrecisionProfile A x r - _ ≤ _ at hk
    linarith only [hcnt,hk,herr,hc]
  refine ⟨u,v,hu,hv,D,hD,hK,?_,?_⟩
  · change (staticPointDimensions (euclideanPresentation 2) A x).1=ENNReal.ofReal d
    apply le_antisymm
    · apply ennreal_le_ofReal_of_forall_add (by unfold d; norm_num)
      intro ε hε
      apply lowerDimension_le_of_precisionDyadic_frequently_le
      apply frequently_atTop.mpr
      intro N
      obtain ⟨R,hR⟩ := eventually_atTop.1 (hErr ε hε)
      let r := fs38StageStart M L (max N R)
      have hrN : N≤r := (le_max_left _ _).trans (hs _)
      have hrR : R≤r := (le_max_right _ _).trans (hs _)
      refine ⟨r,hrN,?_⟩
      have hcnt := fs38SourceCount_stage M L (max N R) hL
      change (fs38SourceCount M L r:ℝ)=((r:ℝ)-fs38StageStart M L 0)/2 at hcnt
      have hk := (abs_le.mp (hK r)).2
      have herr := hR r hrR
      change pinnedDistancePrecisionProfile A x r ≤ (d+ε)*(r:ℝ)
      change pinnedDistancePrecisionProfile A x r - _ ≤ _ at hk
      dsimp only [c,d] at *
      linarith only [hcnt,hk,herr,hc]
    · exact pinnedDyadicLowerDimension_of_eventual _ A x d
        (fun ε hε => eventually_atTop.1 (hlo ε hε))
  · change (staticPointDimensions (euclideanPresentation 2) A x).2 ≤ ENNReal.ofReal b
    apply ennreal_le_ofReal_of_forall_add (by unfold b d; positivity)
    intro ε hε
    exact upperDimension_le_of_precisionDyadic_eventually_le _ A x (b+ε) (hupp ε hε)

end Kolmogorov.PointToSet
