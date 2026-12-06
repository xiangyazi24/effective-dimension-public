/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Hamel.CantorSlice
import EffectiveDimension.Distance.PinnedMeasureRequestOracle
import EffectiveDimension.Distance.PinnedMeasureDyadicBudget
import EffectiveDimension.Distance.PinnedLemma36CircleNull
import EffectiveDimension.Distance.PinnedFrostmanWitness
import EffectiveDimension.Distance.FiedlerStullFullDimensionPairs
import EffectiveDimension.Projections.OptimalHausdorffProductRates
import EffectiveDimension.Projections.LutzStullSingleScaleChain
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Sparse radial distributions for Fiedler–Stull (2309.11701), Lemma 35
-/

namespace Kolmogorov.PointToSet

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Computability

noncomputable section

private def radiusBits (M : Set ℕ) (b : ℕ → Bool) (i : ℕ) : Bool :=
  if i ∈ M then b i else false

private def freeCount (M : Set ℕ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i => i ∈ M)).card

private def sparseRadiusMeasure (M : Set ℕ) : Measure ℝ :=
  Kolmogorov.uniformMeasure.map (fun b => binaryReal (radiusBits M b))

private theorem sparseRadiusMeasure_prob (M : Set ℕ) : IsProbabilityMeasure (sparseRadiusMeasure M) := by
  refine ⟨?_⟩
  unfold sparseRadiusMeasure
  have hm : Measurable (fun b => binaryReal (radiusBits M b)) :=
    (continuous_binaryReal_suppressed M).measurable
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ]
  exact measure_univ

private theorem sparseRadiusMeasure_support (M : Set ℕ) :
    sparseRadiusMeasure M (binaryImage M) = 1 := by
  unfold sparseRadiusMeasure
  have hm : Measurable (fun b => binaryReal (radiusBits M b)) :=
    (continuous_binaryReal_suppressed M).measurable
  rw [Measure.map_apply hm (isCompact_binaryImage M).isClosed.measurableSet]
  have hpre : (fun b : ℕ → Bool => binaryReal (radiusBits M b)) ⁻¹' binaryImage M = univ := by
    ext b
    simp only [mem_preimage, mem_univ, iff_true]
    exact (mem_binaryImage_iff M _).mpr ⟨b, rfl⟩
  rw [hpre]
  exact measure_univ

private theorem radiusBits_canonical (M : Set ℕ) (hM : ∀ n, ∃ i ≥ n, i ∉ M)
    (b : ℕ → Bool) : HasCanonicalBinaryExpansion (radiusBits M b) := by
  intro n
  obtain ⟨i,hi,hiM⟩ := hM n
  exact ⟨i,hi,by simp [radiusBits,hiM]⟩

private def radiusCell (n : ℕ) (j : ℤ) : Set ℝ :=
  Ico ((j : ℝ)*dyadicRadius n) (((j : ℝ)+1)*dyadicRadius n)

private theorem radiusCell_floor {n : ℕ} {j : ℤ} {x : ℝ}
    (hx : x ∈ radiusCell n j) : realDyadicFloor x n = (j : ℚ)/(2:ℚ)^n := by
  have hp : (0 : ℝ) < (2 : ℝ)^n := by positivity
  change (j:ℝ)*dyadicRadius n ≤ x ∧ x < ((j:ℝ)+1)*dyadicRadius n at hx
  unfold dyadicRadius at hx
  have hlo : (j : ℝ) ≤ x * (2:ℝ)^n := by
    simpa [inv_pow,mul_assoc,hp.ne'] using mul_le_mul_of_nonneg_right hx.1 hp.le
  have hhi : x * (2:ℝ)^n < (j:ℝ)+1 := by
    simpa [inv_pow,mul_assoc,hp.ne'] using mul_lt_mul_of_pos_right hx.2 hp
  have hf : ⌊x * (2:ℝ)^n⌋ = j := Int.floor_eq_iff.mpr ⟨hlo,hhi⟩
  simp only [realDyadicFloor,hf]

private theorem sparseRadiusMeasure_cell (M : Set ℕ)
    (hM : ∀ n, ∃ i ≥ n, i ∉ M) (n : ℕ) (j : ℤ) :
    sparseRadiusMeasure M (radiusCell n j) ≤ (2:ℝ≥0∞)⁻¹ ^ freeCount M n := by
  unfold sparseRadiusMeasure
  have hm : Measurable (fun b => binaryReal (radiusBits M b)) :=
    (continuous_binaryReal_suppressed M).measurable
  rw [Measure.map_apply hm (show MeasurableSet (radiusCell n j) from measurableSet_Ico)]
  by_cases hex : ∃ b, binaryReal (radiusBits M b) ∈ radiusCell n j
  · obtain ⟨b,hb⟩ := hex
    let S := (Finset.range n).filter (fun i => i ∈ M)
    have hsub : (fun u : ℕ → Bool => binaryReal (radiusBits M u)) ⁻¹' radiusCell n j ⊆
        Set.pi (S : Set ℕ) (fun i => {b i}) := by
      intro u hu i hi
      have hu' : binaryReal (radiusBits M u) ∈ radiusCell n j := hu
      have hq : Kolmogorov.bitsValue (binaryPrefix (radiusBits M u) n) =
          Kolmogorov.bitsValue (binaryPrefix (radiusBits M b) n) := by
        rw [← binaryReal_realDyadicFloor _ (radiusBits_canonical M hM u) n,
          ← binaryReal_realDyadicFloor _ (radiusBits_canonical M hM b) n,
          radiusCell_floor hu',radiusCell_floor hb]
      have hc : binaryPrefixToGridCode (binaryPrefix (radiusBits M u) n) =
          binaryPrefixToGridCode (binaryPrefix (radiusBits M b) n) := by
        unfold binaryPrefixToGridCode
        rw [hq]
      have hdu := binaryGridCodeToPrefix_value (binaryPrefix (radiusBits M u) n)
      have hdb := binaryGridCodeToPrefix_value (binaryPrefix (radiusBits M b) n)
      simp only [binaryPrefix_length] at hdu hdb
      have heq : binaryPrefix (radiusBits M u) n = binaryPrefix (radiusBits M b) n := by
        rw [← hdu,← hdb,hc]
      obtain ⟨hin,hiM⟩ := Finset.mem_filter.mp hi
      have hi' := Finset.mem_range.mp hin
      have he := congrArg (fun l : List Bool => l[i]?) heq
      change u i = b i
      simpa only [binaryPrefix,List.getElem?_map,List.getElem?_range hi',
        Option.map_some,Option.some.injEq,radiusBits,ite_eq_left hiM] using he
    exact (measure_mono hsub).trans_eq (uniformMeasure_finiteCoordinates S b)
  · have hpre : (fun u : ℕ → Bool => binaryReal (radiusBits M u)) ⁻¹' radiusCell n j = ∅ := by
      ext u
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      exact fun hu => hex ⟨u,hu⟩
    rw [hpre,measure_empty]
    exact bot_le

private theorem sparseRadiusMeasure_interval (M : Set ℕ)
    (hM : ∀ n, ∃ i ≥ n, i ∉ M) (n : ℕ) (a : ℝ) :
    sparseRadiusMeasure M (Icc a (a+4*dyadicRadius n)) ≤
      5 * (2:ℝ≥0∞)⁻¹ ^ freeCount M n := by
  let δ := dyadicRadius n
  let j : ℤ := ⌊a/δ⌋
  have hδ : 0 < δ := dyadicRadius_pos _
  have hjlo : (j:ℝ)*δ ≤ a := (le_div_iff₀ hδ).mp (Int.floor_le (a/δ))
  have hjhi : a < ((j:ℝ)+1)*δ := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (a/δ))
  have hsub : Icc a (a+4*δ) ⊆ ⋃ i : Fin 5, radiusCell n (j+i.val) := by
    intro x hx
    let k : ℤ := ⌊x/δ⌋
    have hklo : (k:ℝ)*δ ≤ x := (le_div_iff₀ hδ).mp (Int.floor_le (x/δ))
    have hkhi : x < ((k:ℝ)+1)*δ := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (x/δ))
    have hjk : j ≤ k := Int.floor_mono (div_le_div_of_nonneg_right hx.1 hδ.le)
    have hkj : k < j+5 := by
      by_contra! hh
      have hh' : (j:ℝ)+5 ≤ k := by exact_mod_cast hh
      have := mul_le_mul_of_nonneg_right hh' hδ.le
      nlinarith only [hx.2,hklo,hjhi,this]
    let i : Fin 5 := ⟨(k-j).toNat, by omega⟩
    refine mem_iUnion.mpr ⟨i,?_⟩
    have he : j+(i.val:ℤ)=k := by dsimp [i]; omega
    rw [he]
    exact ⟨hklo,hkhi⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  calc
    _ ≤ ∑' i : Fin 5, (2:ℝ≥0∞)⁻¹ ^ freeCount M n :=
      ENNReal.tsum_le_tsum fun i => sparseRadiusMeasure_cell M hM n _
    _ = _ := by simp [tsum_fintype]

private def forcedPosition (p : ℕ × Fin 32) : ℕ := 32 * 2^p.1 + p.2.val

private theorem forcedPosition_injective : Function.Injective forcedPosition := by
  intro p q h
  have he : 32*2^p.1+p.2.val = 32*2^q.1+q.2.val := h
  have hpow : (2:ℕ)^p.1 = 2^q.1 := by
    have hp := p.2.isLt
    have hq := q.2.isLt
    omega
  have hfst : p.1=q.1 := (Nat.pow_right_injective (by decide : 1 < 2)) hpow
  apply Prod.ext hfst
  apply Fin.ext
  omega

private def sparseRadiusMask : Set ℕ := (range forcedPosition)ᶜ

private theorem sparseRadiusMask_infinite_zeros (n : ℕ) :
    ∃ i ≥ n, i ∉ sparseRadiusMask := by
  refine ⟨forcedPosition (n,0), ?_, ?_⟩
  · have h := Nat.lt_two_pow_self (n:=n)
    dsimp [forcedPosition]
    omega
  · simp [sparseRadiusMask]

private theorem sparseCount_bounds (n : ℕ) :
    n ≤ freeCount sparseRadiusMask n + 32*(Nat.log 2 n+1) ∧
    freeCount sparseRadiusMask n + 32*(Nat.log 2 n-6) ≤ n := by
  let S := (Finset.range n).filter (fun i => i ∉ sparseRadiusMask)
  let Q (k : ℕ) := (Finset.range k).product (Finset.univ : Finset (Fin 32))
  let e : (ℕ × Fin 32) ↪ ℕ := ⟨forcedPosition,forcedPosition_injective⟩
  have hc (k : ℕ) : ((Q k).map e).card = 32*k := by simp [Q, Nat.mul_comm]
  have hsum : S.card + freeCount sparseRadiusMask n = n := by
    dsimp only [S,freeCount]
    rw [add_comm,Finset.card_filter_add_card_filter_not,Finset.card_range]
  have hu : S ⊆ (Q (Nat.log 2 n+1)).map e := by
    intro i hi
    obtain ⟨hin,hiM⟩ := Finset.mem_filter.mp hi
    obtain ⟨p,rfl⟩ : i ∈ range forcedPosition := by
      simpa [sparseRadiusMask] using hiM
    have hh : 32*2^p.1+p.2.val < n := Finset.mem_range.mp hin
    have hpow : 2^p.1 ≤ n := by omega
    have hl := Nat.le_log_of_pow_le (by norm_num : 1<2) hpow
    exact Finset.mem_map.mpr ⟨p,Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_univ _⟩,rfl⟩
  have hl : (Q (Nat.log 2 n-6)).map e ⊆ S := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hi
    have hk := Finset.mem_range.mp (Finset.mem_product.mp hp).1
    have hpow : 2^(p.1+6) ≤ n := (Nat.pow_le_pow_right (by norm_num) (show p.1+6 ≤ Nat.log 2 n by omega)).trans
      (Nat.pow_log_le_self 2 (by
        intro h; subst n; simp at hk))
    have hp2 := p.2.isLt
    have hpos : 0 < (2:ℕ)^p.1 := by positivity
    rw [pow_add] at hpow
    norm_num at hpow
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_,?_⟩
    · change forcedPosition p < n
      dsimp [forcedPosition]
      omega
    · change forcedPosition p ∉ sparseRadiusMask
      simp [sparseRadiusMask]
  have ha := Finset.card_le_card hu
  have hb := Finset.card_le_card hl
  rw [hc] at ha hb
  omega

private theorem radiusCover (M : Set ℕ) (n : ℕ) :
    ∃ N : ℕ, N ≤ 2 ^ freeCount M (n+2) ∧
      ∃ I : Fin N → ℕ, ∀ t ∈ binaryImage M, ∃ j,
        dist ((euclideanPresentation 1).ι (I j)) (euclideanOne (1+t)) < dyadicRadius n := by
  obtain ⟨N,hN,U,hU,hcover,_⟩ := binaryImage_level_cover M (n+2)
  choose a ha using hU
  have hex (j : Fin N) : ∃ i, dist ((euclideanPresentation 1).ι i)
      (euclideanOne (1+a j)) < dyadicRadius (n+2) := by
    obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp (euclideanPresentation 1).dense
      (euclideanOne (1+a j)) _ (dyadicRadius_pos _)
    exact ⟨i,by rwa [dist_comm]⟩
  choose I hI using hex
  refine ⟨N,hN,I,fun t ht => ?_⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover ht)
  rw [ha j] at hj
  have hj' : t ∈ Icc (a j) (a j + dyadicRadius (n+2)) := hj
  have hdist : dist (euclideanOne (1+a j)) (euclideanOne (1+t)) ≤ dyadicRadius (n+2) := by
    rw [euclideanOne_dist, Real.dist_eq, abs_of_nonpos (by linarith [hj'.1])]
    linarith [hj'.2]
  have hrad : dyadicRadius n = 4*dyadicRadius (n+2) := by
    unfold dyadicRadius
    rw [pow_add]
    ring
  have hpos := dyadicRadius_pos (n+2)
  have htri := dist_triangle ((euclideanPresentation 1).ι (I j))
    (euclideanOne (1+a j)) (euclideanOne (1+t))
  exact ⟨j,by linarith only [htri,hI j,hdist,hrad,hpos]⟩

private theorem radiusCodeOracle (M : Set ℕ) :
    ∃ A : Set ℕ, ∃ c : ℕ, ∀ n, ∀ t ∈ binaryImage M,
      precisionComplexityNat (euclideanPresentation 1) A
        (euclideanOne (1+t)) (dyadicRadius n) ≤ freeCount M (n+2)+pinnedMeasureScale n+c := by
  choose N hN I hI using radiusCover M
  obtain ⟨b,hb⟩ := ENNReal.exists_nat_gt pinnedMeasureScale_mass.ne
  have htotal : (∑' n, (2:ℝ≥0∞)⁻¹ ^ (pinnedMeasureScale n+b)) ≤ 1 := by
    have hpow : (∑' n, (2:ℝ≥0∞)⁻¹ ^ pinnedMeasureScale n) ≤ (2:ℝ≥0∞)^b :=
      hb.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=b)).le)
    simp_rw [pow_add,mul_comm _ ((2:ℝ≥0∞)⁻¹ ^ b)]
    rw [ENNReal.tsum_mul_left]
    calc
      _ ≤ (2:ℝ≥0∞)⁻¹ ^ b * (2:ℝ≥0∞)^b := mul_le_mul_right hpow _
      _ = 1 := by rw [←mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_pow]
  let len (n : ℕ) := freeCount M (n+2)+pinnedMeasureScale n+b
  let q (p : ℕ × ℕ) : Option (BitString × ℕ) :=
    if h : p.2 < N p.1 then some (natBits (I p.1 ⟨p.2,h⟩),len p.1) else none
  let req (i : ℕ) := q (Nat.unpair i)
  have hmass : oracleRequestMass req ≤ 1 := by
    unfold oracleRequestMass
    have heq : (∑' i, (req i).elim 0 (fun u => (2:ℝ≥0∞)⁻¹ ^ u.2)) =
        ∑' p : ℕ × ℕ, (q p).elim 0 (fun u => (2:ℝ≥0∞)⁻¹ ^ u.2) := by
      let e : ℕ ≃ ℕ × ℕ := Equiv.ofBijective Nat.unpair ⟨
        fun a b h => by simpa using congrArg (fun p => Nat.pair p.1 p.2) h,
        fun p => ⟨Nat.pair p.1 p.2,by simp⟩⟩
      exact Equiv.tsum_eq e (fun p => (q p).elim 0 (fun u => (2:ℝ≥0∞)⁻¹ ^ u.2))
    rw [heq,ENNReal.tsum_prod']
    refine (ENNReal.tsum_le_tsum fun n => ?_).trans htotal
    have hs : (∑' j : ℕ, (q (n,j)).elim 0 (fun u => (2:ℝ≥0∞)⁻¹ ^ u.2)) =
        (N n : ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ ^ len n := by
      simp only [q]
      rw [tsum_eq_sum (s := Finset.range (N n)) (fun j hj => by
        have h : ¬ j < N n := fun h => hj (Finset.mem_range.mpr h)
        simp [h])]
      rw [Finset.sum_congr rfl (g := fun _ => (2:ℝ≥0∞)⁻¹ ^ len n) (fun j hj => by
        simp [Finset.mem_range.mp hj])]
      simp
    rw [hs]
    have hN' : (N n : ℝ≥0∞) ≤ (2:ℝ≥0∞) ^ freeCount M (n+2) := by
      exact_mod_cast hN n
    calc
      _ ≤ (2:ℝ≥0∞) ^ freeCount M (n+2) * (2:ℝ≥0∞)⁻¹ ^ len n :=
        mul_le_mul_left hN' _
      _ = _ := by
        dsimp [len]
        rw [show freeCount M (n+2)+pinnedMeasureScale n+b =
          freeCount M (n+2)+(pinnedMeasureScale n+b) by omega,pow_add,←mul_assoc,
          ←mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_pow,one_mul]
  obtain ⟨A,_,c,hc⟩ := pinnedRequestOracle ∅ req hmass
  refine ⟨A,b+c,fun n t ht => ?_⟩
  obtain ⟨j,hj⟩ := hI n t ht
  have hq : req (Nat.pair n j.val) = some (natBits (I n j),len n) := by
    unfold req
    rw [Nat.unpair_pair]
    simp [q,j.isLt]
  have hcost := hc _ _ _ hq
  have hp : precisionComplexity (euclideanPresentation 1) A (euclideanOne (1+t))
      (dyadicRadius n) ≤ (oracleNatComplexity A (I n j) : ENat) :=
    iInf_le_of_le _ (iInf_le_of_le hj le_rfl)
  have hn : precisionComplexityNat (euclideanPresentation 1) A (euclideanOne (1+t))
      (dyadicRadius n) ≤ oracleNatComplexity A (I n j) := by
    simpa [precisionComplexityNat] using ENat.toNat_le_toNat hp (ENat.natCast_ne_top _)
  change oracleNatComplexity A (I n j) ≤ len n+c at hcost
  dsimp [len] at hcost
  omega

private theorem precision_lower_ae_of_ball_mass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → PlanePoint) (J : Set ℕ)
    (L : ℕ → ℕ) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hball : ∀ n q, μ {p | dist (f p) q < dyadicRadius n} ≤
      C * (2:ℝ≥0∞)⁻¹ ^ L n) :
    ∀ᵐ p ∂μ, ∃ R : ℕ, ∀ n ≥ R,
      L n ≤ precisionComplexityNat (euclideanPresentation 2) J (f p) (dyadicRadius n) +
        pinnedMeasureScale n := by
  let bad (n : ℕ) := {p | precisionComplexityNat (euclideanPresentation 2) J
      (f p) (dyadicRadius n)+pinnedMeasureScale n < L n}
  have hmass (n : ℕ) : μ (bad n) ≤ C * (2:ℝ≥0∞)⁻¹ ^ pinnedMeasureScale n := by
    let U (i : ℕ) := if oracleNatComplexity J i+pinnedMeasureScale n < L n
      then {p | dist (f p) ((euclideanPresentation 2).ι i) < dyadicRadius n} else ∅
    have hsub : bad n ⊆ ⋃ i, U i := by
      intro p hp
      obtain ⟨i,hi,he⟩ := staticPointDimensions_attained (euclideanPresentation 2) J
        (f p) (dyadicRadius n) (dyadicRadius_pos n)
      have he' : precisionComplexityNat (euclideanPresentation 2) J
          (f p) (dyadicRadius n) = oracleNatComplexity J i := by simp [precisionComplexityNat,he]
      change precisionComplexityNat (euclideanPresentation 2) J (f p) (dyadicRadius n)
        +pinnedMeasureScale n < L n at hp
      rw [he'] at hp
      refine mem_iUnion.mpr ⟨i,?_⟩
      simpa [U,hp,dist_comm] using hi
    have hU (i : ℕ) : μ (U i) ≤ (C * (2:ℝ≥0∞)⁻¹ ^ pinnedMeasureScale n) *
        (2:ℝ≥0∞)⁻¹ ^ oracleNatComplexity J i := by
      by_cases h : oracleNatComplexity J i+pinnedMeasureScale n < L n
      · dsimp only [U]
        rw [ite_eq_left h, mul_assoc, ←pow_add]
        exact (hball n _).trans (mul_le_mul_right
          (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)) C)
      · simp [U,h]
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    calc
      _ ≤ ∑' i, (C*(2:ℝ≥0∞)⁻¹ ^ pinnedMeasureScale n) *
          (2:ℝ≥0∞)⁻¹ ^ oracleNatComplexity J i := ENNReal.tsum_le_tsum hU
      _ = (C*(2:ℝ≥0∞)⁻¹ ^ pinnedMeasureScale n) *
          (∑' i, (2:ℝ≥0∞)⁻¹ ^ oracleNatComplexity J i) := ENNReal.tsum_mul_left
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_right (oracle_kraft J) _
  have hs : (∑' n, μ (bad n)) < ⊤ := by
    refine (ENNReal.tsum_le_tsum hmass).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top hC.lt_top pinnedMeasureScale_mass
  filter_upwards [ae_finite_setOfPred_mem (μ := μ) (s := bad) hs.ne] with p hp
  obtain ⟨R,hR⟩ := hp.bddAbove
  exact ⟨R+1,fun n hn => le_of_not_gt (fun hf => by
    have h := hR (show n ∈ {i | p ∈ bad i} from hf)
    omega)⟩

private def anglePoint (u : ℝ) : PlanePoint := lineParameters u (Real.sqrt (1-u^2))

private theorem anglePoint_zero (u : ℝ) : anglePoint u 0 = u := by
  simp [anglePoint]

private theorem anglePoint_unit {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : ‖anglePoint u‖ = 1 := by
  have hs : 0 ≤ 1-u^2 := by nlinarith [hu.1,hu.2,mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]
  have hsq : ‖anglePoint u‖^2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [anglePoint,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hs]
  nlinarith [norm_nonneg (anglePoint u)]

private def annularPoint (x : PlanePoint) (p : ℝ × ℝ) : PlanePoint :=
  x+(1+p.1) • anglePoint p.2

private theorem annularPoint_dist (x : PlanePoint) {p : ℝ × ℝ}
    (ht : 0 ≤ p.1) (hu : p.2 ∈ Icc (0:ℝ) 1) :
    dist x (annularPoint x p) = 1+p.1 := by
  rw [dist_comm,dist_eq_norm,annularPoint,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (by linarith),anglePoint_unit hu,mul_one]

private theorem annularPoint_radial (x : PlanePoint) {p : ℝ × ℝ}
    (ht : 0 ≤ p.1) (hu : p.2 ∈ Icc (0:ℝ) 1) :
    pinnedRadialDirection x (annularPoint x p) = anglePoint p.2 := by
  have hp : 0 < 1+p.1 := by linarith
  unfold pinnedRadialDirection annularPoint
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hp,
    anglePoint_unit hu,mul_one,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]

private theorem annularPoint_parameter_dist (x : PlanePoint) {p q : ℝ × ℝ}
    (ht : 0 ≤ p.1) (hs : 0 ≤ q.1) (hu : p.2 ∈ Icc (0:ℝ) 1)
    (hv : q.2 ∈ Icc (0:ℝ) 1) :
    |p.1-q.1| ≤ dist (annularPoint x p) (annularPoint x q) ∧
    |p.2-q.2| ≤ 2*dist (annularPoint x p) (annularPoint x q) := by
  let d := dist (annularPoint x p) (annularPoint x q)
  have h₁ : |p.1-q.1| ≤ d := by
    have h := pinnedDistance_reverse_triangle x (annularPoint x p) (annularPoint x q)
    rw [annularPoint_dist x ht hu,annularPoint_dist x hs hv] at h
    simpa only [add_sub_add_left_eq_sub] using h
  refine ⟨h₁,?_⟩
  have he : (1+p.1) • (anglePoint p.2-anglePoint q.2) =
      (annularPoint x p-annularPoint x q)+(q.1-p.1) • anglePoint q.2 := by
    unfold annularPoint
    rw [smul_sub,sub_smul]
    simp only [add_sub_add_left_eq_sub,add_smul,one_smul]
    abel
  have hnorm := norm_add_le (annularPoint x p-annularPoint x q)
    ((q.1-p.1) • anglePoint q.2)
  rw [←he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith),
    norm_smul,Real.norm_eq_abs,anglePoint_unit hv,mul_one,abs_sub_comm q.1 p.1] at hnorm
  have hdist : ‖annularPoint x p-annularPoint x q‖ = d := (dist_eq_norm _ _).symm
  rw [hdist] at hnorm
  change |p.2-q.2| ≤ 2*d
  have hcoord : |p.2-q.2| ≤ ‖anglePoint p.2-anglePoint q.2‖ := by
    simpa [PiLp.sub_apply,anglePoint_zero,Real.norm_eq_abs] using
      (PiLp.norm_apply_le (anglePoint p.2-anglePoint q.2) (0 : Fin 2))
  have hmul := mul_nonneg ht (norm_nonneg (anglePoint p.2-anglePoint q.2))
  nlinarith only [h₁,hnorm,hcoord,hmul]

private def angleMeasure : Measure ℝ := (volume : Measure ℝ).restrict (Icc 0 1)

private instance angleMeasure_prob : IsProbabilityMeasure angleMeasure := by
  refine ⟨?_⟩
  rw [angleMeasure,Measure.restrict_apply_univ,Real.volume_Icc]
  norm_num

private theorem angleMeasure_interval (a b : ℝ) :
    angleMeasure (Icc a b) ≤ ENNReal.ofReal (b-a) := by
  exact (Measure.restrict_apply_le _ _).trans_eq Real.volume_Icc

private def annularParameters (M : Set ℕ) : Measure (ℝ × ℝ) :=
  (sparseRadiusMeasure M).prod angleMeasure

private theorem annularParameters_prob (M : Set ℕ) : IsProbabilityMeasure (annularParameters M) := by
  let := sparseRadiusMeasure_prob M
  unfold annularParameters
  infer_instance

private theorem annularParameters_support (M : Set ℕ) :
    ∀ᵐ p ∂annularParameters M, p ∈ binaryImage M ×ˢ Icc (0:ℝ) 1 := by
  let := sparseRadiusMeasure_prob M
  let := annularParameters_prob M
  apply mem_ae_iff.mpr
  change annularParameters M (binaryImage M ×ˢ Icc (0:ℝ) 1)ᶜ = 0
  rw [measure_compl ((isCompact_binaryImage M).isClosed.measurableSet.prod measurableSet_Icc)
    (measure_ne_top _ _),measure_univ]
  have h : angleMeasure (Icc (0:ℝ) 1) = 1 := by
    rw [angleMeasure,Measure.restrict_apply measurableSet_Icc,inter_self,Real.volume_Icc]
    norm_num
  rw [annularParameters,Measure.prod_prod,sparseRadiusMeasure_support,h]
  simp

private theorem annular_ball_mass (M : Set ℕ) (hM : ∀ n, ∃ i ≥ n, i ∉ M)
    (x q : PlanePoint) (n : ℕ) :
    annularParameters M {p | dist (annularPoint x p) q < dyadicRadius n} ≤
      40 * (2:ℝ≥0∞)⁻¹ ^ (n+freeCount M n) := by
  let δ := dyadicRadius n
  let := annularParameters_prob M
  let := sparseRadiusMeasure_prob M
  let S := binaryImage M ×ˢ Icc (0:ℝ) 1
  by_cases hex : ∃ p ∈ S, dist (annularPoint x p) q < δ
  · obtain ⟨p,hp,hpq⟩ := hex
    have hp0 := (binaryImage_subset_Icc M hp.1).1
    let I := Icc (p.1-2*δ) (p.1+2*δ)
    let V := Icc (p.2-4*δ) (p.2+4*δ)
    have hsub : ∀ᵐ w ∂annularParameters M,
        w ∈ {w | dist (annularPoint x w) q < δ} → w ∈ I ×ˢ V := by
      filter_upwards [annularParameters_support M] with w hw
      intro h
      have hw0 := (binaryImage_subset_Icc M hw.1).1
      have hd : dist (annularPoint x w) (annularPoint x p) < 2*δ := by
        have := dist_triangle (annularPoint x w) q (annularPoint x p)
        rw [dist_comm q] at this
        exact lt_of_le_of_lt this (by linarith)
      have ⟨h₁,h₂⟩ := annularPoint_parameter_dist x hw0 hp0 hw.2 hp.2
      change w.1 ∈ I ∧ w.2 ∈ V
      dsimp [I,V]
      have h₁' := abs_le.mp (h₁.trans hd.le)
      have h₂' := abs_le.mp (h₂.trans (show 2*dist (annularPoint x w) (annularPoint x p) ≤ 4*δ by linarith))
      exact ⟨⟨by linarith [h₁'.1],by linarith [h₁'.2]⟩,
        ⟨by linarith [h₂'.1],by linarith [h₂'.2]⟩⟩
    have hI := sparseRadiusMeasure_interval M hM n (p.1-2*δ)
    have heI : p.1-2*δ+4*dyadicRadius n=p.1+2*δ := by dsimp [δ]; ring
    rw [heI] at hI
    have hV := angleMeasure_interval (p.2-4*δ) (p.2+4*δ)
    rw [show p.2+4*δ-(p.2-4*δ)=8*δ by ring] at hV
    have hrad : ENNReal.ofReal δ = (2:ℝ≥0∞)⁻¹ ^ n := by
      dsimp [δ,dyadicRadius]
      rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]
      norm_num
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8),hrad] at hV
    calc
      _ ≤ annularParameters M (I ×ˢ V) := measure_mono_ae hsub
      _ = sparseRadiusMeasure M I * angleMeasure V := Measure.prod_prod _ _
      _ ≤ (5*(2:ℝ≥0∞)⁻¹ ^ freeCount M n)*(8*(2:ℝ≥0∞)⁻¹^n) := mul_le_mul' hI (by simpa using hV)
      _ = _ := by rw [pow_add]; ring
  · have hsub : ∀ᵐ w ∂annularParameters M,
        w ∈ {w | dist (annularPoint x w) q < δ} → w ∈ (∅ : Set (ℝ×ℝ)) := by
      filter_upwards [annularParameters_support M] with w hw
      exact fun h => False.elim (hex ⟨w,hw,h⟩)
    exact (measure_mono_ae hsub).trans (by simp)

private theorem angle_ball_mass (M : Set ℕ) (q : PlanePoint) (n : ℕ) :
    annularParameters M {p | dist (anglePoint p.2) q < dyadicRadius n} ≤
      2 * (2:ℝ≥0∞)⁻¹ ^ n := by
  let := sparseRadiusMeasure_prob M
  let δ := dyadicRadius n
  have hsub : {p : ℝ×ℝ | dist (anglePoint p.2) q < δ} ⊆
      (univ : Set ℝ) ×ˢ Icc (q 0-δ) (q 0+δ) := by
    intro p hp
    have h := PiLp.norm_apply_le (anglePoint p.2-q) (0 : Fin 2)
    simp only [PiLp.sub_apply,anglePoint_zero,←dist_eq_norm] at h
    have hh := abs_lt.mp (h.trans_lt hp)
    exact ⟨mem_univ _,by constructor <;> linarith [hh.1,hh.2]⟩
  have h := angleMeasure_interval (q 0-δ) (q 0+δ)
  rw [show q 0+δ-(q 0-δ)=2*δ by ring,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)] at h
  have hrad : ENNReal.ofReal δ = (2:ℝ≥0∞)⁻¹ ^ n := by
    dsimp [δ,dyadicRadius]
    rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num
  rw [hrad] at h
  exact (measure_mono hsub).trans (by
    rw [annularParameters,Measure.prod_prod,measure_univ,one_mul]
    simpa using h)

private theorem sparseRadius_log_bounds (n : ℕ) :
    (Nat.log 2 n : ℝ) ≤ Real.logb 2 ((n:ℝ)+2) ∧
    Real.logb 2 ((n:ℝ)+2) ≤ (Nat.log 2 (n+2):ℝ)+1 := by
  have hp : (2:ℝ)^Nat.log 2 n ≤ (n:ℝ)+2 := by
    by_cases hn : n=0
    · simp [hn]
    · have h : (2:ℝ)^Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn
      linarith
  have h₁ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hp
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one] at h₁
  have hp' : (n:ℝ)+2 ≤ (2:ℝ)^(Nat.log 2 (n+2)+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1<(2:ℕ)) (n+2)).le
  have h₂ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hp'
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one] at h₂
  exact ⟨h₁,by exact_mod_cast h₂⟩

private theorem lower_full_of_rates (A : Set ℕ) (z : PlanePoint)
    (h : ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r ≥ R,
      (2-ε)*r ≤ (precisionComplexityNat (euclideanPresentation 2) A z (dyadicRadius r):ℝ)) :
    staticPointDimensions (euclideanPresentation 2) A z = (2,2) := by
  have hl : (2:ℝ≥0∞) ≤ (staticPointDimensions (euclideanPresentation 2) A z).1 := by
    by_contra! hn
    let d := ((staticPointDimensions (euclideanPresentation 2) A z).1).toReal
    have hfinite : (staticPointDimensions (euclideanPresentation 2) A z).1 ≠ ⊤ := ne_top_of_lt hn
    have hd : ENNReal.ofReal d = (staticPointDimensions (euclideanPresentation 2) A z).1 :=
      ENNReal.ofReal_toReal hfinite
    have hd₂ : d < 2 := by
      rw [←hd,←ENNReal.ofReal_ofNat] at hn
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hn
    let ε := (2-d)/2
    have he : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨R,hR⟩ := h ε he
    have hdim := lowerDimension_of_precisionDyadic_eventually_ge
      (euclideanPresentation 2) A z (2-ε) (eventually_atTop.mpr ⟨R,hR⟩)
    rw [←hd] at hdim
    have hnonneg : 0 ≤ d := ENNReal.toReal_nonneg
    have hle := (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hdim
    dsimp [ε] at hle
    linarith
  have hlu := euclidean_lower_relative_dimension_le_upper 2 A z
  have hu : (staticPointDimensions (euclideanPresentation 2) A z).2 ≤ 2 :=
    euclidean_upper_relative_dimension_le_ambient 2 A z
  exact Prod.ext (le_antisymm (hlu.trans hu) hl) (le_antisymm hu (hl.trans hlu))

/-- Fiedler–Stull (2309.11701), Lemma 35 (33): a fixed full-dimensional
pair with the paper's information assumptions, maximality at every sufficiently
large precision, and an unbounded absolute radial complexity deficit. The
extra oracle is empty. The base oracle is chosen before the pin and target. -/
theorem fs2309_sparseRadius_fullPair :
    ∃ (A : Set ℕ) (x y : PlanePoint), FS2309FullPair A x y ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r ≥ R,
        (2-ε)*r ≤ (precisionComplexityNat (euclideanPresentation 2)
          (oracleJoin A (pointOracle x)) y (dyadicRadius r):ℝ)) ∧
      (∀ M : ℝ, ∃ N : ℕ, ∀ r ≥ N,
        (precisionComplexityNat (euclideanPresentation 1)
          (oracleJoin (oracleJoin A (pointOracle x)) ∅)
          (euclideanOne (dist x y)) (dyadicRadius r):ℝ) < (r:ℝ)-M) := by
  let S := sparseRadiusMask
  obtain ⟨A,c,hcode⟩ := radiusCodeOracle S
  obtain ⟨x,hx⟩ := (euclidean_ae_full_relative_dimensions 2 A).exists
  have hxfull : staticPointDimensions (euclideanPresentation 2) A x = (2,2) := hx
  let J := oracleJoin A (pointOracle x)
  let Z := oracleJoin J ∅
  have hAJ : charOracle A ≤ᵀ charOracle J := oracle_joins _ _
  have hJZ : charOracle J ≤ᵀ charOracle Z := oracle_joins _ _
  have hAZ := hAJ.trans hJZ
  let μ := annularParameters S
  let := annularParameters_prob S
  have hY := precision_lower_ae_of_ball_mass μ (annularPoint x) Z
    (fun n => n+freeCount S n) 40 (by norm_num) (fun n q => annular_ball_mass S sparseRadiusMask_infinite_zeros x q n)
  have hE := precision_lower_ae_of_ball_mass μ (fun p => anglePoint p.2) J id
    2 (by norm_num) (fun n q => angle_ball_mass S q n)
  obtain ⟨p,hp,⟨R,hR⟩,⟨T,hT⟩⟩ := ((annularParameters_support S).and (hY.and hE)).exists
  let y := annularPoint x p
  have hp₀ : 0 ≤ p.1 := (binaryImage_subset_Icc S hp.1).1
  have hdist := annularPoint_dist x hp₀ hp.2
  change dist x y = 1+p.1 at hdist
  have hxy : x ≠ y := by
    intro he
    rw [he,dist_self] at hdist
    linarith
  have heq : pinnedRadialDirection x y = anglePoint p.2 := annularPoint_radial x hp₀ hp.2
  have hlowerZ (n : ℕ) (hn : R ≤ n) :
      (2:ℝ)*n-(34*Real.logb 2 ((n:ℝ)+2)+34) ≤
        (precisionComplexityNat (euclideanPresentation 2) Z y (dyadicRadius n):ℝ) := by
    have hs := (sparseCount_bounds n).1
    have hs' : (n:ℝ) ≤ freeCount S n + 32*((Nat.log 2 n:ℝ)+1) := by exact_mod_cast hs
    have h := hR n hn
    have h' : (n:ℝ)+freeCount S n ≤
        (precisionComplexityNat (euclideanPresentation 2) Z y (dyadicRadius n):ℝ)+pinnedMeasureScale n :=
      by exact_mod_cast h
    linarith only [hs',h',(sparseRadius_log_bounds n).1,pinnedMeasureScale_log n]
  obtain ⟨a,hmonoJ⟩ := precisionComplexityNat_le_of_turing (d:=2) J Z hJZ
  obtain ⟨b,hmonoA⟩ := precisionComplexityNat_le_of_turing (d:=2) A Z hAZ
  have hrate (O : Set ℕ) (k : ℕ)
      (hm : ∀ n, precisionComplexityNat (euclideanPresentation 2) Z y (dyadicRadius n) ≤
        precisionComplexityNat (euclideanPresentation 2) O y (dyadicRadius n)+k) :
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        (2-ε)*n ≤ (precisionComplexityNat (euclideanPresentation 2) O y (dyadicRadius n):ℝ) := by
    intro ε he
    obtain ⟨N,hN⟩ := eventually_logarithmic_precision_bound (34+k) ε he
    refine ⟨max R N,fun n hn => ?_⟩
    have h := hlowerZ n (le_of_max_le_left hn)
    have hm' : (precisionComplexityNat (euclideanPresentation 2) Z y (dyadicRadius n):ℝ) ≤
        (precisionComplexityNat (euclideanPresentation 2) O y (dyadicRadius n):ℝ)+k :=
      by exact_mod_cast hm n
    have hl := hN n (le_of_max_le_right hn)
    have hlog : 0 ≤ Real.logb 2 ((n:ℝ)+2) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    nlinarith only [h,hm',hl,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hlog]
  have hmax := hrate J a (hmonoJ y)
  have hyfull := lower_full_of_rates A y (hrate A b (hmonoA y))
  obtain ⟨CG,hCG,hG⟩ := intervalPrecisionGrowth_le A y
  let K₀ : ℝ := precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius 0)
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hret : PinnedRetains A Z y := by
    refine ⟨CG+34+K₀,by positivity,R,fun n hn => ?_⟩
    have hg := hG 0 n (Nat.zero_le _)
    simp only [pinned28PointK,Nat.cast_zero,sub_zero] at hg
    change (precisionComplexityNat (euclideanPresentation 2) A y (dyadicRadius n):ℝ)-K₀ ≤
      2*(n:ℝ)+CG*Real.logb 2 ((n:ℝ)+2)+CG at hg
    have hl := hlowerZ n hn
    have hlog : 0 ≤ Real.logb 2 ((n:ℝ)+2) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    nlinarith only [hg,hl,mul_nonneg hK₀ hlog]
  have hc4 : PinnedConditionC4 A x y := OracleRetention.mono_right hJZ hret
  obtain ⟨Cu,hCu,hupper⟩ := pinnedUnitCirclePrecisionBound J
    (pinnedRadialDirection x y) (pinnedRadialDirection_unit x y hxy)
  have hc2 : PinnedConditionC2 A x y := by
    refine ⟨Cu+(T:ℝ)+2,by positivity,fun n => abs_le.mpr ?_⟩
    have hlog : 0 ≤ Real.logb 2 ((n:ℝ)+2) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    have hupper' := hupper n
    have hlow :
        (n:ℝ)-(2*Real.logb 2 ((n:ℝ)+2)+2+T) ≤
        (precisionComplexityNat (euclideanPresentation 2) J (pinnedRadialDirection x y)
          (dyadicRadius n):ℝ) := by
      by_cases hn : T ≤ n
      · have h := hT n hn
        have h' : (n:ℝ) ≤
            (precisionComplexityNat (euclideanPresentation 2) J (anglePoint p.2) (dyadicRadius n):ℝ)+pinnedMeasureScale n :=
          by exact_mod_cast h
        rw [←heq] at h'
        linarith only [h',pinnedMeasureScale_log n,Nat.cast_nonneg (α:=ℝ) T]
      · have h' : (n:ℝ) ≤ T := by exact_mod_cast (le_of_not_ge hn)
        have hn0 : (0:ℝ) ≤ (precisionComplexityNat (euclideanPresentation 2) J
          (pinnedRadialDirection x y) (dyadicRadius n):ℝ) := by positivity
        linarith
    change -( (Cu+(T:ℝ)+2)*Real.logb 2 ((n:ℝ)+2)+(Cu+(T:ℝ)+2)) ≤
      (precisionComplexityNat (euclideanPresentation 2) J (pinnedRadialDirection x y) (dyadicRadius n):ℝ)-n ∧ _ at ⊢
    constructor <;> nlinarith only [hlow,hupper',hCu,
      mul_nonneg hCu hlog,mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) hlog,
      Nat.cast_nonneg (α:=ℝ) T,hlog]
  have hC : PinnedConditionsC1C4 2 A x y := ⟨hxy,
    by simp [PinnedConditionC1,hxfull],hc2,by simp [PinnedConditionC3,hyfull],hc4⟩
  have hc5 := (pinned28Lemma31_of_projection hC (stullProjectionUniform A x)).2
  refine ⟨A,x,y,⟨hxy,hxfull,hyfull,hc2,hc4,hret,hc5⟩,hmax,?_⟩
  obtain ⟨e,he⟩ := precisionComplexityNat_le_of_turing (d:=1) A Z hAZ
  intro M
  have hlogT : Tendsto (fun n : ℕ => Real.logb 2 ((n:ℝ)+2)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlogT.eventually_gt_atTop (M+(c:ℝ)+e+300))
  refine ⟨N,fun r hr => ?_⟩
  have hcode' : (precisionComplexityNat (euclideanPresentation 1) A
      (euclideanOne (dist x y)) (dyadicRadius r):ℝ) ≤
      freeCount S (r+2)+pinnedMeasureScale r+c := by
    rw [hdist]
    exact_mod_cast hcode r p.1 hp.1
  have he' : (precisionComplexityNat (euclideanPresentation 1) Z
      (euclideanOne (dist x y)) (dyadicRadius r):ℝ) ≤
      (precisionComplexityNat (euclideanPresentation 1) A
        (euclideanOne (dist x y)) (dyadicRadius r):ℝ)+e :=
    by exact_mod_cast he (euclideanOne (dist x y)) r
  have hs := (sparseCount_bounds (r+2)).2
  have hs' : (freeCount S (r+2):ℝ)+32*((Nat.log 2 (r+2):ℝ)-6) ≤ (r:ℝ)+2 := by
    have hh : (freeCount S (r+2):ℝ)+32*((Nat.log 2 (r+2)-6:ℕ):ℝ) ≤ (r:ℝ)+2 :=
      by exact_mod_cast hs
    by_cases h : 6 ≤ Nat.log 2 (r+2)
    · rw [Nat.cast_sub h] at hh
      norm_num at hh
      exact hh
    · have hh' : (Nat.log 2 (r+2):ℝ) ≤ 6 := by exact_mod_cast (le_of_not_ge h)
      linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (r+2)-6)]
  have hlog := (sparseRadius_log_bounds r).2
  have hscale := pinnedMeasureScale_log r
  have hlarge := hN r hr
  have hnonneg : 0 ≤ Real.logb 2 ((r:ℝ)+2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) r])
  change (precisionComplexityNat (euclideanPresentation 1) Z (euclideanOne (dist x y))
    (dyadicRadius r):ℝ) < (r:ℝ)-M
  linarith only [hcode',he',hs',hlog,hscale,hlarge,hnonneg]


end

end Kolmogorov.PointToSet
