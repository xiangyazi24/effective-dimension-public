/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import EffectiveDimension.Distance.PinnedRecoveryGeometry
import EffectiveDimension.Distance.PinnedRecoveryLength

namespace Kolmogorov.PointToSet

open scoped ENNReal Computability
open EffectiveDimension.StullLemma12 (Plane rationalPoint)

/-- Slope-`τ` recovery step (Fiedler–Stull, 2408.00889, Lemma 20). -/
theorem stull_recovery_distance_of_slope (A : Set ℕ) (x : Plane)
    (g : BitString × ℕ → ℕ) (hg : Computable g) :
    let B := oracleJoin A (pointOracle x)
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (θ σ : BitString) (y : Plane) (r t : ℕ) (τ ε η overhead : ℝ)
      (q : StullRatPoint) (v : Fin 1 → ℚ) (fine : StullRatPoint),
      0 < τ → t < r → 0 ≤ ε → 0 ≤ overhead → overhead < ε * (r : ℝ) / 2 →
      (g (θ,r) : ℝ) ≤ (η + ε / 2) * (r : ℝ) + overhead →
      oraclePrefixComplexityNat A (stullVectorCode 2 fine) σ ≤ g (θ,r) →
      dist (rationalPoint fine) y < stullRadius (r+12) →
      dist (rationalPoint q) y < stullRadius t →
      |(v 0 : ℝ) - dist x y| < stullRadius r →
      (∀ z : Plane, z ≠ y → dist z y < stullRadius t →
        dist x z = dist x y → -Real.logb 2 (dist z y) ≤ (r : ℝ) →
        η * (r : ℝ) + min (ε * (r : ℝ))
          (τ * ((r : ℝ) + Real.logb 2 (dist z y)) - ε * (r : ℝ)) ≤
          (advisedPrecisionComplexityNat 2 A z r σ : ℝ)) →
      ∃ p : StullRatPoint, dist (rationalPoint p) y < stullRadius r ∧
        (oraclePrefixComplexityNat B (stullVectorCode 2 p)
          (stullRecoveryConditionCode (stullVectorCode 2 q,stullVectorCode 1 v,σ)) : ℝ) ≤
          (oracleComplexity B θ : ℝ) + (3*ε*(r : ℝ) + 2*overhead) / τ +
            8*Real.logb 2 ((r : ℝ)+2) + C := by
  let B := oracleJoin A (pointOracle x)
  obtain ⟨F,D,hMap,hSound,hDom,_,_,_,c,hCharge⟩ := stull_recoveryDecoder_prefixCharge A x
  obtain ⟨C,hC,hLength⟩ := stull_recoveryData_charge B g hg
  refine ⟨C+(c : ℝ)+2, by positivity, ?_⟩
  intro θ σ y r t τ ε η overhead q v fine hτ htr hε hO₀ hO hcap hcost hfine hq hv hsep
  obtain ⟨jc,hjc,loc,hLoc,hLocClose⟩ := stullSpatialCode_witness q y t hq
  obtain ⟨jv,hjv,hRadius⟩ := stullScalarOffset_witness (v 0) (dist x y) r hv
  let ρ := stullScalarOffset (v 0) r jv
  let a := (((loc,ρ,r,t),g (θ,r),σ) : StullProgramSearchInput)
  have hAccept : stullAccept x (loc,ρ,r,t) fine := by
    have hFine : dist (rationalPoint fine) y < (stullDyadic (r+12):ℝ) := by
      simpa [stullRadius,stullDyadic,inv_pow] using hfine
    have hLoc' : dist (rationalPoint loc) y < (stullDyadic t:ℝ)/64 := by
      simpa [stullRadius,stullDyadic,inv_pow] using hLocClose
    have hRadius' : |(ρ:ℝ) - dist x y| ≤ (stullDyadic (r+12):ℝ)/4 := by
      simpa [ρ,stullRadius,stullDyadic,inv_pow] using hRadius
    exact stullAccept_of_witness x y fine loc ρ r t htr hFine hLoc' hRadius'
  have hFineAccept : stullProgramAccept A x a (stullVectorCode 2 fine) := by
    apply (stullProgramAccept_iff _ _ _ _).mpr
    simp only [a,stullVectorDecode_code]
    exact ⟨hcost,trivial,hAccept⟩
  have hFD := (hDom a).mpr ⟨_,hFineAccept⟩
  obtain ⟨w,hw⟩ := Part.dom_iff_mem.mp hFD
  have hW := hSound a w hw
  obtain ⟨m,hm,hmBits,u,hu,p,hP,hClose⟩ :=
    stull_gridIndex_of_accept_slope A x y τ hτ r t _ σ w loc ρ ε η overhead htr hε hO₀ hO hcap
      hLocClose hRadius hW hsep
  let inp : StullRecoveryInput :=
    ((stullVectorCode 2 q,stullVectorCode 1 v,σ),((r,t,g (θ,r)),(jc,jv),(m,u)))
  have hInp : stullRecoverySearch inp = a := by
    simp only [stullRecoverySearch,inp,a,hLoc,stullVectorDecode_code,ρ]
  have hDmem : stullVectorCode 2 p ∈ D inp := by
    rw [hMap,hInp]
    change stullVectorCode 2 p ∈ (F a).map (fun p => stullLocalGridCode p r m u)
    exact (Part.mem_map_iff _).mpr ⟨w,hw,hP⟩
  have hcNat := hCharge _ _ hDmem
  have hc :
      (oraclePrefixComplexityNat B (stullVectorCode 2 p)
        (stullRecoveryConditionCode inp.1) : ℝ) ≤
        (oracleComplexity B (stullRecoveryDataCode inp.2) : ℝ) + c := by
    exact_mod_cast hcNat
  have hL := hLength θ r t jc jv m u htr.le hm hjc hjv hu
  refine ⟨p,hClose,?_⟩
  change (oraclePrefixComplexityNat B (stullVectorCode 2 p)
        (stullRecoveryConditionCode inp.1) : ℝ) ≤ _
  change (oracleComplexity B (stullRecoveryDataCode inp.2) : ℝ) ≤ _ at hL
  have hmτ : 2 * (m : ℝ) ≤ (3*ε*(r : ℝ) + 2*overhead) / τ + 2 := by
    have : 2 * (m : ℝ) - 2 ≤ (3*ε*(r : ℝ) + 2*overhead) / τ := by
      rw [le_div_iff₀ hτ]; linarith [hmBits]
    linarith
  linarith

/-- Slope-one form (Stull's Lemma 12 recovery step). -/
theorem stull_recovery_distance (A : Set ℕ) (x : Plane)
    (g : BitString × ℕ → ℕ) (hg : Computable g) :
    let B := oracleJoin A (pointOracle x)
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (θ σ : BitString) (y : Plane) (r t : ℕ) (ε η overhead : ℝ)
      (q : StullRatPoint) (v : Fin 1 → ℚ) (fine : StullRatPoint),
      t < r → 0 ≤ ε → 0 ≤ overhead → overhead < ε * (r : ℝ) / 2 →
      (g (θ,r) : ℝ) ≤ (η + ε / 2) * (r : ℝ) + overhead →
      oraclePrefixComplexityNat A (stullVectorCode 2 fine) σ ≤ g (θ,r) →
      dist (rationalPoint fine) y < stullRadius (r+12) →
      dist (rationalPoint q) y < stullRadius t →
      |(v 0 : ℝ) - dist x y| < stullRadius r →
      (∀ z : Plane, z ≠ y → dist z y < stullRadius t →
        dist x z = dist x y → -Real.logb 2 (dist z y) ≤ (r : ℝ) →
        η * (r : ℝ) + min (ε * (r : ℝ))
          ((r : ℝ) + Real.logb 2 (dist z y) - ε * (r : ℝ)) ≤
          (advisedPrecisionComplexityNat 2 A z r σ : ℝ)) →
      ∃ p : StullRatPoint, dist (rationalPoint p) y < stullRadius r ∧
        (oraclePrefixComplexityNat B (stullVectorCode 2 p)
          (stullRecoveryConditionCode (stullVectorCode 2 q,stullVectorCode 1 v,σ)) : ℝ) ≤
          (oracleComplexity B θ : ℝ) + 3*ε*(r : ℝ) + 2*overhead +
            8*Real.logb 2 ((r : ℝ)+2) + C := by
  obtain ⟨C,hC,h⟩ := stull_recovery_distance_of_slope A x g hg
  refine ⟨C,hC,?_⟩
  intro θ σ y r t ε η overhead q v fine htr hε hO₀ hO hcap hcost hfine hq hv hsep
  obtain ⟨p,hp,hb⟩ := h θ σ y r t 1 ε η overhead q v fine one_pos htr hε hO₀ hO hcap hcost
    hfine hq hv (fun z h1 h2 h3 h4 => by simpa only [one_mul] using hsep z h1 h2 h3 h4)
  refine ⟨p,hp,?_⟩
  rw [div_one] at hb
  linarith

end Kolmogorov.PointToSet
