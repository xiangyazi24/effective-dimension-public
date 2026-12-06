/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Computability.Partrec
import Mathlib.Data.List.TakeDrop

/-! # Computable bounded iteration over a list -/

namespace Kolmogorov.PointToSet


/-- Bounded folding over a list is computable for a computable transition
with a varying parameter. No primitive-recursive bound on the transition
is required; the number of calls is bounded by the input length. -/
theorem computable_list_foldl_param {Q X S : Type*}
    [Primcodable Q] [Primcodable X] [Primcodable S]
    (step : Q → S → X → S) (hstep : Computable (fun z : (Q × S) × X =>
      step z.1.1 z.1.2 z.2)) :
    Computable (fun z : (Q × List X) × S => z.1.2.foldl (step z.1.1) z.2) := by
  let Z := (Q × List X) × S
  let I := Z × (ℕ × S)
  let f : Z → ℕ × S → S := fun z j =>
    Option.casesOn z.1.2[j.1]? j.2 (step z.1.1 j.2)
  have hread : Computable (fun d : I => d.1.1.2[d.2.1]?) := by
    apply Computable.list_getElem?.comp
    · exact Computable.snd.comp (Computable.fst.comp Computable.fst)
    · exact Computable.fst.comp Computable.snd
  have hstate : Computable (fun d : I => d.2.2) := Computable.snd.comp Computable.snd
  have hparam : Computable (fun d : I => d.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hnext : Computable₂ (fun (d : I) (x : X) => step d.1.1.1 d.2.2 x) :=
    (hstep.comp (((hparam.pair hstate).comp
      (Computable.fst : Computable (@Prod.fst I X))).pair Computable.snd)).to₂
  have hf : Computable₂ f :=
    (Computable.option_casesOn hread hstate hnext).to₂
  have hlen : Computable (fun z : Z => z.1.2.length) :=
    Computable.list_length.comp (Computable.snd.comp Computable.fst)
  refine (Computable.nat_rec hlen Computable.snd hf).of_eq ?_
  intro z
  suffices ∀ i : ℕ,
      Nat.rec (motive := fun _ => S) z.2 (fun j s => f z (j,s)) i =
        (z.1.2.take i).foldl (step z.1.1) z.2 by
    simpa using this z.1.2.length
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    change f z (i, Nat.rec (motive := fun _ => S) z.2 (fun j s => f z (j,s)) i) = _
    rw [ih, List.take_add_one, List.foldl_append]
    unfold f
    cases h : z.1.2[i]? <;> rfl

end Kolmogorov.PointToSet
