import OMAStatements.S_mo_445087

open OMA.S_mo_445087

namespace OMA.P_mo_445087

theorem parity_add (m n : Nat) :
    parityBool (m + n) = addMod2 (parityBool m) (parityBool n) := by
  have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hm with hm | hm <;> rcases hn with hn | hn <;>
    simp only [parityBool, Nat.add_mod m n 2, hm, hn] <;> rfl

end OMA.P_mo_445087

theorem OMA.solution : type_of% @OMA.S_mo_445087.main := by
  refine ⟨?_, by decide⟩
  intro H a e z assoc comm unit cancel
  haveI : Std.Associative a := ⟨assoc⟩
  haveI : Std.Commutative a := ⟨comm⟩
  have leftUnit (x : H) : a e x = x := (comm e x).trans (unit x)
  let correction (n : Nat) := if parityBool n then z else e
  have correction_add (m n : Nat) :
      correction (m + n) = a (correction m) (correction n) := by
    unfold correction
    rw [OMA.P_mo_445087.parity_add]
    cases parityBool m <;> cases parityBool n <;> simp [addMod2, unit, leftUnit, cancel]
  have correction_succ (n : Nat) : correction (n + 1) = a (correction n) z :=
    correction_add n 1
  have fold_start (L : List H) (b : H) : L.foldl a b = a b (L.foldl a e) := by
    induction L generalizing b with
    | nil => exact (unit b).symm
    | cons x L ih =>
        simp only [List.foldl_cons]
        rw [ih (a b x), ih (a e x), leftUnit, assoc]
  have remove_pair (p c : H) : a (a p z) (a c z) = a p c := by
    calc
      a (a p z) (a c z) = a (a p c) (a z z) := by ac_rfl
      _ = a p c := by rw [cancel, unit]
  have birth (L : List H) : johnsonLift a e z (z :: L) = johnsonLift a e z L := by
    change a (L.foldl a (a e z)) (correction (L.length + 1)) =
      a (L.foldl a e) (correction L.length)
    rw [leftUnit, fold_start L z, comm z (L.foldl a e), correction_succ, remove_pair]
  have merge (u v t : H) (L : List H) (h : a t (a u v) = z) :
      johnsonLift a e z (u :: v :: L) = johnsonLift a e z (t :: L) := by
    have huv : a t z = a u v := by
      calc
        a t z = a t (a t (a u v)) := congrArg (a t) h.symm
        _ = a u v := by rw [← assoc, cancel, leftUnit]
    change a (L.foldl a (a (a e u) v)) (correction ((L.length + 1) + 1)) =
      a (L.foldl a (a e t)) (correction (L.length + 1))
    rw [leftUnit, leftUnit, ← huv, fold_start L (a t z), fold_start L t,
      correction_succ (L.length + 1)]
    rw [← remove_pair (a t (L.foldl a e)) (correction (L.length + 1))]
    ac_rfl
  have move (L₁ L₂ : List H) (h : johnsonMove a e z L₁ L₂) :
      johnsonLift a e z L₁ = johnsonLift a e z L₂ := by
    rcases h with ⟨hlen, hfold⟩ | ⟨L, h | h⟩ | ⟨u, v, t, L, ht, h | h⟩
    · unfold johnsonLift
      rw [hlen, hfold]
    · rcases h with ⟨h₁, h₂⟩
      rw [h₁, h₂]
      exact (birth L).symm
    · rcases h with ⟨h₁, h₂⟩
      rw [h₁, h₂]
      exact birth L
    · rcases h with ⟨rfl, rfl⟩
      exact merge u v t L ht
    · rcases h with ⟨rfl, rfl⟩
      exact (merge u v t L ht).symm
  have append (L₁ L₂ : List H) : johnsonLift a e z (L₁ ++ L₂) =
      a (johnsonLift a e z L₁) (johnsonLift a e z L₂) := by
    change a ((L₁ ++ L₂).foldl a e) (correction (L₁ ++ L₂).length) =
      a (a (L₁.foldl a e) (correction L₁.length))
        (a (L₂.foldl a e) (correction L₂.length))
    rw [List.foldl_append, fold_start L₂ (L₁.foldl a e), List.length_append, correction_add]
    ac_rfl
  refine ⟨?_, move, ?_, append, ?_, ?_⟩
  · intro u v t ht
    apply merge u v t []
    rw [ht, comm (a u v) z, assoc, cancel, unit]
  · intro chain
    induction chain with
    | nil =>
        intro L₁ L₂ h
        cases h
    | cons L rest ih =>
        intro L₁ L₂ hfirst hlast hchain
        change some L = some L₁ at hfirst
        cases hfirst
        cases rest with
        | nil =>
            change some L = some L₂ at hlast
            cases hlast
            rfl
        | cons M tail =>
            change johnsonMove a e z L M ∧ isMoveChain a e z (M :: tail) at hchain
            exact (move L M hchain.1).trans (ih M L₂ rfl hlast hchain.2)
  · intro ξ hξ he hz
    constructor
    · intro L₁ L₂
      unfold spinQuad
      rw [append, hξ]
    · intro L₁ L₂ L₃ k h
      unfold spinQuad
      rw [h, hξ, hξ]
      cases parityBool k <;> simp [he, hz]
  · intro ξ₁ ξ₂ _ _ h₁ h₂
    refine ⟨?_, fun _ => rfl⟩
    rw [h₁, h₂]
    rfl
