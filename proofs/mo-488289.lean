import OMAStatements.S_mo_488289
import Mathlib

/-!
Part 1: by induction on `Acc`, every node has a child (prunedness), which contradicts the induction
hypothesis. Part 2: both sides are proved outright: dependent choice by iterating a choice function,
and the branch principle by recursion along a chosen child function.
-/

theorem OMA.solution : type_of% @OMA.S_mo_488289.main := by
  refine ⟨?_, ⟨fun _ => ?_, fun _ => ?_⟩⟩
  · intro T parent hp x hacc
    induction hacc with
    | intro x _ ih =>
      obtain ⟨n, t⟩ := x
      obtain ⟨z, hz⟩ := hp n t
      exact ih ⟨n + 1, z⟩ ⟨n, z, rfl, by rw [hz]⟩
  · intro T parent root _ hp
    unfold OMA.S_mo_488289.Pruned at hp
    choose c hc using hp
    exact ⟨fun n => Nat.rec (motive := fun n => T n) root (fun n t => c n t) n, rfl, fun n => hc n _⟩
  · intro α r hr a
    choose g hg using hr
    refine ⟨fun n => g^[n] a, rfl, fun n => ?_⟩
    show r (g^[n] a) (g^[n + 1] a)
    rw [Function.iterate_succ_apply']
    exact hg _
