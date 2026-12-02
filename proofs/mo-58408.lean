import OMAStatements.S_mo_58408
import Mathlib

/-!
A direct application of the corresponding Mathlib theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_58408.main := by
  intro s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    intro h
    have ha := (h a (Multiset.mem_cons_self a s)).2
    have := ih (fun q hq => h q (Multiset.mem_cons_of_mem hq))
    rw [Multiset.sum_cons, Multiset.card_cons]
    obtain ⟨k, rfl⟩ := ha
    omega
