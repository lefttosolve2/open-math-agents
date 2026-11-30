import OMAStatements.S_mo_58408
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_58408.main := by
  intro s hs
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := (hs a (Multiset.mem_cons.2 (Or.inl rfl))).2
    have ih' := ih (fun q hq => hs q (Multiset.mem_cons_of_mem hq))
    rw [Multiset.sum_cons, Multiset.card_cons]
    obtain ⟨j, rfl⟩ := ha
    omega
