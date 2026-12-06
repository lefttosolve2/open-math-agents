import OMAStatements.S_mo_58408
import Mathlib

/-!
Induction on the multiset: adding an odd element flips the parity of both the sum and the card.
-/

theorem OMA.solution : type_of% @OMA.S_mo_58408.main := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons q s ih =>
    intro h
    have hq := (h q (by simp)).2
    have hs := ih (fun r hr => h r (Multiset.mem_cons_of_mem hr))
    rw [Multiset.sum_cons, Multiset.card_cons]
    rcases hq with ⟨k, rfl⟩
    omega
