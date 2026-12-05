import OMAStatements.S_arxiv_2510_11015
import Mathlib

/-!
The inequality holds after any number `k` of events, by induction on `k`: an arrival adds one to
both queues, and a completion removes one customer from the full system and at most one from the
system in which server `j` is omitted (truncated subtraction is monotone). The statement is the
case where `k` is the number of events up to time `t`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_11015.main := by
  intro n event time _ _ hTime initial j t
  have key : ∀ k, OMA.S_arxiv_2510_11015.queueLength event none initial k
      ≤ OMA.S_arxiv_2510_11015.queueLength event (some j) initial k := by
    intro k
    induction k with
    | zero => exact le_refl _
    | succ k ih =>
      rw [OMA.S_arxiv_2510_11015.queueLength, OMA.S_arxiv_2510_11015.queueLength]
      cases event k with
      | arrival => exact Nat.succ_le_succ ih
      | completion i =>
        show OMA.S_arxiv_2510_11015.queueLength event none initial k
            - (if (none : Option (Fin n)) = some i then 0 else 1)
          ≤ OMA.S_arxiv_2510_11015.queueLength event (some j) initial k
            - (if some j = some i then 0 else 1)
        rw [if_neg (by simp : ¬ (none : Option (Fin n)) = some i)]
        split_ifs <;> omega
  exact key _
