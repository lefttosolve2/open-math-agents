import OMAStatements.S_mo_194567
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_194567.main := by
  intro V _ _ G _ h v
  constructor
  · rw [Fintype.card_congr' rfl, SimpleGraph.card_neighborSet_eq_degree]
    exact h.regular v
  · intro w
    rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_eq_nat_card]
    have hc := h.of_adj v w.1 w.2
    rw [Fintype.card_eq_nat_card] at hc
    rw [← hc]
    apply Nat.card_congr
    exact {
      toFun := fun u => ⟨u.1.1, u.1.2, u.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun u => rfl
      right_inv := fun x => rfl }
