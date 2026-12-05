import FormalConjectures.OEIS.«189409»

/-! At index 9, the square of 29 divides the sequence value. -/

theorem OMA.disproof : ¬ (type_of% @OeisA189409.conjecture_1) := by
  intro h
  have unit := h 9 29 (by norm_num [OeisA189409.a, Nat.kthPrimorial_succ])
  norm_num at unit
