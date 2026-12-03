import OMAStatements.S_mo_423839
import Mathlib

/-- K = L = 2, M = 1: the solution (1, 0, -2) is not in the span of (-2, 2, 0) and (0, -1, 2). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423839.main) := by
  intro h
  obtain ⟨a, b, hab⟩ := h 2 2 1 (by decide) (by decide) (by decide) (1, 0, -2) (by decide)
  have h1 := congrArg Prod.fst hab
  simp at h1
  omega
