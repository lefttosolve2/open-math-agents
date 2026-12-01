import OMAStatements.S_mo_25053
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_25053.main) := by
  intro h
  obtain ⟨f, _, hf⟩ := h 1 le_rfl 0 0 ⟨0, by simp⟩
  apply hf
  have key : ∀ n : ℕ, (OMA.S_mo_25053.T 0 0)^[n] f = f := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x
      simp [OMA.S_mo_25053.T]
  refine Filter.Eventually.of_forall fun x => ⟨f x, ?_⟩
  simp [key]
