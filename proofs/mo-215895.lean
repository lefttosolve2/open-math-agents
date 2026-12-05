import OMAStatements.S_mo_215895
import Mathlib

/-!
# Proof of `OMA.S_mo_215895.main`

If every hyperedge has the form `{i, i + 1, i + 2}`, coloring vertex `n : ℕ` by `n % 2`
uses only colors `0` and `1` and assigns distinct colors to `i` and `i + 1` in every edge.
-/

namespace OMA.P_mo_215895

private lemma solution_aux : type_of% @OMA.S_mo_215895.main := by
  intro edges hedges
  refine ⟨fun n => n % 2, ?_, ?_⟩
  · intro i
    dsimp
    omega
  · intro e he
    rcases hedges e he with ⟨i, rfl⟩
    refine ⟨i, by simp, i + 1, by simp, ?_⟩
    dsimp
    omega

end OMA.P_mo_215895

theorem OMA.solution : type_of% @OMA.S_mo_215895.main := OMA.P_mo_215895.solution_aux
