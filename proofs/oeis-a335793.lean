import OMAStatements.S_oeis_a335793

-- Problem: A335793: the recurrence count(n+4) = 5 count(n+3) - 6 count(n+2) + 4 count(n+1).
-- Upstream: formal-conjectures statements/oeis-a335793.lean:0 (declaration OMA.S_oeis_a335793.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Every state in the image of `step` has `a = 2 s`, `b = d + e`, `f = g` and `initial = 0`, and
on that subspace the observation satisfies the order-3 recurrence. Unfolding four steps from an
arbitrary state gives a polynomial identity in its nine coordinates, closed by `ring`. -/

namespace A335793Aux

open OMA.S_oeis_a335793

theorem solve : ∀ n : ℕ,
    count (n + 4) = 5 * count (n + 3) - 6 * count (n + 2) + 4 * count (n + 1) := by
  intro n
  simp only [count, observe, run, step]
  ring

end A335793Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a335793.main := A335793Aux.solve
