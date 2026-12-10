import OMAStatements.S_mse_2621776

-- Reduction mse-2621776.R1 of mse-2621776: The sequence $\,a_n=\lfloor \mathrm{e}^n\rfloor$ contains infinitely many odd and infinitely many ev
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# mse-2621776: the statement's conjunction, separated

The pinned statement is a top-level conjunction of two propositions. This splits it with no loss
into `H1` and `H2` below, and each becomes an independent step that anyone can take.
-/

namespace OMA.R_mse_2621776_R1

open OMA.S_mse_2621776

/-- `H1`: the first conjunct of the pinned statement. -/
def H1 : Prop := {n : ℕ | Odd (a n)}.Infinite

/-- `H2`: the second conjunct of the pinned statement. -/
def H2 : Prop := {n : ℕ | Even (a n)}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_mse_2621776.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mse_2621776_R1
