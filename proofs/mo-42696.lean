import OMAStatements.S_mo_42696

-- Credit: @Oceanswave

/-!
The Bernoulli polynomials satisfy the finite difference equation
`Bₙ(1 + x) = Bₙ(x) + n * x ^ (n - 1)`, proved in Mathlib as `Polynomial.bernoulli_eval_one_add`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_42696.main := by
  intro n x
  exact Polynomial.bernoulli_eval_one_add n x
