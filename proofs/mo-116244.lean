import OMAStatements.S_mo_116244
import Mathlib

/-!
This is Euler's evaluation of the even zeta values, which Mathlib has as `hasSum_zeta_nat`:
the sum is (-1)^(k+1) 2^(2k-1) B_(2k) / (2k)! times π^(2k), and the coefficient is rational.
-/

theorem OMA.solution : type_of% @OMA.S_mo_116244.main := by
  intro k hk
  refine ⟨(-1) ^ (k + 1) * 2 ^ (2 * k - 1) * bernoulli (2 * k) / ((2 * k).factorial : ℚ), ?_⟩
  have h := hasSum_zeta_nat (k := k) (by omega)
  convert h using 1
  push_cast
  ring
