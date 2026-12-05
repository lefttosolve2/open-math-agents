import OMAReductions.R_oeis_a370206_R1

-- Step oeis-a370206.R1.H2: hypothesis H2 of reduction oeis-a370206.R1
-- Credit: @Whiteoak789
-- H2 := ∀ t : ℕ, 0 < t →   ((pattern (t*(t+1)/2 : ℕ) = [1,2,1,0,1,2,1] ∧ MeetsAtDiagonal (t*(t+1)/2 : ℕ)) ↔   ∃ a p : ℕ, p.Prime ∧ p % 2 = 1 ∧ p < 2^(a+1) ∧     t = 2^(a+1)*p ∧ (t+1).Prime)

-- Method: the reduction file itself already proves this hypothesis as `diagonal_iff_prime_shape`.

theorem OMA.solution : OMA.R_oeis_a370206_R1.H2 :=
  OMA.R_oeis_a370206_R1.diagonal_iff_prime_shape

