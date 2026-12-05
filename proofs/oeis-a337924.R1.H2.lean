import OMAReductions.R_oeis_a337924_R1

-- Step oeis-a337924.R1.H2: hypothesis H2 of reduction oeis-a337924.R1
-- Credit: @Whiteoak789
-- H2 := ∀ x : ℕ, (x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 59 ∨ x = 151) → (Odd x ∧ ∀ p q : ℕ, p.Prime → q.Prime → x = p + 2 * q →       ¬ (x + 2 * p).Prime ∧ ¬ (x + 2 * q).Prime)  set_option maxHeartbeats 1000000 in

-- Method: the reduction file itself already proves this hypothesis as `h2_true`.

theorem OMA.solution : OMA.R_oeis_a337924_R1.H2 :=
  OMA.R_oeis_a337924_R1.h2_true

