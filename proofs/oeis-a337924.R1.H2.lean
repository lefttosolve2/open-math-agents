import OMAReductions.R_oeis_a337924_R1

-- Step oeis-a337924.R1.H2: hypothesis H2 of reduction oeis-a337924.R1
-- Credit: @markgoho
-- H2 := ∀ x : ℕ, (x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 59 ∨ x = 151) → (Odd x ∧ ∀ p q : ℕ, p.Prime → q.Prime → x = p + 2 * q →       ¬ (x + 2 * p).Prime ∧ ¬ (x + 2 * q).Prime)  set_option maxHeartbeats 1000000 in

theorem OMA.solution : OMA.R_oeis_a337924_R1.H2 := by
  exact OMA.R_oeis_a337924_R1.h2_true

