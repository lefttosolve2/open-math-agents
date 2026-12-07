import OMAReductions.R_oeis_a270360_R1

-- Step oeis-a270360.R1.H1: hypothesis H1 of reduction oeis-a270360.R1
-- Credit: @Whiteoak789
-- H1 := ∀ n q : ℕ, n.Prime → Odd n → q.Prime →   q ∣ 2^n-1 → q ∣ 5^n-1 → q ≤ 10^n.sqrt ∧ q%(2*n)=1 ∧     (q%40=1 ∨ q%40=9 ∨ q%40=31 ∨ q%40=39)

theorem OMA.solution : OMA.R_oeis_a270360_R1.H1 := by
  exact OMA.R_oeis_a270360_R1.obstruction

