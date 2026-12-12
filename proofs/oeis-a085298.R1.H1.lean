import OMAReductions.R_oeis_a085298_R1

-- The square is only needed for 19. Test the resulting function on primes below 20.
open OMA.S_oeis_a085298 in
theorem OMA.solution : OMA.R_oeis_a085298_R1.H1 := by
  intro p hp h
  have t : ∀ q < 20, q.Prime → (rev10 (q ^ (if q = 19 then 2 else 1))).Prime := by decide +kernel
  exact ⟨_, by split <;> decide, t p (by omega) hp⟩
