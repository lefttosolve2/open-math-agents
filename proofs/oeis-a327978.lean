import OMAStatements.S_oeis_a327978

/-!
n = 922334641167462111 = 3^2 * 43054087 * 2380299617 has arithmetic derivative primorial 47 and is
divisible by 3 without being 9. Shorter version of the merged proof: the factorisation comes from Mathlib's
`Nat.primeFactorsList_ofNat` simproc instead of a hand-written trial-division certificate.
-/

open OMA.S_oeis_a327978 in
set_option maxRecDepth 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a327978.main) := by
  intro h
  have d : arithmeticDerivative 922334641167462111 = primorial 47 := by
    simp only [arithmeticDerivative, Nat.primeFactorsList_ofNat]; decide +kernel
  exact absurd ((h _ (by rw [d]; decide) ⟨47, d⟩).2 (by decide)) (by decide)
