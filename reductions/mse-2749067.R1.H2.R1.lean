import OMAReductions.R_mse_2749067_R1

-- Credit: @thesky1231
/-!
# A finite window of quadratic-residue obstructions for factorial squares

For a prime q = m+t+1, Wilson's theorem relates m! modulo q to the much
shorter t!. The Jacobi symbol below is therefore a necessary local test.
The remaining hypothesis only tests primes q in [m+4,2m].
-/

namespace OMA.R_mse_2749067_R1_H2_R1

/-- A necessary quadratic character test, valid at every prime above m. -/
def H1 : Prop := ∀ m t : ℕ, (m+t+1).Prime → IsSquare (m.factorial+1) →
  jacobiSym ((t.factorial : ℤ) * (t.factorial + (-1)^(t+1))) (m+t+1) ≠ -1

/-- Only the values passing every test with q at most 2m remain. -/
def H2 : Prop := ∀ m x : ℕ, 20 ≤ m → ¬ (m+1).Prime →
  (∀ q : ℕ, q.Prime → (q = m+2 ∨ q = m+3) → q % 8 = 1 ∨ q % 8 = 7) →
  (∀ t : ℕ, 3 ≤ t → t < m → (m+t+1).Prime → jacobiSym ((t.factorial : ℤ) * (t.factorial + (-1)^(t+1))) (m+t+1) ≠ -1) →
  m.factorial ≠ 100*x^2 + 20*x

theorem main : H1 → H2 → OMA.R_mse_2749067_R1.H2 := by
  intro test remaining m x hm hn hsmall he
  have hs : IsSquare (m.factorial+1) := ⟨10*x+1, by rw [he]; ring⟩
  exact remaining m x hm hn hsmall (fun t _ _ hp => test m t hp hs) he

end OMA.R_mse_2749067_R1_H2_R1
