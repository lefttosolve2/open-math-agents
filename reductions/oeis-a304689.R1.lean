import OMAStatements.S_oeis_a304689

-- Reduction oeis-a304689.R1 of A304689: Number of nonnegative integers k such that n - F(k)*F(k+1) is positive and squarefree, where F(k) denotes the k-th Fibonacci numbe
-- Credit: @tsalderton-source
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a304689_R1

def H1 : Prop := ∀ n : ℕ, 0 < n → 0 < OMA.S_oeis_a304689.a n

def H2 : Prop := ∀ n : ℕ, 0 < n → OMA.S_oeis_a304689.a n = 1 →
  n ∈ ({1, 10, 90, 66690, 67452, 22756020} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a304689.main := by
  intro h₁ h₂ n hn
  exact ⟨h₁ n hn, h₂ n hn⟩

end OMA.R_oeis_a304689_R1
