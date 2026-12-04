import OMAReductions.R_oeis_a110673_R1

-- Step oeis-a110673.R1.H1: hypothesis H1 of reduction oeis-a110673.R1
-- An even n <= 500 is a difference of two primes (q + n and q with q < 32), so it is not a term.

namespace OMAHelp_a2z
end OMAHelp_a2z

open OMA.S_oeis_a110673 in
theorem OMA.solution : OMA.R_oeis_a110673_R1.H1 := by
  show ∀ n : ℕ, n ≤ 500 → IsTerm n → Odd n
  have key : ∀ n < 501, n % 2 = 0 → 0 < n → ∃ q < 32, q.Prime ∧ (q + n).Prime := by
    decide +kernel
  rintro n h1 ⟨h0, -, h3⟩
  by_contra hc
  rw [Nat.not_odd_iff] at hc
  obtain ⟨q, -, hq, hp⟩ := key n (by omega) hc h0
  exact h3 ⟨q + n, q, hp, hq, rfl⟩
