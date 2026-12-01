import OMAStatements.S_mse_1971626
import Mathlib

-- An odd m has φ(2m) = φ(m). If n is odd, 2n is a second preimage of φ(n); if n = 2m with m odd,
-- m is one. So a positive n that is the only preimage of its totient is divisible by 4.

private theorem totient_two_mul_of_odd {m : ℕ} (hm : Odd m) : (2 * m).totient = m.totient := by
  rw [Nat.totient_mul ((Nat.coprime_two_left).2 hm), Nat.totient_two, one_mul]

theorem OMA.solution : type_of% @OMA.S_mse_1971626.main := by
  intro n hn huniq
  by_contra h4
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
  · -- n = m + m = 2m, and m is odd because 4 ∤ n
    have hn2 : n = 2 * m := by omega
    have hmodd : Odd m := by
      rcases Nat.even_or_odd m with ⟨j, hj⟩ | h
      · exact absurd ⟨j, by omega⟩ h4
      · exact h
    have := huniq m (by rw [hn2, totient_two_mul_of_odd hmodd])
    omega
  · have := huniq (2 * n) (totient_two_mul_of_odd hodd)
    omega
