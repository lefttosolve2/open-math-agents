import OMAStatements.S_oeis_a181741
import Mathlib

/-!
Disproof of the conjectured equality of A181741 with the primes of A089633.

2 is prime and its binary representation 10 has exactly one 0, so 2 is in A089633 (the
entry's data reads 0, 1, 2, 3, 5, ...). But 2 is not in A181741 (the data starts at 3):
2 = 2^t - 2^k - 1 with k >= 1 would give 2^t = 2^k + 3, an odd number, so t = 0 and
1 = 2^k + 3, which is impossible. Hence the second set equality fails at 2.
(The first equality, with A081118, is not needed here.)
-/

namespace OMA.A181741Disproof

open OMA.S_oeis_a181741

theorem not_two : ¬ IsA181741 2 := by
  rintro ⟨-, t, k, hk, h⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rcases t with _ | s
  · have : (0 : ℤ) < 2 ^ (j + 1) := by positivity
    simp at h
    omega
  · rw [pow_succ, pow_succ] at h
    generalize (2 : ℤ) ^ s = a at h
    generalize (2 : ℤ) ^ j = b at h
    omega

theorem two_in : 2 ∈ {p : ℕ | p.Prime} ∩ {m : ℕ | IsA089633 m} := by
  refine ⟨Nat.prime_two, ?_⟩
  show zeros 2 ≤ 1
  decide

end OMA.A181741Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a181741.main) := by
  intro h
  have h2 := OMA.A181741Disproof.two_in
  rw [← h.2] at h2
  exact OMA.A181741Disproof.not_two h2
