import OMAStatements.S_mo_280566

namespace OMA.P_mo_280566

open OMA.S_mo_280566

theorem solution : ∀ (a ν : ℕ) (hν : 1 ≤ ν) (h : Nat.Coprime a (2^ν)),
    a ^ (2 ^ (ν - 1)) ≡ 1 [MOD 2 ^ ν] := by
  intro a ν hν h
  have htot : Nat.totient (2 ^ ν) = 2 ^ (ν - 1) := by
    rw [Nat.totient_prime_pow Nat.prime_two hν]
    simp
  rw [← htot]
  exact Nat.ModEq.pow_totient h

end OMA.P_mo_280566

theorem OMA.solution : type_of% @OMA.S_mo_280566.main := OMA.P_mo_280566.solution
