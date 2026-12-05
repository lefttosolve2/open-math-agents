import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_kummer_R1
import Mathlib

/-!
If `1 < d < m` and `d ∣ m`, then `1 < m`, and `m` is not prime because the only divisors of a
prime `m` are `1` and `m`.
-/

theorem OMA.solution :
    OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_kummer_R1.H2 := by
  intro m d hd hdm hdvd
  refine ⟨by omega, fun hp => ?_⟩
  rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega
