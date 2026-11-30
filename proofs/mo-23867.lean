import OMAStatements.S_mo_23867
import Mathlib

-- k^ω(N) ≤ ∏_{p ∣ N} p ≤ N, since every prime factor is at least k and the radical divides N.

theorem OMA.solution : type_of% @OMA.S_mo_23867.main := by
  intro N k hN hk
  calc k ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ hk
    _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
