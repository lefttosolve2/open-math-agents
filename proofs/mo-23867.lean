import OMAStatements.S_mo_23867
import Mathlib

-- If every prime factor of N is at least k, then k ^ omega(N) is at most N.

namespace OMA.P_mo_23867

theorem main : ∀ (N k : ℕ) (hN : 0 < N) (hk : ∀ p ∈ N.primeFactors, k ≤ p),
    k ^ N.primeFactors.card ≤ N := by
  intro N k hN hk
  calc k ^ N.primeFactors.card = ∏ p ∈ N.primeFactors, k := (Finset.prod_const k).symm
    _ ≤ ∏ p ∈ N.primeFactors, p := by
        apply Finset.prod_le_prod
        · intro p hp; exact Nat.zero_le k
        · intro p hp; exact hk p hp
    _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)

end OMA.P_mo_23867

theorem OMA.solution : type_of% @OMA.S_mo_23867.main := OMA.P_mo_23867.main
