import OMAStatements.S_mo_23867
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_23867.main := by
  intro N k hN hk
  calc k ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, k := by simp
    _ ≤ ∏ p ∈ N.primeFactors, p := Finset.prod_le_prod' hk
    _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
