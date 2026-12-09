import OMAStatements.S_oeis_a076135
import Mathlib

open OMA.S_oeis_a076135

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a076135.main) := by
  intro h
  have hm : (1 : ℕ) ∈ {n : ℕ | 0 < n ∧ O n + 1 = E n} := by
    change 0 < (1 : ℕ) ∧ _
    simp [O, E, Finset.filter_singleton, Nat.primeFactorsList_one]
  exact (by decide : ¬ (906180359 : ℕ) ≤ 1) (h.2 hm)


