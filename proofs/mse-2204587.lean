import OMAStatements.S_mse_2204587
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2204587.main := by
  constructor
  · intro m n h
    rw [Nat.Coprime.primeFactors_mul h, Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors h), pow_add]
  · intro h
    have h4 := h 2 2
    rw [show (2 : ℕ) * 2 = 2 ^ 2 by norm_num, Nat.primeFactors_pow _ (by norm_num), Nat.prime_two.primeFactors] at h4
    norm_num at h4
