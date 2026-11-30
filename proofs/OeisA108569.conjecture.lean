import FormalConjectures.OEIS.«108569»

open OeisA108569

set_option maxRecDepth 10000 in
theorem OMA.disproof : ¬ (type_of% @OeisA108569.conjecture) := by
  intro h
  have ha : A 5095354107 := by
    refine ⟨by decide, ?_⟩
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.totient_eq_div_primeFactors_mul]
    decide +kernel
  have := h _ (lt_of_lt_of_le (by decide : 0 < Nat.count A 2) (Nat.count_monotone _ (by decide : 2 ≤ 5095354107)))
  rw [a, Nat.nth_count ha] at this
  exact absurd this (by decide)
