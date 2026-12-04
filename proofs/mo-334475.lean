import OMAStatements.S_mo_334475
import Mathlib

/- A nontrivial divisor `d` is its own gcd with `n`; conversely `gcd x n` divides `n`. -/
theorem OMA.solution : type_of% @OMA.S_mo_334475.main := by
  intro n
  constructor
  · rintro ⟨d, h1, h2, h3⟩
    refine ⟨d, ?_⟩
    rw [Nat.gcd_eq_left h3]
    exact ⟨h1, h2⟩
  · rintro ⟨x, h1, h2⟩
    exact ⟨Nat.gcd x n, h1, h2, Nat.gcd_dvd_right x n⟩
