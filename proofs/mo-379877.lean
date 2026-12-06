import OMAStatements.S_mo_379877
import Mathlib

/-!
# Proof of MO 379877: Ratios of primes in a root set

Taking `a = -(p : ℤ)` and `b = (q : ℤ)` gives allowed coefficients with `b ≠ 0` such that
`a * (p / q) + b * (p / q)^2 = -p^2 / q + q * p^2 / q^2 = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_379877.main := by
  intro p q hp hq
  refine ⟨-(p : ℤ), (q : ℤ), ?_, ?_, ?_, ?_⟩
  · exact Or.inr ⟨p, hp, Or.inr rfl⟩
  · exact Or.inr ⟨q, hq, Or.inl rfl⟩
  · exact Int.natCast_ne_zero.mpr hq.ne_zero
  · have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    push_cast
    field_simp
    ring
