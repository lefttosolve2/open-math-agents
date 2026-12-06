import OMAStatements.S_oeis_a242857
import Mathlib

namespace OMA.R_oeis_a242857_R1

open OMA.S_oeis_a242857

/-- Infinitely many n ≥ 1 where the n-th convergent of 2π is twice the n-th convergent of π. -/
def H1 : Prop := {n : ℕ | 1 ≤ n ∧ conv (2 * Real.pi) n = 2 * conv Real.pi n}.Infinite

/-- Every convergent of π is nonzero. -/
def H2 : Prop := ∀ n : ℕ, conv Real.pi n ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242857.main := by
  intro h1 h2
  apply h1.mono
  rintro n ⟨hn, he⟩
  refine ⟨hn, ?_⟩
  unfold a242647
  rw [sign_eq_zero_iff, sub_eq_zero, div_eq_iff (h2 n), he, mul_comm]

end OMA.R_oeis_a242857_R1
