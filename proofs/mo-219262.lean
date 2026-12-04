import OMAStatements.S_mo_219262
import Mathlib

/- A geometric sum with ratio `ζ ^ d ≠ 1` whose `N`-th power is `1`. -/
theorem OMA.solution : type_of% @OMA.S_mo_219262.main := by
  intro N d ζ h1 h2
  have e : ∀ k, ζ ^ (d * k) = (ζ ^ d) ^ k := fun k => pow_mul ζ d k
  simp only [e]
  rw [geom_sum_eq h2, ← pow_mul, mul_comm, pow_mul, h1, one_pow, sub_self, zero_div]
