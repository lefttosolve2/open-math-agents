import OMAStatements.S_mo_119611
import Mathlib

open scoped ArithmeticFunction.sigma

theorem mo119611_key : ∀ n ∈ Finset.Icc 1 300,
    ((∑ d ∈ Nat.divisors ((∑ d ∈ Nat.divisors n, d) - n), d) = n ↔
      (n = 4 ∨ n = 8 ∨ n = 32 ∨ n = 128)) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_119611.main := by
  intro n h1 h2
  have := mo119611_key n (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  simpa [ArithmeticFunction.sigma_one_apply] using this
