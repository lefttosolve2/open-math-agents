import OMAStatements.S_mo_190770
import Mathlib

-- Finite checks over the six permutations of Fin 3: a commutator never squares to 1
-- unless it is trivial, and the commutators are exactly the even permutations.

theorem OMA.solution : type_of% @OMA.S_mo_190770.main := by
  constructor
  · intro g h ho
    have hfin : ∀ g h : Equiv.Perm (Fin 3),
        (g * h * g⁻¹ * h⁻¹) ^ 2 = 1 → g * h * g⁻¹ * h⁻¹ = 1 := by decide +kernel
    have h2 : (g * h * g⁻¹ * h⁻¹) ^ 2 = 1 := by rw [← ho]; exact pow_orderOf_eq_one _
    have h1 := hfin g h h2
    rw [h1, orderOf_one] at ho
    omega
  · decide +kernel
