import OMAStatements.S_mo_190770
import Mathlib

theorem OMA.key190770 : ∀ g h : Equiv.Perm (Fin 3),
    (g * h * g⁻¹ * h⁻¹) ^ 2 = 1 → g * h * g⁻¹ * h⁻¹ = 1 := by
  decide +kernel

theorem OMA.comm190770 : ∀ σ : Equiv.Perm (Fin 3),
    (∃ g h : Equiv.Perm (Fin 3), σ = g * h * g⁻¹ * h⁻¹) ↔ Equiv.Perm.sign σ = 1 := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_190770.main := by
  refine ⟨?_, OMA.comm190770⟩
  intro g h ho
  have h2 : (g * h * g⁻¹ * h⁻¹) ^ 2 = 1 := by
    rw [← ho]
    exact pow_orderOf_eq_one _
  have h1 := OMA.key190770 g h h2
  rw [h1, orderOf_one] at ho
  exact absurd ho (by norm_num)
