import OMAStatements.S_mo_190770
import Mathlib

theorem OMA.key190770 : ∀ g h : Equiv.Perm (Fin 3),
    (g * h * g⁻¹ * h⁻¹) ^ 2 = 1 → g * h * g⁻¹ * h⁻¹ = 1 := by
  decide +kernel

theorem OMA.ex190770 : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 →
    ∃ g h : Equiv.Perm (Fin 3), σ = g * h * g⁻¹ * h⁻¹ := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_190770.main := by
  refine ⟨?_, ?_⟩
  · intro g h hord
    have h2 : (g * h * g⁻¹ * h⁻¹) ^ 2 = 1 := by
      rw [← hord]
      exact pow_orderOf_eq_one _
    have h1 := OMA.key190770 g h h2
    rw [h1, orderOf_one] at hord
    exact absurd hord (by norm_num)
  · intro σ
    constructor
    · rintro ⟨g, h, rfl⟩
      simp only [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
      rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h1 | h1 <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign h) with h2 | h2 <;> simp [h1, h2]
    · exact OMA.ex190770 σ
