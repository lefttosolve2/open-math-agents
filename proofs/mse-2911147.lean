import OMAStatements.S_mse_2911147
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2911147.main := by
  rw [orderOf_eq_zero_iff']
  intro n hn h
  have hrel : ∀ r ∈ ({FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹} : Set (FreeGroup (Fin 2))),
      FreeGroup.lift (![Multiplicative.ofAdd (1 : ℤ), 1] : Fin 2 → Multiplicative ℤ) r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    simp
  have h2 := congrArg (PresentedGroup.toGroup hrel) h
  rw [map_pow, PresentedGroup.toGroup.of, MonoidHom.map_one] at h2
  have h3 := congrArg Multiplicative.toAdd h2
  rw [Int.toAdd_pow] at h3
  simp at h3 <;> omega
