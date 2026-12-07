import OMAStatements.S_mse_2820812
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2820812.main := by
  intro h
  have hS : IsDomain (⊥ : Subring (ℤ × ℤ)) := by
    have hinj : Function.Injective ((RingHom.fst ℤ ℤ).comp (⊥ : Subring (ℤ × ℤ)).subtype) := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      obtain ⟨m, rfl⟩ := Subring.mem_bot.mp hx
      obtain ⟨k, rfl⟩ := Subring.mem_bot.mp hy
      simp at hxy
      subst hxy
      rfl
    exact Function.Injective.isDomain _ hinj
  haveI := h (ℤ × ℤ) ⊥ hS
  have h1 : ((1, 0) : ℤ × ℤ) * (0, 1) = 0 := by
    ext <;> simp
  rcases mul_eq_zero.mp h1 with h2 | h2
  · have := congrArg Prod.fst h2
    simp at this
  · have := congrArg Prod.snd h2
    simp at this
