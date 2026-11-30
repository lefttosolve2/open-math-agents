import OMAStatements.S_mo_190770
import Mathlib

-- Commutators have sign 1, elements of order 2 in S₃ are transpositions (sign -1);
-- the even permutations are commutators by a finite check.

namespace OMA.P190770

theorem sign_comm (g h : Equiv.Perm (Fin 3)) : Equiv.Perm.sign (g * h * g⁻¹ * h⁻¹) = 1 := by
  simp only [map_mul, map_inv]
  rw [mul_comm (Equiv.Perm.sign g) (Equiv.Perm.sign h)]
  group

theorem invol : ∀ σ : Equiv.Perm (Fin 3), σ ^ 2 = 1 → σ ≠ 1 → Equiv.Perm.sign σ = -1 := by
  decide

theorem even_comm : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 →
    ∃ g h : Equiv.Perm (Fin 3), σ = g * h * g⁻¹ * h⁻¹ := by
  decide

end OMA.P190770

open OMA.P190770 in
theorem OMA.solution : type_of% @OMA.S_mo_190770.main := by
  refine ⟨fun g h ho => ?_, fun σ => ⟨?_, even_comm σ⟩⟩
  · have h2 : (g * h * g⁻¹ * h⁻¹) ^ 2 = 1 := ho ▸ pow_orderOf_eq_one _
    have h1 : g * h * g⁻¹ * h⁻¹ ≠ 1 := by
      intro e; rw [e, orderOf_one] at ho; exact absurd ho (by norm_num)
    have := invol _ h2 h1
    rw [sign_comm] at this
    exact absurd this (by decide)
  · rintro ⟨g, h, rfl⟩
    exact sign_comm g h
