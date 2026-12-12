import OMAStatements.S_mo_255022
import Mathlib

/-!
# Proof of MO 255022: Scalar ASEP scattering factors

Both `S p q x y * S p q y x = 1` and the commutative Yang–Baxter identity follow by
clearing the nonzero denominators with `field_simp` and closing with `ring`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_255022.main := by
  intro p q x y z hy hx
  refine ⟨?_, ?_⟩
  · dsimp [OMA.S_mo_255022.S]
    field_simp [hy, hx]
  · ring
