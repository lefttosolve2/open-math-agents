import Mathlib

/-!
# An elementary matrix polynomial homotopy

For a 3-by-3 elementary shear over ℚ, this gives an explicit invertible
polynomial matrix connecting it to the identity. It is a special case of the
converse direction and does not settle the regular-ring question.

Source: https://mathoverflow.net/questions/344168
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_344168

open Polynomial Matrix

noncomputable def homotopy (a : ℚ) : Matrix (Fin 3) (Fin 3) ℚ[X] :=
  !![1, C a * (1-X), 0; 0, 1, 0; 0, 0, 1]

noncomputable def inverseHomotopy (a : ℚ) : Matrix (Fin 3) (Fin 3) ℚ[X] :=
  !![1, -(C a * (1-X)), 0; 0, 1, 0; 0, 0, 1]

theorem main : ∀ a : ℚ,
  homotopy a * inverseHomotopy a = 1 ∧ inverseHomotopy a * homotopy a = 1 ∧
  (fun i j => Polynomial.eval 0 (homotopy a i j)) = !![1,a,0;0,1,0;0,0,1] ∧
  (fun i j => Polynomial.eval 1 (homotopy a i j)) = (1 : Matrix (Fin 3) (Fin 3) ℚ) := by sorry

end OMA.S_mo_344168