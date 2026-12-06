import Mathlib

/-!
# det [[3x, −x+y, −x+z], [−y+x, 3y, −y+z], [−z+x, −z+y, 3z]] = 3(x+y+z)(xy+yz+zx)

The question: prove that the determinant with rows `(3x, −x+y, −x+z)`, `(−y+x, 3y, −y+z)`, `(−z+x, −z+y, 3z)` equals `3(x+y+z)(xy+yz+zx)`. Real entries are used; the proof expands the determinant.

Source: https://math.stackexchange.com/questions/2670540
-/

namespace OMA.S_mse_2670540

theorem main : ∀ x y z : ℝ, Matrix.det !![3 * x, -x + y, -x + z; -y + x, 3 * y, -y + z; -z + x, -z + y, 3 * z] = 3 * (x + y + z) * (x * y + y * z + z * x) := by
  sorry

end OMA.S_mse_2670540
