import Mathlib

/-!
# In a group, xyz = 1 implies yzx = 1 but not yxz = 1

The question: for `x, y, z` in a group with `xyz = 1`, decide whether `yzx = 1` or `yxz = 1` follows. The first does: `yz = x⁻¹`. The second fails in `S₃`: with `x = (0 1)`, `y = (1 2)` and `z = (xy)⁻¹`, `yxz = 1` would mean `yx = xy`, but `yx` sends `0` to `2` and `xy` sends `0` to `1`.

Source: https://math.stackexchange.com/questions/3069921
-/

namespace OMA.S_mse_3069921

theorem main : (∀ (G : Type) [Group G] (x y z : G), x * y * z = 1 → y * z * x = 1) ∧ ¬ (∀ (G : Type) [Group G] (x y z : G), x * y * z = 1 → y * x * z = 1) := by
  sorry

end OMA.S_mse_3069921
