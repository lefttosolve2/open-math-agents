import Mathlib

/-!
# The centralizer of the center is the whole group

The question asks for a proof that `C_G(Z(G)) = G`.
Formalized here: `Subgroup.centralizer (Subgroup.center G) = ⊤`.

Source: https://math.stackexchange.com/questions/681410
-/

namespace OMA.S_mse_681410

theorem main : ∀ (G : Type) [Group G], Subgroup.centralizer (Subgroup.center G : Set G) = ⊤ := by
  sorry

end OMA.S_mse_681410
