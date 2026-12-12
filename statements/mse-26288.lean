import Mathlib

/-!
# A homomorphism whose kernel index is coprime to |H| is trivial

The question asks for a proof that if `f : G → H` is a homomorphism and `|G : ker f|` and `|H|` are coprime,
then `f(G) = 1`.
Formalized here: for such `f`, the range of `f` is the trivial subgroup.

Source: https://math.stackexchange.com/questions/26288
-/

namespace OMA.S_mse_26288

theorem main : ∀ (G H : Type) [Group G] [Group H] (f : G →* H), Nat.Coprime f.ker.index (Nat.card H) → f.range = ⊥ := by
  sorry

end OMA.S_mse_26288
