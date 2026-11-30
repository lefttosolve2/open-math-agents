import OMAStatements.S_mo_479648
import Mathlib.Order.Fin.Basic

-- Problem: Kripke models with growing substructures (MathOverflow 479648)
-- Upstream: statements/mo-479648.lean (declaration OMA.S_mo_479648.main)
-- Direct unfolding; the countermodel is 0 ≤ 1 in Fin 2 with p true only at 1.

namespace OMA.P479648

theorem part1 (W : Type) [Preorder W] (V : W → Prop) (hmono : ∀ u v, u ≤ v → V u → V v) :
    ((∀ u v, u ≤ v → (V u ↔ V v)) ↔ ∀ w, V w ∨ ∀ v, w ≤ v → ¬ V v) := by
  constructor
  · intro h w
    by_cases hw : V w
    · exact Or.inl hw
    · exact Or.inr fun v hv hV => hw ((h w v hv).2 hV)
  · intro h u v huv
    refine ⟨hmono u v huv, fun hv => ?_⟩
    rcases h u with hu | hu
    · exact hu
    · exact absurd hv (hu v huv)

theorem part2 : ∃ (W : Type) (_ : Preorder W) (V : W → Prop), (∀ u v, u ≤ v → V u → V v) ∧
    ∃ w, ¬ (V w ∨ ∀ v, w ≤ v → ¬ V v) := by
  refine ⟨Fin 2, inferInstance, fun w => w = 1, ?_, 0, ?_⟩
  · intro u v huv hu
    subst hu
    exact le_antisymm (Fin.le_last v) huv
  · rintro (h | h)
    · exact absurd h (by decide)
    · exact h 1 (Fin.zero_le _) rfl

end OMA.P479648

open OMA.P479648 in
theorem OMA.solution : type_of% @OMA.S_mo_479648.main := ⟨part1, part2⟩
