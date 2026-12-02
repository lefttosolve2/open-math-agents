import Mathlib

namespace OMA.S_mo_5077

/--
MathOverflow 5077:
1. Every continuous representation of a compact totally disconnected Hausdorff topological group
   into `GL_n(ℂ)` is continuous when `GL_n(ℂ)` is equipped with the discrete topology.
2. This statement fails for arbitrary totally disconnected Hausdorff topological groups
   (even for `n = 1`).
-/
theorem main :
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
        (n : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ),
        Continuous ρ → @Continuous G (Matrix.GeneralLinearGroup (Fin n) ℂ) _ ⊥ ρ) ∧
    (∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
        IsTopologicalGroup G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧
        ∃ (ρ : G →* Matrix.GeneralLinearGroup (Fin 1) ℂ),
          Continuous ρ ∧ ¬ @Continuous G (Matrix.GeneralLinearGroup (Fin 1) ℂ) _ ⊥ ρ) := by
  sorry

end OMA.S_mo_5077
