import OMAStatements.S_mo_418902
open OMA.S_mo_418902
namespace OMAAux_S_mo_418902

theorem main_aux : ∀ (G V : Type) [Group G] [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (rho : G →* Module.End ℂ V),
    (∀ W : Submodule ℂ V, invariant rho W → W = ⊥ ∨ W = ⊤) ↔
    (∀ W : Submodule ℂ V, IsClosed (W : Set V) → invariant rho W → W = ⊥ ∨ W = ⊤)  := by
  intro G V _ _ _ _ rho
  constructor
  · intro h W _ hW
    exact h W hW
  · intro h W hW
    exact h W (Submodule.closed_of_finiteDimensional W) hW
end OMAAux_S_mo_418902

theorem OMA.solution : type_of% @OMA.S_mo_418902.main := by exact @OMAAux_S_mo_418902.main_aux
