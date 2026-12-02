import OMAStatements.S_mo_272626

namespace OMA.X_mo_272626

open OMA.S_mo_272626

def H : Finset (Finset (Fin 3)) := {{0, 1, 2}}
def K : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}

theorem adj_eq : ∀ a b : Fin 3, (a ≠ b ∧ ∃ e ∈ H, a ∈ e ∧ b ∈ e) ↔
    (a ≠ b ∧ ∃ e ∈ K, a ∈ e ∧ b ∈ e) := by
  unfold H K
  decide

end OMA.X_mo_272626

open OMA.S_mo_272626 OMA.X_mo_272626 in
theorem OMA.solution : type_of% @OMA.S_mo_272626.main := by
  refine ⟨fun V _ H e => ?_, H, K, by unfold H K; decide, ?_⟩
  · ext v
    simp [incidence]
  · ext a b
    exact adj_eq a b
