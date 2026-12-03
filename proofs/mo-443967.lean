import OMAStatements.S_mo_443967

namespace OMA.P_mo_443967
open OMA.S_mo_443967

theorem solution : ∀ (G A : Type*) [Group G] [CommGroup A] (χ : G →* A) (g : G),
    g ∈ commutator G → χ g = 1 := by
  intro G A _ _ χ g hg
  exact Abelianization.commutator_subset_ker χ hg

end OMA.P_mo_443967

theorem OMA.solution : type_of% @OMA.S_mo_443967.main := OMA.P_mo_443967.solution
