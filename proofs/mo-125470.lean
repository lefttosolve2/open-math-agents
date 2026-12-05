import OMAStatements.S_mo_125470
open OMA.S_mo_125470
namespace OMAAux_S_mo_125470

theorem main_aux : ∀ (G : Type) [Group G] [Fintype G],
    (∀ a b : MonoidAlgebra ℂ G, a*b=b*a) ↔ (∀ x y : G, x*y=y*x)  := by
  intro G _ _
  constructor
  · intro h x y
    have := h (MonoidAlgebra.single x 1) (MonoidAlgebra.single y 1)
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single] at this
    exact MonoidAlgebra.single_left_injective (one_ne_zero (α := ℂ) |> fun h => by simpa using h) this
  · intro h a b
    letI : CommGroup G := { (inferInstance : Group G) with mul_comm := h }
    exact mul_comm a b
end OMAAux_S_mo_125470

theorem OMA.solution : type_of% @OMA.S_mo_125470.main := by exact @OMAAux_S_mo_125470.main_aux
