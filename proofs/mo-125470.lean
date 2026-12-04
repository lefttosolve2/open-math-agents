import OMAStatements.S_mo_125470

namespace OMA.P_mo_125470

open OMA.S_mo_125470

theorem solution : ∀ (G : Type) [Group G] [Fintype G],
    (∀ a b : MonoidAlgebra ℂ G, a*b=b*a) ↔ (∀ x y : G, x*y=y*x) := by
  intro G _ _
  classical
  constructor
  · intro h x y
    have hxy := h (MonoidAlgebra.single x (1 : ℂ)) (MonoidAlgebra.single y (1 : ℂ))
    simp only [MonoidAlgebra.single_mul_single, one_mul] at hxy
    have hev := congr_arg (fun f : MonoidAlgebra ℂ G => f.coeff (x * y)) hxy
    simp only [MonoidAlgebra.coeff_single] at hev
    rw [Finsupp.single_eq_same, Finsupp.single_apply] at hev
    by_contra hne
    rw [if_neg (Ne.symm hne)] at hev
    exact one_ne_zero hev
  · intro h a b
    let : CommGroup G := { ‹Group G› with mul_comm := h }
    exact mul_comm a b

end OMA.P_mo_125470

theorem OMA.solution : type_of% @OMA.S_mo_125470.main := OMA.P_mo_125470.solution
