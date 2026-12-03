import OMAStatements.S_mo_108364

namespace OMA.P_mo_108364

theorem solution : type_of% @OMA.S_mo_108364.main := by
  intro steps hsteps
  induction steps with
  | nil => simp
  | cons v vs ih =>
    have hv := hsteps v List.mem_cons_self
    have hvs : ∀ u ∈ vs, u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1) ∨ u = (0, -1) :=
      fun u hu => hsteps u (List.mem_cons_of_mem v hu)
    have hrec := ih hvs
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rcases hv with rfl | rfl | rfl | rfl <;> omega

end OMA.P_mo_108364

theorem OMA.solution : type_of% @OMA.S_mo_108364.main :=
  OMA.P_mo_108364.solution
