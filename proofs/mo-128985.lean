import OMAStatements.S_mo_128985

namespace OMA.P_mo_128985

theorem solution : type_of% @OMA.S_mo_128985.main := by
  intro X _ c hc
  refine ⟨fun x y => by linarith [dist_nonneg (x := x) (y := y)],
    fun x y => by rw [dist_comm],
    fun x y z => by linarith [dist_triangle x y z],
    fun x => by simp⟩

end OMA.P_mo_128985

theorem OMA.solution : type_of% @OMA.S_mo_128985.main :=
  OMA.P_mo_128985.solution
