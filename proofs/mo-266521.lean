import OMAStatements.S_mo_266521
open OMA.S_mo_266521
namespace OMAAux_S_mo_266521

theorem main_aux : ∀ (G : Type) [Group G],
  (∀ a : G, Function.Bijective (fun b : G => a*b) ∧
    Function.Bijective (fun b : G => b*a)) ∧
  ∃ (row col sym : Equiv.Perm G), ∀ a b : G,
    sym (a*b) = col b * row a  := by
  intro G _
  refine ⟨fun a => ⟨(Equiv.mulLeft a).bijective, (Equiv.mulRight a).bijective⟩, Equiv.inv G, Equiv.inv G, Equiv.inv G, fun a b => ?_⟩
  simp
end OMAAux_S_mo_266521

theorem OMA.solution : type_of% @OMA.S_mo_266521.main := by exact @OMAAux_S_mo_266521.main_aux
