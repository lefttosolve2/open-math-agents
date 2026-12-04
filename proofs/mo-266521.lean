import OMAStatements.S_mo_266521

namespace OMA.P_mo_266521

open OMA.S_mo_266521

theorem solution : ∀ (G : Type) [Group G],
  (∀ a : G, Function.Bijective (fun b : G => a*b) ∧
    Function.Bijective (fun b : G => b*a)) ∧
  ∃ (row col sym : Equiv.Perm G), ∀ a b : G,
    sym (a*b) = col b * row a := by
  intro G _
  refine ⟨fun a => ⟨(Equiv.mulLeft a).bijective, (Equiv.mulRight a).bijective⟩,
    Equiv.inv G, Equiv.inv G, Equiv.inv G, fun a b => mul_inv_rev a b⟩

end OMA.P_mo_266521

theorem OMA.solution : type_of% @OMA.S_mo_266521.main := OMA.P_mo_266521.solution
