import OMAStatements.S_mo_300704
open OMA.S_mo_300704
namespace OMAAux_S_mo_300704

theorem main_aux : ∀ {A : Type*} [AddGroup A] (x y : A),
    ((-y, -x) = (x, y) ↔ y = -x) ∧
    (-(-x), -(-y)) = (x, y) ∧
    Function.Injective (fun z : A => (z, -z))  := by
  intro A _ x y
  refine ⟨?_, by simp, fun a b h => (Prod.mk.inj h).1⟩
  constructor
  · intro h
    exact (Prod.mk.inj h).2.symm
  · intro h
    subst h
    simp
end OMAAux_S_mo_300704

theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by exact @OMAAux_S_mo_300704.main_aux
