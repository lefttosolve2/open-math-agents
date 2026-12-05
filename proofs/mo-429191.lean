import OMAStatements.S_mo_429191

namespace OMA.P_mo_429191

open OMA.S_mo_429191 CategoryTheory

theorem solution : type_of% @OMA.S_mo_429191.main := by
  intro C _ _ X
  let f : Sieve X → Set (Σ Y : C, Y ⟶ X) := fun S => {p | S.arrows p.2}
  have hf : Function.Injective f := by
    intro S T hST
    ext Y g
    have := Set.ext_iff.mp hST ⟨Y, g⟩
    exact this
  exact small_of_injective hf

end OMA.P_mo_429191

theorem OMA.solution : type_of% @OMA.S_mo_429191.main :=
  OMA.P_mo_429191.solution
