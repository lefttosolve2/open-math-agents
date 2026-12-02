import OMAStatements.S_mo_403541
import Mathlib.Tactic

open OMA.S_mo_403541 in
theorem OMA.solution : type_of% @OMA.S_mo_403541.main := by
  refine ⟨rfl,?_,?_⟩
  · intro u v hu hv
    change u.length % 2=0 at hu
    change v.length % 2=0 at hv
    simp [evenWord,List.length_append,Nat.add_mod,hu,hv]
  · refine ⟨[()],[(),()],[()],?_⟩
    simp [evenWord]
