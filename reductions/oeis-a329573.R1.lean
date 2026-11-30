import OMAStatements.S_oeis_a329573
import Mathlib

/-!
Reduction of oeis-a329573: split BijOn into MapsTo+injOn and surjOn.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a329573_R1

open OMA.S_oeis_a329573

def H1 : Prop := Set.MapsTo a (Set.Ici 1) (Set.Ici 1) ∧ Set.InjOn a (Set.Ici 1)

def H2 : Prop := Set.SurjOn a (Set.Ici 1) (Set.Ici 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329573.main := by
  intro ⟨hmap, hinj⟩ hsurj
  exact ⟨hmap, hinj, hsurj⟩

end OMA.R_oeis_a329573_R1
