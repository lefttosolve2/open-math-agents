import OMAStatements.S_oeis_a085910
import Mathlib

/-!
Reduction of oeis-a085910: split BijOn into MapsTo+InjOn and SurjOn.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a085910_R1

open OMA.S_oeis_a085910

def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {q : ℕ | q.Prime ∧ q ≠ 2} ∧
    Set.InjOn a {n : ℕ | 1 ≤ n}

def H2 : Prop := Set.SurjOn a {n : ℕ | 1 ≤ n} {q : ℕ | q.Prime ∧ q ≠ 2}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085910.main := by
  intro ⟨hmap, hinj⟩ hsurj
  exact ⟨hmap, hinj, hsurj⟩

end OMA.R_oeis_a085910_R1
