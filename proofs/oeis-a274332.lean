-- Adapted from lefttosolve2/open-math-agents#131445 (Apache-2.0); modified.
import OMAStatements.S_oeis_a274332

/-! A balanced tournament for 9 players (team size 4), from the quadratic character of the field
with 9 elements, written as a + 3b for a + b i with i^2 = -1 over F_3. In match m player p rests if
p = m, is in team 1 if p - m is a nonzero square, and in team 2 otherwise. Since 9 is not prime,
this refutes the claimed equivalence at n = 4. -/

namespace OMA.A274332

def tbl : List (List (Option Bool)) :=
  [[none, some true, some true, some true, some false, some false, some true, some false, some false],
   [some true, none, some true, some false, some true, some false, some false, some true, some false],
   [some true, some true, none, some false, some false, some true, some false, some false, some true],
   [some true, some false, some false, none, some true, some true, some true, some false, some false],
   [some false, some true, some false, some true, none, some true, some false, some true, some false],
   [some false, some false, some true, some true, some true, none, some false, some false, some true],
   [some true, some false, some false, some true, some false, some false, none, some true, some true],
   [some false, some true, some false, some false, some true, some false, some true, none, some true],
   [some false, some false, some true, some false, some false, some true, some true, some true, none]]

def role (m p : Fin 9) : Option Bool := (tbl.getD m.val []).getD p.val none

end OMA.A274332

set_option maxRecDepth 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a274332.main) := by
  intro h
  have hp : Nat.Prime (2 * 4 + 1) := (h 4 (by decide)).mp ⟨OMA.A274332.role, by decide, by decide⟩
  rcases hp.eq_one_or_self_of_dvd 3 ⟨3, rfl⟩ with h1 | h1 <;> exact absurd h1 (by decide)
