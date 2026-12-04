import OMAStatements.S_oeis_a274332

namespace OMA.A274332Disproof

/-- Rows are matches; `none` rests, `some true` is Team 1, `some false` is Team 2.
This is the Paley-type tournament over the field with nine elements. -/
def rows : List (List (Option Bool)) :=
  [[none, some true, some true, some true, some false, some false, some true, some false, some false],
   [some true, none, some true, some false, some true, some false, some false, some true, some false],
   [some true, some true, none, some false, some false, some true, some false, some false, some true],
   [some true, some false, some false, none, some true, some true, some true, some false, some false],
   [some false, some true, some false, some true, none, some true, some false, some true, some false],
   [some false, some false, some true, some true, some true, none, some false, some false, some true],
   [some true, some false, some false, some true, some false, some false, none, some true, some true],
   [some false, some true, some false, some false, some true, some false, some true, none, some true],
   [some false, some false, some true, some false, some false, some true, some true, some true, none]]

def role (m p : Fin (2 * 4 + 1)) : Option Bool :=
  (rows.getD m.val []).getD p.val none

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tournament : OMA.S_oeis_a274332.HasBalancedTournament 4 :=
  ⟨role, by decide, by decide⟩

end OMA.A274332Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a274332.main) := by
  intro h
  have h9 : Nat.Prime (2 * 4 + 1) := (h 4 (by decide)).mp OMA.A274332Disproof.tournament
  exact absurd h9 (by decide)
