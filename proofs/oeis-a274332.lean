import OMAStatements.S_oeis_a274332

namespace A274332Proof
open OMA.S_oeis_a274332

/-- Place the 9 players on a 3 × 3 grid with coordinates `(p / 3, p % 3)`.
In match `m`, player `m` rests; the 4 players sharing a row or column with `m`
form Team 1 (`some true`), and the remaining 4 players form Team 2 (`some false`).
Equivalently, this is the Paley conference matrix construction over `F_9`. -/
private def gridRole (m p : Fin 9) : Option Bool :=
  if m = p then none
  else if m.val / 3 = p.val / 3 ∨ m.val % 3 = p.val % 3 then some true
  else some false

private theorem gridRole_balanced : HasBalancedTournament 4 := by
  refine ⟨gridRole, ?_, ?_⟩ <;> decide

private theorem not_prime_nine : ¬ Nat.Prime 9 := by
  intro h
  have h3 : 3 ∣ 9 := ⟨3, rfl⟩
  rcases h.eq_one_or_self_of_dvd 3 h3 with h1 | h9 <;> omega

end A274332Proof

open A274332Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a274332.main) := by
  intro h
  have h9 : Nat.Prime (2 * 4 + 1) := (h 4 (by omega)).mp gridRole_balanced
  exact not_prime_nine h9
