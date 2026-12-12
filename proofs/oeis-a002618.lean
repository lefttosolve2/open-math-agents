import OMAStatements.S_oeis_a002618

-- The implication inside IsAPPermutation is vacuous at c = 0 for n = 4.
-- This refutes only the formal statement. See the earlier counterexample:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7e2233e221f062002bbe4773af570aa12a401177/proofs/oeis-a002618.lean (via LTS Wiki)
open OMA.S_oeis_a002618 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a002618.main) := by
  intro h
  have eq := h 4 (by decide)
  have all (f : Fin 4 → Fin 4) : IsAPPermutation f := ⟨0, 0, by simp⟩
  simp only [all, and_true] at eq
  have card : Nat.card {f : Fin 4 → Fin 4 | Function.Bijective f} =
      Nat.card (Equiv.Perm (Fin 4)) := Nat.card_congr Equiv.bijectiveEquiv
  rw [card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at eq
  exact absurd eq (by unfold a; decide)
