import OMAStatements.S_oeis_a002126
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a002126.main :=
  ⟨fun n => ((Finset.range (n + 1)).filter fun p =>
      (Nat.Prime p ∨ p = 0) ∧ (Nat.Prime (n - p) ∨ n - p = 0)).card,
    fun _ => rfl, fun _ hb => funext hb⟩
