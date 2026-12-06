import OMAStatements.S_mse_1194504
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1194504.main := by
  intro G _ hG
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h3 : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact ⟨mulEquivOfPrimeCardEq hG h3⟩
