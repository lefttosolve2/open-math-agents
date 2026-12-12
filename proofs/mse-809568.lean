import OMAStatements.S_mse_809568
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_809568.main := by
  intro p _ G _ _ hc
  have hp : IsPGroup p G := IsPGroup.of_card (n := 2) (by rw [Nat.card_eq_fintype_card, hc])
  have : Nontrivial G := by
    rw [← Fintype.one_lt_card_iff_nontrivial, hc]
    exact Nat.one_lt_pow two_ne_zero (Fact.out : p.Prime).one_lt
  exact hp.center_nontrivial
