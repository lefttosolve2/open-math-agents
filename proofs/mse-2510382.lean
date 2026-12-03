import OMAStatements.S_mse_2510382
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2510382.main := by
  intro p _ n hn
  classical
  calc (Finset.univ.filter (fun x : ZMod p => x ^ n = 1)).card ≤ (Polynomial.nthRoots n (1 : ZMod p)).toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
        exact hx.2
    _ ≤ Multiset.card (Polynomial.nthRoots n (1 : ZMod p)) := Multiset.toFinset_card_le _
    _ ≤ n := Polynomial.card_nthRoots n 1
