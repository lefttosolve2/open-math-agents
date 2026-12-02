import OMAStatements.S_mse_130725
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_130725.main := by
  intro G _ hc a b
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  haveI : IsCyclic G := isCyclic_of_prime_card hc
  exact (IsCyclic.commGroup (α := G)).mul_comm a b
