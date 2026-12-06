import OMAStatements.S_mse_1216827
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1216827.main := by
  intro G _ _ hG a b
  have hpos : 0 < Nat.card G := Nat.card_pos
  interval_cases h : Nat.card G
  · haveI := (Nat.card_eq_one_iff_unique.mp h).1
    exact Subsingleton.elim _ _
  · haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    haveI := isCyclic_of_prime_card h
    exact (IsCyclic.isMulCommutative (α := G)).is_comm.comm a b
  · haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    haveI := isCyclic_of_prime_card h
    exact (IsCyclic.isMulCommutative (α := G)).is_comm.comm a b
  · haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have h4 : IsMulCommutative G := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by rw [h]; norm_num)
    exact h4.is_comm.comm a b
  · haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    haveI := isCyclic_of_prime_card h
    exact (IsCyclic.isMulCommutative (α := G)).is_comm.comm a b
