import OMAStatements.S_mse_2522600
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2522600.main := by
  refine ⟨?_, Set.to_countable _⟩
  have hinj : Function.Injective (fun k : ℕ => 10 ^ k * 7) := fun a b h => by
    have h' : 10 ^ a = 10 ^ b := Nat.eq_of_mul_eq_mul_right (by norm_num) h
    exact Nat.pow_right_injective (by norm_num) h'
  refine Set.infinite_of_injective_forall_mem hinj (fun k => ?_)
  show (Nat.digits 10 (10 ^ k * 7)).count 7 = 1
  rw [Nat.digits_base_pow_mul (by norm_num) (by norm_num)]
  have h7 : Nat.digits 10 7 = [7] := by norm_num
  rw [h7]
  simp [List.count_replicate]
