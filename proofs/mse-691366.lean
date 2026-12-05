import OMAStatements.S_mse_691366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_691366.main := by
  refine ⟨fun a b c => ?_, by first | norm_num | decide | rfl, by norm_num⟩
  refine ⟨Int.gcdA (Int.gcd a b) c * Int.gcdA a b, Int.gcdA (Int.gcd a b) c * Int.gcdB a b,
    Int.gcdB (Int.gcd a b) c, ?_⟩
  rw [Int.gcd_eq_gcd_ab (Int.gcd a b : ℤ) c, Int.gcd_eq_gcd_ab a b]
  ring
