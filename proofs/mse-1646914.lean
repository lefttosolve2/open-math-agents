import OMAStatements.S_mse_1646914
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1646914.main := by
  have ht : Nat.totient 55 = 40 := by
    rw [show (55 : ℕ) = 5 * 11 by norm_num, Nat.totient_mul (by norm_num), Nat.totient_prime (by norm_num),
      Nat.totient_prime (by norm_num)]
  have h40 : ∀ z : (ZMod 55)ˣ, z ^ 40 = 1 := fun z => by
    have := ZMod.pow_totient z
    rwa [ht] at this
  have key : ∀ z : (ZMod 55)ˣ, (z ^ 3) ^ 27 = z := fun z => by
    rw [← pow_mul, show 3 * 27 = 40 * 2 + 1 by norm_num, pow_succ, pow_mul, h40, one_pow, one_mul]
  intro x y h
  calc x = (x ^ 3) ^ 27 := (key x).symm
    _ = (y ^ 3) ^ 27 := by rw [h]
    _ = y := key y
