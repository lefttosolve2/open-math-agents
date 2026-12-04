import OMAStatements.S_mse_3401085
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3401085.main := by
  intro n hn x y hx hy h
  haveI := Fact.mk Nat.prime_two
  have h1 := congrArg (padicValNat 2) h
  rw [padicValNat.pow, padicValNat.mul (a := 2) (b := x ^ n) (by norm_num) (by positivity), padicValNat.pow, padicValNat_self] at h1
  have h2 : n ∣ n * padicValNat 2 x + 1 := by
    rw [add_comm, ← h1]
    exact dvd_mul_right _ _
  have h3 : n ∣ 1 := (Nat.dvd_add_right (dvd_mul_right _ _)).mp h2
  have := Nat.le_of_dvd one_pos h3
  omega
