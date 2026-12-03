import OMAReductions.R_Erdos647_erdos_647_R3
import Mathlib

/-! Step Erdos647.erdos_647.R3.H1: multiplying by a prime at most doubles the divisor count. -/

open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R3.H1 := by
  intro u L hL
  induction L generalizing u with
  | nil => simp
  | cons p L ih =>
    have hp : p.Prime := hL p (by simp)
    have ih' := ih (u * p) (fun q hq => hL q (by simp [hq]))
    have h2 : (u * p).divisors.card ≤ 2 * u.divisors.card := by
      rw [Nat.divisors_mul]
      calc (u.divisors * p.divisors).card ≤ u.divisors.card * p.divisors.card :=
            Finset.card_mul_le
        _ = 2 * u.divisors.card := by rw [Nat.Prime.divisors hp]; simp [Finset.card_pair hp.one_lt.ne, mul_comm]
    calc (u * (p :: L).prod).divisors.card = (u * p * L.prod).divisors.card := by
          rw [List.prod_cons, mul_assoc]
      _ ≤ 2 ^ L.length * (u * p).divisors.card := ih'
      _ ≤ 2 ^ L.length * (2 * u.divisors.card) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (p :: L).length * u.divisors.card := by simp [pow_succ]; ring
