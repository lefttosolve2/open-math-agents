import OMAStatements.S_mse_313501
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_313501.main := by
  intro a ha n hn
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨k, hk⟩ := id ha
    rw [hk]
    have e : (2 * k + 1) ^ 2 ^ 1 - 1 = 4 * (k * (k + 1)) := by ring
    rw [e]
    obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
    rw [hm]
    exact ⟨m, by ring⟩
  | succ n hn ih =>
    obtain ⟨c, hc⟩ := ih
    have hodd : Odd (a ^ 2 ^ n) := ha.pow
    obtain ⟨d, hd⟩ := hodd
    have e : a ^ 2 ^ (n + 1) - 1 = (a ^ 2 ^ n - 1) * (a ^ 2 ^ n + 1) := by
      rw [pow_succ, pow_mul]
      ring
    rw [e, hc, hd]
    exact ⟨c * (d + 1), by ring⟩
