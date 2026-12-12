import OMAStatements.S_mse_3080393
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3080393.main := by
  intro a b c d h1 h3
  by_cases hs : a + b = 0
  · have hb : b = -a := by linarith
    have hd : d = -c := by linarith
    have hodd : Odd 2009 := by decide
    rw [hb, hd, hodd.neg_pow, hodd.neg_pow]
    ring
  · have hp : a * b = c * d := by
      have e1 : a ^ 3 + b ^ 3 = (a + b) ^ 3 - 3 * (a * b) * (a + b) := by ring
      have e2 : c ^ 3 + d ^ 3 = (c + d) ^ 3 - 3 * (c * d) * (c + d) := by ring
      rw [e1, e2, h1] at h3
      have hz : (a * b - c * d) * (c + d) = 0 := by
        linear_combination (-1 / 3 : ℝ) * h3
      rw [← h1] at hz
      rcases mul_eq_zero.mp hz with h | h
      · linarith
      · exact absurd h hs
    have hq : (c - a) * (c - b) = 0 := by
      have hd : d = a + b - c := by linarith
      rw [hd] at hp
      linear_combination hp
    rcases mul_eq_zero.mp hq with h | h
    · have hc : c = a := by linarith
      have hd : d = b := by linarith
      rw [hc, hd]
    · have hc : c = b := by linarith
      have hd : d = a := by linarith
      rw [hc, hd, add_comm]
