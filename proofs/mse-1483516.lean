import OMAStatements.S_mse_1483516
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1483516.main := by
  intro n p hn hp h
  have hlt : n < p := by
    by_contra hc
    push_neg at hc
    have h1 : p ∣ n.factorial := Nat.dvd_factorial hp.pos hc
    have h2 : p ∣ 1 := (Nat.dvd_add_right h1).1 h
    exact hp.one_lt.ne' (Nat.dvd_one.1 h2)
  refine ⟨?_, hlt⟩
  rcases hp.eq_two_or_odd' with h2 | ho
  · exfalso
    omega
  · exact ho
