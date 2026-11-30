import OMAReductions.R_opg_sum_of_prime_and_semiprime_conjecture_R1
import Mathlib

/-! Forget the ordering constraint on the two summands. -/

theorem OMA.solution : OMA.R_opg_sum_of_prime_and_semiprime_conjecture_R1.H2 := by
  intro h n hn he
  obtain ⟨p, s, hp, hpo, hs, hso, hsum, _⟩ := h n hn he
  exact ⟨p, s, hp, hpo, hs, hso, hsum⟩
