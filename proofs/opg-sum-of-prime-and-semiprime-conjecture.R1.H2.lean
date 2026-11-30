import OMAReductions.R_opg_sum_of_prime_and_semiprime_conjecture_R1
-- Step opg-sum-of-prime-and-semiprime-conjecture.R1.H2: hypothesis H2 of reduction opg-sum-of-prime-and-semiprime-conjecture.R1
-- Credit: @ehsanmok
-- Dropping the extra conjunct p <= s from each witness. The reduction file proves the same in-file as
-- transfer_is_proved (by PetrouilFan); same argument.

theorem OMA.solution : OMA.R_opg_sum_of_prime_and_semiprime_conjecture_R1.H2 := by
  intro h n hn he
  obtain ⟨p, s, h1, h2, h3, h4, h5, -⟩ := h n hn he
  exact ⟨p, s, h1, h2, h3, h4, h5⟩
