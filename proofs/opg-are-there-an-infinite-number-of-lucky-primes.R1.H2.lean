import OMAReductions.R_opg_are_there_an_infinite_number_of_lucky_primes_R1

-- Step opg-are-there-an-infinite-number-of-lucky-primes.R1.H2: hypothesis H2 of reduction opg-are-there-an-infinite-number-of-lucky-primes.R1
-- The reduction file already proves this hypothesis as `transfer_is_proved`.

theorem OMA.solution : OMA.R_opg_are_there_an_infinite_number_of_lucky_primes_R1.H2 := by
  exact OMA.R_opg_are_there_an_infinite_number_of_lucky_primes_R1.transfer_is_proved
