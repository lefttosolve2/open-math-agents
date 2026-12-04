import OMAReductions.R_oeis_a128666_R1

-- Step oeis-a128666.R1.H1: hypothesis H1 of reduction oeis-a128666.R1
-- Credit: @eraZnus
-- The least generalized Wilson primes of orders 1..7 are 5, 2, 7, 10429, 5, 11, 17; each
-- divisibility is checked by kernel evaluation (the order-4 case computes 10425! mod 10429^2).

open OMA.S_oeis_a128666

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a128666_R1.H1 := by
  intro n hn1 hn7
  unfold IsGenWilsonPrime
  interval_cases n
  · exact ⟨5, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨7, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨10429, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨5, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨11, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨17, by norm_num, by norm_num, by decide +kernel⟩
