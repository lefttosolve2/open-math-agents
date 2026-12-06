import OMAReductions.R_oeis_a306400_R1
-- Step oeis-a306400.R1.H1: hypothesis H1 of reduction oeis-a306400.R1
-- Credit: @muhuuh

/-!
A finite check. Write `p = 6k + 5` with `k ≤ 165`. For each of the 86 primes among these
an explicit prime `q` puts `p + q^2` in the middle of a twin prime pair (all primality facts
by `norm_num`); the other values of `k` give composite `p`.
-/

theorem OMA.solution : OMA.R_oeis_a306400_R1.H1 := by
  intro p hp hprime h5
  obtain ⟨k, rfl⟩ : ∃ k, p = 6 * k + 5 := ⟨p / 6, by omega⟩
  have hk : k ≤ 165 := by omega
  interval_cases k
  · use 5 <;> norm_num
  · use 7 <;> norm_num
  · use 5 <;> norm_num
  · use 7 <;> norm_num
  · use 11 <;> norm_num
  · exact absurd hprime (by norm_num)
  · use 23 <;> norm_num
  · use 5 <;> norm_num
  · use 7 <;> norm_num
  · use 7 <;> norm_num
  · exact absurd hprime (by norm_num)
  · use 11 <;> norm_num
  · exact absurd hprime (by norm_num)
  · use 5 <;> norm_num
  · use 7 <;> norm_num
  · exact absurd hprime (by norm_num)
  · use 7 <;> norm_num
  · use 11 <;> norm_num
  · use 5 <;> norm_num
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · use 7 <;> norm_num
  · use 701 <;> norm_num
  · exact absurd hprime (by norm_num)
  · use 7 <;> norm_num
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · use 5 <;> norm_num
  · use 5 <;> norm_num
  · use 7 <;> norm_num
  · exact absurd hprime (by norm_num)
  · use 7 <;> norm_num
  · use 41 <;> norm_num
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · use 11 <;> norm_num
  · use 7 <;> norm_num
  · use 19 <;> norm_num
  · exact absurd hprime (by norm_num)
  · use 13 <;> norm_num
  · use 5 <;> norm_num
  · use 7 <;> norm_num
  · use 31 <;> norm_num
  · exact absurd hprime (by norm_num)
  · use 17 <;> norm_num
  · exact absurd hprime (by norm_num)
  · use 13 <;> norm_num
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · use 11 <;> norm_num
  · use 31 <;> norm_num
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · use 41 <;> norm_num
  · use 13 <;> norm_num
  · use 31 <;> norm_num
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · use 7 <;> norm_num
  · use 29 <;> norm_num
  · exact absurd hprime (by norm_num)
  · use 11 <;> norm_num
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · use 37 <;> norm_num
  · exact absurd hprime (by norm_num)
  · use 13 <;> norm_num
  · exact absurd hprime (by norm_num)
  · use 53 <;> norm_num
  · use 11 <;> norm_num
  · exact absurd hprime (by norm_num)
  · use 19 <;> norm_num
  · use 19 <;> norm_num
  · exact absurd hprime (by norm_num)
  · use 11 <;> norm_num
  · exact absurd hprime (by norm_num)
  · use 13 <;> norm_num
  · exact absurd hprime (by norm_num)
  · use 23 <;> norm_num
  · use 37 <;> norm_num
  · exact absurd hprime (by norm_num)
  · use 7 <;> norm_num
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · use 41 <;> norm_num
  · use 23 <;> norm_num
  · use 7 <;> norm_num
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · use 29 <;> norm_num
  · use 5 <;> norm_num
  · use 71 <;> norm_num
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · use 5 <;> norm_num
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · use 13 <;> norm_num
  · use 29 <;> norm_num
  · use 13 <;> norm_num
  · use 13 <;> norm_num
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · use 59 <;> norm_num
  · use 97 <;> norm_num
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · use 11 <;> norm_num
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · use 37 <;> norm_num
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · use 17 <;> norm_num
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · use 7 <;> norm_num
  · exact absurd hprime (by norm_num)
  · use 7 <;> norm_num
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · use 5 <;> norm_num
  · exact absurd hprime (by norm_num)
  · use 7 <;> norm_num
  · exact absurd hprime (by norm_num)
  · use 157 <;> norm_num
  · use 29 <;> norm_num
  · exact absurd hprime (by norm_num)
  · use 43 <;> norm_num
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · use 5 <;> norm_num
  · use 13 <;> norm_num
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · use 13 <;> norm_num
  · use 79 <;> norm_num
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · use 11 <;> norm_num
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · use 11 <;> norm_num
  · exact absurd hprime (by norm_num)
  · use 11 <;> norm_num
  · use 29 <;> norm_num
  · use 23 <;> norm_num
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · use 7 <;> norm_num
  · use 41 <;> norm_num
  · use 7 <;> norm_num
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
