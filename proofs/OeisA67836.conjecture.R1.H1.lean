import OMAReductions.R_OeisA67836_conjecture_R1

/-!
# The primes up to 13 occur in A067836

Unfolding the recursion six times: the products are `1, 2, 6, 30, 210, 2730`, the least primes
above `product + 1` are `3, 5, 11, 37, 223, 2741`, so the terms are `2, 3, 5, 7, 13, 11`.
Each least prime is certified with `OeisA67836.leastPrimeAbove_eq`: it is prime and every
number strictly between the bound and it is composite.
-/

namespace OMA.A67836Small

open OeisA67836

theorem lpa2 : leastPrimeAbove 2 = 3 :=
  leastPrimeAbove_eq 2 3 (by norm_num) (by norm_num) (fun q h1 h2 => absurd h2 (by omega))

theorem lpa3 : leastPrimeAbove 3 = 5 :=
  leastPrimeAbove_eq 3 5 (by norm_num) (by norm_num) (fun q h1 h2 => by
    interval_cases q; norm_num)

theorem lpa7 : leastPrimeAbove 7 = 11 :=
  leastPrimeAbove_eq 7 11 (by norm_num) (by norm_num) (fun q h1 h2 => by
    interval_cases q <;> norm_num)

theorem lpa31 : leastPrimeAbove 31 = 37 :=
  leastPrimeAbove_eq 31 37 (by norm_num) (by norm_num) (fun q h1 h2 => by
    interval_cases q <;> norm_num)

theorem lpa211 : leastPrimeAbove 211 = 223 :=
  leastPrimeAbove_eq 211 223 (by norm_num) (by norm_num) (fun q h1 h2 => by
    interval_cases q <;> norm_num)

theorem lpa2731 : leastPrimeAbove 2731 = 2741 :=
  leastPrimeAbove_eq 2731 2741 (by norm_num) (by norm_num) (fun q h1 h2 => by
    interval_cases q <;> norm_num)

theorem state_succ (n : ℕ) : state (n + 1) =
    ⟨leastPrimeAbove ((state n).product + 1) - (state n).product,
      (state n).product * (leastPrimeAbove ((state n).product + 1) - (state n).product)⟩ := rfl

theorem state0 : state 0 = ⟨1, 1⟩ := rfl

theorem s1 : state 1 = ⟨2, 2⟩ := by
  rw [state_succ 0, state0]
  norm_num [lpa2]

theorem s2 : state 2 = ⟨3, 6⟩ := by
  rw [state_succ 1, s1]
  norm_num [lpa3]

theorem s3 : state 3 = ⟨5, 30⟩ := by
  rw [state_succ 2, s2]
  norm_num [lpa7]

theorem s4 : state 4 = ⟨7, 210⟩ := by
  rw [state_succ 3, s3]
  norm_num [lpa31]

theorem s5 : state 5 = ⟨13, 2730⟩ := by
  rw [state_succ 4, s4]
  norm_num [lpa211]

theorem s6 : state 6 = ⟨11, 30030⟩ := by
  rw [state_succ 5, s5]
  norm_num [lpa2731]

end OMA.A67836Small

open OMA.A67836Small in
theorem OMA.solution : OMA.R_OeisA67836_conjecture_R1.H1 := by
  intro p hp hp13
  interval_cases p
  · norm_num at hp
  · norm_num at hp
  · exact ⟨1, le_refl _, by rw [OeisA67836.a, s1]⟩
  · exact ⟨2, by norm_num, by rw [OeisA67836.a, s2]⟩
  · norm_num at hp
  · exact ⟨3, by norm_num, by rw [OeisA67836.a, s3]⟩
  · norm_num at hp
  · exact ⟨4, by norm_num, by rw [OeisA67836.a, s4]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num, by rw [OeisA67836.a, s6]⟩
  · norm_num at hp
  · exact ⟨5, by norm_num, by rw [OeisA67836.a, s5]⟩
