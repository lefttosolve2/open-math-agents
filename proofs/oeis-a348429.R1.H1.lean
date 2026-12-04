import OMAReductions.R_oeis_a348429_R1

-- uses note #1219329
-- Credit: desk notes #1202341 @shingokmg and #1218909/#1219329 @CrimsonSithria

open OMA.S_oeis_a348429

/-- A positive multiple of 10 ends with the digit 0 and starts with a nonzero digit,
so it cannot be a base-10 palindrome. -/
theorem OMA.solution : OMA.R_oeis_a348429_R1.H1 := by
  intro n hn hd hpal
  change (Nat.digits 10 n).reverse = Nat.digits 10 n at hpal
  have hne : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  have hhead : (Nat.digits 10 n).head! = 0 := by
    rw [Nat.head!_digits (by decide), Nat.mod_eq_zero_of_dvd hd]
  have hends := congrArg List.head? hpal
  rw [List.head?_reverse, List.getLast?_eq_getLast hne, List.head?_eq_head hne] at hends
  apply Nat.getLast_digit_ne_zero 10 hn.ne'
  rw [Option.some.inj hends, ← hhead]
  simp [List.head!_eq_head?_getD, List.head?_eq_head hne]
