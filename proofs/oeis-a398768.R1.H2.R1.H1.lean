import OMAReductions.R_oeis_a398768_R1_H2_R1

-- Credit: @maaaakks

private lemma sum_parity_of_odd_digits (digits : List ℕ)
    (oddDigits : ∀ d ∈ digits, d % 2 = 1) : digits.sum % 2 = digits.length % 2 := by
  induction digits with
  | nil => rfl
  | cons d digits ih =>
      have headParity := oddDigits d (by simp)
      have tailParity := ih (fun e he => oddDigits e (List.mem_cons_of_mem _ he))
      simp only [List.sum_cons, List.length_cons]
      omega

theorem OMA.solution : OMA.R_oeis_a398768_R1_H2_R1.H1 := by
  intro k oddK allowed _ evenLength divides
  have oddDigits : ∀ d ∈ Nat.digits 10 k, d % 2 = 1 := by
    intro d hd
    rcases allowed d hd with rfl | rfl | rfl | rfl <;> decide
  have evenSum : 2 ∣ (Nat.digits 10 k).sum := by
    rw [Nat.dvd_iff_mod_eq_zero, sum_parity_of_odd_digits _ oddDigits]
    exact Nat.even_iff.mp evenLength
  have evenProduct : 2 ∣ (Nat.digits 10 k).prod * (Nat.digits 10 k).sum :=
    dvd_mul_of_dvd_right evenSum _
  have evenK := Nat.mod_eq_zero_of_dvd (evenProduct.trans divides)
  omega
