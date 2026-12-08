import OMAReductions.R_Erdos137_erdos_137_R1_H2_R2

/-!
Step Erdos137.erdos_137.R1.H2.R2.H2. A prime factor `p` of `2 ^ (e + 2) * a ^ 2 * b ^ 3` divides
`2`, `a` or `b`. In the first case `p ^ 2 ∣ 2 ^ 2 ∣ 2 ^ (e + 2)`, in the second `p ^ 2 ∣ a ^ 2`,
and in the third `p ^ 2 ∣ p ^ 3 ∣ b ^ 3`. In each case `p ^ 2` divides the whole product.
-/

theorem OMA.solution : OMA.R_Erdos137_erdos_137_R1_H2_R2.H2 := by
  intro e a b p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ 2 ^ (e + 2) * a ^ 2 * b ^ 3 := Nat.dvd_of_mem_primeFactors hp
  rcases (Nat.Prime.dvd_mul hpp).mp hdvd with h1 | h3
  · rcases (Nat.Prime.dvd_mul hpp).mp h1 with h2 | h2
    · have h2' : p ∣ 2 := hpp.dvd_of_dvd_pow h2
      have hsq : p ^ 2 ∣ 2 ^ (e + 2) :=
        (pow_dvd_pow_of_dvd h2' 2).trans (pow_dvd_pow 2 (by omega))
      exact (hsq.mul_right _).mul_right _
    · have ha : p ∣ a := hpp.dvd_of_dvd_pow h2
      exact ((pow_dvd_pow_of_dvd ha 2).mul_left _).mul_right _
  · have hb : p ∣ b := hpp.dvd_of_dvd_pow h3
    have hsq : p ^ 2 ∣ b ^ 3 := (pow_dvd_pow p (by norm_num)).trans (pow_dvd_pow_of_dvd hb 3)
    exact hsq.mul_left _
