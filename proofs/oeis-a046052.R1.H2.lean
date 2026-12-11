import OMAReductions.R_oeis_a046052_R1

theorem OMA.solution : OMA.R_oeis_a046052_R1.H2 := by
  show 2 ≤ (2 ^ (2 ^ 5) + 1).primeFactorsList.length
  have h : (2 ^ (2 ^ 5) + 1 : ℕ) = 641 * 6700417 := by norm_num
  have hp : (641 * 6700417 : ℕ).primeFactorsList.Perm ([641] ++ [6700417]) := by
    have := Nat.perm_primeFactorsList_mul (a := 641) (b := 6700417) (by norm_num) (by norm_num)
    rwa [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 641),
      Nat.primeFactorsList_prime (by norm_num : Nat.Prime 6700417)] at this
  rw [h, hp.length_eq]
  simp
