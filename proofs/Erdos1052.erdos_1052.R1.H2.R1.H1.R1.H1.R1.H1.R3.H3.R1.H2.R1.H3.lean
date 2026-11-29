import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1.H2.R1.H3 (dyadic and ternary charges of the stripped balance)
-- Credit: @dogaozden (Claude Opus 5.5)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1.H3
  intro a P hP ha he h
  have hP0 : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have hP1 : ∀ p ∈ P, p + 1 ≠ 0 := fun p _ => by omega
  have hA : 2 ^ a + 1 ≠ 0 := by positivity
  have hprod1 : (∏ p ∈ P, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP1
  have hprod0 : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP0
  have key : ∀ q : ℕ, (2 ^ a + 1).factorization q + (256 : ℕ).factorization q
      + ∑ p ∈ P, (p + 1).factorization q
      = (2 ^ (a + 1)).factorization q + (243 : ℕ).factorization q + ∑ p ∈ P, p.factorization q := by
    intro q
    have e := congrArg (fun m => m.factorization q) h
    rw [Nat.factorization_mul (by positivity) hprod1, Nat.factorization_mul hA (by norm_num),
      Nat.factorization_mul (by positivity) hprod0, Nat.factorization_mul (by positivity) (by norm_num),
      Nat.factorization_prod hP1, Nat.factorization_prod hP0] at e
    simpa only [Finsupp.add_apply, Finsupp.finsetSum_apply] using e
  have z2 : ∑ p ∈ P, p.factorization 2 = 0 := Finset.sum_eq_zero fun p hp =>
    Nat.factorization_eq_zero_of_not_dvd fun d => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp d
      have := (hP p hp).2; omega
  have z3 : ∑ p ∈ P, p.factorization 3 = 0 := Finset.sum_eq_zero fun p hp =>
    Nat.factorization_eq_zero_of_not_dvd fun d => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp d
      have := (hP p hp).2; omega
  have a2 : (2 ^ a + 1).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd fun d => by
    have h2 : (2:ℕ) ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have := (Nat.dvd_add_right h2).mp d
    norm_num at this
  have a3 : (2 ^ a + 1).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd fun d => by
    obtain ⟨k, rfl⟩ := he
    have hm : (2 ^ (k + k) + 1) % 3 = 2 := by
      rw [← two_mul, pow_mul]; norm_num [Nat.add_mod, Nat.pow_mod]
    omega
  have f256_2 : (256 : ℕ).factorization 2 = 8 := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]; simp
  have f256_3 : (256 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have f243_2 : (243 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have f243_3 : (243 : ℕ).factorization 3 = 5 := by
    rw [show (243 : ℕ) = 3 ^ 5 by norm_num, Nat.Prime.factorization_pow Nat.prime_three]; simp
  have p2 : (2 ^ (a + 1)).factorization 2 = a + 1 := by
    rw [Nat.Prime.factorization_pow Nat.prime_two]; simp
  have p3 : (2 ^ (a + 1)).factorization 3 = 0 := by
    rw [Nat.Prime.factorization_pow Nat.prime_two]; simp
  have k2 := key 2
  have k3 := key 3
  rw [a2, f256_2, z2, f243_2, p2] at k2
  rw [a3, f256_3, z3, f243_3, p3] at k3
  have c2 : ∑ p ∈ P, padicValNat 2 (p + 1) = ∑ p ∈ P, (p + 1).factorization 2 :=
    Finset.sum_congr rfl fun p _ => (Nat.factorization_def _ Nat.prime_two).symm
  have c3 : ∑ p ∈ P, padicValNat 3 (p + 1) = ∑ p ∈ P, (p + 1).factorization 3 :=
    Finset.sum_congr rfl fun p _ => (Nat.factorization_def _ Nat.prime_three).symm
  rw [c2, c3]
  constructor <;> omega
