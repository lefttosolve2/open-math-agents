import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R1.H1
-- Credit: @trnorga

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1.H1 := by
  intro c a hc ha S b u h
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have h2c : 2 ∉ c.primeFactors := fun h2 => by
    have := (Nat.dvd_of_mem_primeFactors h2); rw [← even_iff_two_dvd] at this
    exact (Nat.not_even_iff_odd.2 hc) this
  have hpf : b.primeFactors = insert 2 c.primeFactors := by
    simp only [b]; rw [Nat.primeFactors_mul (by positivity) hc0,
      Nat.primeFactors_prime_pow (by omega) Nat.prime_two]; rfl
  have hfac : ∀ p, b.factorization p = (if p = 2 then a else 0) + c.factorization p := by
    intro p; simp only [b]
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two]
    by_cases hp : p = 2 <;> simp [hp]
  have hu : u = (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
    simp only [u]; rw [hpf, Finset.prod_insert h2c, hfac 2]
    simp only [if_true, Nat.factorization_eq_zero_of_not_dvd (fun h => h2c
      (Nat.mem_primeFactors.2 ⟨Nat.prime_two, h, hc0⟩)), add_zero]
    rw [add_comm 1]; congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [hfac p, if_neg (show ¬p = 2 from fun e => h2c (e ▸ hp)), zero_add]
  refine ⟨hu, ?_⟩
  have hd : 2 ^ a + 1 ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have : 2 ^ a + 1 ∣ u * ∏ p ∈ S, (1 + p) := hu ▸ Dvd.dvd.mul_right (dvd_mul_right _ _) _
    rw [h] at this; convert this using 1; simp only [b]; ring
  refine (Nat.Coprime.dvd_of_dvd_mul_left ?_ hd)
  refine Nat.Coprime.pow_right _ ?_
  rw [Nat.coprime_two_right]
  exact Even.add_one (by simp [Nat.even_pow]; omega)
