import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Credit: @NathanNT
open Finset

private lemma exp_charge (n : ℕ) : n * 2 ^ n ≤ 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : 2 ≤ n
    · rw [pow_succ, pow_succ]
      calc
        (n + 1) * (2 ^ n * 2) = ((n + 1) * 2) * 2 ^ n := by ring
        _ ≤ (3 * n) * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
        _ = n * 2 ^ n * 3 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ ih
    · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> decide

private lemma odd_shift_prod (S : Finset ℕ) :
    ordCompl[2] (∏ p ∈ S, (1 + p)) = ∏ p ∈ S, ordCompl[2] (1 + p) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd 1 Nat.prime_two).2 (by decide)
  | @insert p S hp ih => rw [prod_insert hp, prod_insert hp, Nat.ordCompl_mul, ih]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro A u e Q _ hQ hsq hu heq
  have h2 : ¬ 2 ∣ u := by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hu
  have hu' := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd u Nat.prime_two).2 (Or.inr h2)
  have he := congrArg (fun m => ordCompl[2] m) heq
  change ordCompl[2] (A * _) = ordCompl[2] ((2 ^ e * Q) * u) at he
  rw [Nat.ordCompl_mul, Nat.ordCompl_mul (2 ^ e * Q), Nat.ordCompl_self_pow_mul Q e Nat.prime_two,
      hu', odd_shift_prod] at he
  have term (p) (hp : p ∈ u.primeFactors) : 3 * ordCompl[2] (1 + p) ≤ 2 * p := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hn : p ≠ 2 := fun h => h2 (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have h3 : 3 ≤ p := by have := hprime.two_le; omega
    have heven : 2 ∣ 1 + p := by
      obtain ⟨m, hm⟩ := hprime.odd_of_ne_two hn
      omega
    rw [← Nat.ordCompl_div_of_dvd Nat.prime_two heven]
    have := Nat.ordCompl_le ((1 + p) / 2) 2
    omega
  have prodBound := Finset.prod_le_prod' term
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const,
      Nat.prod_primeFactors_of_squarefree hsq] at prodBound
  let r := u.primeFactors.card
  have hqu : u ≤ ordCompl[2] Q * u := Nat.le_mul_of_pos_left _ (Nat.ordCompl_pos 2 hQ.ne')
  have cost : 3 ^ r * u ≤ ordCompl[2] A * (2 ^ r * u) := calc
    _ ≤ 3 ^ r * (ordCompl[2] Q * u) := Nat.mul_le_mul_left _ hqu
    _ = ordCompl[2] A * (3 ^ r * ∏ p ∈ u.primeFactors, ordCompl[2] (1 + p)) := by rw [← he]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ prodBound
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ r * u from Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero hsq.ne_zero))
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right u (exp_charge r)).trans cost
