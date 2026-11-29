import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2

-- Step Erdos1052.erdos_1052.R1.H2.R2.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R2.H3.R2
-- Credit: @Lexovian

open OMA.R_Erdos1052_erdos_1052_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R2

private lemma pow_mod_four_of_one (x k : ℕ) (hx : x % 4 = 1) : x ^ k % 4 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hx]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2.H2 := by
  intro n hn h8 q hq hqdvd
  have hpos : 0 < n := hn.2
  have hv1 : 1 ≤ padicValNat 2 n := two_dvd_of_isUnitaryPerfect hn
  have hdvd2n : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := two_pow_add_one_dvd_two_mul hn
  have hq_ne2 : q ≠ 2 := prime_ne_two_of_dvd_two_pow_add_one hv1 hqdvd
  have hq_n : q ∣ n := by
    rcases hq.dvd_mul.mp (dvd_trans hqdvd hdvd2n) with h2 | hn_dvd
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2) hq_ne2
    · exact hn_dvd
  have hq8 : q % 8 = 1 := h8 q hq hqdvd
  have hq9 : q ≠ 9 := by
    rintro rfl
    exact absurd hq (by decide)
  have hq2 : 2 ≤ q := hq.two_le
  refine ⟨Finset.mem_erase.mpr ⟨hq_ne2, Nat.mem_primeFactors.mpr ⟨hq, hq_n, hpos.ne'⟩⟩,
    by omega, ?_⟩
  have hmod1 : q ^ n.factorization q % 4 = 1 := pow_mod_four_of_one _ _ (by omega)
  have hne : 1 + q ^ n.factorization q ≠ 0 := by positivity
  have h2dvd : 2 ^ 1 ∣ 1 + q ^ n.factorization q := by omega
  have h4ndvd : ¬ 2 ^ 2 ∣ 1 + q ^ n.factorization q := by omega
  have hge : 1 ≤ (1 + q ^ n.factorization q).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h2dvd
  have hlt : ¬ 2 ≤ (1 + q ^ n.factorization q).factorization 2 := fun hle =>
    h4ndvd ((Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr hle)
  omega
