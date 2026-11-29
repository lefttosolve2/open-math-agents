import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R3.H2 := by
  intro c hc a S
  dsimp only
  intro _ha _hsub hS hbal t ht hct
  let b := 2 ^ a * c
  let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
  change u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p at hbal
  have htp : t.Prime := (hS t ht).1
  have ht_rhs : t ∣ (2 * b) * ∏ p ∈ S, p :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p => p) ht) (2 * b)
  rw [← hbal] at ht_rhs
  rcases htp.dvd_mul.mp ht_rhs with htu | htprod
  · obtain ⟨q, hqb, htq⟩ := htp.prime.exists_mem_finset_dvd htu
    obtain ⟨hqp, _, hb0⟩ := Nat.mem_primeFactors.mp hqb
    by_cases hq2 : q = 2
    · subst q
      have hnot2c : ¬ 2 ∣ c := by
        obtain ⟨k, hk⟩ := hc
        omega
      have hbf2 : b.factorization 2 = a := by
        dsimp only [b]
        rw [Nat.factorization_mul (pow_ne_zero a (by decide)) hc.pos.ne',
          Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hnot2c, add_zero]
      rw [hbf2, add_comm] at htq
      exact Or.inl htq
    · have hpow_b : q ^ b.factorization q ∣ 2 ^ a * c :=
        (hqp.pow_dvd_iff_le_factorization hb0).mpr le_rfl
      have hcop : (q ^ b.factorization q).Coprime (2 ^ a) :=
        ((hqp.coprime_iff_not_dvd.mpr fun hd =>
          hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hd)).pow_left _).pow_right a
      have hpow_c : q ^ b.factorization q ∣ c := hcop.dvd_of_dvd_mul_left hpow_b
      have hle_c : q ^ b.factorization q ≤ c := Nat.le_of_dvd hc.pos hpow_c
      have htle : t ≤ 1 + q ^ b.factorization q := Nat.le_of_dvd (by omega) htq
      omega
  · obtain ⟨y, hy, hty⟩ := htp.prime.exists_mem_finset_dvd htprod
    exact Or.inr ⟨y, hy, hty⟩
