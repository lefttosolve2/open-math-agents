import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R3.H2
-- Credit: @heftystepon123-bit

open scoped BigOperators in
open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R3.H2 := by
  intro c hc _ a S b u ha hsub hS hbal t ht hct
  have htp : t.Prime := (hS t ht).1
  have ht_dvd : t ∣ u * ∏ p ∈ S, (1 + p) := by
    rw [hbal]; exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ ht) _
  rcases htp.dvd_mul.mp ht_dvd with htu | hts
  · left
    obtain ⟨q, hq, htd⟩ := (htp.prime.dvd_finsetProd_iff _).mp htu
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    by_cases hq2 : q = 2
    · subst hq2
      have hbf : b.factorization 2 = a := by
        dsimp only [b]
        rw [Nat.factorization_mul (pow_ne_zero a two_ne_zero) hc0, Finsupp.add_apply,
          Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd fun hd => by have := Nat.odd_iff.mp hc; omega]
        omega
      rw [hbf, add_comm] at htd; exact htd
    · have hbf : b.factorization q = c.factorization q := by
        dsimp only [b]
        rw [Nat.factorization_mul (pow_ne_zero a two_ne_zero) hc0, Finsupp.add_apply,
          Nat.prime_two.factorization_pow, Finsupp.single_apply, if_neg (Ne.symm hq2), zero_add]
      have hle : q ^ b.factorization q ≤ c := by
        rw [hbf]; exact Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) (Nat.ordProj_dvd c q)
      have htle : t ≤ 1 + q ^ b.factorization q := Nat.le_of_dvd (by omega) htd
      omega
  · right
    exact (htp.prime.dvd_finsetProd_iff _).mp hts
