import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R3

/-! Step Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H1.R3.H2.
A prime `t ∈ S` divides the right-hand side, hence `u` or some `1 + y` with `y ∈ S`.
Factors of `u` are `1 + 2^a` and `1 + q^e` with `q^e ∣ c`, and the latter are `≤ c + 1 < t`. -/

namespace OMA.P_Erdos1052_R2_H2_R1_H3_R2_H1_R3_H2

/-- For an odd prime `q`, the `q`-adic exponent of `2^a * c` is that of `c`. -/
theorem factorization_odd {a c q : ℕ} (hc : c ≠ 0) (hq : q ≠ 2) :
    (2 ^ a * c).factorization q = c.factorization q := by
  rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hc, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hq),
    zero_add]

/-- The `2`-adic exponent of `2^a * c` with `c` odd is `a`. -/
theorem factorization_two {a c : ℕ} (hc : Odd c) :
    (2 ^ a * c).factorization 2 = a := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hc0, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by simpa [Nat.odd_iff, Nat.dvd_iff_mod_eq_zero] using hc),
    add_zero]

end OMA.P_Erdos1052_R2_H2_R1_H3_R2_H1_R3_H2

open OMA.P_Erdos1052_R2_H2_R1_H3_R2_H1_R3_H2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R3.H2 := by
  intro c hc a S b u _ _ hS heq t ht hct
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have htp : t.Prime := (hS t ht).1
  have htR : t ∣ (2 * b) * ∏ p ∈ S, p :=
    Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ ht) _
  rw [← heq] at htR
  rcases (Nat.Prime.dvd_mul htp).mp htR with hu | hy
  · obtain ⟨q, hq, htq⟩ := (Prime.dvd_finsetProd_iff htp.prime _).mp hu
    by_cases hq2 : q = 2
    · subst hq2
      left
      rw [show b = 2 ^ a * c from rfl, factorization_two hc, add_comm] at htq
      exact htq
    · exfalso
      rw [show b = 2 ^ a * c from rfl, factorization_odd hc0 hq2] at htq
      have hle : q ^ c.factorization q ≤ c := Nat.le_of_dvd (Nat.pos_of_ne_zero hc0)
        (Nat.ordProj_dvd c q)
      have := Nat.le_of_dvd (by positivity) htq
      omega
  · right
    obtain ⟨y, hy, hty⟩ := (Prime.dvd_finsetProd_iff htp.prime _).mp hy
    exact ⟨y, hy, hty⟩
