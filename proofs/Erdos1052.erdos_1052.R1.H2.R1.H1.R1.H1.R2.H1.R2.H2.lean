import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R2

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1.R2.H2

Hypothesis H2 of the reduction is a pure 2-adic congruence statement about the shifts
`p + 1` (simple prime divisors) and `1 + q ^ e` (repeated prime divisors). None of the
four conjuncts needs the unitary-perfect hypothesis: each is elementary modular arithmetic.

  * `p % 4 = 3` gives `4 ∣ p + 1`, hence `2 <= v_2(p + 1)`.
  * `p % 8 = 7` gives `8 ∣ p + 1`, hence `3 <= v_2(p + 1)`.
  * `q % 4 = 1` gives `q ^ e % 4 = 1`, so `1 + q ^ e % 4 = 2`, hence `v_2 = 1`.
  * `q` odd and `e` even give `q ^ e % 8 = 1` (an odd square is `1` mod `8`),
    so `1 + q ^ e % 8 = 2`, hence `v_2 = 1`.

The valuation is handled through `Nat.Prime.pow_dvd_iff_le_factorization`.
-/

lemma h2step_fact_two_ge_of_dvd {x k : ℕ} (hx : x ≠ 0) (h : 2 ^ k ∣ x) : k ≤ x.factorization 2 :=
  (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hx).mp h

lemma h2step_dvd_four_add_one {p : ℕ} (h : p % 4 = 3) : 4 ∣ p + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h]

lemma h2step_dvd_eight_add_one {p : ℕ} (h : p % 8 = 7) : 8 ∣ p + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h]

lemma h2step_two_le_fact_two_of_mod4 {p : ℕ} (h : p % 4 = 3) : 2 ≤ (p + 1).factorization 2 := by
  refine h2step_fact_two_ge_of_dvd (by omega) ?_
  have h4 := h2step_dvd_four_add_one h
  simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h4

lemma h2step_three_le_fact_two_of_mod8 {p : ℕ} (h : p % 8 = 7) : 3 ≤ (p + 1).factorization 2 := by
  refine h2step_fact_two_ge_of_dvd (by omega) ?_
  have h8 := h2step_dvd_eight_add_one h
  simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h8

lemma h2step_fact_two_eq_one_of_mod4 {x : ℕ} (h : x % 4 = 2) : x.factorization 2 = 1 := by
  have hx : x ≠ 0 := by omega
  have hx4 : x = 4 * (x / 4) + 2 := by
    have := Nat.div_add_mod x 4
    omega
  have h2dvd : 2 ∣ x := ⟨2 * (x / 4) + 1, by omega⟩
  have h4ndvd : ¬ 4 ∣ x := by
    intro h4
    have h0 : x % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
    omega
  have h1 : 1 ≤ x.factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hx).mp h2dvd
  have h2 : ¬ 2 ≤ x.factorization 2 := by
    intro hle
    refine h4ndvd (by simpa using ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hx).mpr hle))
  omega

lemma h2step_fact_two_eq_one_of_mod8 {x : ℕ} (h : x % 8 = 2) : x.factorization 2 = 1 := by
  refine h2step_fact_two_eq_one_of_mod4 ?_
  have hx8 : x = 8 * (x / 8) + 2 := by
    have := Nat.div_add_mod x 8
    omega
  rw [hx8, Nat.add_mod]
  have hz : (8 * (x / 8)) % 4 = 0 := by omega
  rw [hz]

lemma h2step_mod4_add_one_pow (q e : ℕ) (h : q % 4 = 1) : (1 + q ^ e) % 4 = 2 := by
  have hp : q ^ e % 4 = 1 := by
    rw [Nat.pow_mod, h]
    norm_num
  rw [Nat.add_mod, hp]

lemma h2step_odd_sq_mod8 (u : ℕ) (hu : Odd u) : u ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := hu
  have h8 : 8 ∣ 4 * (k * (k + 1)) := by
    obtain ⟨j, hj⟩ := Nat.even_mul_succ_self k
    exact ⟨j, by omega⟩
  have hcalc : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  rw [hcalc, Nat.add_mod, Nat.mod_eq_zero_of_dvd h8]

lemma h2step_mod8_add_one_pow (q e : ℕ) (hq : Odd q) (he : Even e) : (1 + q ^ e) % 8 = 2 := by
  obtain ⟨m, rfl⟩ := he
  have hpow : q ^ (m + m) = (q ^ m) ^ 2 := by rw [pow_add, pow_two]
  rw [hpow, Nat.add_mod, h2step_odd_sq_mod8 _ hq.pow]

lemma h2step_core (n : ℕ) :
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p % 4 = 3 →
      2 ≤ (p + 1).factorization 2) ∧
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p % 8 = 7 →
      3 ≤ (p + 1).factorization 2) ∧
    (∀ q ∈ n.primeFactors.erase 2, q % 4 = 1 →
      (1 + q ^ n.factorization q).factorization 2 = 1) ∧
    (∀ q ∈ n.primeFactors.erase 2, Even (n.factorization q) →
      (1 + q ^ n.factorization q).factorization 2 = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p _ _ hp4
    exact h2step_two_le_fact_two_of_mod4 hp4
  · intro p _ _ hp8
    exact h2step_three_le_fact_two_of_mod8 hp8
  · intro q _ hq4
    exact h2step_fact_two_eq_one_of_mod4 (h2step_mod4_add_one_pow q (n.factorization q) hq4)
  · intro q hq he
    have hmem : q ∈ n.primeFactors := (Finset.mem_erase.mp hq).2
    have hne : q ≠ 2 := (Finset.mem_erase.mp hq).1
    have hqprime : q.Prime := (Nat.mem_primeFactors.mp hmem).1
    have hqodd : Odd q := hqprime.odd_of_ne_two hne
    exact h2step_fact_two_eq_one_of_mod8 (h2step_mod8_add_one_pow q (n.factorization q) hqodd he)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R2.H2 := by
  intro n _
  exact h2step_core n
