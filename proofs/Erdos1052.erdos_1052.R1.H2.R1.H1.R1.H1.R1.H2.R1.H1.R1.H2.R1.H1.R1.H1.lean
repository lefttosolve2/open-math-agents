import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @lukemuz
-- uses note #261074 (@ReSparkOS: the plan via 2^538 + 1, 5 and 3229)
-- The class is empty, so A = 0 works.  With a = padicValNat 2 n, a ≡ 2 (mod 4) and 269 ∣ a give
-- a = 538 k with k odd, so 2^538 + 1 ∣ 2^a + 1.  Both 5 and 3229 divide 2^538 + 1.  By `facts`
-- (with N = {3}), 3229 is then a simple prime of n, yet 5 ∣ 3229 + 1 while 5 ∣ 2^a + 1: contradiction.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, fun n h hiff he he4 _ _ h269 _ => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hle : ¬ 2 ≤ n.factorization r := fun hle =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hle⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h h3pf (by norm_num) hs
  rw [he, ha] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := fun c hc hd => by
    rw [Finset.mem_singleton]
    exact (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
  have F := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK E
  obtain ⟨j, hj⟩ := h269
  have hk : padicValNat 2 n = 538 * (j / 2) := by omega
  have hkodd : Odd (j / 2) := Nat.odd_iff.mpr (by omega)
  have hdiv : 2 ^ 538 + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow (2 ^ 538) 1 hkodd
    rwa [one_pow, ← pow_mul, ← hk] at this
  have h3229' : 3229 ∣ 2 ^ 538 + 1 := by
    have e : (2 : ℕ) ^ 538 = (2 ^ 256) ^ 2 * 2 ^ 26 := by rw [← pow_mul, ← pow_add]
    rw [e, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h3229 : 3229 ∣ 2 ^ padicValNat 2 n + 1 := h3229'.trans hdiv
  have h5 : 5 ∣ 2 ^ padicValNat 2 n + 1 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one he4
  have hmem := F.2.1 3229 (by norm_num) (by norm_num) (by simp) h3229
  exact F.2.2.2.1 5 (by norm_num) (by norm_num) (by simp) h5 3229 hmem (by norm_num)
