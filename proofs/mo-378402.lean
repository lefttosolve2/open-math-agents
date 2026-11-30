import OMAStatements.S_mo_378402

-- σ(q^k) = 2a with a odd (it is k + 1 ≡ 2 mod 4) and prime to q; a σ(n^2) = q^k n^2, so with
-- σ(n^2) = n t we get a t = q^k n, hence a ∣ n ∣ σ(n^2), and σ(n^2) is odd: the gcd is a.

namespace OMA.P378402

theorem geom_mod4 {q : ℕ} (hq : q % 4 = 1) :
    ∀ k : ℕ, (∑ i ∈ Finset.range (k + 1), q ^ i) % 4 = (k + 1) % 4 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have : q ^ (k + 1) % 4 = 1 := by rw [Nat.pow_mod, hq]; simp
    rw [this]
    omega

theorem geom_q (q k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), q ^ i = q * (∑ i ∈ Finset.range k, q ^ i) + 1 := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_comm]

end OMA.P378402

open OMA.P378402 in
theorem OMA.solution : type_of% @OMA.S_mo_378402.main := by
  intro q k n hq hq4 hk4 hqn hodd hperf hdiv
  set A := ArithmeticFunction.sigma 1 (q ^ k) with hA
  set B := ArithmeticFunction.sigma 1 (n ^ 2) with hB
  have hAB : A * B = 2 * (q ^ k * n ^ 2) := by
    rw [hA, hB, ← ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (Nat.Coprime.pow k 2 hqn), hperf]
  have hAsum : A = ∑ i ∈ Finset.range (k + 1), q ^ i :=
    ArithmeticFunction.sigma_one_apply_prime_pow hq
  have hA4 : A % 4 = 2 := by rw [hAsum, geom_mod4 hq4]; omega
  obtain ⟨a, ha⟩ : ∃ a, A = 2 * a := ⟨A / 2, by omega⟩
  have hao : a % 2 = 1 := by omega
  have haq : Nat.Coprime a q := by
    have hcA : Nat.Coprime q A := by
      rw [Nat.Prime.coprime_iff_not_dvd hq, hAsum, geom_q]
      intro h
      have h1 : q ∣ 1 := (Nat.dvd_add_right (dvd_mul_right q _)).1 h
      exact hq.one_lt.ne' (Nat.dvd_one.1 h1)
    exact (Nat.Coprime.coprime_dvd_right ⟨2, by rw [ha]; ring⟩ hcA).symm
  have haB : a * B = q ^ k * n ^ 2 := by
    have : 2 * (a * B) = 2 * (q ^ k * n ^ 2) := by rw [← hAB, ha]; ring
    omega
  have hBodd : Odd B := by
    rw [← haB] at hodd
    exact (Nat.odd_mul.1 hodd).2
  obtain ⟨t, ht⟩ := hdiv
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hodd
    · exact h
  have hat : a * t = q ^ k * n := by
    have : n * (a * t) = n * (q ^ k * n) := by
      calc n * (a * t) = a * (n * t) := by ring
        _ = q ^ k * n ^ 2 := by rw [← ht, haB]
        _ = n * (q ^ k * n) := by ring
    exact Nat.eq_of_mul_eq_mul_left hn0 this
  have han : a ∣ n :=
    (Nat.Coprime.pow_right k haq).dvd_of_dvd_mul_left ⟨t, hat.symm⟩
  obtain ⟨c, hc⟩ : a ∣ B := by rw [ht]; exact Dvd.dvd.mul_right han t
  have hco : Odd c := by
    rw [hc] at hBodd
    exact (Nat.odd_mul.1 hBodd).2
  rw [ha, hc, mul_comm 2 a, Nat.gcd_mul_left, Nat.coprime_two_left.2 hco]
  omega
