import OMAReductions.R_oeis_a249903_R2

open ArithmeticFunction in
theorem OMA.solution : OMA.R_oeis_a249903_R2.H1 := by
  intro n h
  have h1 : ∀ {m}, 1 < m → sigma 1 m ≠ 1 := fun {m} hm => by
    have : m ≤ sigma 1 m := by
      rw [sigma_one_apply]
      exact Finset.single_le_sum (fun d _ => Nat.zero_le d) (Nat.mem_divisors_self m (by omega))
    omega
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · exact absurd h Nat.not_prime_zero
    · exact ⟨2, 0, Nat.prime_two, rfl⟩
  set p := n.minFac
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  set k := n.factorization p
  set m := n / p ^ k
  have hsplit : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  by_cases hm1 : m = 1
  · exact ⟨p, k, hp, by rw [← hsplit, hm1, mul_one]⟩
  rw [← hsplit, isMultiplicative_sigma.map_mul_of_coprime
    ((Nat.coprime_ordCompl hp (show n ≠ 0 by omega)).pow_left k), Nat.prime_mul_iff] at h
  rcases h with ⟨_, e⟩ | ⟨_, e⟩
  · change sigma 1 m = 1 at e
    have hm0 : m ≠ 0 := fun h0 => by rw [h0, mul_zero] at hsplit; omega
    exact absurd e (h1 (Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨hm0, hm1⟩))
  · have hk : 1 ≤ k := (hp.dvd_iff_one_le_factorization (show n ≠ 0 by omega)).1 (Nat.minFac_dvd n)
    exact absurd e (h1 (Nat.one_lt_pow (by omega) hp.one_lt))
