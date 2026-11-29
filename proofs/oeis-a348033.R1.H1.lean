import OMAReductions.R_oeis_a348033_R1

-- Step oeis-a348033.R1.H1: every even superperfect number is a power of 2 (Suryanarayana 1969)
-- Credit: @YevhenDiachenko0

open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a348033_R1.H1 := by
  intro x hx1 heven hsp
  have hx0 : x ≠ 0 := by omega
  rcases Nat.exists_eq_two_pow_mul_odd hx0 with ⟨k, u, hu_odd, hx_eq⟩
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    subst hk'
    simp only [pow_zero, one_mul] at hx_eq
    rw [hx_eq] at heven
    exact (Nat.not_even_iff_odd.mpr hu_odd) heven
  have hcop : Nat.Coprime (2 ^ k) u :=
    (Nat.coprime_two_left.mpr hu_odd).pow_left k
  have hsig_pow : sigma 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    have hgeom : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), (2 : ℕ) ^ i = 2 ^ (n + 1) - 1 := by
      intro n
      induction n with
      | zero => decide
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
        rw [pow_succ]
        omega
    exact hgeom k
  have hsig_x : sigma 1 x = (2 ^ (k + 1) - 1) * sigma 1 u := by
    rw [hx_eq, isMultiplicative_sigma.map_mul_of_coprime hcop, hsig_pow]
  by_cases hu1 : u = 1
  · exact ⟨k, by rw [hx_eq, hu1, mul_one]⟩
  · have hu_pos : 0 < u := by
      rcases hu_odd with ⟨m, rfl⟩
      omega
    have hu_gt1 : 1 < u := by omega
    have hsu_gt : u + 1 ≤ sigma 1 u := by
      rw [sigma_apply]
      have hsub : ({1, u} : Finset ℕ) ⊆ u.divisors := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rw [Nat.mem_divisors]
        rcases hd with rfl | rfl
        · exact ⟨one_dvd u, by omega⟩
        · exact ⟨dvd_rfl, by omega⟩
      have hpair : ∑ d ∈ ({1, u} : Finset ℕ), d ^ 1 = 1 + u := by
        rw [Finset.sum_pair (by omega)]
        simp
      have hle := Finset.sum_le_sum_of_subset (f := fun d => d ^ 1) hsub
      rw [hpair] at hle
      omega
    have h2k_ge : 4 ≤ 2 ^ (k + 1) := by
      have h1 : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    set A := 2 ^ (k + 1) - 1
    set B := sigma 1 u
    have hA_ge3 : 3 ≤ A := by omega
    have hB_pos : 0 < B := by omega
    have hAB_pos : 0 < A * B := Nat.mul_pos (by omega) hB_pos
    have hB_lt : B < A * B := by nlinarith
    have hsub : ({B, A * B} : Finset ℕ) ⊆ (A * B).divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Nat.mem_divisors]
      rcases hd with rfl | rfl
      · exact ⟨dvd_mul_left B A, by omega⟩
      · exact ⟨dvd_rfl, by omega⟩
    have hsum_ge : B + A * B ≤ sigma 1 (A * B) := by
      rw [sigma_apply]
      have hpair : ∑ d ∈ ({B, A * B} : Finset ℕ), d ^ 1 = B + A * B := by
        rw [Finset.sum_pair (ne_of_lt hB_lt)]
        simp
      rw [← hpair]
      exact Finset.sum_le_sum_of_subset (f := fun d => d ^ 1) hsub
    have hA1 : A + 1 = 2 ^ (k + 1) := by omega
    have hge1 : 2 ^ (k + 1) * B ≤ sigma 1 (A * B) := by
      have hring : (A + 1) * B = B + A * B := by ring
      rw [← hA1, hring]
      exact hsum_ge
    have hsp' : sigma 1 (A * B) = 2 ^ (k + 1) * u := by
      rw [← hsig_x, hsp, hx_eq, pow_succ]
      ring
    have hgt : 2 ^ (k + 1) * u < 2 ^ (k + 1) * B :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
