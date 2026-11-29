import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R1

-- Credit: @Oceanswave
/-! Mod-6 classification and forced even-exponent repetition (`Erdos1052.erdos_1052.R6.H3.R1.H1`). -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R1.H1 := by
  intro n hn _ _ hmod3 p hp
  have hpM : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
  have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hpM
  have hpOdd : Odd p := hpP.odd_of_ne_two hp2
  have hpe1 : 1 ≤ n.factorization p :=
    (hpP.dvd_iff_one_le_factorization hn.2.ne').mp (Nat.dvd_of_mem_primeFactors hpM)
  have h3 : p ^ n.factorization p % 3 = 1 := hmod3 p hpM hp2
  have h2 : p ^ n.factorization p % 2 = 1 := Nat.odd_iff.mp (hpOdd.pow)
  have hge3 : 3 ≤ p ^ n.factorization p := by
    have hp3 : 3 ≤ p := by have := hpP.two_le; omega
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpP.pos hpe1
  have h6 : p ^ n.factorization p % 6 = 1 := by omega
  refine ⟨by omega, h6, fun hp32 => ?_⟩
  have heven : Even (n.factorization p) := by
    rcases Nat.even_or_odd (n.factorization p) with he | ho
    · exact he
    · exfalso
      obtain ⟨k, hk⟩ := ho
      have hpow3 : ∀ j : ℕ, p ^ (2 * j + 1) % 3 = 2 := by
        intro j
        induction j with
        | zero => simpa using hp32
        | succ j ih =>
          have hstep : p ^ (2 * (j + 1) + 1) = p ^ (2 * j + 1) * (p * p) := by ring
          rw [hstep, Nat.mul_mod, ih, Nat.mul_mod p p 3, hp32]
      have := hpow3 k
      rw [← hk] at this
      omega
  refine ⟨heven, by obtain ⟨k, hk⟩ := heven; omega, ?_⟩
  obtain ⟨m, hm⟩ := heven
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by have := Nat.odd_iff.mp hpOdd; omega
  have hsq4 : (p * p) % 4 = 1 := by
    rw [Nat.mul_mod]; rcases hp4 with h | h <;> rw [h]
  have hpow4 : ∀ j : ℕ, p ^ (j + j) % 4 = 1 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      have hstep : p ^ (j + 1 + (j + 1)) = p ^ (j + j) * (p * p) := by ring
      rw [hstep, Nat.mul_mod, ih, hsq4]
  have hm4 : p ^ (m + m) % 4 = 1 := hpow4 m
  rw [hm]
  have hne : 1 + p ^ (m + m) ≠ 0 := by positivity
  have h2d : 2 ^ 1 ∣ 1 + p ^ (m + m) := by omega
  have h4nd : ¬ 2 ^ 2 ∣ 1 + p ^ (m + m) := by omega
  have hge1 := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h2d
  have hlt2 : ¬ 2 ≤ (1 + p ^ (m + m)).factorization 2 :=
    fun h => h4nd ((Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h)
  omega
