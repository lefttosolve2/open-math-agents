import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R3
-- Credit: @heftystepon123-bit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R3.H2 := by
  intro n hn hnsq ha4 S hS
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hnpos.ne'] at hsum
  have hfact2 : n.factorization 2 = padicValNat 2 n :=
    Nat.factorization_def n Nat.prime_two
  have h2dvd_pow : 2 ^ padicValNat 2 n ∣ n := by
    rw [← hfact2]
    exact Nat.ordProj_dvd n 2
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hnpos.ne'⟩
    exact (dvd_pow_self 2 (by omega : padicValNat 2 n ≠ 0)).trans h2dvd_pow
  refine ⟨?_, ?_, ?_⟩
  · set m := n / 2 ^ padicValNat 2 n
    have hm_dvd : m ∣ n := Nat.div_dvd_of_dvd h2dvd_pow
    have hm_pos : 0 < m :=
      Nat.div_pos (Nat.le_of_dvd hnpos h2dvd_pow) (by positivity)
    have h2ndvd_m : ¬ 2 ∣ m := by
      have hmul : m * 2 ^ padicValNat 2 n = n := Nat.div_mul_cancel h2dvd_pow
      intro h2m
      have : 2 ^ (padicValNat 2 n + 1) ∣ n := by
        obtain ⟨k, hk⟩ := h2m
        refine ⟨k, ?_⟩
        calc
          n = m * 2 ^ padicValNat 2 n := hmul.symm
          _ = (2 * k) * 2 ^ padicValNat 2 n := by rw [hk]
          _ = 2 ^ (padicValNat 2 n + 1) * k := by rw [pow_succ]; ring
      have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hnpos.ne').mp this
      omega
    have hnot_sq : ∃ x : ℕ, x * x ∣ m ∧ ¬ IsUnit x := by
      simpa [Squarefree] using hnsq
    obtain ⟨x, hx_dvd, hx_nu⟩ := hnot_sq
    have hx_ne0 : x ≠ 0 := by
      rintro rfl
      simp at hx_dvd
      omega
    have hx_ne1 : x ≠ 1 := by
      intro h1
      exact hx_nu (h1 ▸ isUnit_one)
    obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hx_ne1
    have hp2_dvd_m : p ^ 2 ∣ m := by
      rw [pow_two]
      exact (mul_dvd_mul hpx hpx).trans hx_dvd
    have hp2_ne : p ≠ 2 := by
      rintro rfl
      exact h2ndvd_m ((dvd_pow_self 2 (by decide : 2 ≠ 0)).trans hp2_dvd_m)
    exact ⟨p, (hS p).mpr ⟨hp, hp2_ne, hp2_dvd_m.trans hm_dvd⟩⟩
  · have hseed_dvd_2n : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
      rw [← hsum, add_comm, ← hfact2]
      exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
    have hseed_odd : Odd (2 ^ padicValNat 2 n + 1) := by
      obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : padicValNat 2 n ≠ 0)
      exact ⟨k, by omega⟩
    have hseed_dvd_n : 2 ^ padicValNat 2 n + 1 ∣ n :=
      (Nat.coprime_two_right.mpr hseed_odd).dvd_of_dvd_mul_left hseed_dvd_2n
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hpne2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hseed_odd
      omega
    exact Finset.mem_erase.mpr
      ⟨hpne2, Nat.mem_primeFactors.mpr ⟨hprime, hdvd.trans hseed_dvd_n, hnpos.ne'⟩⟩
  · intro p hp
    obtain ⟨hp_sdiff, hp_eq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp_er, _⟩ := Finset.mem_sdiff.mp hp_sdiff
    obtain ⟨hpne2, hpmem⟩ := Finset.mem_erase.mp hp_er
    have hprime := Nat.prime_of_mem_primeFactors hpmem
    have hp3 : 3 ≤ p := by
      have := hprime.two_le
      omega
    set k := (p + 1).factorization 2
    have hk2 : 2 ≤ k := by
      by_contra! hlt
      interval_cases k <;> simp at hp_eq <;> omega
    have h4 : 4 ∣ p + 1 := by
      rw [hp_eq]
      exact (show 4 = 2 ^ 2 by decide) ▸ Nat.pow_dvd_pow 2 hk2
    exact ⟨hk2, by omega⟩
