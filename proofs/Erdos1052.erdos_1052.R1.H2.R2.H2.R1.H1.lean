import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R1
-- Credit: @heftystepon123-bit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1.H1 := by
  intro n hn hnsq
  have hnpos : 0 < n := hn.2
  have hfact2 : n.factorization 2 = padicValNat 2 n :=
    Nat.factorization_def n Nat.prime_two
  have h2dvd_pow : 2 ^ padicValNat 2 n ∣ n := by
    rw [← hfact2]
    exact Nat.ordProj_dvd n 2
  set m := n / 2 ^ padicValNat 2 n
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
  obtain ⟨r, hr, hrx⟩ := Nat.exists_prime_and_dvd hx_ne1
  have hr2_dvd_m : r ^ 2 ∣ m := by
    rw [pow_two]
    exact (mul_dvd_mul hrx hrx).trans hx_dvd
  have hrne2 : r ≠ 2 := by
    rintro rfl
    exact h2ndvd_m ((dvd_pow_self 2 (by decide : 2 ≠ 0)).trans hr2_dvd_m)
  have hr2_dvd_n : r ^ 2 ∣ n := hr2_dvd_m.trans hm_dvd
  have hrmem : r ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr, (dvd_pow_self r (by decide : 2 ≠ 0)).trans hr2_dvd_n, hnpos.ne'⟩
  have hrfact : 2 ≤ n.factorization r :=
    (hr.pow_dvd_iff_le_factorization hnpos.ne').mp hr2_dvd_n
  exact ⟨r, hrmem, hrne2, hrfact⟩
