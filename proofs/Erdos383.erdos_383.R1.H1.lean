import OMAReductions.R_Erdos383_erdos_383_R1

-- Step Erdos383.erdos_383.R1.H1
-- Credit: @xor2k

theorem OMA.solution : OMA.R_Erdos383_erdos_383_R1.H1 := by
  intro h k
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  rcases k with _ | k
  · obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (N + 1)
    refine ⟨p, ⟨hp_prime, ?_⟩, by omega⟩
    simp only [Finset.Icc_self, Finset.prod_singleton, add_zero]
    rw [sq, Nat.maxPrimeFac_mul hp_prime.ne_zero hp_prime.ne_zero,
      hp_prime.maxPrimeFac_eq_self, max_self]
  · obtain ⟨p, hp_ge, hp_prime, hsmooth⟩ := h (k + 1) (by omega) (N + 1)
    refine ⟨p, ⟨hp_prime, ?_⟩, by omega⟩
    set P : ℕ := ∏ i ∈ Finset.Icc 0 (k + 1), (p ^ 2 + i)
    have hP_pos : 0 < P := Finset.prod_pos fun i _ => by
      have := hp_prime.pos
      positivity
    have hP_gt1 : 1 < P := by
      have h0 : 0 ∈ Finset.Icc 0 (k + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hdvd : p ^ 2 + 0 ∣ P := Finset.dvd_prod_of_mem (fun i => p ^ 2 + i) h0
      have hle : p ^ 2 ≤ P := Nat.le_of_dvd hP_pos (by simpa using hdvd)
      have := hp_prime.two_le
      nlinarith
    have hp_dvd : p ∣ P := by
      have h0 : 0 ∈ Finset.Icc 0 (k + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hdvd : p ^ 2 + 0 ∣ P := Finset.dvd_prod_of_mem (fun i => p ^ 2 + i) h0
      rw [add_zero] at hdvd
      exact dvd_trans (dvd_pow_self p (by omega : 2 ≠ 0)) hdvd
    have hge : p ≤ P.maxPrimeFac := Nat.le_maxPrimeFac hP_pos.ne' hp_prime hp_dvd
    have hle : P.maxPrimeFac ≤ p := by
      have hq_prime : P.maxPrimeFac.Prime := Nat.prime_maxPrimeFac_of_one_lt P hP_gt1
      have hq_dvd : P.maxPrimeFac ∣ P := Nat.maxPrimeFac_dvd
      obtain ⟨i, hi, hqi⟩ := hq_prime.prime.dvd_finsetProd_iff _ |>.mp hq_dvd
      rcases i with _ | i
      · simp only [add_zero] at hqi
        have hqp : P.maxPrimeFac ∣ p := hq_prime.dvd_of_dvd_pow hqi
        exact Nat.le_of_dvd hp_prime.pos hqp
      · have hi' : i + 1 ∈ Finset.Icc 1 (k + 1) := by
          rw [Finset.mem_Icc] at hi ⊢; omega
        exact hsmooth (i + 1) hi' P.maxPrimeFac hq_prime hqi
    exact le_antisymm hle hge
