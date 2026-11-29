import OMAReductions.R_Erdos276_erdos_276_R1

-- Credit: @Oceanswave
/-! Fibonacci linear-combination recurrence, explicit factorization, and coprimality bridge
(`Erdos276.erdos_276.R1.H1`). -/

private def lucasFrom (a₀ a₁ : ℕ) : ℕ → ℕ
  | 0 => a₀
  | k + 1 => a₀ * Nat.fib k + a₁ * Nat.fib (k + 1)

private lemma composite_of_mul_ge_two {u v m : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) (huv : u * v = m) :
    m.Composite := by
  refine ⟨by nlinarith, ?_⟩
  intro hprime
  rw [← huv] at hprime
  rcases Nat.prime_mul_iff.mp hprime with ⟨_, hv1⟩ | ⟨_, hu1⟩ <;> omega

private lemma gcd_eq_one_of_not_dvd_primeFactors {n m : ℕ} (hn : 1 < n)
    (havoid : ∀ p ∈ n.primeFactors, ¬ (p ∣ m)) : Nat.gcd n m = 1 := by
  by_contra hne
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
  have hpn : p ∣ n := hp_dvd.trans (Nat.gcd_dvd_left n m)
  have hpm : p ∣ m := hp_dvd.trans (Nat.gcd_dvd_right n m)
  have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpn, by omega⟩
  exact havoid p hpmem hpm

theorem OMA.solution : OMA.R_Erdos276_erdos_276_R1.H1 := by
  rintro ⟨a₀, a₁, hcomp0, hcomp_succ, havoid⟩
  refine ⟨lucasFrom a₀ a₁, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero =>
      simp only [lucasFrom, Nat.fib_zero, Nat.fib_one]
      ring
    | succ k =>
      simp only [lucasFrom, Nat.fib_add_two]
      ring
  · intro k
    cases k with
    | zero =>
      obtain ⟨u, v, hu, hv, huv⟩ := hcomp0
      exact composite_of_mul_ge_two hu hv huv
    | succ k =>
      obtain ⟨u, v, hu, hv, huv⟩ := hcomp_succ k
      exact composite_of_mul_ge_two hu hv huv
  · intro n hn
    have hprime_pf : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    rcases havoid n.primeFactors hprime_pf with h0 | ⟨k, hk⟩
    · exact ⟨0, gcd_eq_one_of_not_dvd_primeFactors hn h0⟩
    · exact ⟨k + 1, gcd_eq_one_of_not_dvd_primeFactors hn hk⟩
