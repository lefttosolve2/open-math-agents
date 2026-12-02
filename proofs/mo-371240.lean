import OMAStatements.S_mo_371240

theorem OMA.solution : type_of% @OMA.S_mo_371240.main := by
  intro P hP
  refine ⟨?_, ∏ p ∈ P, p, rfl⟩
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨1, 0, by norm_num⟩
  | @insert p s hps ih =>
    obtain ⟨hp_prime, x, y, hpxy⟩ := hP p (Finset.mem_insert_self p s)
    obtain ⟨u, v, huv⟩ := ih (fun q hq => hP q (Finset.mem_insert_of_mem hq))
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hqs
      have hq_prime := (hP q (Finset.mem_insert_of_mem hqs)).1
      have hne : p ≠ q := fun h => hps (h ▸ hqs)
      exact (Nat.coprime_primes hp_prime hq_prime).mpr hne
    rw [Finset.prod_insert hps, Nat.totient_mul hcop, Nat.totient_prime hp_prime]
    have hp1 : ((p - 1 : ℕ) : ℤ) = x ^ 2 + y ^ 2 := by
      have hpge : 1 ≤ p := hp_prime.one_le
      rw [Nat.cast_sub hpge, Nat.cast_one]
      linarith
    refine ⟨x * u - y * v, x * v + y * u, ?_⟩
    push_cast
    rw [hp1, huv]
    ring
