import OMAStatements.S_oeis_a243485

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a243485

theorem solution_proof : Goldbach → ∀ n : ℕ, 2 < n → Even n → 0 < a n := by
  intro hg n hn hev
  obtain ⟨p, q, hp, hq, hsum⟩ := hg n hn hev
  let i := min p q
  have hi_mem : i ∈ Finset.Icc 1 (n / 2) := by
    simp only [Finset.mem_Icc]
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    omega
  have hi_prime : i.Prime := by
    by_cases h : p ≤ q
    · simpa [i, min_eq_left h] using hp
    · simpa [i, min_eq_right (le_of_not_ge h)] using hq
  have hsub_prime : (n - i).Prime := by
    by_cases h : p ≤ q
    · have : n - i = q := by simp [i, min_eq_left h]; omega
      rw [this]; exact hq
    · have : n - i = p := by simp [i, min_eq_right (le_of_not_ge h)]; omega
      rw [this]; exact hp
  have hterm_pos : 0 < (if i.Prime ∧ (n - i).Prime then i * (n - i) else 0) := by
    rw [if_pos ⟨hi_prime, hsub_prime⟩]
    exact Nat.mul_pos hi_prime.pos hsub_prime.pos
  unfold a
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum (f := fun j => if j.Prime ∧ (n - j).Prime then j * (n - j) else 0)
      (fun _ _ => Nat.zero_le _) hi_mem)

end OMA.S_oeis_a243485

theorem OMA.solution : type_of% @OMA.S_oeis_a243485.main :=
  OMA.S_oeis_a243485.solution_proof
