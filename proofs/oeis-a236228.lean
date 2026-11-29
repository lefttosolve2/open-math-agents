import OMAStatements.S_oeis_a236228

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a236228

theorem solution_proof : ∃ n ≥ 2, ∃ x ≥ 30, ∃ y z : ℕ, (x, y, z) ∈ solutions n := by
  have hp : Nat.Prime 65537 := by norm_num
  let k := Nat.count Nat.Prime 65537
  have hk_pos : 1 ≤ k := by
    by_contra hk
    have hk0 : k = 0 := by omega
    have h2 : Nat.nth Nat.Prime 0 = 65537 := by
      rw [← hk0]
      exact Nat.nth_count hp
    rw [Nat.nth_prime_zero_eq_two] at h2
    norm_num at h2
  refine ⟨k + 1, by omega, 30, le_rfl, 1, 32769, ?_⟩
  change 2 ^ 30 + (prime (k + 1)) ^ 1 = 32769 ^ 2
  have hpk : prime (k + 1) = 65537 := by
    unfold prime
    simp only [Nat.add_sub_cancel]
    exact Nat.nth_count hp
  rw [hpk]
  norm_num

end OMA.S_oeis_a236228

theorem OMA.solution : type_of% @OMA.S_oeis_a236228.main :=
  OMA.S_oeis_a236228.solution_proof
