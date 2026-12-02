import OMAStatements.S_oeis_a072251

theorem OMA.solution : type_of% @OMA.S_oeis_a072251.main := by
  intro n
  unfold OMA.S_oeis_a072251.a
  have h4 : ∀ m : ℕ, (4 : ℤ) ^ m % 3 = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih => rw [pow_succ, Int.mul_emod, ih]; rfl
  have hd : (3 : ℤ) ∣ (23 - 6 * (n : ℤ)) * 2 ^ (2 * n + 1) - 1 := by
    have e : (2 : ℤ) ^ (2 * n + 1) = 2 * 4 ^ n := by
      rw [pow_succ, pow_mul]; ring
    rw [e]
    have h3 : (3 : ℤ) ∣ 4 ^ n - 1 := by
      have := h4 n
      omega
    obtain ⟨c, hc⟩ := h3
    refine ⟨c * (46 - 12 * (n : ℤ)) + 15 - 4 * (n : ℤ), ?_⟩
    have : (4 : ℤ) ^ n = 3 * c + 1 := by linarith
    rw [this]; ring
  rw [Int.mul_ediv_cancel' hd]
  ring
