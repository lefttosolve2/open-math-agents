import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R2.H2.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R2.H2.R3
-- Credit: @shtorin
-- H2 := ∀ p c : ℕ, p.Prime → (∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (c % p ^ j)) →     ∃ r : ℕ, p ≤ 2 * ((c / p ^ r) % p)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3.H2 := by
  intro p c hp hj
  obtain ⟨j, _, hj⟩ := hj
  by_contra hcon
  push_neg at hcon
  have key : ∀ j, 2 * (c % p ^ j) + 1 ≤ p ^ j := by
    intro j
    induction j with
    | zero => simp [Nat.mod_one]
    | succ j ih =>
      rw [Nat.mod_pow_succ, pow_succ]
      have h1 : p ^ j * (2 * (c / p ^ j % p) + 1) ≤ p ^ j * p := Nat.mul_le_mul_left _ (hcon j)
      have h2 : p ^ j * (2 * (c / p ^ j % p) + 1) = 2 * (p ^ j * (c / p ^ j % p)) + p ^ j := by ring
      omega
  have := key j
  omega

