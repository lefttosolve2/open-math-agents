import OMAStatements.S_mo_268138

theorem OMA.solution : type_of% @OMA.S_mo_268138.main := by
  intro a h0 hs
  have h (n : ℕ) : a n = (Nat.centralBinom n : ℚ) := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
        rw [hs, ih]
        have hcast : ((n : ℚ) + 1) * (Nat.centralBinom (n + 1) : ℚ) =
            2 * (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ) := by
          exact_mod_cast Nat.succ_mul_centralBinom_succ n
        field_simp
        linarith only [hcast]
  exact ⟨h, fun n => ⟨Nat.centralBinom n, by rw [h n]; norm_cast⟩⟩
