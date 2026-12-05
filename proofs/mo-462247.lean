import OMAStatements.S_mo_462247

namespace OMA.P_mo_462247

theorem solution : type_of% @OMA.S_mo_462247.main := by
  intro n
  have h1 : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) = 2 * (2 * n + 1) * Nat.choose (2 * n) n := by
    have hf1 : Nat.choose (2 * (n + 1)) (n + 1) * (n + 1).factorial * (n + 1).factorial =
        (2 * (n + 1)).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 2 * (n + 1) by omega)
      simpa [show 2 * (n + 1) - (n + 1) = n + 1 by omega] using this
    have hf2 : Nat.choose (2 * n) n * n.factorial * n.factorial = (2 * n).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      simpa [show 2 * n - n = n by omega] using this
    have hfac_pos : 0 < n.factorial * n.factorial * (n + 1) := by positivity
    apply Nat.eq_of_mul_eq_mul_right hfac_pos
    have hLHS : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) * (n.factorial * n.factorial * (n + 1)) =
        Nat.choose (2 * (n + 1)) (n + 1) * (n + 1).factorial * (n + 1).factorial := by
      rw [Nat.factorial_succ]
      ring
    have hRHS : 2 * (2 * n + 1) * Nat.choose (2 * n) n * (n.factorial * n.factorial * (n + 1)) =
        (2 * (n + 1)).factorial := by
      have h2f : (2 * (n + 1)).factorial = (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring
      rw [h2f, ← hf2]
      ring
    rw [hLHS, hf1, hRHS]
  refine ⟨h1, ?_⟩
  calc (n + 1) ^ 2 * Nat.choose (2 * (n + 1)) (n + 1) ^ 2
      = ((n + 1) * Nat.choose (2 * (n + 1)) (n + 1)) ^ 2 := by ring
    _ = (2 * (2 * n + 1) * Nat.choose (2 * n) n) ^ 2 := by rw [h1]
    _ = 4 * (2 * n + 1) ^ 2 * Nat.choose (2 * n) n ^ 2 := by ring

end OMA.P_mo_462247

theorem OMA.solution : type_of% @OMA.S_mo_462247.main :=
  OMA.P_mo_462247.solution
