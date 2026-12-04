import OMAStatements.S_mo_268138

namespace OMA.P_mo_268138
open OMA.S_mo_268138

theorem solution : ∀ a : ℕ → ℚ, a 0 = 1 →
    (∀ n, a (n+1) = (2 * (2 * (n : ℚ) + 1) / ((n : ℚ) + 1)) * a n) →
    (∀ n, a n = (Nat.centralBinom n : ℚ)) ∧ (∀ n, ∃ z : ℤ, a n = z) := by
  intro a h0 hrec
  have hmain : ∀ n, a n = (Nat.centralBinom n : ℚ) := by
    intro n
    induction n with
    | zero => simpa [Nat.centralBinom] using h0
    | succ k ih =>
      rw [hrec k, ih]
      have hcb : ((k + 1 : ℕ) : ℚ) * (Nat.centralBinom (k + 1) : ℚ) =
          (2 * (2 * (k : ℚ) + 1)) * (Nat.centralBinom k : ℚ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ k
      have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      rw [div_mul_eq_mul_div, div_eq_iff hk1]
      push_cast at hcb
      linarith
  exact ⟨hmain, fun n => ⟨(Nat.centralBinom n : ℤ), by rw [hmain n]; norm_cast⟩⟩

end OMA.P_mo_268138

theorem OMA.solution : type_of% @OMA.S_mo_268138.main := OMA.P_mo_268138.solution
