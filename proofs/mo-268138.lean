import OMAStatements.S_mo_268138
open OMA.S_mo_268138
namespace OMAAux_S_mo_268138

theorem main_aux : ∀ a : ℕ → ℚ, a 0 = 1 →
    (∀ n, a (n+1) = (2 * (2 * (n : ℚ) + 1) / ((n : ℚ) + 1)) * a n) →
    (∀ n, a n = (Nat.centralBinom n : ℚ)) ∧ (∀ n, ∃ z : ℤ, a n = z)  := by
  intro a h0 hs
  have key : ∀ n, a n = (Nat.centralBinom n : ℚ) := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have h := Nat.succ_mul_centralBinom_succ n
      have h' : ((n:ℚ) + 1) * (Nat.centralBinom (n+1) : ℚ)
          = 2 * (2 * (n:ℚ) + 1) * (Nat.centralBinom n : ℚ) := by exact_mod_cast h
      have hn : ((n:ℚ) + 1) ≠ 0 := by positivity
      rw [hs, ih, div_mul_eq_mul_div, div_eq_iff hn, ← h', mul_comm]
  exact ⟨key, fun n => ⟨(Nat.centralBinom n : ℤ), by rw [key]; simp⟩⟩
end OMAAux_S_mo_268138

theorem OMA.solution : type_of% @OMA.S_mo_268138.main := by exact @OMAAux_S_mo_268138.main_aux
