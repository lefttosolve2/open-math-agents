import OMAStatements.S_mo_268138

-- Problem: Algorithm for holonomic sequence
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_268138.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace LTS268138

theorem key (a : ℕ → ℚ) (h0 : a 0 = 1)
    (h : ∀ n, a (n+1) = (2 * (2 * (n : ℚ) + 1) / ((n : ℚ) + 1)) * a n) :
    ∀ n, a n = (Nat.centralBinom n : ℚ) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih]
    have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have h2 := Nat.succ_mul_centralBinom_succ n
    have h3 : ((n : ℚ) + 1) * (Nat.centralBinom (n + 1) : ℚ)
        = 2 * (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ) := by
      exact_mod_cast h2
    rw [div_mul_eq_mul_div, div_eq_iff h1]
    linear_combination -h3

end LTS268138

theorem OMA.solution : type_of% @OMA.S_mo_268138.main := by
  intro a h0 h
  have k := LTS268138.key a h0 h
  refine ⟨k, fun n => ⟨(Nat.centralBinom n : ℤ), ?_⟩⟩
  rw [k n]
  norm_cast
