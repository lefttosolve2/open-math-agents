import OMAStatements.S_mo_402233

-- Problem: powers of the golden ratio and Fibonacci numbers (MathOverflow 402233)
-- Upstream: formal-conjectures statements/mo-402233.lean (declaration OMA.S_mo_402233.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- φ² = φ + 1, so φ^(k+1) = F_k φ + F_{k-1} by induction with fib (k + 3) = fib (k + 2) +
-- fib (k + 1). At k = 1 the asker's identity would say φ = φ + 1.

namespace OMA.P402233

open OMA.S_mo_402233

theorem phi_sq : φ ^ 2 = φ + 1 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [φ]
  linear_combination h / 4

theorem pow_succ_eq (k : ℕ) : φ ^ (k + 2) = F (k + 1) * φ + F k := by
  induction k with
  | zero =>
    rw [phi_sq]; simp [F]
  | succ k ih =>
    have hf : F (k + 2) = F (k + 1) + F k := by
      simp only [F]
      rw [show k + 2 + 1 = (k + 1) + 2 by ring, Nat.fib_add_two]
      push_cast; ring
    rw [pow_succ, ih, hf]
    linear_combination F (k + 1) * phi_sq

end OMA.P402233

open OMA.S_mo_402233 OMA.P402233 in
theorem OMA.solution : type_of% @OMA.S_mo_402233.main := by
  constructor
  · intro h
    have h1 := h 1 le_rfl
    simp [F] at h1
  · intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [show j + 1 + 1 = j + 2 by ring, pow_succ_eq, show j + 1 - 1 = j by omega]
