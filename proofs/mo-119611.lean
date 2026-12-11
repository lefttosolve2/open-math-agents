import OMAStatements.S_mo_119611

open scoped ArithmeticFunction.sigma

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem check_range :
    ∀ n : Fin 301, 0 < (n : ℕ) →
      (σ 1 (σ 1 (n : ℕ) - (n : ℕ)) = (n : ℕ) ↔
        ((n : ℕ) = 4 ∨ (n : ℕ) = 8 ∨ (n : ℕ) = 32 ∨ (n : ℕ) = 128)) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_119611.main := by
  intro n hn hbound
  exact check_range ⟨n, Nat.lt_succ_of_le hbound⟩ hn
