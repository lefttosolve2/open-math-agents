import OMAStatements.S_mse_1524445
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1524445.main := by
  intro N hN
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : ∑ d ∈ N.divisors, (1 / (d : ℚ)) = (∑ d ∈ N.divisors, (d : ℚ)) / N := by
    rw [Finset.sum_div, ← Nat.sum_div_divisors N (fun d => (d : ℚ) / N)]
    apply Finset.sum_congr rfl
    intro d hd
    have hdN := Nat.dvd_of_mem_divisors hd
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    show (1 : ℚ) / d = ((N / d : ℕ) : ℚ) / N
    rw [Nat.cast_div hdN hd0]
    field_simp
  have hS : (∑ d ∈ N.divisors, (d : ℚ)) ≠ 0 := by
    have : 0 < ∑ d ∈ N.divisors, (d : ℚ) :=
      Finset.sum_pos (fun d hd => by exact_mod_cast Nat.pos_of_mem_divisors hd) ⟨N, Nat.mem_divisors_self N hN.ne'⟩
    exact this.ne'
  rw [h1, div_div_eq_mul_div, mul_div_cancel_left₀ _ hS]
