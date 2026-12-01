import OMAStatements.S_mo_319719
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319719.main := by
  have hmono : StrictMono (fun k : ℕ => ((k : ℚ) + 1) * harmonic k) := by
    apply strictMono_nat_of_lt_succ
    intro n
    have hn : 0 ≤ harmonic n := by
      by_cases h : n = 0
      · simp [h, harmonic_zero]
      · exact (harmonic_pos h).le
    have hp : 0 < (n : ℚ) + 1 := by positivity
    simp only [harmonic_succ, Nat.cast_add, Nat.cast_one]
    have h₁ : ((n : ℚ) + 1) * harmonic n ≤
        (((n : ℚ) + 1) + 1) * harmonic n :=
      mul_le_mul_of_nonneg_right (by linarith) hn
    have h₂ : 0 < (((n : ℚ) + 1) + 1) * (((n : ℚ) + 1)⁻¹) := by
      positivity
    rw [mul_add]
    linarith
  refine ⟨hmono, ?_⟩
  intro c n m hn hm
  apply hmono.injective
  change ((n : ℚ) + 1) * harmonic n = ((m : ℚ) + 1) * harmonic m
  have hc (k : ℕ) (hk : harmonic k = c / ((k : ℚ) + 1)) :
      ((k : ℚ) + 1) * harmonic k = c := by
    rw [mul_comm]
    exact (eq_div_iff (by positivity : (k : ℚ) + 1 ≠ 0)).mp hk
  exact (hc n hn).trans (hc m hm).symm
