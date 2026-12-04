import OMAStatements.S_mo_319719
import Mathlib

-- (k+2) H_{k+1} = (k+2) H_k + (k+2)/(k+1) > (k+1) H_k since H_k >= 0. Injectivity of
-- k -> (k+1) H_k then gives the uniqueness statement.

theorem OMA.solution : type_of% @OMA.S_mo_319719.main := by
  have hnn : ∀ k : ℕ, 0 ≤ harmonic k := by
    intro k
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · exact (harmonic_pos h.ne').le
  have hmono : StrictMono (fun k : ℕ => ((k : ℚ) + 1) * harmonic k) := by
    apply strictMono_nat_of_lt_succ
    intro k
    simp only [harmonic_succ]
    push_cast
    have hk : (0 : ℚ) < (k : ℚ) + 1 := by positivity
    have h1 : ((k : ℚ) + 1 + 1) * (harmonic k + ((k : ℚ) + 1)⁻¹)
        = ((k : ℚ) + 1) * harmonic k + harmonic k + ((k : ℚ) + 1 + 1) * ((k : ℚ) + 1)⁻¹ := by
      ring
    rw [h1]
    have h2 : (0 : ℚ) < ((k : ℚ) + 1 + 1) * ((k : ℚ) + 1)⁻¹ := by positivity
    linarith [hnn k]
  refine ⟨hmono, ?_⟩
  intro c n m hn hm
  apply hmono.injective
  show ((n : ℚ) + 1) * harmonic n = ((m : ℚ) + 1) * harmonic m
  have hn0 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hm0 : ((m : ℚ) + 1) ≠ 0 := by positivity
  rw [hn, hm, mul_div_cancel₀ c hn0, mul_div_cancel₀ c hm0]
