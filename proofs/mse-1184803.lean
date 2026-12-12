import OMAStatements.S_mse_1184803
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1184803.main := by
  rintro ⟨⟨g, hg⟩⟩
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg (g / 2))
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg 1)
  rw [zsmul_eq_mul] at hn hm
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hm
  have h2 : ((2 * n - 1 : ℤ) : ℚ) * g = 0 := by
    push_cast
    linarith
  rcases mul_eq_zero.mp h2 with h3 | h3
  · have h4 : (2 * n - 1 : ℤ) = 0 := by exact_mod_cast h3
    omega
  · exact hg0 h3
