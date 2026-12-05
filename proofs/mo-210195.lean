import OMAStatements.S_mo_210195
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_210195.main := by
  intro c x y
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hx : x = 0 := by
      have h : x ^ 99 = 0 := by linarith
      exact (pow_eq_zero_iff (by norm_num)).mp h
    have hy : y = 0 := by
      have h : y ^ 99 = 0 := by linarith
      exact (pow_eq_zero_iff (by norm_num)).mp h
    rw [hx, hy] at h1
    refine ⟨hx, hy, ?_⟩
    norm_num at h1
    exact h1
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num
