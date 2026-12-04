import OMAStatements.S_mo_198156
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_198156.main := by
  refine ⟨?_, ?_⟩
  · intro p q h
    simp only [Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.1 h.2
  · intro x y h
    refine ⟨by rw [neg_sq]; exact h, ?_⟩
    constructor
    · intro hy
      have hy0 : y = 0 := by linarith
      subst hy0
      have hx : (x - 1) * (x + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hx with h1 | h1
      · exact ⟨Or.inl (by linarith), rfl⟩
      · exact ⟨Or.inr (by linarith), rfl⟩
    · rintro ⟨_, rfl⟩
      simp
