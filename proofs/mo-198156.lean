import OMAStatements.S_mo_198156
import Mathlib

/-! The reflection is injective coordinate by coordinate, `(-y) ^ 2 = y ^ 2`, and `-y = y` means
`y = 0`, in which case `x ^ 2 = 1`, that is `x = 1` or `x = -1`. -/

theorem OMA.solution : type_of% @OMA.S_mo_198156.main := by
  refine ⟨?_, ?_⟩
  · intro a b h
    have h' : (a.1, -a.2) = (b.1, -b.2) := h
    exact Prod.ext (Prod.mk.inj h').1 (neg_inj.1 (Prod.mk.inj h').2)
  · intro x y h
    refine ⟨by rw [neg_sq]; exact h, ?_⟩
    constructor
    · intro hy
      have hy0 : y = 0 := by linarith
      rw [hy0] at h
      have hx : (x - 1) * (x + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 hx with h1 | h1
      · exact ⟨Or.inl (by linarith), hy0⟩
      · exact ⟨Or.inr (by linarith), hy0⟩
    · rintro ⟨-, hy0⟩
      rw [hy0, neg_zero]
