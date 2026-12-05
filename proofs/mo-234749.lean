import OMAStatements.S_mo_234749
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_234749.main := by
  intro A B C D hAB hCD
  have key : ∀ t : ℝ, ((1-t) • A + t • C) * ((1-t) • B + t • D) - ((1-t) • B + t • D) * ((1-t) • A + t • C)
      = (t*(1-t)) • ((A * D + C * B) - (B * C + D * A)) := by
    intro t
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hAB, hCD]
    module
  constructor
  · intro h
    have := key (1/2)
    rw [h (1/2), sub_self] at this
    have h2 := this.symm
    rw [smul_eq_zero] at h2
    rcases h2 with h1 | h1
    · norm_num at h1
    · exact sub_eq_zero.mp h1
  · intro h t
    rw [← sub_eq_zero, key t, h, sub_self, smul_zero]
