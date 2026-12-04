import OMAStatements.S_mo_234749
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234749.main := by
  intro A B C D hAB hCD
  have key : ∀ t : ℝ, ((1-t) • A + t • C) * ((1-t) • B + t • D) -
      ((1-t) • B + t • D) * ((1-t) • A + t • C) =
      ((1-t)*t) • ((A*D + C*B) - (B*C + D*A)) := by
    intro t
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hAB, hCD]
    module
  constructor
  · intro h
    have h2 := key (1/2)
    rw [h (1/2), sub_self] at h2
    have h3 := (smul_eq_zero.mp h2.symm).resolve_left (by norm_num)
    exact sub_eq_zero.mp h3
  · intro h t
    have h2 := key t
    rw [h, sub_self, smul_zero] at h2
    exact sub_eq_zero.mp h2
