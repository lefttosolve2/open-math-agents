import OMAStatements.S_mse_1650094
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1650094.main := by
  intro G _
  constructor
  · rintro ⟨φ, hφ⟩ a b
    have h := map_mul φ (1, a) (b, 1)
    rw [hφ, hφ, hφ] at h
    simpa using h.symm
  · intro h
    refine ⟨{ toFun := fun p => p.1 * p.2, map_one' := by simp, map_mul' := ?_ }, fun p => rfl⟩
    rintro ⟨a, b⟩ ⟨c, d⟩
    show a * c * (b * d) = a * b * (c * d)
    rw [mul_assoc, mul_assoc, ← mul_assoc c, h c b, mul_assoc]
