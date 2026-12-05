import OMAStatements.S_mo_31560
import Mathlib

/-!
If a * z = 0 with a ≠ 0 then z = 0, and z = 0 is a solution for any a in the nonempty set A.
So the union is {0}, and its complement is the set of nonzero elements.
-/

theorem OMA.solution : type_of% @OMA.S_mo_31560.main := by
  intro K _ A hA hA0
  have h1 : {z : K | ∃ a ∈ A, a*z = 0} = {0} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, h⟩
      exact (mul_eq_zero.mp h).resolve_left (hA0 a ha)
    · rintro rfl
      obtain ⟨a, ha⟩ := hA
      exact ⟨a, ha, mul_zero a⟩
  refine ⟨h1, ?_⟩
  rw [h1]
  ext z
  simp
