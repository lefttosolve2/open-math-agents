import OMAStatements.S_mo_124417
import Mathlib

/- The integers inside the rationals contain `1` but not `1 / 2`. -/
theorem OMA.solution : type_of% @OMA.S_mo_124417.main := by
  refine ⟨AddSubgroup.zmultiples 1, AddSubgroup.mem_zmultiples 1, ?_⟩
  rw [AddSubgroup.mem_zmultiples_iff]
  rintro ⟨k, hk⟩
  have h2 : (2 * k : ℚ) = 1 := by
    have h1 : (k : ℚ) = 1 / 2 := by simpa using hk
    linarith
  have h3 : (2 * k : ℤ) = 1 := by exact_mod_cast h2
  omega
