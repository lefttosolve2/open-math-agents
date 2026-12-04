import OMAStatements.S_mo_72039
import Mathlib

/- The inverted quantity `w = z - (1 - u) / t` is nonzero (else `t = 0`), so `t * w = -1`,
which gives `t * z = -u`. -/
theorem OMA.solution : type_of% @OMA.S_mo_72039.main := by
  intro t z u ht hz h
  have hw : z - (1 - u) / t ≠ 0 := by
    intro h0
    rw [h0, inv_zero, neg_zero] at h
    exact ht h
  have h1 : t * (z - (1 - u) / t) = -(z - (1 - u) / t)⁻¹ * (z - (1 - u) / t) :=
    congrArg (fun s => s * (z - (1 - u) / t)) h
  rw [neg_mul, inv_mul_cancel₀ hw] at h1
  have e : t * (z - (1 - u) / t) = t * z - (1 - u) := by
    field_simp
  have h2 : t * z = -u := by linear_combination h1 - e
  rw [eq_div_iff hz]
  linear_combination t * h2
