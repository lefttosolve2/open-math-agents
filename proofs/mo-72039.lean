import OMAStatements.S_mo_72039
import Mathlib

-- From t = -(z - (1-u)/t)^-1 with t nonzero: the bracket w is nonzero and t*w = -1,
-- so t*z = -u, hence t^2 * z = -(t*u).

theorem OMA.solution : type_of% @OMA.S_mo_72039.main := by
  intro t z u ht hz h
  have hw : z - (1 - u) / t ≠ 0 := by
    intro h0
    rw [h0] at h
    simp at h
    exact ht h
  have h1 : t * (z - (1 - u) / t) = -1 := by
    have h3 : t * (z - (1 - u) / t) = -(z - (1 - u) / t)⁻¹ * (z - (1 - u) / t) :=
      congrArg (fun x => x * (z - (1 - u) / t)) h
    rw [h3, neg_mul, inv_mul_cancel₀ hw]
  have h2 : t * z = -u := by
    have : t * (z - (1 - u) / t) = t * z - (1 - u) := by
      field_simp
    rw [this] at h1
    linear_combination h1
  rw [eq_div_iff hz]
  linear_combination t * h2
