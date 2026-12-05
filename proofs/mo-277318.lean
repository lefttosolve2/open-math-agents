import OMAStatements.S_mo_277318
import Mathlib

/-!
The coboundary map is multiplication by the signed incidence matrix, so the rank of the matrix
is the dimension of the range of `cob s t`; rank-nullity for the quotient gives the formula.
-/

theorem OMA.solution : type_of% @OMA.S_mo_277318.main := by
  intro V E _ _ _ s t
  have h1 : Matrix.mulVecLin ((fun (e : E) (v : V) =>
      (if t e = v then (1 : ℚ) else 0) - (if s e = v then 1 else 0)) : Matrix E V ℚ) =
      OMA.S_mo_277318.cob s t := by
    refine LinearMap.ext fun f => funext fun e => ?_
    show ∑ v, ((if t e = v then (1 : ℚ) else 0) - (if s e = v then 1 else 0)) * f v =
      f (t e) - f (s e)
    simp [sub_mul, Finset.sum_sub_distrib]
  have h3 : Matrix.rank ((fun (e : E) (v : V) =>
      (if t e = v then (1 : ℚ) else 0) - (if s e = v then 1 else 0)) : Matrix E V ℚ) =
      Module.finrank ℚ (LinearMap.range (OMA.S_mo_277318.cob s t)) := by
    unfold Matrix.rank
    rw [h1]
  have h2 := (LinearMap.range (OMA.S_mo_277318.cob s t)).finrank_quotient_add_finrank
  rw [Module.finrank_fintype_fun_eq_card] at h2
  rw [h3]
  omega
