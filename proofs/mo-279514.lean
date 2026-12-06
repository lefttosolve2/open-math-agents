import OMAStatements.S_mo_279514

/-!
# Proof of MathOverflow 279514 (special fiber calculation)

All three parts follow directly from the polynomial identity for `F a x y z`,
simplifying at `z = 0`, and computing the complex derivative of the linear
function `v ↦ 2 * v - (3 * y + 1)`.
-/

namespace OMA.S_mo_279514_proof

open OMA.S_mo_279514

private lemma main_proof : type_of% @OMA.S_mo_279514.main := by
  intro a x y z
  refine ⟨?_, ?_, ?_⟩
  · simp only [F]
    ring
  · simp only [F]
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h
  · have hfn : (fun v : ℂ => F a v y 0) = fun v : ℂ => (2 : ℂ) * v - (3 * y + 1) := by
      funext v
      simp only [F]
      ring
    rw [hfn, deriv_sub_const, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]

end OMA.S_mo_279514_proof

open OMA.S_mo_279514_proof in
theorem OMA.solution : type_of% @OMA.S_mo_279514.main := main_proof
