import OMAStatements.S_mo_318757

/-!
# Proof of MathOverflow 318757 (pointwise positivity on a totally real subspace)

For `v ≠ 0`, nonnegativity of `q` gives `0 ≤ q v` and `0 ≤ q (J v)`. If
`q v + q (J v) ≤ 0`, then `q v = 0` and `q (J v) = 0`, placing both `v` and
`J v` in `L` and forcing `v = 0` by total reality of `L`.
-/

namespace OMA.S_mo_318757_proof

private lemma main_proof : type_of% @OMA.S_mo_318757.main := by
  intro E _ _ J L q hnonneg hker htr v hv
  by_contra hle
  push_neg at hle
  have hqv_nonneg : 0 ≤ q v := hnonneg v
  have hqJv_nonneg : 0 ≤ q (J v) := hnonneg (J v)
  have hqv : q v = 0 := by linarith
  have hqJv : q (J v) = 0 := by linarith
  exact hv (htr v ((hker v).mp hqv) ((hker (J v)).mp hqJv))

end OMA.S_mo_318757_proof

open OMA.S_mo_318757_proof in
theorem OMA.solution : type_of% @OMA.S_mo_318757.main := main_proof
