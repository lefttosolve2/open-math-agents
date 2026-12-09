import OMAStatements.S_mo_456224
import Mathlib

-- Problem: MO 456224, the row-Gram correction is the nearest solution of A y = b.
-- Upstream: formal-conjectures statements/mo-456224.lean:0 (declaration OMA.S_mo_456224.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! `G = A Aᵀ` has rank `rank A = m`, so `det G ≠ 0` (a nonzero kernel vector would drop the rank
by rank-nullity). With `u = G⁻¹ (b - A v)` and `c = v + Aᵀ u`: `A c = A v + G G⁻¹ (b - A v) = b`.
For `A y = b`, `w = y - c` satisfies `A w = 0`, so `w ⬝ Aᵀ u = (A w) ⬝ u = 0` and
`|y - v|² = |w|² + |Aᵀ u|² ≥ |Aᵀ u|² = |c - v|²`. -/

open OMA.S_mo_456224 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_456224.main := by
  intro m n A b v hA
  let G := A * A.transpose
  have hi : G * G⁻¹ = 1 := by
    apply mul_nonsing_inv
    rw [← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit]
    change Function.Surjective G.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    change G.rank = Module.finrank ℚ (Fin m → ℚ)
    rw [Module.finrank_fin_fun, show G.rank = m from (rank_self_mul_transpose A).trans hA]
  have h1 : A.mulVec (corrected A b v) = b := by
    rw [corrected, mulVec_add, mulVec_mulVec, mulVec_mulVec, hi, one_mulVec]
    abel
  refine ⟨h1, fun y hy => ?_⟩
  let z := A.transpose.mulVec (G⁻¹.mulVec (b - A.mulVec v))
  have horth : dotProduct (y - corrected A b v) z = 0 := by
    change dotProduct (y - corrected A b v) (A.transpose.mulVec _) = 0
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_sub, hy, h1, sub_self, zero_dotProduct]
  have hnn : 0 ≤ dotProduct (y - corrected A b v) (y - corrected A b v) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have e1 : y - v = (y - corrected A b v) + z := by
    change y - v = (y - (v + z)) + z
    abel
  have e2 : corrected A b v - v = z := by
    change (v + z) - v = z
    abel
  unfold sqdist
  rw [e1, e2, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm z (y - corrected A b v), horth]
  linarith
