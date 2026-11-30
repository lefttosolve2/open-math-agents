import OMAStatements.S_mo_425670
import Mathlib.LinearAlgebra.Dimension.Constructions

-- Problem: the chart A ↦ col (I_k over A) of the Grassmannian is injective (MathOverflow 425670)
-- Upstream: formal-conjectures statements/mo-425670.lean (declaration OMA.S_mo_425670.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- (I_k over A) v = (v, A v): the top block makes the map injective (rank k), and a vector
-- (v, A v) of col B must be (v, B v), so A v = B v for all v.

namespace OMA.P425670

open OMA.S_mo_425670 Matrix

theorem apply {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (v : Fin k → ℝ) :
    (fromRows (1 : Matrix (Fin k) (Fin k) ℝ) A).mulVecLin v = Sum.elim v (A *ᵥ v) := by
  rw [Matrix.mulVecLin_apply, fromRows_mulVec, one_mulVec]

theorem inj {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    Function.Injective (fromRows (1 : Matrix (Fin k) (Fin k) ℝ) A).mulVecLin := by
  intro v w h
  rw [apply, apply] at h
  funext j
  exact congrFun h (Sum.inl j)

end OMA.P425670

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_425670.main := by
  intro k m A B
  refine ⟨?_, ?_⟩
  · unfold OMA.S_mo_425670.colSpace
    rw [LinearMap.finrank_range_of_inj (OMA.P425670.inj A), Module.finrank_fin_fun]
  · intro h
    rw [ext_iff_mulVec]
    intro v
    have hv : Sum.elim v (A *ᵥ v) ∈ OMA.S_mo_425670.colSpace B := by
      rw [← h, ← OMA.P425670.apply]
      exact LinearMap.mem_range_self _ v
    obtain ⟨c, hc⟩ := hv
    rw [OMA.P425670.apply] at hc
    have hcv : c = v := funext fun j => congrFun hc (Sum.inl j)
    subst hcv
    funext i
    exact (congrFun hc (Sum.inr i)).symm
