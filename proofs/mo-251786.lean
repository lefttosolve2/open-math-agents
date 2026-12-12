import OMAStatements.S_mo_251786
import Mathlib
-- Credit: @pankajarm
open InnerProductSpace

namespace OMA.P251786

theorem rankOne_compact {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : IsCompactOperator (rankOne ℂ x y) := by
  have h := (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ y)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ x)
  exact h

theorem star_inner_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y : E) :
    star (inner ℂ x y) = inner ℂ y x := by
  exact inner_conj_symm y x

theorem lift_exists {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (u w : E) (hu : ‖u‖ = 1)
    (hw : star (inner ℂ u w) = inner ℂ u w) :
    ∃ K : E →L[ℂ] E, IsCompactOperator K ∧ IsSelfAdjoint (H + K) ∧ (H + K) u = w := by
  set v := w - H u with hv
  set c : ℂ := inner ℂ u v with hc
  have hHs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hH
  have hcs : star c = c := by
    rw [hc, hv, inner_sub_right, star_sub, hw, star_inner_eq]
    exact congrArg _ (hHs u u)
  refine ⟨rankOne ℂ v u + rankOne ℂ u v - c • rankOne ℂ u u, ?_, ?_, ?_⟩
  · exact ((rankOne_compact v u).add (rankOne_compact u v)).sub ((rankOne_compact u u).smul c)
  · refine hH.add ?_
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    simp only [map_sub, map_add, LinearIsometryEquiv.map_smulₛₗ, adjoint_rankOne]
    rw [show (starRingEnd ℂ) c = star c from rfl, hcs, add_comm (rankOne ℂ u v)]
  · have huu : inner ℂ u u = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hu]; simp
    have hvu : inner ℂ v u = c := by rw [← star_inner_eq, ← hc, hcs]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, rankOne_apply, huu, hvu, one_smul]
    rw [hv]; abel

end OMA.P251786

theorem OMA.solution : type_of% @OMA.S_mo_251786.main := by
  intro E Q _ _ _ _ q hq S _ e H hH x hx
  refine ⟨?_, ?_⟩
  · rw [hx, ← StarSubalgebra.spectrum_eq S, ← AlgEquiv.spectrum_eq e x,
      ContinuousMap.spectrum_eq_range]
  · intro u w hu
    constructor
    · rintro ⟨B, -, hB, rfl⟩
      have hBs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB
      rw [OMA.P251786.star_inner_eq]
      exact hBs u u
    · intro hw
      obtain ⟨K, hK, hs, hKu⟩ := OMA.P251786.lift_exists H hH u w hu hw
      refine ⟨H + K, ?_, hs, hKu⟩
      rw [map_add, (hq K).mpr hK, add_zero]
