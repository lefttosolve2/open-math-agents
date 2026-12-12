import OMAStatements.S_mo_251786
import Mathlib

/-!
The spectrum of `q H` in the Calkin algebra equals its spectrum in the closed star subalgebra
(spectral permanence), which the algebra isomorphism carries to the spectrum of a continuous
function on the circle, namely its range. For the second claim, a self-adjoint operator has a
real diagonal matrix element; conversely, with `v = w - H u` and `r = ⟪u, v⟫` real, the
rank-two operator `v ⊗ u* + u ⊗ v* - r • u ⊗ u*` is compact, self-adjoint and sends `u` to `v`,
so adding it to `H` gives the required lift.
-/

theorem OMA.solution : type_of% @OMA.S_mo_251786.main := by
  intro E Q _ _ _ _ q hq S _ e H hH x hx
  have hreal : ∀ B : E →L[ℂ] E, IsSelfAdjoint B → ∀ u : E,
      star (inner ℂ u (B u)) = inner ℂ u (B u) := by
    intro B hB u
    have h1 : star (inner ℂ u (B u)) = inner ℂ (B u) u := inner_conj_symm (B u) u
    exact h1.trans ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB) u u)
  have hrk : ∀ a c : E, IsCompactOperator (InnerProductSpace.rankOne ℂ a c) := fun a c =>
    (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ c)).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ a)
  have hstar : ∀ a c : E, star (InnerProductSpace.rankOne ℂ a c) =
      InnerProductSpace.rankOne ℂ c a := by
    intro a c
    rw [ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
  refine ⟨?_, ?_⟩
  · rw [hx, ← S.spectrum_eq (a := x), ← AlgEquiv.spectrum_eq e x,
      ContinuousMap.spectrum_eq_range]
  · intro u w hu
    constructor
    · rintro ⟨B, -, hB, rfl⟩
      exact hreal B hB u
    · intro hw
      obtain ⟨v, hv⟩ : ∃ v : E, v = w - H u := ⟨_, rfl⟩
      have hr : star (inner ℂ u v) = inner ℂ u v := by
        rw [hv, inner_sub_right, star_sub, hw, hreal H hH u]
      have hvu : inner ℂ v u = inner ℂ u v := (inner_conj_symm v u).symm.trans hr
      have huu : inner ℂ u u = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hu]
        simp
      obtain ⟨K, hK⟩ : ∃ K : E →L[ℂ] E, K = InnerProductSpace.rankOne ℂ v u +
          InnerProductSpace.rankOne ℂ u v - inner ℂ u v • InnerProductSpace.rankOne ℂ u u :=
        ⟨_, rfl⟩
      have hKu : K u = v := by
        rw [hK]
        show inner ℂ u u • v + inner ℂ v u • u - inner ℂ u v • (inner ℂ u u • u) = v
        rw [huu, hvu, one_smul, one_smul, add_sub_cancel_right]
      have hKc : IsCompactOperator K := by
        rw [hK]
        exact ((hrk v u).add (hrk u v)).sub ((hrk u u).smul (inner ℂ u v))
      have hKs : IsSelfAdjoint K := by
        rw [hK]
        show star (InnerProductSpace.rankOne ℂ v u + InnerProductSpace.rankOne ℂ u v -
            inner ℂ u v • InnerProductSpace.rankOne ℂ u u) =
          InnerProductSpace.rankOne ℂ v u + InnerProductSpace.rankOne ℂ u v -
            inner ℂ u v • InnerProductSpace.rankOne ℂ u u
        rw [star_sub, star_add, star_smul, hstar, hstar, hstar, hr, add_comm]
      have hqK : q K = 0 := (hq K).mpr hKc
      refine ⟨H + K, by rw [map_add, hqK, add_zero], hH.add hKs, ?_⟩
      show H u + K u = w
      rw [hKu, hv]
      exact add_sub_cancel _ _
