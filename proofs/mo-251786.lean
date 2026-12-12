import OMAStatements.S_mo_251786

open OMA.S_mo_251786 InnerProductSpace ContinuousLinearMap

namespace OMA.P_mo_251786

lemma compact_rank {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a b : E) : IsCompactOperator (rankOne ℂ a b) := by
  rw [rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ b)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ a)

lemma diagonal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (u : E) :
    star (inner ℂ u (A u)) = inner ℂ u (A u) := by
  calc
    star (inner ℂ u (A u)) = inner ℂ (A u) u := inner_conj_symm _ _
    _ = inner ℂ u (A u) := by
      rw [← A.adjoint_inner_right, hA.adjoint_eq]

lemma star_rank {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (a b : E) : star (rankOne ℂ a b) = rankOne ℂ b a := by
  rw [ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne]

end OMA.P_mo_251786

open OMA.P_mo_251786

theorem OMA.solution : type_of% @OMA.S_mo_251786.main := by
  intro E Q _ _ _ _ q hq S hS e H hH x hx
  constructor
  · rw [hx, ← StarSubalgebra.spectrum_eq (hS := hS), ← AlgEquiv.spectrum_eq e,
      ContinuousMap.spectrum_eq_range]
  intro u w hu
  constructor
  · rintro ⟨B, _, hB, hBu⟩
    simpa only [hBu] using diagonal hB u
  · intro hw
    let d := w - H u
    let c := inner ℂ u d
    have hc : star c = c := by
      dsimp [c, d]
      simp only [inner_sub_right, map_sub]
      exact congrArg₂ Sub.sub hw (diagonal hH u)
    have hdu : inner ℂ d u = c := (inner_conj_symm d u).symm.trans hc
    have huu : inner ℂ u u = 1 := by
      simp [inner_self_eq_norm_sq_to_K, hu]
    let K := rankOne ℂ d u + rankOne ℂ u d - c • rankOne ℂ u u
    have hK : IsSelfAdjoint K := by
      change star (rankOne ℂ d u + rankOne ℂ u d - c • rankOne ℂ u u) = K
      simp only [K, star_sub, star_add, star_smul, star_rank, hc,
        add_comm (rankOne ℂ u d) (rankOne ℂ d u)]
    have hqK : q K = 0 := by
      have hr (a b : E) : q (rankOne ℂ a b) = 0 :=
        (hq _).2 (compact_rank a b)
      simp [K, map_smul, hr]
    have hKu : K u = d := by
      simp [K, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, huu, hdu, hu]
    refine ⟨H + K, by rw [map_add, hqK, add_zero], hH.add hK, ?_⟩
    rw [ContinuousLinearMap.add_apply, hKu]
    dsimp [d]
    abel
