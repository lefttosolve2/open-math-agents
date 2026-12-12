import OMAStatements.S_mo_251786

open InnerProductSpace

namespace OMA.ToeplitzSpectralLifts

private theorem spectrum_continuousMap (f : C(Circle, ℂ)) :
    spectrum ℂ f = Set.range (fun z : Circle => f z) := by
  ext r
  constructor
  · intro h
    by_contra hn
    let g : C(Circle, ℂ) := algebraMap ℂ C(Circle, ℂ) r - f
    have hg (z : Circle) : g z ≠ 0 := by
      intro hz
      apply hn
      refine ⟨z, ?_⟩
      have hz' : r - f z = 0 := by simpa [g] using hz
      exact (sub_eq_zero.mp hz').symm
    let gi : C(Circle, ℂ) := ⟨fun z => (g z)⁻¹, g.continuous.inv₀ hg⟩
    apply (spectrum.mem_iff.mp h)
    refine ⟨⟨g, gi, ?_, ?_⟩, rfl⟩
    · ext z : 1
      exact mul_inv_cancel₀ (hg z)
    · ext z : 1
      exact inv_mul_cancel₀ (hg z)
  · rintro ⟨z, rfl⟩
    exact AlgHom.apply_mem_spectrum (ContinuousMap.evalAlgHom ℂ ℂ z) f

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem compact_rankOne (u v : E) : IsCompactOperator (rankOne ℂ u v) := by
  rw [rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ v)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ u)

variable [CompleteSpace E]

private theorem inner_apply_eq_star (B : E →L[ℂ] E) (hB : IsSelfAdjoint B) (u : E) :
    star (inner ℂ u (B u)) = inner ℂ u (B u) := by
  exact (inner_conj_symm (𝕜 := ℂ) (B u) u).trans
    ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB) u u)

private theorem compact_interpolation (u d : E) (hu : ‖u‖ = 1)
    (hd : star (inner ℂ u d) = inner ℂ u d) :
    ∃ K : E →L[ℂ] E, IsCompactOperator K ∧ IsSelfAdjoint K ∧ K u = d := by
  let R := rankOne ℂ d u
  let P := rankOne ℂ u u
  let c := inner ℂ u d
  have hR : star R = rankOne ℂ u d := adjoint_rankOne d u
  have hP : IsSelfAdjoint P := adjoint_rankOne u u
  have hc : IsSelfAdjoint c := hd
  refine ⟨R + star R - c • P, ?_, (IsSelfAdjoint.add_star_self R).sub (hc.smul hP), ?_⟩
  · rw [hR]
    exact ((compact_rankOne d u).add (compact_rankOne u d)).sub
      ((compact_rankOne u u).smul c)
  · rw [hR]
    have hdu : inner ℂ d u = c := (inner_conj_symm (𝕜 := ℂ) d u).symm.trans hd
    simp [R, P, hu, hdu]

end OMA.ToeplitzSpectralLifts

open OMA.ToeplitzSpectralLifts in
theorem OMA.solution : type_of% @OMA.S_mo_251786.main := by
  intro E Q _ _ _ _ q hq S _ e H hH x hx
  refine ⟨?_, ?_⟩
  · rw [hx, ← S.spectrum_eq, ← AlgEquiv.spectrum_eq e x]
    exact spectrum_continuousMap (e x)
  · intro u w hu
    constructor
    · rintro ⟨B, _, hB, rfl⟩
      exact inner_apply_eq_star B hB u
    · intro hw
      have hd : star (inner ℂ u (w - H u)) = inner ℂ u (w - H u) := by
        rw [inner_sub_right, star_sub, hw, inner_apply_eq_star H hH u]
      obtain ⟨K, hK, hKs, hKu⟩ := compact_interpolation u (w - H u) hu hd
      refine ⟨H + K, ?_, hH.add hKs, ?_⟩
      · rw [map_add, (hq K).mpr hK, add_zero]
      · simp [hKu]
