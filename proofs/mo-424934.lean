import OMAStatements.S_mo_424934

namespace OMA.X_mo_424934

open MeasureTheory InnerProductSpace
open scoped Topology NNReal

private theorem compact_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (hA : IsCompactOperator (A : E → E))
    (C : ℝ≥0) (h : ∀ f : E, ‖f‖ ≤ (C : ℝ) * ‖A f‖) : FiniteDimensional ℝ E := by
  have ha : AntilipschitzWith C A := AddMonoidHomClass.antilipschitz_of_bound A h
  have he := ha.isClosedEmbedding A.uniformContinuous
  obtain ⟨K,hK,hAK⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := A.toLinearMap) hA 1
  have hc : IsCompact (Metric.closedBall (0:E) 1) :=
    (he.isCompact_preimage hK).of_isClosed_subset Metric.isClosed_closedBall
      (Set.image_subset_iff.mp hAK)
  apply FiniteDimensional.of_isCompactOperator_id
  exact ⟨Metric.closedBall 0 1, hc, Metric.closedBall_mem_nhds 0 zero_lt_one⟩

private theorem adjoint_lb {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (J : E →L[ℝ] F) (C : ℝ) (_hC : 0 < C) (h : ∀ f, ‖f‖ ≤ C * ‖J f‖) :
    ∀ f, ‖f‖ ≤ C^2 * ‖(J.adjoint.comp J) f‖ := by
  intro f
  by_cases hf : f = 0
  · simp [hf]
  · have hn : 0 < ‖f‖ := norm_pos_iff.mpr hf
    apply le_of_mul_le_mul_right _ hn
    calc
      ‖f‖ * ‖f‖ ≤ (C * ‖J f‖) * (C * ‖J f‖) :=
        mul_self_le_mul_self hn.le (h f)
      _ = C^2 * inner ℝ ((J.adjoint.comp J) f) f := by
        have he : inner ℝ ((J.adjoint.comp J) f) f = ‖J f‖ ^ 2 := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
            real_inner_self_eq_norm_sq]
        rw [he]
        ring
      _ ≤ C^2 * (‖(J.adjoint.comp J) f‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (sq_nonneg C)
      _ = _ := by rw [mul_assoc]

section
universe u v
variable {X : Type u} {H : Type v}
variable [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]
variable (P : Measure X)

private theorem kernel_symm (x y : X) :
    RKHS.kernel H x y (1 : ℝ) = RKHS.kernel H y x (1 : ℝ) := by
  simpa only [RKHS.inner_kerFun, Real.inner_apply, mul_one, RKHS.kerFun_apply] using
    (real_inner_comm (RKHS.kerFun H x (1:ℝ)) (RKHS.kerFun H y (1:ℝ)))

private theorem eq_adjoint (J : H →L[ℝ] Lp ℝ 2 P)
    (hJ : ∀ f : H, (J f : X → ℝ) =ᵐ[P] (f : X → ℝ))
    (T : Lp ℝ 2 P →L[ℝ] H)
    (hT : ∀ (f : Lp ℝ 2 P) (x : X),
      (T f) x = ∫ y, RKHS.kernel H x y (1 : ℝ) * f y ∂P) :
    T = J.adjoint := by
  apply ContinuousLinearMap.ext
  intro f
  apply RKHS.ext
  intro x
  calc
    (T f) x = ∫ y, RKHS.kernel H x y (1 : ℝ) * f y ∂P := hT f x
    _ = inner ℝ f (J (RKHS.kerFun H x (1:ℝ))) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hJ (RKHS.kerFun H x (1:ℝ))] with y hy
      rw [Real.inner_apply, hy, RKHS.kerFun_apply, kernel_symm (H := H) x y, mul_comm]
    _ = inner ℝ (J.adjoint f) (RKHS.kerFun H x (1:ℝ)) :=
      (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = (J.adjoint f) x := by simp

private theorem norm_equiv (J : H →L[ℝ] Lp ℝ 2 P) (hJ : Function.Injective J)
    (hT : IsCompactOperator (J.adjoint : Lp ℝ 2 P → H)) :
    (∃ C : ℝ, 0 < C ∧ ∀ f : H, ‖f‖ ≤ C * ‖J f‖) ↔ FiniteDimensional ℝ H := by
  constructor
  · rintro ⟨C,hC,h⟩
    exact compact_lower (J.adjoint.comp J) (hT.comp_clm J)
      ⟨C^2, sq_nonneg _⟩ (adjoint_lb J C hC h)
  · intro hdim
    let := hdim
    obtain ⟨K,hK,hA⟩ := J.toLinearMap.injective_iff_antilipschitz.mp hJ
    exact ⟨K, NNReal.coe_pos.mpr hK, hA.le_mul_norm J.map_zero⟩

end

end OMA.X_mo_424934

open OMA.X_mo_424934 in
theorem OMA.solution : type_of% @OMA.S_mo_424934.main := by
  intro X H _ _ _ _ _ P _ J hJ hi T hT hc
  rw [eq_adjoint P J hJ T hT] at hc
  exact norm_equiv P J hi hc
