import OMAStatements.S_mo_21453

-- f = 1 and g = fourier 1: g (x - t) = g x * fourier (-1) t, and ∫ fourier (-1) = 0 is the
-- first Fourier coefficient of the constant 1. Both have modulus 1, so neither is a.e. zero.

namespace OMA.P21453

open MeasureTheory

theorem not_ae_zero (T : ℝ) [Fact (0 < T)] (n : ℤ) :
    ¬ ((fourier n : AddCircle T → ℂ) =ᵐ[volume] 0) := by
  intro h
  have hne : (volume : Measure (AddCircle T)) ≠ 0 := by
    intro h0
    have h1 : (volume : Measure (AddCircle T)) Set.univ = ENNReal.ofReal T :=
      AddCircle.measure_univ T
    rw [h0, Measure.coe_zero, Pi.zero_apply] at h1
    have h2 := ENNReal.ofReal_eq_zero.1 h1.symm
    linarith [(Fact.out : 0 < T)]
  have : (ae (volume : Measure (AddCircle T))).NeBot := ae_neBot.2 hne
  obtain ⟨x, hx⟩ := h.exists
  have := Circle.norm_coe (AddCircle.toCircle (n • x))
  rw [← fourier_apply] at this
  rw [hx] at this
  simp at this

theorem integral_fourier_neg_one (T : ℝ) [Fact (0 < T)] :
    ∫ t, (fourier (-1) t : ℂ) ∂(volume : Measure (AddCircle T)) = 0 := by
  have h := congrFun (fourierCoeff_fourier (T := T) 0) 1
  rw [fourierCoeff] at h
  simp only [fourier_zero, smul_eq_mul, mul_one, Pi.single_apply] at h
  rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure, h]
  simp

theorem memLp_fourier (T : ℝ) [Fact (0 < T)] (n : ℤ) (p : ENNReal) :
    MemLp (fourier n : AddCircle T → ℂ) p volume :=
  MemLp.of_bound (fourier n).continuous.aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      rw [fourier_apply, Circle.norm_coe])

end OMA.P21453

open OMA.P21453 in
theorem OMA.solution : type_of% @OMA.S_mo_21453.main := by
  intro T _
  refine ⟨fourier 0, fourier 1, (fourier 0).continuous, (fourier 1).continuous,
    fun p => ⟨memLp_fourier T 0 p, memLp_fourier T 1 p⟩,
    not_ae_zero T 0, not_ae_zero T 1, fun x => ?_⟩
  have e : ∀ t : AddCircle T, (fourier 0 t : ℂ) * fourier 1 (x - t) =
      fourier 1 x * fourier (-1) t := by
    intro t
    rw [fourier_zero, one_mul]
    simp only [fourier_apply, one_zsmul, neg_one_zsmul]
    rw [sub_eq_add_neg, AddCircle.toCircle_add, Circle.coe_mul]
  simp_rw [e]
  rw [MeasureTheory.integral_const_mul, integral_fourier_neg_one, mul_zero]
