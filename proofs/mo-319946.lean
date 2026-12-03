import OMAStatements.S_mo_319946
namespace ConvexDualShift
open scoped RealInnerProductSpace
abbrev E := EuclideanSpace ℝ (Fin 1)
noncomputable def qf (a x : E) : ℝ := ‖x‖^2+inner ℝ x a
noncomputable abbrev conj := OMA.S_mo_319946.fenchelConjugate (d := 1)

lemma square_completion (a y x : E) :
    inner ℝ x y-qf a x=(1/4 : ℝ)*‖y-a‖^2-‖x-(1/2 : ℝ) • (y-a)‖^2 := by
  have h := norm_sub_sq_real x ((1/2 : ℝ) • (y-a))
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<1/2),
    real_inner_smul_right,inner_sub_right] at h
  unfold qf
  nlinarith

lemma conj_eq (a y : E) : conj (qf a) y=(1/4 : ℝ)*‖y-a‖^2 := by
  have hbound : ∀ x : E, inner ℝ x y-qf a x≤(1/4 : ℝ)*‖y-a‖^2 := by
    intro x
    rw [square_completion]
    exact sub_le_self _ (sq_nonneg _)
  have hmax : inner ℝ ((1/2 : ℝ) • (y-a)) y-qf a ((1/2 : ℝ) • (y-a))=
      (1/4 : ℝ)*‖y-a‖^2 := by
    rw [square_completion]
    simp
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro z ⟨x,rfl⟩
    exact hbound x
  · exact le_csSup ⟨(1/4 : ℝ)*‖y-a‖^2,by
      rintro z ⟨x,rfl⟩
      exact hbound x⟩ ⟨(1/2 : ℝ) • (y-a),hmax⟩

lemma grad_eq (a y : E) : gradient (conj (qf a)) y=(1/2 : ℝ) • (y-a) := by
  have heq : conj (qf a)=(fun z : E => (1/4 : ℝ)*‖z-a‖^2) := funext (conj_eq a)
  rw [heq]
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (((hasFDerivAt_id y).sub_const a).norm_sq.const_mul (1/4 : ℝ)) using 1 <;>
    ext z <;> simp [InnerProductSpace.toDual_apply_apply,real_inner_smul_left] <;> ring

lemma uniform (a : E) (x x' : E) (α : ℝ) (hα : α∈Set.Icc (0 : ℝ) 1) :
    qf a (α • x+(1-α) • x') ≤ α*qf a x+(1-α)*qf a x' -
      1*(α*(1-α)/2)*‖x-x'‖^(2 : ℝ) := by
  have hα' : 0≤1-α := sub_nonneg.mpr hα.2
  have hn := norm_add_sq_real (α • x) ((1-α) • x')
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hα.1,abs_of_nonneg hα',
    real_inner_smul_left,real_inner_smul_right] at hn
  have hd := norm_sub_sq_real x x'
  have hp : 0≤α*(1-α)*‖x-x'‖^2 :=
    mul_nonneg (mul_nonneg hα.1 hα') (sq_nonneg _)
  simp only [qf,inner_add_left,real_inner_smul_left,Real.rpow_two]
  rw [hn,hd]
  rw [hd] at hp
  nlinarith only [hp]

noncomputable def a : E := EuclideanSpace.single (0 : Fin 1) 1
lemma norm_a : ‖a‖=1 := by simp [a]

lemma vicinity (x : E) : |qf 0 x-qf a x|≤1*‖x‖ := by
  have h := abs_real_inner_le_norm x a
  simpa [qf,norm_a] using h

lemma obstruction (c : ℝ) :
    ¬ ‖gradient (conj (qf 0)) (0 : E)-gradient (conj (qf a)) 0‖≤c*1*‖(0 : E)‖ := by
  rw [grad_eq,grad_eq]
  simp [norm_smul,norm_a]

end ConvexDualShift

open ConvexDualShift in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319946.main) := by
  intro h
  obtain ⟨c,hc,hc'⟩ := h 1 2 1 (by norm_num) (by norm_num)
  have h0 : OMA.S_mo_319946.IsUniformlyConvex 2 1 (qf (0 : E)) := uniform 0
  have ha : OMA.S_mo_319946.IsUniformlyConvex 2 1 (qf a) := uniform a
  have hh := hc' (qf 0) (qf a) 1 h0 ha (by norm_num) vicinity (0 : E)
  exact obstruction c hh
