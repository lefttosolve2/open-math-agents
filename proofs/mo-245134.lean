import OMAStatements.S_mo_245134
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_245134.main := by
  intro A _
  constructor
  · rintro ⟨C, hC, hCa⟩ x y
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
    let u : ℂ → Aˣ := fun z =>
      ⟨NormedSpace.exp (z • x), NormedSpace.exp (z • (-x)), by
        rw [smul_neg, ← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _))]
        simp, by
        rw [smul_neg, ← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _))]
        simp⟩
    let f : ℂ → A := fun z => NormedSpace.exp (z • x) * y * NormedSpace.exp (z • (-x))
    have hfu : ∀ z, f z = (u z : A) * y * ((u z)⁻¹ : Aˣ) := fun z => rfl
    have hdiff : Differentiable ℂ f := by
      intro z
      exact (((differentiable_exp_smul_const ℂ x) z).mul_const y).mul
        ((differentiable_exp_smul_const ℂ (-x)) z)
    have hbd : Bornology.IsBounded (Set.range f) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨‖y‖ / C, ?_⟩
      rintro _ ⟨z, rfl⟩
      have h1 := hCa (f z)
      have h2 : spectralRadius ℂ (f z) = spectralRadius ℂ y := by
        rw [hfu]; unfold spectralRadius; rw [spectrum.units_conjugate]
      rw [h2] at h1
      have h3 := le_trans h1 (spectrum.spectralRadius_le_nnnorm (𝕜 := ℂ) y)
      rw [ENNReal.ofReal_le_iff_le_toReal (by simp)] at h3
      simp at h3
      rw [le_div_iff₀ hC]; linarith
    have hconst : ∀ z, f z = f 0 := fun z =>
      Differentiable.apply_eq_apply_of_bounded hdiff hbd z 0
    have hd : HasDerivAt f (x * y - y * x) 0 := by
      have e1 := hasDerivAt_exp_smul_const (𝕂 := ℂ) x 0
      have e2 := hasDerivAt_exp_smul_const (𝕂 := ℂ) (-x) 0
      have := (e1.mul_const y).mul e2
      refine this.congr_deriv ?_
      simp [sub_eq_add_neg]
    have hd0 : HasDerivAt f 0 0 := by
      have : f = fun _ => f 0 := funext hconst
      rw [this]; exact hasDerivAt_const _ _
    have := hd.unique hd0
    exact sub_eq_zero.mp this
  · intro h
    refine ⟨1, one_pos, fun a => ?_⟩
    have : IsStarNormal a := ⟨h _ _⟩
    rw [IsStarNormal.spectralRadius_eq_nnnorm a, one_mul]
    simp
