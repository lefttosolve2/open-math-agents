import OMAStatements.S_mo_350878
import Mathlib

private noncomputable def generator : ℂ →L[ℂ] ℂ :=
  Complex.I • (1 : ℂ →L[ℂ] ℂ)

private theorem adjoint_generator : generator.adjoint = -generator := by
  simp [generator, map_smulₛₗ, Complex.conj_I, ContinuousLinearMap.adjoint_one]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350878.main) := by
  intro h
  have hspec : ∀ (z v : ℂ), v ≠ 0 → (generator + generator.adjoint) v = z • v → 0 ≤ z.re := by
    intro z v hv hz
    rw [adjoint_generator, add_neg_cancel, zero_apply] at hz
    have hzero : z = 0 := (smul_eq_zero.mp hz.symm).resolve_right hv
    simp [hzero]
  have hf := (h ℂ generator).mpr hspec 1 (by norm_num)
  let +nondep : NormedAlgebra ℚ (ℂ →L[ℂ] ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ (ℂ →L[ℂ] ℂ)
  rw [adjoint_generator, smul_neg, ← NormedSpace.exp_add_of_commute
    (Commute.refl ((-(↑(1 : ℝ) : ℂ)) • generator)).neg_right,
    add_neg_cancel, NormedSpace.exp_zero, norm_one] at hf
  exact (lt_irrefl _ hf)
