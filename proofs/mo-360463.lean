import OMAStatements.S_mo_360463
import Mathlib

-- Problem: mo-360463
-- Upstream: https://mathoverflow.net/questions/360463
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_360463

open OMA.S_mo_360463
open scoped BigOperators TensorProduct

private noncomputable def augmentation : HomologyMO →ₐ[F₂] DualSteenrod :=
  MvPolynomial.aeval fun _ : ℕ => (0 : DualSteenrod)

private noncomputable def project : (DualSteenrod ⊗[F₂] HomologyMO) →ₐ[F₂] DualSteenrod :=
  Algebra.TensorProduct.lift (AlgHom.id F₂ DualSteenrod) augmentation
    (fun _ _ => Commute.all _ _)

private lemma project_tmul (x : DualSteenrod) (y : HomologyMO) :
    project (x ⊗ₜ[F₂] y) = x * augmentation y := by
  rw [project, Algebra.TensorProduct.lift_tmul]
  rfl

private lemma z_one : z 1 = MvPolynomial.X 0 := by
  rw [z.eq_2]
  simp [b]

private lemma zeta_one : zeta 1 = MvPolynomial.X 0 := by
  rw [zeta.eq_2]
  simp [zeta.eq_1, xi]

private lemma xi_coeff_two : PowerSeries.coeff 2 xiSeries = MvPolynomial.X 0 := by
  rw [xiSeries, PowerSeries.coeff_mk]
  simp [Finset.sum_range_succ, xi]

private lemma project_rho_z_one : project (rho (z 1)) = MvPolynomial.X 0 := by
  rw [z_one, rho, MvPolynomial.aeval_X]
  simp [Finset.sum_range_succ, project_tmul, b, augmentation, xi_coeff_two]

theorem counterexample : ¬ (type_of% @OMA.S_mo_360463.main) := by
  intro h
  have h₁ := h 1
  rw [show (1 : ℕ) + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one] at h₁
  change rho (z 1) =
    ((zeta 0) ⊗ₜ[F₂] (z 1)) ^ 1 + ((zeta 1) ⊗ₜ[F₂] (z 0)) ^ 2 at h₁
  have hp := congrArg project h₁
  rw [project_rho_z_one, map_add, map_pow, map_pow] at hp
  have hx : (MvPolynomial.X 0 : DualSteenrod) = (MvPolynomial.X 0) ^ 2 := by
    simpa [project_tmul, z_one, zeta_one, z.eq_1, zeta.eq_1, augmentation] using hp
  have hc := congrArg (MvPolynomial.coeff (Finsupp.single (0 : ℕ) 1)) hx
  have hne : Finsupp.single (0 : ℕ) (2 : ℕ) ≠ Finsupp.single 0 1 := by
    intro he
    have := congrFun (congrArg DFunLike.coe he) 0
    simp at this
  have hzero : (1 : F₂) = 0 := by
    simpa only [MvPolynomial.coeff_X_same, MvPolynomial.coeff_X_pow, if_neg hne] using hc
  exact one_ne_zero hzero

end OMA.Aux_mo_360463

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360463.main) := by
  exact OMA.Aux_mo_360463.counterexample
