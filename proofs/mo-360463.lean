import OMAStatements.S_mo_360463

/-
Crux. Let φ : DualSteenrod ⊗[F₂] HomologyMO →ₐ[F₂] Polynomial F₂ send every
left variable to Polynomial.X and every right variable to 0. Then
  φ (rho (z 1)) = Polynomial.X
and
  φ (∑ i ∈ Finset.range 2,
    (zeta i ⊗ₜ[F₂] z (2 ^ (1 - i) - 1)) ^ (2 ^ i)) = Polynomial.X ^ 2.
Their coefficients in degree one are 1 and 0, respectively.
-/

open scoped BigOperators TensorProduct
open OMA.S_mo_360463

private noncomputable def project :
    DualSteenrod ⊗[F₂] HomologyMO →ₐ[F₂] Polynomial F₂ :=
  Algebra.TensorProduct.lift
    (MvPolynomial.aeval fun _ : ℕ => Polynomial.X)
    (MvPolynomial.aeval fun _ : ℕ => 0)
    (fun _ _ => Commute.all _ _)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360463.main) := by
  intro h
  have h₁ := h 1
  change rho (z 1) =
    ∑ i ∈ Finset.range 2, (zeta i ⊗ₜ[F₂] z (2 ^ (1 - i) - 1)) ^ (2 ^ i) at h₁
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h₁
  change rho (z 1) = (zeta 0 ⊗ₜ[F₂] z 1) ^ 1 + (zeta 1 ⊗ₜ[F₂] z 0) ^ 2 at h₁
  have hz : z 1 = MvPolynomial.X 0 := by
    rw [z.eq_2 0, b.eq_2]
    simp
  have hzeta : zeta 1 = MvPolynomial.X 0 := by
    rw [zeta.eq_2 0]
    simp [zeta.eq_1, xi]
  rw [hz, hzeta, zeta.eq_1, z.eq_1, pow_one, rho, MvPolynomial.aeval_X] at h₁
  have h₂ := congrArg (fun t => project t) h₁
  have hCoeff : PowerSeries.coeff 2 xiSeries = MvPolynomial.X 0 := by
    simp [xiSeries, Finset.sum_range_succ, xi]
  rw [map_sum] at h₂
  have hX : (Polynomial.X : Polynomial F₂) = Polynomial.X ^ 2 := by
    simpa [project, Finset.sum_range_succ, b, hCoeff] using h₂
  have hc := congrArg (fun p : Polynomial F₂ => p.coeff 1) hX
  simpa [Polynomial.coeff_X_pow] using hc
