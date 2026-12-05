import OMAStatements.S_mo_478879

namespace OMA.P_mo_478879

open OMA.S_mo_478879
open scoped TensorProduct

theorem solution : type_of% @OMA.S_mo_478879.main := by
  dsimp only
  let A := Polynomial ℚ
  let _ : Algebra (A ⊗[ℚ] A) A :=
    (Algebra.TensorProduct.lmul' (S := A) ℚ).toRingHom.toAlgebra
  refine ⟨inferInstance, ?_⟩
  intro hProj
  let μ : (A ⊗[ℚ] A) →ₗ[A ⊗[ℚ] A] A :=
    { toFun := Algebra.TensorProduct.lmul' (S := A) ℚ
      map_add' := map_add _
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, smul_eq_mul, Algebra.smul_def, map_mul]
        rfl }
  have hμ_surj : Function.Surjective μ := fun a =>
    ⟨a ⊗ₜ[ℚ] 1, by simp [μ]⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property μ LinearMap.id hμ_surj
  let e : A ⊗[ℚ] A := s 1
  -- (X ⊗ₜ 1 - 1 ⊗ₜ X) * e = 0 in A ⊗[ℚ] A
  have hkill : (Polynomial.X ⊗ₜ[ℚ] (1 : A) - (1 : A) ⊗ₜ[ℚ] Polynomial.X) * e = 0 := by
    have hsmul : (Polynomial.X ⊗ₜ[ℚ] (1 : A) - (1 : A) ⊗ₜ[ℚ] Polynomial.X) • (1 : A) = 0 := by
      simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    calc (Polynomial.X ⊗ₜ[ℚ] (1 : A) - (1 : A) ⊗ₜ[ℚ] Polynomial.X) * e
        = (Polynomial.X ⊗ₜ[ℚ] (1 : A) - (1 : A) ⊗ₜ[ℚ] Polynomial.X) • s 1 := rfl
      _ = s ((Polynomial.X ⊗ₜ[ℚ] (1 : A) - (1 : A) ⊗ₜ[ℚ] Polynomial.X) • (1 : A)) := (s.map_smul _ _).symm
      _ = s 0 := by rw [hsmul]
      _ = 0 := map_zero s
  -- Map A ⊗[ℚ] A →ₐ[ℚ] MvPolynomial (Fin 2) ℚ via X ⊗ₜ 1 ↦ X 0, 1 ⊗ₜ X ↦ X 1!
  let φL : A →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := Polynomial.aeval (MvPolynomial.X 0)
  let φR : A →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := Polynomial.aeval (MvPolynomial.X 1)
  let Φ : (A ⊗[ℚ] A) →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := Algebra.TensorProduct.lift φL φR (fun _ _ => Commute.all _ _)
  have hΦ_kill : (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1) * Φ e = 0 := by
    have h1 := congrArg Φ hkill
    simp only [map_mul, map_sub, map_zero, Φ, Algebra.TensorProduct.lift_tmul, φL, φR,
      map_one, mul_one, one_mul] at h1
    have hX0 : Polynomial.aeval (R := ℚ) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ)
        (Polynomial.X : Polynomial ℚ) = MvPolynomial.X (0 : Fin 2) := Polynomial.aeval_X _
    have hX1 : Polynomial.aeval (R := ℚ) (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ)
        (Polynomial.X : Polynomial ℚ) = MvPolynomial.X (1 : Fin 2) := Polynomial.aeval_X _
    change (Polynomial.aeval (R := ℚ) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ)
        (Polynomial.X : Polynomial ℚ) -
        Polynomial.aeval (R := ℚ) (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ)
        (Polynomial.X : Polynomial ℚ)) * Φ e = 0 at h1
    rwa [hX0, hX1] at h1
  have hne : (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval ![1, 0]) h
    simp at this
  have hΦe : Φ e = 0 := (mul_eq_zero.mp hΦ_kill).resolve_left hne
  -- Compose with MvPolynomial.eval (fun _ => (0 : ℚ)) : MvPolynomial (Fin 2) ℚ → ℚ!
  -- Actually, eval ![0, 0] (Φ z) = (μ z).eval 0 for ALL z ∈ A ⊗[ℚ] A!
  have heval_eq : ∀ (j : Fin 2) (p : Polynomial ℚ),
      MvPolynomial.eval ![0, 0] (Polynomial.aeval (MvPolynomial.X j) p) = p.eval 0 := by
    intro j p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, Polynomial.eval_add, ha, hb]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow,
        MvPolynomial.eval_X]
      have hj : (![0, 0] : Fin 2 → ℚ) j = 0 := by fin_cases j <;> rfl
      rw [hj]
      simp
  have hcomp : ∀ z : A ⊗[ℚ] A, MvPolynomial.eval ![0, 0] (Φ z) = (μ z).eval 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp only [Φ, μ, LinearMap.coe_mk, AddHom.coe_mk, Algebra.TensorProduct.lmul'_apply_tmul,
        Algebra.TensorProduct.lift_tmul, map_mul, φL, φR]
      rw [heval_eq 0 p, heval_eq 1 q, Polynomial.eval_mul]
    | add x y hx hy => rw [map_add, map_add, map_add, Polynomial.eval_add, hx, hy]
  have h1 : (μ e).eval 0 = 1 := by
    have hme : μ e = 1 := by
      have := LinearMap.congr_fun hs 1
      simpa [e] using this
    rw [hme, Polynomial.eval_one]
  have h0 : (μ e).eval 0 = 0 := by
    rw [← hcomp e, hΦe, map_zero]
  linarith

end OMA.P_mo_478879

theorem OMA.solution : type_of% @OMA.S_mo_478879.main :=
  OMA.P_mo_478879.solution
