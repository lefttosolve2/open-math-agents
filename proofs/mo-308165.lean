import OMAStatements.S_mo_308165
import Mathlib

-- Problem: MathOverflow 308165 (jacobian condition over a domain and finiteness of the quotient).
-- Proof: k = F_2[t], n = 1, f = x + t x^2, whose derivative is 1 in characteristic 2. Sending x to
-- 1 / t maps the quotient to F_2(t); if the quotient were finite over k then 1 / t would be
-- integral over F_2[t], hence a polynomial, making t a unit.

open OMA.S_mo_308165 in
theorem OMA.solution : type_of% @OMA.S_mo_308165.main := by
  refine ⟨Polynomial (ZMod 2), inferInstance, inferInstance, 1,
    fun _ => MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 0 ^ 2, ?_, ?_⟩
  · have h : (2 : ZMod 2) = 0 := by decide
    have h2 : (2 : MvPolynomial (Fin 1) (Polynomial (ZMod 2))) = 0 := by
      rw [← map_ofNat (MvPolynomial.C (σ := Fin 1) (R := Polynomial (ZMod 2))) 2,
        ← map_ofNat (Polynomial.C (R := ZMod 2)) 2, h, map_zero, map_zero]
    rw [Matrix.det_fin_one]
    simp only [Matrix.of_apply, map_add, MvPolynomial.pderiv_X_self, Derivation.leibniz,
      MvPolynomial.pderiv_C, Derivation.leibniz_pow, smul_eq_mul]
    simp
    exact h2
  · intro hfin
    have h2 : (2 : RatFunc (ZMod 2)) = 0 := by
      have h : (2 : ZMod 2) = 0 := by decide
      rw [← map_ofNat (algebraMap (ZMod 2) (RatFunc (ZMod 2))) 2, h, map_zero]
    let φ : MvPolynomial (Fin 1) (Polynomial (ZMod 2)) →ₐ[Polynomial (ZMod 2)] RatFunc (ZMod 2) :=
      MvPolynomial.aeval (fun _ => (RatFunc.X)⁻¹)
    have hφ : ∀ p ∈ Ideal.span (Set.range (fun _ : Fin 1 =>
        (MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 0 ^ 2 :
          MvPolynomial (Fin 1) (Polynomial (ZMod 2))))), φ p = 0 := by
      intro p hp
      have hle : Ideal.span (Set.range (fun _ : Fin 1 =>
        (MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 0 ^ 2 :
          MvPolynomial (Fin 1) (Polynomial (ZMod 2))))) ≤ RingHom.ker φ.toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        show φ _ = 0
        simp only [φ, map_add, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
        have hX : (RatFunc.X : RatFunc (ZMod 2)) ≠ 0 := RatFunc.X_ne_zero
        have : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) Polynomial.X = RatFunc.X :=
          RatFunc.algebraMap_X
        rw [this]
        field_simp
        linear_combination h2
      exact hle hp
    let ψ := Ideal.Quotient.liftₐ _ φ hφ
    have hint : IsIntegral (Polynomial (ZMod 2))
        (ψ (Ideal.Quotient.mk _ (MvPolynomial.X 0))) :=
      (Algebra.IsIntegral.isIntegral (R := Polynomial (ZMod 2)) _).map ψ
    have hval : ψ (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = (RatFunc.X)⁻¹ := by
      change φ (MvPolynomial.X 0) = _
      simp [φ]
    rw [hval] at hint
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    have hX : (RatFunc.X : RatFunc (ZMod 2)) ≠ 0 := RatFunc.X_ne_zero
    have h1 : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (y * Polynomial.X) =
        algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) 1 := by
      rw [map_mul, hy, RatFunc.algebraMap_X, map_one, inv_mul_cancel₀ hX]
    have h3 : y * Polynomial.X = 1 :=
      (IsFractionRing.injective (Polynomial (ZMod 2)) (RatFunc (ZMod 2))) h1
    exact Polynomial.not_isUnit_X (IsUnit.of_mul_eq_one y (by rw [mul_comm]; exact h3))
