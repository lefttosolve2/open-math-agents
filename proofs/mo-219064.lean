import OMAStatements.S_mo_219064
import Mathlib

-- Problem: mo-219064
-- Upstream: https://mathoverflow.net/questions/219064
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux219064

open MvPolynomial OMA.S_mo_219064

theorem scal {k : Type} [Field k] {m : ℕ} (z : k) (d : ℕ) (f : MvPolynomial (Fin m) k)
    (hf : f.IsHomogeneous d) :
    aeval (fun i => (C z * X i : MvPolynomial (Fin m) k)) f = z ^ d • f := by
  conv_lhs => rw [← f.support_sum_monomial_coeff]
  conv_rhs => rw [← f.support_sum_monomial_coeff]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd := hf.degree_eq_sum_deg_support hs
  rw [aeval_monomial]
  simp only [mul_pow, Finsupp.prod_mul]
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← hd]
  rw [show (s.prod fun i e => (X i : MvPolynomial (Fin m) k) ^ e) = monomial s 1 by
    rw [monomial_eq]; simp]
  rw [← map_pow, algebraMap_eq, ← mul_assoc, ← map_mul, C_mul_monomial, smul_monomial]
  simp [mul_comm]

theorem act_smul {k : Type} [Field k] {m : ℕ} (z : k) (A : Matrix (Fin m) (Fin m) k) (d : ℕ)
    (f : MvPolynomial (Fin m) k) (hf : f.IsHomogeneous d) :
    act (z • A) f = z ^ d • act A f := by
  have h : act (z • A) = (act A).comp (aeval (fun i => (C z * X i : MvPolynomial (Fin m) k))) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [act, Finset.mul_sum, mul_assoc]
  rw [h, AlgHom.comp_apply, scal z d f hf, map_smul]

theorem act_one {k : Type} [Field k] {m : ℕ} (f : MvPolynomial (Fin m) k) :
    act (1 : Matrix (Fin m) (Fin m) k) f = f := by
  have h : act (1 : Matrix (Fin m) (Fin m) k) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [act, Matrix.one_apply]
  rw [h]; rfl

end OMA.Aux219064

open MvPolynomial OMA.S_mo_219064 OMA.Aux219064 in
theorem OMA.solution : type_of% @OMA.S_mo_219064.main := by
  intro k _ _ _ n d
  refine ⟨fun f g hf hg => ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨A, hA, c, hc, h⟩
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (A.det)⁻¹ (Nat.succ_pos n)
    have hdet : A.det ≠ 0 := hA.ne_zero
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (Nat.succ_ne_zero n)] at hz
      exact inv_ne_zero hdet hz.symm
    refine ⟨z • A, ?_, z ^ d * c, mul_ne_zero (pow_ne_zero _ hz0) hc, ?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin, hz, inv_mul_cancel₀ hdet]
    · rw [act_smul z A d f hf, h, smul_smul]
  · rintro ⟨A, hA, c, hc, h⟩
    exact ⟨A, by rw [hA]; exact isUnit_one, c, hc, h⟩
  · rintro ⟨q, rfl⟩ A hA ⟨z, rfl⟩ f hf
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hA
    rw [act_smul z 1 _ f hf, pow_mul, hA, one_pow, one_smul, act_one]
  · intro h
    have : NeZero ((n + 1 : ℕ) : k) := ⟨by exact_mod_cast Nat.succ_ne_zero n⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (n + 1)
    have h1 := h (ζ • 1) (by rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
      hζ.pow_eq_one]) ⟨ζ, rfl⟩ (X 0 ^ d) (isHomogeneous_X_pow 0 d)
    rw [act_smul ζ 1 d _ (isHomogeneous_X_pow 0 d), act_one] at h1
    apply hζ.dvd_of_pow_eq_one
    have h2 := congrArg (coeff (Finsupp.single 0 d)) h1
    rw [coeff_smul, X_pow_eq_monomial, coeff_monomial] at h2
    simpa using h2
