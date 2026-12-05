import OMAStatements.S_mo_253149
import Mathlib

theorem OMA.P253149.unit_form (f : LaurentPolynomial ℂ) (hf : IsUnit f) :
    ∃ (c : ℂ) (j : ℤ), c ≠ 0 ∧ f = LaurentPolynomial.C c * LaurentPolynomial.T j := by
  obtain ⟨g, hg⟩ := hf.exists_right_inv
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow f
  obtain ⟨m, q, hq⟩ := LaurentPolynomial.exists_T_pow g
  have hpq : p * q = Polynomial.X ^ (n + m) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hp, hq, Polynomial.toLaurent_X_pow]
    calc f * LaurentPolynomial.T n * (g * LaurentPolynomial.T m)
        = (f * g) * (LaurentPolynomial.T n * LaurentPolynomial.T m) := by ring
      _ = LaurentPolynomial.T (↑(n + m)) := by
        rw [hg, one_mul, ← LaurentPolynomial.T_add]
        push_cast
        rfl
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X (n + m)).mp ⟨q, hpq.symm⟩
  obtain ⟨u, hu⟩ := hi
  obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  refine ⟨c⁻¹, (i : ℤ) + -(n : ℤ), inv_ne_zero hc.ne_zero, ?_⟩
  have hp2 : p = Polynomial.C c⁻¹ * Polynomial.X ^ i := by
    rw [← hu, ← hcu, mul_comm p, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc.ne_zero]
    simp
  have h3 : f = f * LaurentPolynomial.T n * LaurentPolynomial.T (-n) := by
    rw [LaurentPolynomial.mul_T_assoc]
    simp
  rw [h3, ← hp, hp2, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow, mul_assoc,
    ← LaurentPolynomial.T_add]

theorem OMA.solution : type_of% @OMA.S_mo_253149.main := by
  refine ⟨⟨LaurentPolynomial.T 1, LaurentPolynomial.isUnit_T 1, fun c h => ?_⟩, ?_⟩
  · have h2 := congrArg (fun p : LaurentPolynomial ℂ => p.coeff 1) h
    simp at h2
  · intro f hf ⟨c', hc', h⟩
    obtain ⟨c, j, hc, rfl⟩ := OMA.P253149.unit_form f hf
    refine ⟨c, hc, ?_⟩
    have h2 := congrArg (fun p : LaurentPolynomial ℂ => p.coeff (-j)) h
    simp only [map_mul, LaurentPolynomial.invert_C,
      LaurentPolynomial.invert_T] at h2
    have hj : j = 0 := by
      by_contra hj
      have hne : ¬ (j = -j) := by omega
      rw [← mul_assoc, ← map_mul, ← LaurentPolynomial.single_eq_C_mul_T,
        ← LaurentPolynomial.single_eq_C_mul_T] at h2
      rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        Finsupp.single_apply, if_pos rfl, if_neg hne] at h2
      exact hc h2
    rw [hj, LaurentPolynomial.T_zero, mul_one]
