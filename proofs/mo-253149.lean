import OMAStatements.S_mo_253149

open LaurentPolynomial Polynomial

namespace OMA.X_mo_253149

private theorem unit_form (f : LaurentPolynomial ℂ) (hf : IsUnit f) :
    ∃ (a : ℂ) (d : ℤ), a ≠ 0 ∧ f = LaurentPolynomial.C a * T d := by
  obtain ⟨u, rfl⟩ := hf
  obtain ⟨n, p, hp⟩ := exists_T_pow (u : LaurentPolynomial ℂ)
  obtain ⟨m, q, hq⟩ := exists_T_pow (↑u⁻¹ : LaurentPolynomial ℂ)
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, map_zero] at hp
    exact (mul_ne_zero u.ne_zero (isUnit_T _).ne_zero) hp.symm
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, map_zero] at hq
    exact (mul_ne_zero (u⁻¹).ne_zero (isUnit_T _).ne_zero) hq.symm
  have hmul : p * q = X^(n+m) := by
    apply toLaurent_injective
    rw [map_mul, hp, hq, toLaurent_X_pow, Int.natCast_add]
    rw [show ((u : LaurentPolynomial ℂ)*T (n : ℤ)) * ((↑u⁻¹ : LaurentPolynomial ℂ)*T (m : ℤ)) =
        ((u : LaurentPolynomial ℂ)*↑u⁻¹)*(T (n : ℤ)*T (m : ℤ)) by ac_rfl]
    rw [Units.mul_inv, one_mul, ← T_add]
  have hdeg := congrArg natDegree hmul
  rw [natDegree_mul hp0 hq0, natDegree_X_pow] at hdeg
  have htrail := congrArg natTrailingDegree hmul
  rw [natTrailingDegree_mul hp0 hq0, natTrailingDegree_X_pow] at htrail
  have hpdeg := p.natTrailingDegree_le_natDegree
  have hqdeg := q.natTrailingDegree_le_natDegree
  have hmono : p = Polynomial.C p.leadingCoeff * X^p.natDegree := by
    rw [C_mul_X_pow_eq_monomial]
    ext i
    by_cases he : p.natDegree = i
    · subst i
      rw [coeff_monomial, if_pos rfl]
      rfl
    · simp only [coeff_monomial, if_neg he]
      rcases lt_or_gt_of_ne he with h | h
      · exact coeff_eq_zero_of_natDegree_lt h
      · exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  have hp' := congrArg Polynomial.toLaurent hmono
  rw [hp, map_mul, toLaurent_C, toLaurent_X_pow] at hp'
  refine ⟨p.leadingCoeff, (p.natDegree : ℤ) - n, leadingCoeff_ne_zero.mpr hp0, ?_⟩
  calc
    (u : LaurentPolynomial ℂ) = (↑u * T (n : ℤ)) * T (-(n : ℤ)) := by simp [mul_T_assoc]
    _ = _ := by rw [hp', mul_T_assoc, sub_eq_add_neg]

end OMA.X_mo_253149

open OMA.X_mo_253149

theorem OMA.solution : type_of% @OMA.S_mo_253149.main := by
  constructor
  · refine ⟨T 1, isUnit_T _, fun c h => ?_⟩
    have hle := degree_C_le c
    rw [← h, degree_T] at hle
    exact (by decide : ¬ (1 : ℤ) ≤ 0) (WithBot.coe_le_coe.mp hle)
  · rintro f hf ⟨c, hc, he⟩
    obtain ⟨a, d, ha, rfl⟩ := unit_form f hf
    rw [map_mul, invert_C, invert_T, ← mul_assoc, ← map_mul] at he
    have hdeg := congrArg LaurentPolynomial.degree he
    rw [degree_C_mul_T _ _ ha, degree_C_mul_T _ _ (mul_ne_zero hc ha)] at hdeg
    have hd : -d = d := WithBot.coe_injective hdeg
    have h0 : d = 0 := by omega
    exact ⟨a, ha, by simp [h0]⟩
