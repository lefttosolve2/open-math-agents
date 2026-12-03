import OMAStatements.S_arxiv_2302_13175

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13175.main := by
  intro k J _
  haveI : IsJacobsonRing ℤ := by
    rw [isJacobsonRing_iff_prime_eq]
    intro P hP
    by_cases hbot : P = ⊥
    · subst hbot
      refine le_antisymm (fun x hx => ?_) Ideal.le_jacobson
      rw [Ideal.mem_jacobson_bot] at hx
      have h := hx x
      rw [Int.isUnit_iff] at h
      rw [Ideal.mem_bot]
      rcases h with h | h <;> nlinarith [sq_nonneg x]
    · haveI := hP.isMaximal hbot
      exact Ideal.jacobson_eq_self_of_isMaximal
  letI : Field (MvPolynomial (Fin k) ℤ ⧸ J) := Ideal.Quotient.field J
  have hfin : Module.Finite ℤ (MvPolynomial (Fin k) ℤ ⧸ J) :=
    finite_of_finite_type_of_isJacobsonRing ℤ _
  haveI : Algebra.IsIntegral ℤ (MvPolynomial (Fin k) ℤ ⧸ J) := Algebra.IsIntegral.of_finite ℤ _
  obtain ⟨p, hp⟩ := CharP.exists (MvPolynomial (Fin k) ℤ ⧸ J)
  rcases CharP.char_is_prime_or_zero (MvPolynomial (Fin k) ℤ ⧸ J) p with hpp | hp0
  · haveI : Fact p.Prime := ⟨hpp⟩
    letI : Algebra (ZMod p) (MvPolynomial (Fin k) ℤ ⧸ J) := ZMod.algebra _ p
    haveI : Module.Finite (ZMod p) (MvPolynomial (Fin k) ℤ ⧸ J) :=
      Module.Finite.of_restrictScalars_finite ℤ (ZMod p) _
    exact Module.finite_of_finite (ZMod p)
  · subst hp0
    haveI : CharZero (MvPolynomial (Fin k) ℤ ⧸ J) := CharP.charP_to_charZero _
    have hint : IsIntegral ℤ ((2 : MvPolynomial (Fin k) ℤ ⧸ J)⁻¹) :=
      Algebra.IsIntegral.isIntegral _
    obtain ⟨z, hz⟩ := (IsIntegral.exists_int_iff_exists_rat hint).1 ⟨1 / 2, by push_cast; simp⟩
    have h2 : (2 : MvPolynomial (Fin k) ℤ ⧸ J) ≠ 0 := two_ne_zero
    have h1 : ((1 : ℤ) : MvPolynomial (Fin k) ℤ ⧸ J) = ((2 * z : ℤ) : MvPolynomial (Fin k) ℤ ⧸ J) := by
      push_cast
      rw [← hz, mul_inv_cancel₀ h2]
    have h1' : (1 : ℤ) = 2 * z := Int.cast_injective h1
    omega
