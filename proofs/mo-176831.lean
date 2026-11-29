import OMAStatements.S_mo_176831

-- Credit: @Oceanswave
/-! Direct proof of `mo-176831`: `-4 q^4` is not a rational square yet `X^4 + 4 q^4` factors over `ℚ[X]`. -/

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_176831.main := by
  intro q hq
  have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq
  refine ⟨fun ⟨r, hr⟩ => ?_, fun hirr => ?_⟩
  · have hq4 : 0 < q ^ 4 := by rw [show q ^ 4 = (q ^ 2) ^ 2 by ring]; exact sq_pos_of_ne_zero hq2.ne'
    nlinarith [sq_nonneg r]
  · have hfac : (X : ℚ[X]) ^ 4 - C (-4 * q ^ 4) =
        (X ^ 2 + C (2 * q) * X + C (2 * q ^ 2)) * (X ^ 2 + C (-(2 * q)) * X + C (2 * q ^ 2)) := by
      simp only [map_neg, map_mul, map_pow, Polynomial.C_ofNat]; ring
    have hnu : ∀ c : ℚ, c = 2 * q ∨ c = -(2 * q) → ¬ IsUnit ((X : ℚ[X]) ^ 2 + C c * X + C (2 * q ^ 2)) := fun c hc hu => by
      rcases Polynomial.isUnit_iff.mp hu with ⟨r, _, hr⟩
      have h0 := congrArg (Polynomial.eval 0) hr; have h1 := congrArg (Polynomial.eval q) hr
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h0 h1
      rcases hc with rfl | rfl <;> nlinarith
    exact (hirr.isUnit_or_isUnit hfac).elim (hnu _ (Or.inl rfl)) (hnu _ (Or.inr rfl))
