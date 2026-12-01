import OMAStatements.S_mo_350532
import Mathlib

-- Counterexample over ℚ with n = 2: φ = [[exp X, -1], [0, 0]]. A polynomial kernel vector
-- (p, q) would give exp X · p = q; differentiating gives exp X · p' = q' - q, so by induction on
-- the degree p = 0 (a nonzero constant multiple of exp X is not a polynomial), hence q = 0. But
-- (1, exp X) is a nonzero power-series kernel vector.

namespace OMA.P350532

open PowerSeries

theorem dexp : d⁄dX ℚ (exp ℚ) = exp ℚ := by
  ext n
  rw [coeff_derivative, coeff_exp, coeff_exp, Nat.factorial_succ]
  push_cast
  field_simp

theorem key (k : ℕ) : ∀ (p q : Polynomial ℚ), p.natDegree = k →
    exp ℚ * (p : ℚ⟦X⟧) = (q : ℚ⟦X⟧) → p = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p q hk h
    by_contra hp
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · obtain ⟨c, rfl⟩ : ∃ c, p = Polynomial.C c := ⟨_, Polynomial.eq_C_of_natDegree_eq_zero (hk.trans h0)⟩
      have hc : c ≠ 0 := by rintro rfl; exact hp (by simp)
      have := congrArg (coeff (q.natDegree + 1)) h
      rw [Polynomial.coe_C, coeff_mul_C, coeff_exp, Polynomial.coeff_coe,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at this
      simp [hc, Nat.factorial_ne_zero] at this
    · have hd := congrArg (d⁄dX ℚ) h
      rw [Derivation.leibniz, dexp, derivative_coe, derivative_coe, smul_eq_mul, smul_eq_mul,
        mul_comm (p : ℚ⟦X⟧) (exp ℚ), h] at hd
      have h2 : exp ℚ * ((Polynomial.derivative p : Polynomial ℚ) : ℚ⟦X⟧) =
          ((Polynomial.derivative q - q : Polynomial ℚ) : ℚ⟦X⟧) := by
        rw [Polynomial.coe_sub]
        linear_combination hd
      have hlt : (Polynomial.derivative p).natDegree < k :=
        hk ▸ Polynomial.natDegree_derivative_lt (by omega)
      have h3 := ih _ hlt _ _ rfl h2
      have := Polynomial.natDegree_eq_zero_of_derivative_eq_zero h3
      omega

end OMA.P350532

open PowerSeries OMA.P350532 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350532.main) := by
  intro h
  have hw := h ℚ 2 !![exp ℚ, -1; 0, 0] (fun v hv => by
    have h0 := congrFun hv 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    have e : exp ℚ * ((v 0 : Polynomial ℚ) : ℚ⟦X⟧) = ((v 1 : Polynomial ℚ) : ℚ⟦X⟧) := by
      linear_combination h0
    have hv0 := key _ (v 0) (v 1) rfl e
    rw [hv0, Polynomial.coe_zero, mul_zero] at e
    have hv1 : v 1 = 0 := by exact_mod_cast e.symm
    ext i
    fin_cases i <;> simp [hv0, hv1]) ![1, exp ℚ] (by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have := congrFun hw 0
  simp at this
