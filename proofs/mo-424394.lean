import OMAStatements.S_mo_424394
import Mathlib

namespace OMA.P424394

open OMA.S_mo_424394 PowerSeries

/-- Coefficientwise partial derivative with respect to `m_k`. -/
noncomputable def Dk (k : ℕ) (A : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => MvPolynomial.pderiv k (PowerSeries.coeff n A)

theorem coeff_Dk (k n : ℕ) (A : PowerSeries R) :
    coeff n (Dk k A) = MvPolynomial.pderiv k (coeff n A) := by
  simp [Dk]

theorem Dk_mul (k : ℕ) (A B : PowerSeries R) : Dk k (A * B) = Dk k A * B + A * Dk k B := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_Dk, coeff_mul, map_add, map_sum, Derivation.leibniz, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem Dk_deriv (k : ℕ) (A : PowerSeries R) :
    Dk k (derivative R A) = derivative R (Dk k A) := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_Dk, coeff_derivative, coeff_derivative, coeff_Dk, Derivation.leibniz]
  have h : MvPolynomial.pderiv k ((n : R) + 1) = 0 := by
    have := Derivation.map_natCast (MvPolynomial.pderiv (R := ℚ) (σ := ℕ) k) (n + 1)
    push_cast at this
    exact this
  rw [h, smul_zero, zero_add, smul_eq_mul, mul_comm]

theorem constantCoeff_Dk (k : ℕ) (A : PowerSeries R) :
    constantCoeff (Dk k A) = MvPolynomial.pderiv k (constantCoeff A) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_Dk, coeff_zero_eq_constantCoeff_apply]

theorem Dk_f (k : ℕ) (hk : 1 ≤ k) :
    Dk k f = PowerSeries.C (MvPolynomial.C (1 / (k.factorial : ℚ))) * X ^ k := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_Dk, coeff_C_mul, coeff_X_pow]
  simp only [f, coeff_mk]
  rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul]
  by_cases h0 : n = 0
  · subst h0
    have hk0 : ¬ (0 = k) := by omega
    simp [mom, hk0]
  · simp only [mom, if_neg h0, MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases hnk : n = k
    · subst hnk
      simp
    · simp [hnk]

theorem hc : constantCoeff f = ((1 : Rˣ) : R) := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [f, mom]

theorem hc1 : constantCoeff f = 1 := by rw [hc]; simp

theorem hs : HasSubst (f - 1) :=
  HasSubst.of_constantCoeff_zero' (by rw [map_sub, hc1, map_one, sub_self])

/-- The geometric series `1 / (1 + X)`. -/
noncomputable def geo : PowerSeries R := mk fun n => algebraMap ℚ R ((-1 : ℚ) ^ n)

theorem hgeo : geo * (1 + X) = 1 := by
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | n
  · simp [geo, mul_add]
  · simp [geo, mul_add, coeff_succ_mul_X, pow_succ, coeff_one]

theorem e2 : (subst (f - 1) geo : PowerSeries R) * f = 1 := by
  have e := congrArg (fun g : PowerSeries R => (subst (f - 1) g : PowerSeries R)) hgeo
  rw [← coe_substAlgHom hs, map_mul, map_add, map_one, coe_substAlgHom hs, subst_X hs] at e
  rw [add_sub_cancel] at e
  exact e

theorem h1 : derivative R (logOf f) * f = derivative R f := by
  have hd : derivative R (logOf f) = (subst (f - 1) geo : PowerSeries R) * derivative R f := by
    rw [logOf_eq, derivative_subst hs, deriv_log, map_sub, Derivation.map_one_eq_zero, sub_zero]
    rfl
  rw [hd]
  linear_combination (derivative R f) * e2

theorem h3 : f * invOfUnit f 1 = 1 := mul_invOfUnit f 1 hc

theorem h4 : derivative R f * invOfUnit f 1 + f * derivative R (invOfUnit f 1) = 0 := by
  have := congrArg (derivative R) h3
  rw [Derivation.leibniz, Derivation.map_one_eq_zero] at this
  simp only [smul_eq_mul] at this
  linear_combination this

theorem h2 (k : ℕ) : Dk k (derivative R (logOf f)) * f + derivative R (logOf f) * Dk k f =
    derivative R (Dk k f) := by
  have := congrArg (Dk k) h1
  rw [Dk_mul, Dk_deriv k f] at this
  exact this

theorem key (k : ℕ) (hk : 1 ≤ k) : Dk k (logOf f) = Dk k f * invOfUnit f 1 := by
  have : IsAddTorsionFree R := IsAddTorsionFree.of_module_rat R
  apply derivative.ext
  · rw [← Dk_deriv, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination (invOfUnit f 1) * h2 k - (Dk k f) * (invOfUnit f 1) ^ 2 * h1 +
      ((Dk k f) * (invOfUnit f 1) * derivative R (logOf f) +
        (Dk k f) * derivative R (invOfUnit f 1) - Dk k (derivative R (logOf f))) * h3 -
      (Dk k f) * (invOfUnit f 1) * h4
  · rw [constantCoeff_Dk, constantCoeff_logOf hc1, map_mul, constantCoeff_Dk, hc1,
      MvPolynomial.pderiv_one, map_zero, zero_mul]

end OMA.P424394

open OMA.S_mo_424394 OMA.P424394 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_424394.main := by
  intro n k hk
  unfold cum p
  rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, smul_eq_mul,
    ← coeff_Dk, key k hk, Dk_f k hk, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs with h
  · have hq : (n.factorial : ℚ) * (1 / k.factorial) = n.choose k * (n - k).factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial h]
      push_cast
      field_simp
    have h' : (n.factorial : R) * MvPolynomial.C (1 / (k.factorial : ℚ)) =
        (n.choose k : R) * ((n - k).factorial : R) := by
      rw [← map_natCast (MvPolynomial.C (σ := ℕ) (R := ℚ)), ← map_mul, hq, map_mul, map_natCast,
        map_natCast]
    linear_combination (coeff (n - k) (invOfUnit f 1)) * h'
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
