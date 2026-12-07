import OMAStatements.S_oeis_a115399
namespace OMA.P399

open PowerSeries

/-- The Catalan generating function over the integers. -/
noncomputable def Cz : PowerSeries ℤ := PowerSeries.mk fun n => (catalan n : ℤ)

lemma hC : Cz = 1 + X * Cz ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℤ))
    PowerSeries.catalanSeries_sq_mul_X_add_one
  have hm : PowerSeries.map (Nat.castRingHom ℤ) PowerSeries.catalanSeries = Cz := by
    ext n
    simp [Cz, PowerSeries.catalanSeries]
  simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X, hm] at h
  linear_combination (-1 : PowerSeries ℤ) * h

/-- The substituted series X^3 - X^2. -/
noncomputable def u : PowerSeries ℤ := X ^ 3 - X ^ 2

lemma hu : HasSubst u := HasSubst.of_constantCoeff_zero' (by simp [u])

/-- The composition c(X^3 - X^2). -/
noncomputable def G : PowerSeries ℤ := Cz.subst u

lemma hG : G = 1 + u * G ^ 2 := by
  have h := congrArg (PowerSeries.subst u) hC
  rw [subst_add hu, subst_mul hu, subst_pow hu, subst_X hu] at h
  have h1 : (1 : PowerSeries ℤ).subst u = 1 := by
    rw [← coe_substAlgHom hu]
    exact map_one _
  rw [h1] at h
  exact h

lemma coeff_u_pow (k n : ℕ) : coeff n (u ^ k)
    = if 2 * k ≤ n then (-1) ^ (k - (n - 2 * k)) * (k.choose (n - 2 * k) : ℤ) else 0 := by
  have e : u ^ k = X ^ (2 * k)
      * (((Polynomial.X + Polynomial.C (-1 : ℤ)) ^ k : Polynomial ℤ) : PowerSeries ℤ) := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C]
    unfold u
    have e2 : (X : PowerSeries ℤ) ^ 3 - X ^ 2 = X ^ 2 * (X + PowerSeries.C (-1)) := by
      simp only [map_neg, map_one]
      ring
    rw [e2, mul_pow, ← pow_mul]
  rw [e, coeff_X_pow_mul']
  split_ifs with h
  · rw [Polynomial.coeff_coe, Polynomial.coeff_X_add_C_pow]
  · rfl

lemma coeff_G (n : ℕ) : coeff n G = OMA.S_oeis_a115399.a n := by
  unfold G OMA.S_oeis_a115399.a
  rw [coeff_subst' hu, finsum_eq_sum_of_support_subset (s := Finset.range (n / 2 + 1))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < n / 2 + 1 := Finset.mem_range.mp hk
    have h2 : 2 * k ≤ n := by omega
    rw [coeff_u_pow, if_pos h2]
    simp only [Cz, coeff_mk, smul_eq_mul]
    rcases Nat.lt_or_ge k (n - 2 * k) with hlt | hge
    · rw [Nat.choose_eq_zero_of_lt hlt]
      simp
    · have hp : (-1 : ℤ) ^ (k - (n - 2 * k)) = (-1) ^ (n - k) := by
        rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := n - k)]
        congr 1
        omega
      rw [hp]
      ring
  · intro d hd
    simp only [Function.mem_support, ne_eq] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hcon
    apply hd
    rw [coeff_u_pow, if_neg (by omega)]
    simp

/-- H = u G satisfies H^2 = H - u. -/
noncomputable def H : PowerSeries ℤ := u * G

open OMA.S_oeis_a115399

lemma coeff_H (m : ℕ) : coeff (m + 3) H = a m - a (m + 1) := by
  rw [H, u, sub_mul, map_sub, coeff_X_pow_mul G 3 m, coeff_X_pow_mul G 2 (m + 1),
    coeff_G, coeff_G]

/-- Differentiate H² = H - u, then eliminate H² to get a linear equation. -/
lemma ode :
    let d := derivative ℤ H
    d + 4 • (X ^ 2 * d) - 4 • (X ^ 3 * d) + 6 • (X ^ 2 * H) - 4 • (X * H)
      = 3 • X ^ 2 - 2 • X := by
  have e : H ^ 2 = H - (X ^ 3 - X ^ 2) := by
    change (u * G) ^ 2 = u * G - u
    linear_combination -u * hG
  have h := congrArg (derivative ℤ) e
  simp only [map_sub, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul] at h
  simp only [nsmul_eq_mul]
  linear_combination (2 * H - 1) * h - 4 * derivative ℤ H * e

end OMA.P399

open OMA.P399 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a115399.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
  have h := congrArg (coeff (N + 5)) ode
  simp only [map_add, map_sub, map_nsmul, coeff_X_pow_mul (derivative ℤ H) 2 (N + 3),
    coeff_X_pow_mul (derivative ℤ H) 3 (N + 2), coeff_X_pow_mul H 2 (N + 3),
    coeff_succ_X_mul (N + 4), coeff_X_pow, coeff_X, if_neg (show N + 5 ≠ 2 by omega),
    if_neg (show N + 5 ≠ 1 by omega), coeff_derivative, coeff_H (N + 3), coeff_H (N + 1),
    coeff_H N] at h
  rw [show N + 4 - 1 = N + 3 by omega, show N + 4 - 2 = N + 2 by omega,
    show N + 4 - 3 = N + 1 by omega, Nat.add_sub_cancel]
  simp only [nsmul_eq_mul] at h
  push_cast at *
  linear_combination -h
