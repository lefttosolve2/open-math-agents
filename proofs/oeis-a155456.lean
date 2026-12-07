import OMAStatements.S_oeis_a155456

/-! The continued fraction is the equivalence transform T(k) = (1+2(k+1)x)*J(k) of the J-fraction
J(k) = 1/(1 + 2(k+1)x - (k+1)(k+2)x^2*J(k+1)). The products L(d) = J(0)*...*J(d) satisfy
L(d)*(1+2(d+1)x) - (d+1)(d+2)x^2*L(d+1) = L(d-1), and we check that the explicit series with
coefficients ell(n,d) = (-1)^n*(n+d)!*(n+d+1)!/(d!*(d+1)!*n!) solve these relations. The products of
the tails T(k) satisfy the matching relations, which determine them coefficient by coefficient; so
T(0) = (1+2x)*sum (-1)^n*(n+1)!*x^n, which gives the conjectured g.f. -/

open PowerSeries

namespace A155456Aux

open OMA.S_oeis_a155456

noncomputable def bb (k : ℕ) : ℚ⟦X⟧ := 1 + C (2 * ((k : ℚ) + 1)) * X
noncomputable def uu (k : ℕ) : ℚ⟦X⟧ := C (((k : ℚ) + 1) * ((k : ℚ) + 2)) * X ^ 2
noncomputable def vv (k : ℕ) : ℚ⟦X⟧ :=
  (1 + C (2 * ((k : ℚ) + 1)) * X) * (1 + C (2 * ((k : ℚ) + 2)) * X)

theorem vv_eq (k : ℕ) : vv k = bb k * bb (k + 1) := by
  simp only [vv, bb]
  rw [show ((k + 1 : ℕ) : ℚ) + 1 = (k : ℚ) + 2 by push_cast; ring]

noncomputable def ell (n d : ℕ) : ℚ :=
  (-1) ^ n * (((n + d).factorial : ℚ) * ((n + d + 1).factorial : ℚ)) /
    ((d.factorial : ℚ) * ((d + 1).factorial : ℚ) * (n.factorial : ℚ))

noncomputable def Lser (d : ℕ) : ℚ⟦X⟧ := PowerSeries.mk (fun n => ell n d)

theorem ell_zero (d : ℕ) : ell 0 d = 1 := by
  unfold ell
  rw [pow_zero, one_mul, Nat.zero_add, Nat.factorial_zero, Nat.cast_one, mul_one]
  exact div_self (by positivity)

theorem ell_succ_n (n d : ℕ) :
    ell (n + 1) d = -ell n d * (((n : ℚ) + d + 1) * ((n : ℚ) + d + 2)) / ((n : ℚ) + 1) := by
  unfold ell
  rw [show n + 1 + d = n + d + 1 by ring, Nat.factorial_succ (n + d + 1), Nat.factorial_succ (n + d),
    Nat.factorial_succ n]
  have h1 : ((n + d).factorial : ℚ) ≠ 0 := by positivity
  have h2 : (d.factorial : ℚ) ≠ 0 := by positivity
  have h3 : ((d + 1).factorial : ℚ) ≠ 0 := by positivity
  have h4 : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem ell_succ_d (n d : ℕ) :
    ell n (d + 1) = ell n d * (((n : ℚ) + d + 1) * ((n : ℚ) + d + 2)) /
      (((d : ℚ) + 1) * ((d : ℚ) + 2)) := by
  unfold ell
  rw [show n + (d + 1) = n + d + 1 by ring, Nat.factorial_succ (n + d + 1), Nat.factorial_succ (n + d),
    Nat.factorial_succ (d + 1), Nat.factorial_succ d]
  have h1 : ((n + d).factorial : ℚ) ≠ 0 := by positivity
  have h2 : (d.factorial : ℚ) ≠ 0 := by positivity
  have h4 : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

noncomputable def L' : ℕ → ℚ⟦X⟧
  | 0 => 1
  | d + 1 => Lser d

theorem Lrel (d : ℕ) : Lser d * bb d - uu d * Lser (d + 1) = L' d := by
  rw [show Lser d * bb d - uu d * Lser (d + 1) = Lser d + C (2 * ((d : ℚ) + 1)) * (X ^ 1 * Lser d) -
      C (((d : ℚ) + 1) * ((d : ℚ) + 2)) * (X ^ 2 * Lser (d + 1)) by unfold bb uu; ring]
  ext n
  rcases n with _ | _ | m <;> cases d <;>
    simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', Lser, L', coeff_mk, coeff_one] <;>
    simp [ell_succ_n, ell_succ_d, ell_zero] <;> field_simp <;> ring_nf
  norm_cast; omega

theorem dvd_cancel {m : ℕ} {F : ℚ⟦X⟧} (k : ℕ) (h : X ^ m ∣ F * vv k) : X ^ m ∣ F :=
  (IsUnit.dvd_mul_right (isUnit_iff_constantCoeff.2 (by simp [vv]))).1 h

theorem dvd_uu {m : ℕ} {F : ℚ⟦X⟧} (k : ℕ) (h : X ^ m ∣ F) : X ^ (m + 1) ∣ uu k * F := by
  rw [pow_succ']
  exact mul_dvd_mul (dvd_mul_of_dvd_right (dvd_pow_self _ two_ne_zero) _) h

end A155456Aux

open OMA.S_oeis_a155456 A155456Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a155456.main := by
  intro T W Z hW hZ hT
  have hrel : ∀ k, T k * (vv k - uu k * T (k + 1)) = vv k := fun k => by
    simp only [vv, uu]
    linear_combination
      ((1 + C (2 * ((k : ℚ) + 1)) * X) * (1 + C (2 * ((k : ℚ) + 2)) * X) -
        C (((k : ℚ) + 1) * ((k : ℚ) + 2)) * X ^ 2 * T (k + 1)) * hT k + T (k + 1) * hZ k +
        Z k * hW k
  let P d := ∏ i ∈ Finset.range d, T i
  let E d := (∏ i ∈ Finset.range d, bb i) * L' d
  have hdvd : ∀ n d, X ^ n ∣ P d - E d := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro d
      induction d with
      | zero => simp [P, E, L']
      | succ d ihd =>
        apply dvd_cancel d
        rw [show (P (d + 1) - E (d + 1)) * vv d = vv d * (P d - E d) + uu d * (P (d + 2) - E (d + 2)) by
          simp only [P, E, Finset.prod_range_succ, L'.eq_2, vv_eq] at hrel ⊢
          linear_combination (∏ i ∈ Finset.range d, T i) * hrel d -
            (∏ i ∈ Finset.range d, bb i) * bb d * bb (d + 1) * Lrel d]
        exact dvd_add (dvd_mul_of_dvd_right ihd _) (dvd_uu d (ih _))
  have hT0 : T 0 = bb 0 * Lser 0 := by
    have h : P 1 - E 1 = 0 := by
      ext n
      have h := hdvd (n + 1) 1
      rw [PowerSeries.X_pow_dvd_iff] at h
      simpa using h n (by omega)
    simp only [P, E, L', Finset.prod_range_one] at h
    linear_combination h
  have hb0 : bb 0 = 1 + 2 * X := by
    simp only [bb, Nat.cast_zero, zero_add, mul_one, map_ofNat]
  have hA : PowerSeries.mk a = X ^ 2 * Lser 0 - 1 - X := by
    ext n
    rcases n with _ | _ | m <;>
      simp [a, c, logOnePlus, coeff_X_pow_mul', coeff_X, Lser, ell, Nat.factorial_succ] <;>
      field_simp <;> ring
  rw [hT0, hb0, hA]
  ring
