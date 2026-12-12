import OMAStatements.S_oeis_a186364
namespace OMA.S_oeis_a186364

open PowerSeries

private abbrev q0 := PowerSeries ℚ

private noncomputable abbrev D := derivative ℚ

@[simp] private theorem q1 : constantCoeff (sin ℚ) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply, sin]

@[simp] private theorem q2 : constantCoeff (cos ℚ) = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply, cos]

private theorem d_sin : D (sin ℚ) = cos ℚ := by
  ext n
  rw [coeff_derivative]
  simp only [sin, cos, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  by_cases h : Even n
  · have hn : ¬ Even (n + 1) := by simp only [Nat.even_iff] at h ⊢; omega
    have he : (n + 1) / 2 = n / 2 := by
      have hm := Nat.even_iff.mp h
      omega
    rw [if_neg hn, if_pos h, he]
    have hn' : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  · have hn : Even (n + 1) := by simp only [Nat.even_iff] at h ⊢; omega
    rw [if_pos hn, if_neg h, zero_mul]

private theorem d_cos : D (cos ℚ) = -sin ℚ := by
  ext n
  rw [coeff_derivative]
  simp only [sin, cos, map_neg, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  by_cases h : Even n
  · have hn : ¬ Even (n + 1) := by simp only [Nat.even_iff] at h ⊢; omega
    rw [if_neg hn, if_pos h, zero_mul, neg_zero]
  · have hn : Even (n + 1) := by simp only [Nat.even_iff] at h ⊢; omega
    have he : (n + 1) / 2 = n / 2 + 1 := by
      have hm : n % 2 ≠ 0 := by simpa only [Nat.even_iff] using h
      omega
    rw [if_pos hn, if_neg h, he, pow_succ]
    have hn' : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp

private theorem q3 : (sin ℚ)^2 + (cos ℚ)^2 = 1 := by
  apply derivative.ext
  · rw [map_add, derivative_pow, derivative_pow, d_cos, d_sin, derivative_one]
    norm_num
    ring
  · simp

private noncomputable def q4 : q0 := 1 - sin ℚ

@[simp] private theorem q5 : constantCoeff q4 = 1 := by
  simp [q4]

private theorem q6 : q4 * q4⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

private theorem q7 : D (rescale (-1) (exp ℚ)) = -rescale (-1) (exp ℚ) := by
  ext n
  simp only [coeff_derivative, map_neg, coeff_rescale, coeff_exp, Algebra.algebraMap_self,
    RingHom.id_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp

private noncomputable def y : q0 := cos ℚ * q4⁻¹ - 1

@[simp] private theorem q8 : constantCoeff y = 0 := by simp [y]

@[simp] private theorem q9 : constantCoeff egf = 1 := by
  have he : constantCoeff (rescale (-1) (exp ℚ)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_exp]
  change constantCoeff (rescale (-1) (exp ℚ) * q4⁻¹) = 1
  simp [he]

private theorem d_egf : D egf = egf * y := by
  change D (rescale (-1) (exp ℚ) * q4⁻¹) =
    rescale (-1) (exp ℚ) * q4⁻¹ * y
  simp only [Derivation.leibniz, smul_eq_mul, q7, derivative_inv',
    q4, map_sub, derivative_one, d_sin, zero_sub, y]
  ring

private theorem d_y : D y = 1 + y + C (1 / 2 : ℚ) * y ^ 2 := by
  have hhalf : (2 : q0) * C (1 / 2 : ℚ) = 1 := by
    calc
      (2 : q0) * C (1 / 2 : ℚ) = C (2 * (1 / 2) : ℚ) := by
        rw [map_mul, map_ofNat]
      _ = 1 := by norm_num
  have hcos : (cos ℚ)^2 = q4 * (1 + sin ℚ) := by
    unfold q4
    linear_combination q3
  have hsq : (cos ℚ * q4⁻¹)^2 = (1 + sin ℚ) * q4⁻¹ := by
    rw [mul_pow, hcos, pow_two]
    linear_combination ((1 + sin ℚ) * q4⁻¹) * q6
  have hinv : q4⁻¹ - sin ℚ * q4⁻¹ = 1 := by
    simpa only [q4, sub_mul, one_mul] using q6
  have htwo : (2 : q0) ≠ 0 := by
    intro h
    have hc := congrArg (constantCoeff (R := ℚ)) h
    rw [map_ofNat] at hc
    norm_num at hc
  apply mul_left_cancel₀ (a := (2 : q0)) htwo
  have hderiv : D y = -(sin ℚ) * q4⁻¹ +
      (cos ℚ * q4⁻¹)^2 := by
    simp only [y, map_sub, derivative_one, sub_zero, Derivation.leibniz, smul_eq_mul,
      d_cos, derivative_inv', q4, d_sin, zero_sub]
    ring
  rw [hderiv]
  change (2 : q0) * (-(sin ℚ) * q4⁻¹ + (cos ℚ * q4⁻¹)^2) =
    2 * (1 + (cos ℚ * q4⁻¹ - 1) + C (1 / 2 : ℚ) *
      (cos ℚ * q4⁻¹ - 1)^2)
  linear_combination hsq + hinv - (cos ℚ * q4⁻¹ - 1)^2 * hhalf

private noncomputable def basis (k : ℕ) : q0 := egf * y ^ k

private theorem qa : D (basis 0) = basis 1 := by
  simpa [basis] using d_egf

private theorem qb (k : ℕ) :
    D (basis (k + 1)) =
      C (k + 1 : ℚ) * basis k +
      C (k + 1 : ℚ) * basis (k + 1) +
      C ((k + 3 : ℚ) / 2) * basis (k + 2) := by
  have hc : C ((k + 3 : ℚ) / 2) =
      1 + C (k + 1 : ℚ) * C (1 / 2 : ℚ) := by
    rw [← map_mul, ← map_one (C (R := ℚ)), ← map_add]
    congr 1
    ring
  rw [basis, Derivation.leibniz, derivative_pow, d_egf, d_y, hc]
  simp only [smul_eq_mul, Nat.add_sub_cancel, basis, Nat.cast_succ, map_add, map_one,
    map_natCast]
  rw [pow_succ y (k + 1), pow_succ y k]
  ring

private noncomputable def ordinary (f : q0) : q0 :=
  mk fun n => (n.factorial : ℚ) * coeff n f

private theorem qc (f g : q0) : ordinary (f + g) = ordinary f + ordinary g := by
  ext n
  simp [ordinary, mul_add]

private theorem qd (a : ℚ) (f : q0) :
    ordinary (C a * f) = C a * ordinary f := by
  ext n
  simp [ordinary, coeff_C_mul]
  ring

private theorem qe (f : q0) :
    ordinary f = C (constantCoeff f) + X * ordinary (D f) := by
  ext n
  cases n with
  | zero => simp [ordinary, coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    simp only [ordinary, coeff_mk, map_add, coeff_C, Nat.succ_ne_zero, if_false, zero_add,
      coeff_succ_X_mul, coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring

private noncomputable def qf (k : ℕ) : q0 :=
  mk fun n => ((n + k).factorial : ℚ) / (k.factorial : ℚ) * coeff (n + k) (basis k)

private theorem qg : ∃ u : q0, y = X * u ∧ constantCoeff u = 1 := by
  obtain ⟨u, hu⟩ := (PowerSeries.X_dvd_iff.mpr q8)
  have h := congrArg (coeff 0) d_y
  rw [coeff_derivative] at h
  norm_num at h
  have hc : coeff 1 y = 1 := by simpa [coeff_zero_eq_constantCoeff_apply] using h
  refine ⟨u, hu, ?_⟩
  rwa [hu, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at hc

private theorem qh (k : ℕ) :
    ∃ v : q0, basis k = X ^ k * v ∧ constantCoeff v = 1 := by
  obtain ⟨u, hu, hc⟩ := qg
  refine ⟨egf * u ^ k, ?_, by simp [hc]⟩
  rw [basis, hu, mul_pow]
  ring

@[simp] private theorem qi (k : ℕ) : constantCoeff (qf k) = 1 := by
  obtain ⟨v, hv, hc⟩ := qh k
  rw [qf, constantCoeff_mk, zero_add, hv]
  have h : coeff k (X ^ k * v) = 1 := by
    simpa [coeff_zero_eq_constantCoeff_apply, hc] using (coeff_X_pow_mul v k 0)
  rw [h, mul_one]
  exact div_self (by positivity)

private noncomputable def qj (k : ℕ) : q0 :=
  C (k.factorial : ℚ)

private theorem qk (k : ℕ) :
    ordinary (basis k) = qj k * (X ^ k * qf k) := by
  ext n
  simp only [ordinary, qj, coeff_mk, coeff_C_mul]
  by_cases h : k ≤ n
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm k d, coeff_X_pow_mul, qf, coeff_mk]
    have hk : (k.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  · have hn : n < k := by omega
    obtain ⟨v, hv, _⟩ := qh k
    rw [hv]
    have zeroBelow (f : q0) : coeff n (X ^ k * f) = 0 :=
      PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _) n hn
    rw [zeroBelow, zeroBelow, mul_zero, mul_zero]

private theorem ql (k : ℕ) :
    qj (k + 1) = C (k + 1 : ℚ) * qj k := by
  simp [qj, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]

private theorem qm (k : ℕ) : qj k ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp [qj, Nat.factorial_ne_zero] at h'

private noncomputable def qn (k : ℕ) : q0 :=
  C ((k + 2 : ℚ) / 2) * C (k + 1 : ℚ) * X ^ 2

private theorem qo (k : ℕ) :
    2 * qn k = quadraticTerm k := by
  unfold qn quadraticTerm
  rw [← mul_assoc, ← mul_assoc, ← map_ofNat (C (R := ℚ)) 2, ← map_mul, ← map_mul]
  congr 2
  ring

private theorem qp : qf 0 = 1 + qn 0 * qf 1 := by
  have h := qe (basis 0)
  rw [qa, qk 0, qk 1] at h
  simpa [basis, qj, qn, pow_two, mul_assoc] using h

private theorem qq (k : ℕ) :
    qf (k + 1) = qf k + C (k + 1 : ℚ) * X * qf (k + 1) +
      qn (k + 1) * qf (k + 2) := by
  have h := qe (basis (k + 1))
  have hc : constantCoeff (basis (k + 1)) = 0 := by simp [basis, pow_succ]
  rw [hc, map_zero, zero_add, qb, qc, qc,
    qd, qd, qd, qk, qk k,
    qk (k + 2)] at h
  have hfac := ql k
  have hfac' : qj (k + 2) = C (↑(k + 1) + 1 : ℚ) * qj (k + 1) :=
    ql (k + 1)
  apply mul_left_cancel₀ (a := qj (k + 1) * (X : q0)^(k + 1))
    (mul_ne_zero (qm _) (pow_ne_zero _ X_ne_zero))
  rw [hfac', pow_succ (X : q0) (k + 1)] at h
  rw [qn, Nat.cast_succ]
  have hscalar : (k : ℚ) + 1 + 2 = k + 3 := by ring
  rw [hscalar, pow_two]
  rw [Nat.cast_succ] at h
  rw [pow_succ (X : q0) k] at h ⊢
  linear_combination h - X ^ k * X * qf k * hfac

private noncomputable def qr : ℕ → q0
  | 0 => 1
  | k + 1 => qf k

@[simp] private theorem qs (k : ℕ) : constantCoeff (qr k) = 1 := by
  cases k <;> simp [qr]

private theorem qt (k : ℕ) :
    qf k = qr k + C (k : ℚ) * X * qf k +
      qn k * qf (k + 1) := by
  cases k with
  | zero => simpa [qr] using qp
  | succ k => simpa [qr, Nat.cast_succ] using qq k

private noncomputable def qu (k : ℕ) : q0 := qf k * (qr k)⁻¹

@[simp] private theorem qv (k : ℕ) : constantCoeff (qu k) = 1 := by
  simp [qu]

private theorem qw (k : ℕ) : qu k * qr k = qf k := by
  have hi := PowerSeries.inv_mul_cancel (qr k) (by simp)
  rw [qu, mul_assoc, hi, mul_one]

private theorem qx (k : ℕ) :
    (linearTerm k - qn k * qu (k + 1)) * qu k = 1 := by
  have hp : qr k ≠ 0 := by
    intro h
    simpa using congrArg constantCoeff h
  apply mul_right_cancel₀ (b := qr k) hp
  rw [mul_assoc, qw, one_mul, linearTerm]
  have hn : qu (k + 1) * qf k = qf (k + 1) :=
    qw (k + 1)
  linear_combination qt k - qn k * hn

private noncomputable def tails (k : ℕ) : q0 := linearTerm k * qu k

@[simp] private theorem qy (k : ℕ) : constantCoeff (linearTerm k) = 1 := by
  simp [linearTerm]

end OMA.S_oeis_a186364

open OMA.S_oeis_a186364 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a186364.main := by
  refine ⟨tails, ?_, fun k => ⟨by simp [tails], ?_⟩⟩
  · simp [tails, linearTerm, qu, qr, qf, ogf, basis]
  · rw [← qo k]
    simp only [tails]
    linear_combination (2 * linearTerm (k + 1) * linearTerm k) * qx k
