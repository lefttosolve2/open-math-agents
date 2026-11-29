import OMAStatements.S_mo_460960

/-!
# Proof of mo-460960

Let `L = logOf A = (log ℚ).subst (A - 1)`. Using `(1 + X) * derivative (log ℚ) = 1`, substituting
`A - 1` shows `A` is invertible with `A * L' = A'`, hence `L' = 1 + A * L`. Comparing derivatives
shows `A = (exp ℚ).subst L`, so `L' = rhs.subst L` where `rhs = 1 + X * exp ℚ`, and
`A' = (rhs * exp ℚ).subst L`. Defining `F 0 = exp ℚ` and `F (n + 1) = derivative (rhs * F n)`,
induction gives `coeff q (F n) = R n q / q!` and `derivative^[n + 1] A = (rhs * F n).subst L`.
Taking constant coefficients yields `(n + 1)! * coeff (n + 1) A = R n 0`.
-/

namespace OMA.S_mo_460960.Proof

open Finset PowerSeries OMA.S_mo_460960

private noncomputable def rhs : PowerSeries ℚ := 1 + X * exp ℚ

private noncomputable def F : ℕ → PowerSeries ℚ
  | 0 => exp ℚ
  | n + 1 => derivative (R := ℚ) (rhs * F n)

private lemma deriv_mul (f g : PowerSeries ℚ) :
    derivative (R := ℚ) (f * g) = f * derivative (R := ℚ) g + derivative (R := ℚ) f * g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g]

private lemma eq_C_of_derivative_eq_zero {f : PowerSeries ℚ}
    (hf : derivative (R := ℚ) f = 0) : f = C f.constantCoeff := by
  ext n
  cases n with
  | zero => simp
  | succ k =>
    have h0 := congrArg (coeff k) hf
    rw [coeff_derivative, map_zero] at h0
    have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
    have hfk : coeff (k + 1) f = 0 := by
      have h1 : coeff (k + 1) f * ((k : ℚ) + 1) = 0 := by simpa [Nat.cast_succ] using h0
      exact (mul_eq_zero.mp h1).resolve_right hk
    rw [hfk, coeff_C]
    simp

private lemma deriv_exp_rat : derivative (R := ℚ) (exp ℚ) = exp ℚ := by
  ext n
  rw [coeff_derivative, coeff_exp, coeff_exp]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private lemma one_add_X_mul_deriv_log :
    (1 + X) * derivative (R := ℚ) (log ℚ) = 1 := by
  have hd : ∀ n : ℕ, coeff n (derivative (R := ℚ) (log ℚ)) = (-1 : ℚ) ^ n := by
    intro n
    rw [deriv_log, coeff_mk]
    simp
  ext n
  rw [add_mul, one_mul, map_add]
  cases n with
  | zero =>
    rw [hd 0, coeff_zero_X_mul, add_zero, coeff_one]
    simp
  | succ k =>
    rw [hd (k + 1), coeff_succ_X_mul, hd k, coeff_one]
    simp [pow_succ]

private lemma constantCoeff_subst_eq {u : PowerSeries ℚ} (hu : u.constantCoeff = 0)
    (g : PowerSeries ℚ) : constantCoeff (g.subst u) = g.constantCoeff := by
  have hsu : HasSubst u := HasSubst.of_constantCoeff_zero' hu
  have hsub : constantCoeff (g - C g.constantCoeff) = 0 := by
    rw [map_sub, constantCoeff_C, sub_self]
  have h0 : constantCoeff ((g - C g.constantCoeff).subst u) = 0 :=
    constantCoeff_subst_eq_zero hu _ hsub
  have hC : constantCoeff ((C g.constantCoeff).subst u) = g.constantCoeff := by
    rw [subst_C]
    exact constantCoeff_C g.constantCoeff
  have hg : g = C g.constantCoeff + (g - C g.constantCoeff) := by ring
  conv_lhs => rw [hg, subst_add hsu, map_add, hC, h0, add_zero]

private lemma coeff_F (n q : ℕ) :
    coeff q (F n) = (R n q : ℚ) / (q.factorial : ℚ) := by
  induction n generalizing q with
  | zero =>
    simp [F, R, coeff_exp]
  | succ n ih =>
    have hsplit : F (n + 1) =
        derivative (R := ℚ) (F n) +
          derivative (R := ℚ) (X * (F n * exp ℚ)) := by
      simp [F, rhs, add_mul, mul_assoc, mul_comm (exp ℚ) (F n)]
    rw [hsplit, map_add, coeff_derivative, coeff_derivative,
      coeff_succ_X_mul, ih (q + 1), coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ
        (fun j k => coeff j (F n) * coeff k (exp ℚ))]
    have hsum : ∑ j ∈ range (q + 1),
        coeff j (F n) * coeff (q - j) (exp ℚ) =
        (∑ j ∈ range (q + 1), (q.choose j : ℚ) * (R n j : ℚ)) /
          (q.factorial : ℚ) := by
      simp only [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun j hj => ?_
      have hjle : j ≤ q := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [ih j, coeff_exp]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, inv_eq_one_div]
      have hch : (q.choose j : ℚ) * (j.factorial : ℚ) * ((q - j).factorial : ℚ) =
          (q.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjle
      have hqfac : (q.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
      have hjfac : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hqjfac : ((q - j).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q - j))
      field_simp
      rw [← hch]
      ring
    rw [hsum]
    have hqfac : (q.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    have hq1 : (q : ℚ) + 1 ≠ 0 := by positivity
    rw [Nat.factorial_succ]
    simp only [R, Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
    field_simp
    ring

private lemma iterate_deriv_A (A L : PowerSeries ℚ) (hL0 : L.constantCoeff = 0)
    (hLd : derivative (R := ℚ) L = rhs.subst L)
    (hAd : derivative (R := ℚ) A = (rhs * exp ℚ).subst L) (n : ℕ) :
    (derivative (R := ℚ))^[n + 1] A = (rhs * F n).subst L := by
  induction n with
  | zero =>
    simpa [F] using hAd
  | succ n ih =>
    have hL : HasSubst L := HasSubst.of_constantCoeff_zero' hL0
    rw [Function.iterate_succ_apply', ih, derivative_subst hL, hLd,
      ← subst_mul hL, mul_comm rhs (F (n + 1))]
    rfl

private lemma subst_one_ps {u : PowerSeries ℚ} : (1 : PowerSeries ℚ).subst u = 1 := by
  rw [← map_one (C : ℚ →+* PowerSeries ℚ), subst_C]
  rfl

private theorem mo_460960_main :
    ∀ A : PowerSeries ℚ, A.constantCoeff = 1 →
      PowerSeries.derivative ℚ A = A + A ^ 2 * PowerSeries.logOf A →
      ∀ n : ℕ, 0 < n → (R (n - 1) 0 : ℚ) = (n.factorial : ℚ) * PowerSeries.coeff n A := by
  intro A hA1 hAd n hn
  have hAm1_0 : (A - 1).constantCoeff = 0 := by
    rw [map_sub, hA1, map_one, sub_self]
  have hsAm1 : HasSubst (A - 1) := HasSubst.of_constantCoeff_zero' hAm1_0
  let L : PowerSeries ℚ := logOf A
  have hL_eq : L = (log ℚ).subst (A - 1) := logOf_eq A
  have hL0 : L.constantCoeff = 0 := constantCoeff_logOf hA1
  have hsL : HasSubst L := HasSubst.of_constantCoeff_zero' hL0
  have hnegL0 : (-L).constantCoeff = 0 := by
    rw [map_neg, hL0, neg_zero]
  have hsnegL : HasSubst (-L) := HasSubst.of_constantCoeff_zero' hnegL0
  let Ainv : PowerSeries ℚ := (derivative (R := ℚ) (log ℚ)).subst (A - 1)
  have hA_mul_Ainv : A * Ainv = 1 := by
    have hsub := congrArg (fun p : PowerSeries ℚ => p.subst (A - 1)) one_add_X_mul_deriv_log
    rw [subst_mul hsAm1, subst_add hsAm1, subst_one_ps, subst_X hsAm1] at hsub
    have h1A : (1 : PowerSeries ℚ) + (A - 1) = A := by ring
    rwa [h1A] at hsub
  have hderiv_Am1 : derivative (R := ℚ) (A - 1) = derivative (R := ℚ) A := by
    rw [map_sub, derivative_one, sub_zero]
  have hL_deriv : derivative (R := ℚ) L = Ainv * derivative (R := ℚ) A := by
    rw [hL_eq]
    simp only [Ainv]
    rw [derivative_subst hsAm1, hderiv_Am1]
  have hAL' : A * derivative (R := ℚ) L = derivative (R := ℚ) A := by
    rw [hL_deriv, ← mul_assoc, hA_mul_Ainv, one_mul]
  have hLd_A : derivative (R := ℚ) L = 1 + A * L := by
    calc
      derivative (R := ℚ) L = Ainv * derivative (R := ℚ) A := hL_deriv
      _ = Ainv * (A + A ^ 2 * L) := by rw [hAd]
      _ = (A * Ainv) + (A * Ainv) * (A * L) := by ring
      _ = 1 + A * L := by rw [hA_mul_Ainv, one_mul]
  let E : PowerSeries ℚ := (exp ℚ).subst L
  let Einv : PowerSeries ℚ := (exp ℚ).subst (-L)
  have hE_deriv : derivative (R := ℚ) E = E * derivative (R := ℚ) L := by
    simp only [E]
    rw [derivative_subst hsL, deriv_exp_rat]
  have hEinv_deriv : derivative (R := ℚ) Einv = -(Einv * derivative (R := ℚ) L) := by
    simp only [Einv]
    rw [derivative_subst hsnegL, deriv_exp_rat, map_neg]
    ring
  have hE0 : E.constantCoeff = 1 := by
    rw [constantCoeff_subst_eq hL0, constantCoeff_exp]
  have hEinv0 : Einv.constantCoeff = 1 := by
    rw [constantCoeff_subst_eq hnegL0, constantCoeff_exp]
  have hAEinv : A * Einv = 1 := by
    have hd0 : derivative (R := ℚ) (A * Einv) = 0 := by
      rw [deriv_mul, hEinv_deriv, ← hAL']
      ring
    have hC := eq_C_of_derivative_eq_zero hd0
    have hc : (A * Einv).constantCoeff = 1 := by
      rw [map_mul, hA1, hEinv0, mul_one]
    rw [hc, map_one] at hC
    exact hC
  have hEEinv : E * Einv = 1 := by
    have hd0 : derivative (R := ℚ) (E * Einv) = 0 := by
      rw [deriv_mul, hEinv_deriv, hE_deriv]
      ring
    have hC := eq_C_of_derivative_eq_zero hd0
    have hc : (E * Einv).constantCoeff = 1 := by
      rw [map_mul, hE0, hEinv0, mul_one]
    rw [hc, map_one] at hC
    exact hC
  have hE_eq_A : E = A := by
    calc
      E = E * (A * Einv) := by rw [hAEinv, mul_one]
      _ = (E * Einv) * A := by ring
      _ = A := by rw [hEEinv, one_mul]
  have hLd : derivative (R := ℚ) L = rhs.subst L := by
    rw [hLd_A, ← hE_eq_A]
    simp only [rhs, E]
    rw [subst_add hsL, subst_one_ps, subst_mul hsL, subst_X hsL, mul_comm]
  have hAd_L : derivative (R := ℚ) A = (rhs * exp ℚ).subst L := by
    rw [← hAL', ← hE_eq_A, hLd, subst_mul hsL]
    simp only [E]
    ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hiter := iterate_deriv_A A L hL0 hLd hAd_L m
  have hc := congrArg constantCoeff hiter
  rw [constantCoeff_iterate_derivative, constantCoeff_subst_eq hL0, map_mul] at hc
  have hrhs0 : constantCoeff rhs = 1 := by
    simp [rhs]
  have hFm0 : constantCoeff (F m) = (R m 0 : ℚ) := by
    rw [← coeff_zero_eq_constantCoeff, coeff_F]
    simp
  rw [hrhs0, hFm0, one_mul] at hc
  simpa using hc.symm

end OMA.S_mo_460960.Proof

theorem OMA.solution : type_of% @OMA.S_mo_460960.main :=
  OMA.S_mo_460960.Proof.mo_460960_main
