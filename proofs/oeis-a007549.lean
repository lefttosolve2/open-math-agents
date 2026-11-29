import OMAStatements.S_oeis_a007549
import Mathlib

/-!
Proof of Peter Bala's conjecture for OEIS A007549.

Given formal power series `A, E1, E2 : PowerSeries ℚ` satisfying `A(0) = 0`,
`E1(0) = 1`, `E1' = A' * E1`, `E2(0) = 1`, `E2' = E1' * E2`, and `A' = E2`,
we set `u = E1 - 1` (so `u(0) = 0`). Then `E2 = expSeries.subst u` by uniqueness
of solutions to `F' = E1' * F` with `F(0) = 1`, and
`u' = E1' = A' * E1 = E2 * (1 + u) = (expSeries * (1 + X)).subst u`.
By induction on `m` using the formal power series chain rule,
`(derivative ℚ)^[m] (derivative ℚ A) = (balaD^[m] expSeries).subst u`.
Evaluating `constantCoeff` at `m = n - 1` yields
`n! * coeff n A = constantCoeff (balaD^[n - 1] expSeries)`.
-/

namespace OMA.A007549Proof

open OMA.S_oeis_a007549
open PowerSeries

private lemma constantCoeff_expSeries : constantCoeff expSeries = 1 := by
  simp [expSeries]

private lemma derivative_expSeries : derivative ℚ expSeries = expSeries := by
  ext k
  rw [coeff_derivative]
  simp only [expSeries, coeff_mk]
  have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hfac : ((k + 1).factorial : ℚ) = ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfac]
  field_simp
  push_cast
  ring

private lemma derivative_mul_eq (F G : PowerSeries ℚ) :
    derivative ℚ (F * G) = F * derivative ℚ G + G * derivative ℚ F := by
  simp [Derivation.leibniz, smul_eq_mul]

private lemma derivative_pow_eq (F : PowerSeries ℚ) :
    ∀ k : ℕ, derivative ℚ (F ^ (k + 1)) = C ((k + 1 : ℕ) : ℚ) * F ^ k * derivative ℚ F
  | 0 => by
    simp
  | k + 1 => by
    rw [pow_succ, derivative_mul_eq, derivative_pow_eq F k]
    have hC : C ((k + 1 + 1 : ℕ) : ℚ) = C ((k + 1 : ℕ) : ℚ) + 1 := by
      push_cast
      rw [map_add, map_one]
    rw [hC, pow_succ]
    ring

private lemma subst_C_eq {u : PowerSeries ℚ} (r : ℚ) :
    (C r).subst u = C r :=
  subst_C r

private lemma subst_one_eq {u : PowerSeries ℚ} :
    (1 : PowerSeries ℚ).subst u = 1 := by
  rw [← map_one C, subst_C_eq, map_one]

private lemma subst_zero_eq {u : PowerSeries ℚ} :
    (0 : PowerSeries ℚ).subst u = 0 := by
  rw [← map_zero C, subst_C_eq, map_zero]

private lemma subst_sum_eq {ι : Type*} {u : PowerSeries ℚ} (hsub : HasSubst u)
    (s : Finset ι) (f : ι → PowerSeries ℚ) :
    (∑ i ∈ s, f i).subst u = ∑ i ∈ s, (f i).subst u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [subst_zero_eq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, subst_add hsub, ih, Finset.sum_insert ha]

private lemma coeff_eq_zero_of_dvd_X_pow {F G : PowerSeries ℚ} {n k : ℕ}
    (h : F = X ^ n * G) (hk : k < n) : coeff k F = 0 := by
  rw [h, coeff_X_pow_mul']
  simp [Nat.not_le.mpr hk]

private lemma exists_X_mul_of_constantCoeff_zero {u : PowerSeries ℚ}
    (hu : constantCoeff u = 0) : ∃ v : PowerSeries ℚ, u = X * v := by
  refine ⟨PowerSeries.mk (fun k => coeff (k + 1) u), ?_⟩
  ext k
  cases k with
  | zero =>
    rw [coeff_zero_eq_constantCoeff, hu, map_mul, constantCoeff_X, zero_mul]
  | succ k =>
    rw [coeff_succ_X_mul, coeff_mk]

private lemma constantCoeff_subst_eq {u : PowerSeries ℚ} (hu : constantCoeff u = 0)
    (F : PowerSeries ℚ) : constantCoeff (F.subst u) = constantCoeff F := by
  have hsub : HasSubst u := HasSubst.of_constantCoeff_zero hu
  let R : PowerSeries ℚ := PowerSeries.mk (fun k => coeff (k + 1) F)
  have hF : F = C (constantCoeff F) + X * R := by
    ext k
    cases k with
    | zero =>
      rw [map_add, coeff_zero_eq_constantCoeff, constantCoeff_C,
        map_mul, constantCoeff_X, zero_mul, add_zero]
    | succ k =>
      rw [map_add, coeff_succ_C, zero_add, coeff_succ_X_mul, coeff_mk]
  conv_lhs => rw [hF, subst_add hsub, subst_C_eq, subst_mul hsub, subst_X hsub]
  rw [map_add, constantCoeff_C, map_mul, hu, zero_mul, add_zero]

private lemma coeff_subst_X_pow_mul_eq_zero {u G : PowerSeries ℚ}
    (hu : constantCoeff u = 0) {n k : ℕ} (hk : k < n) :
    coeff k ((X ^ n * G).subst u) = 0 := by
  have hsub : HasSubst u := HasSubst.of_constantCoeff_zero hu
  obtain ⟨v, rfl⟩ := exists_X_mul_of_constantCoeff_zero hu
  rw [subst_mul hsub, subst_pow hsub, subst_X hsub, mul_pow, mul_assoc]
  exact coeff_eq_zero_of_dvd_X_pow rfl hk

private lemma coeff_derivative_subst_eq {u : PowerSeries ℚ} (hu : constantCoeff u = 0)
    (F : PowerSeries ℚ) (n : ℕ) :
    coeff n (derivative ℚ (F.subst u)) =
      coeff n ((derivative ℚ F).subst u * derivative ℚ u) := by
  have hsub : HasSubst u := HasSubst.of_constantCoeff_zero hu
  let P : PowerSeries ℚ := ∑ i ∈ Finset.range (n + 2), C (coeff i F) * X ^ i
  let R : PowerSeries ℚ := PowerSeries.mk (fun k => coeff (k + (n + 2)) F)
  have hF : F = P + X ^ (n + 2) * R := by
    ext k
    rw [map_add]
    by_cases hk : k < n + 2
    · have hR : coeff k (X ^ (n + 2) * R) = 0 := coeff_eq_zero_of_dvd_X_pow rfl hk
      rw [hR, add_zero]
      simp only [P, map_sum, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · intro hk'
        exact absurd (Finset.mem_range.mpr hk) hk'
    · push Not at hk
      have hP : coeff k P = 0 := by
        simp only [P, map_sum, coeff_C_mul_X_pow]
        apply Finset.sum_eq_zero
        intro b hb
        rw [Finset.mem_range] at hb
        have : k ≠ b := by omega
        simp [this]
      rw [hP, zero_add, coeff_X_pow_mul']
      simp [hk, R, Nat.sub_add_cancel hk]
  have hP_deriv : derivative ℚ (P.subst u) = (derivative ℚ P).subst u * derivative ℚ u := by
    simp only [P, map_sum, subst_sum_eq hsub, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [subst_mul hsub, subst_C_eq, subst_pow hsub, subst_X hsub]
    rw [derivative_mul_eq, derivative_C, mul_zero, add_zero]
    rw [derivative_mul_eq, derivative_C, mul_zero, add_zero]
    cases i with
    | zero =>
      simp [subst_zero_eq]
    | succ i =>
      rw [derivative_pow_eq u i, derivative_pow_eq X i, derivative_X, mul_one]
      rw [subst_mul hsub, subst_C_eq, subst_mul hsub, subst_C_eq, subst_pow hsub, subst_X hsub]
      ring
  have hrem1 : coeff n (derivative ℚ ((X ^ (n + 2) * R).subst u)) = 0 := by
    rw [coeff_derivative]
    rw [coeff_subst_X_pow_mul_eq_zero hu (by omega : n + 1 < n + 2)]
    ring
  have hrem2 : coeff n ((derivative ℚ (X ^ (n + 2) * R)).subst u * derivative ℚ u) = 0 := by
    have hderiv_rem : derivative ℚ (X ^ (n + 2) * R) =
        X ^ (n + 1) * (C ((n + 2 : ℕ) : ℚ) * R + X * derivative ℚ R) := by
      rw [derivative_mul_eq, derivative_pow_eq X (n + 1), derivative_X, mul_one]
      rw [show (n + 2 : ℕ) = (n + 1) + 1 from rfl, pow_succ]
      ring
    rw [hderiv_rem]
    obtain ⟨v, hv⟩ := exists_X_mul_of_constantCoeff_zero hu
    rw [subst_mul hsub, subst_pow hsub, subst_X hsub, hv, mul_pow]
    have : X ^ (n + 1) * v ^ (n + 1) *
        (C ((n + 2 : ℕ) : ℚ) * R + X * derivative ℚ R).subst (X * v) * derivative ℚ (X * v) =
        X ^ (n + 1) * (v ^ (n + 1) *
        (C ((n + 2 : ℕ) : ℚ) * R + X * derivative ℚ R).subst (X * v) * derivative ℚ (X * v)) := by
      ring
    rw [this]
    exact coeff_eq_zero_of_dvd_X_pow rfl (by omega)
  conv_lhs => rw [hF, subst_add hsub, map_add, map_add]
  conv_rhs => rw [hF, map_add, subst_add hsub, add_mul, map_add]
  rw [hP_deriv, hrem1, hrem2]

private lemma derivative_subst_eq {u : PowerSeries ℚ} (hu : constantCoeff u = 0)
    (F : PowerSeries ℚ) :
    derivative ℚ (F.subst u) = (derivative ℚ F).subst u * derivative ℚ u := by
  ext n
  exact coeff_derivative_subst_eq hu F n

private lemma ode_unique {G F1 F2 : PowerSeries ℚ}
    (h0 : constantCoeff F1 = constantCoeff F2)
    (h1 : derivative ℚ F1 = G * F1)
    (h2 : derivative ℚ F2 = G * F2) :
    F1 = F2 := by
  ext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      simpa [coeff_zero_eq_constantCoeff] using h0
    | succ k =>
      have hderiv : coeff k (derivative ℚ F1) = coeff k (derivative ℚ F2) := by
        rw [h1, h2, coeff_mul, coeff_mul]
        apply Finset.sum_congr rfl
        intro p hp
        have hp' : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hlt : p.2 < k + 1 := by omega
        rw [ih p.2 hlt]
      rw [coeff_derivative, coeff_derivative] at hderiv
      have hne : (k : ℚ) + 1 ≠ 0 := by positivity
      exact mul_right_cancel₀ hne hderiv

private lemma constantCoeff_iter_derivative (F : PowerSeries ℚ) (n : ℕ) :
    constantCoeff ((derivative ℚ)^[n] F) = (n.factorial : ℚ) * coeff n F := by
  have hgen : ∀ m k : ℕ,
      coeff k ((derivative ℚ)^[m] F) =
        (((k + m).factorial : ℚ) / (k.factorial : ℚ)) * coeff (k + m) F := by
    intro m
    induction m with
    | zero =>
      intro k
      simp [Nat.factorial_ne_zero]
    | succ m ih =>
      intro k
      rw [Function.iterate_succ_apply', coeff_derivative, ih (k + 1)]
      have h1 : k + 1 + m = k + (m + 1) := by omega
      rw [h1]
      have hk1 : ((k + 1).factorial : ℚ) = ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hne1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hne2 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [hk1]
      field_simp
      push_cast
      ring
  have h0 := hgen n 0
  rw [← coeff_zero_eq_constantCoeff]
  simpa using h0

end OMA.A007549Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a007549.main := by
  intro A E1 E2 hA0 hE1_0 hE1' hE2_0 hE2' hA' n hn
  open OMA.S_oeis_a007549 PowerSeries OMA.A007549Proof in
  let u : PowerSeries ℚ := E1 - 1
  have hu0 : constantCoeff u = 0 := by
    simp [u, hE1_0]
  have hsub : HasSubst u := HasSubst.of_constantCoeff_zero hu0
  have hu' : derivative ℚ u = derivative ℚ E1 := by
    simp [u]
  have hE2_eq : E2 = expSeries.subst u := by
    apply ode_unique (G := derivative ℚ E1)
    · rw [hE2_0, constantCoeff_subst_eq hu0, constantCoeff_expSeries]
    · exact hE2'
    · rw [derivative_subst_eq hu0, derivative_expSeries, hu', mul_comm]
  have hu'_subst : derivative ℚ u = (expSeries * (1 + X)).subst u := by
    rw [hu', hE1', hA', hE2_eq]
    rw [subst_mul hsub, subst_add hsub, subst_one_eq, subst_X hsub]
    simp [u]
  have hiter : ∀ m : ℕ,
      (derivative ℚ)^[m] (derivative ℚ A) = (balaD^[m] expSeries).subst u := by
    intro m
    induction m with
    | zero =>
      simp [hA', hE2_eq]
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      rw [derivative_subst_eq hu0, hu'_subst, balaD]
      rw [← subst_mul hsub, mul_comm]
  have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  have hlhs : constantCoeff ((derivative ℚ)^[n - 1] (derivative ℚ A)) =
      (n.factorial : ℚ) * coeff n A := by
    rw [← Function.iterate_succ_apply (derivative ℚ) (n - 1) A, Nat.succ_eq_add_one, hn1]
    exact constantCoeff_iter_derivative A n
  have hrhs : constantCoeff ((balaD^[n - 1] expSeries).subst u) =
      constantCoeff (balaD^[n - 1] expSeries) := by
    rw [constantCoeff_subst_eq hu0]
  rw [← hlhs, hiter (n - 1), hrhs]
