import OMAStatements.S_mo_339061
import Mathlib

namespace OMA.P_mo_339061

open OMA.S_mo_339061 MvPolynomial

private noncomputable def collapse : MvPolynomial ℕ ℤ →ₐ[ℤ] Polynomial ℤ :=
  MvPolynomial.aeval (fun _ => Polynomial.X)

private lemma collapse_D (P : MvPolynomial ℕ ℤ) :
    collapse (D P) = Polynomial.X * Polynomial.derivative (collapse P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [D, collapse]
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add]
  | mul_X p n hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    have hD : D (X n) = X (n + 1) := by simp [D]
    have hXn : collapse (X n) = Polynomial.X := by simp [collapse]
    have hXn1 : collapse (X (n + 1)) = Polynomial.X := by simp [collapse]
    rw [hD, hXn, hXn1, hp, Polynomial.derivative_mul, Polynomial.derivative_X]
    ring

private lemma collapse_T (P : MvPolynomial ℕ ℤ) :
    collapse (T P) = Polynomial.X ^ 2 * Polynomial.derivative (collapse P) := by
  rw [T, map_mul, collapse_D]
  have hX0 : collapse (X 0) = Polynomial.X := by simp [collapse]
  rw [hX0]
  ring

private lemma collapse_iter (n : ℕ) :
    collapse (T^[n] (X 0)) = Polynomial.C (n.factorial : ℤ) * Polynomial.X ^ (n + 1) := by
  induction n with
  | zero =>
    simp [collapse]
  | succ n ih =>
    rw [Function.iterate_succ_apply', collapse_T, ih]
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      map_mul, map_add, map_one]
    ring

private lemma eval_one_eq (P : MvPolynomial ℕ ℤ) :
    eval (fun _ => (1 : ℤ)) P = (collapse P).eval 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [collapse]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [collapse, hp]

end OMA.P_mo_339061

theorem OMA.solution : type_of% @OMA.S_mo_339061.main := by
  intro n
  rw [OMA.P_mo_339061.eval_one_eq, OMA.P_mo_339061.collapse_iter]
  simp
