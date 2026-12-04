import OMAStatements.S_mo_339061
import Mathlib

open MvPolynomial OMA.S_mo_339061

namespace OMA.X_mo_339061

private noncomputable def spec : MvPolynomial ℕ ℤ →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)

private theorem spec_D (P : MvPolynomial ℕ ℤ) :
    spec (D P) = Polynomial.X * (spec P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [spec, D]
  | add P Q hP hQ =>
    simp [hP,hQ,mul_add]
  | mul_X P k hP =>
    have hx (i : ℕ) : spec (X i) = Polynomial.X := by simp [spec]
    have hd : D (X k) = X (k+1) := by simp [D]
    rw [Derivation.leibniz, map_add]
    simp only [smul_eq_mul, map_mul, hd, hx, hP, Polynomial.derivative_mul,
      Polynomial.derivative_X]
    ring

private theorem spec_iter (n : ℕ) : spec (T^[n] (X 0)) =
    Polynomial.C (n.factorial : ℤ) * Polynomial.X^(n+1) := by
  induction n with
  | zero => simp [spec]
  | succ n hn =>
    rw [Function.iterate_succ_apply', T, map_mul, spec_D, hn]
    have hx : spec (X 0) = Polynomial.X := by simp [spec]
    rw [hx, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
      Nat.factorial_succ, Nat.cast_mul]
    simp only [Nat.add_one_sub_one]
    rw [show ((n+1+1):ℕ)=n+2 by omega, pow_add]
    rw [map_mul]
    ring

end OMA.X_mo_339061

open OMA.X_mo_339061 in
theorem OMA.solution : type_of% @OMA.S_mo_339061.main := by
  intro n
  have hmaps : (Polynomial.evalRingHom 1).comp spec = eval (fun _ : ℕ => (1:ℤ)) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [spec]
  have he := congrArg (Polynomial.evalRingHom (1:ℤ)) (spec_iter n)
  change ((Polynomial.evalRingHom 1).comp spec) (T^[n] (X 0)) = _ at he
  simpa [hmaps] using he
