import OMAStatements.S_mo_339061
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Tactic.Ring

-- Problem: row sums of the refined Eulerian numbers (MathOverflow 339061)
-- Upstream: formal-conjectures statements/mo-339061.lean (declaration OMA.S_mo_339061.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- Send every variable X k to t in ℤ[t] (φ). Then φ (D P) = t · (φ P)' (induction on P), so
-- φ ((X 0 · D)^n (X 0)) = n! · t^(n+1), and evaluating at t = 1 gives n!.

namespace OMA.P339061

open OMA.S_mo_339061 Polynomial

noncomputable def φ : MvPolynomial ℕ ℤ →ₐ[ℤ] ℤ[X] := MvPolynomial.aeval fun _ => X

theorem hD (P : MvPolynomial ℕ ℤ) : φ (D P) = X * derivative (φ P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap]
    simp [φ]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | mul_X p n hp =>
    rw [Derivation.leibniz, D, MvPolynomial.mkDerivation_X, ← D]
    simp only [smul_eq_mul, map_add, map_mul, hp, derivative_mul]
    simp [φ]
    ring

theorem hT (n : ℕ) : φ (T^[n] (MvPolynomial.X 0)) = (n.factorial : ℤ[X]) * X ^ (n + 1) := by
  induction n with
  | zero => simp [φ]
  | succ n ih =>
    rw [Function.iterate_succ_apply', T, map_mul, hD, ih]
    simp only [φ, MvPolynomial.aeval_X, derivative_mul, derivative_natCast, zero_mul,
      zero_add, derivative_X_pow, Nat.factorial_succ]
    push_cast
    simp only [map_add, map_natCast, map_one]
    ring

theorem hev (P : MvPolynomial ℕ ℤ) :
    MvPolynomial.eval (fun _ => (1 : ℤ)) P = (φ P).eval 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [φ]
  | add p q hp hq => simp only [map_add, hp, hq, eval_add]
  | mul_X p n hp => simp [φ, hp] at *

end OMA.P339061

open OMA.S_mo_339061 OMA.P339061 in
theorem OMA.solution : type_of% @OMA.S_mo_339061.main := by
  intro n
  rw [hev, hT]
  simp
