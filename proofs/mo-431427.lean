import OMAStatements.S_mo_431427
import Mathlib

/-!
# Proof of mo-431427: Differential recurrence for probabilists' Hermite polynomials

Using `Polynomial.hermite_succ`, we first show `derivative (hermite (n + 1)) = (n + 1) • hermite n`
by induction on `n`, and then differentiate `hermite (n + 2) = X * hermite (n + 1) - derivative (hermite (n + 1))`.
-/

namespace OMA.P_mo_431427

open Polynomial

private lemma derivative_hermite_succ (n : ℕ) :
    derivative (hermite (n + 1)) = (n + 1) • hermite n := by
  induction n with
  | zero =>
    rw [hermite_succ, hermite_zero]
    simp
  | succ m ih =>
    rw [hermite_succ (m + 1), derivative_sub, derivative_mul, derivative_X, one_mul, ih,
      map_nsmul, mul_smul_comm, add_sub_assoc, ← smul_sub, ← hermite_succ m]
    simpa [Nat.succ_eq_add_one, add_comm] using (succ_nsmul' (hermite (m + 1)) (m + 1)).symm

theorem main_proof : type_of% @OMA.S_mo_431427.main := by
  intro n
  rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul,
    derivative_hermite_succ n, map_nsmul]

end OMA.P_mo_431427

theorem OMA.solution : type_of% @OMA.S_mo_431427.main := OMA.P_mo_431427.main_proof
