import OMAStatements.S_mo_364814

/-!
# mo-364814: `x ↦ c · x'` is nilpotent on each polynomial

The constant `C c` commutes with differentiation, so the `n`-th iterate is `C cⁿ · p⁽ⁿ⁾`, which
vanishes once `n > deg p`.
-/

-- Problem: MathOverflow 364814
-- Credit: @SulkBash

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_364814.main := by
  intro c p
  have key : ∀ m : ℕ, ∀ q : Polynomial (Polynomial ℂ),
      (fun x : Polynomial (Polynomial ℂ) => C c * derivative x)^[m] q =
        C c ^ m * derivative^[m] q := by
    intro m
    induction m with
    | zero => intro q; simp
    | succ m ih =>
      intro q
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      rw [show (C c ^ m : Polynomial (Polynomial ℂ)) = C (c ^ m) by simp, derivative_C_mul, map_pow]
      ring
  refine ⟨p.natDegree + 1, ?_⟩
  rw [key, iterate_derivative_eq_zero (Nat.lt_succ_self _), mul_zero]
