import OMAStatements.S_mo_207209
import Mathlib

/-!
# Proof for `mo-207209`

Proves `OMA.S_mo_207209.main`:
* `c + (f z - c) * exp (g z) = c` iff `(f z - c) * exp (g z) = 0` iff `f z = c`, since
  `exp (g z) ≠ 0`.
* At `x` where `f x = c`, the product rule gives derivative `0 * (exp (g x) * b) + a * exp (g x) =
  a * exp (g x)` for `fun z => c + (f z - c) * exp (g z)`, which is nonzero since `a ≠ 0` and
  `exp (g x) ≠ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_207209.main := by
  intro f g c x a b hf hg hfx ha
  refine ⟨fun z => ?_, ?_, mul_ne_zero ha (Real.exp_ne_zero _)⟩
  · constructor
    · intro h
      have h0 : (f z - c) * Real.exp (g z) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with hfc | hexp
      · exact sub_eq_zero.mp hfc
      · exact False.elim (Real.exp_ne_zero (g z) hexp)
    · intro h
      rw [h, sub_self, zero_mul, add_zero]
  · have hsub : HasDerivAt (fun z => f z - c) a x := hf.sub_const c
    have hexp : HasDerivAt (fun z => Real.exp (g z)) (Real.exp (g x) * b) x :=
      hg.exp
    have hprod := (hsub.mul hexp).const_add c
    simpa [hfx] using hprod
