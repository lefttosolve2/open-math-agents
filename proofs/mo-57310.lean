import OMAStatements.S_mo_57310
import Mathlib

/-!
# Infinite quotient of the (2,4,4) triangle group on ℤ²

Proves `OMA.S_mo_57310.main`:
- `a² = 1`, `b⁴ = 1`, and `(a * b)⁴ = 1` by direct computation on coordinates `(x, y) : ℤ × ℤ`.
- Since `a * b²` translates `(x, y)` to `(x - 1, y - 1)`, induction on `n` gives
  `((a * b²) ^ n) (x, y) = (x - n, y - n)`, and hence `((a * b²) ^ n) (0, 0) = (-n, -n)`.
-/

open OMA.S_mo_57310

namespace OMA.P_mo_57310

private lemma a_apply (p : ℤ × ℤ) : a p = (-p.1, -p.2) := rfl

private lemma b_apply (p : ℤ × ℤ) : b p = (1 - p.2, p.1) := rfl

private lemma step_apply (x y : ℤ) : (a * b ^ 2) (x, y) = (x - 1, y - 1) := by
  rw [Equiv.Perm.mul_apply, sq, Equiv.Perm.mul_apply, b_apply, b_apply, a_apply]
  ext <;> dsimp <;> ring

private lemma iter_apply (n : ℕ) (x y : ℤ) :
    ((a * b ^ 2) ^ n) (x, y) = (x - n, y - n) := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, step_apply, ih]
    ext <;> dsimp <;> ring

end OMA.P_mo_57310

open OMA.S_mo_57310 OMA.P_mo_57310 in
theorem OMA.solution : type_of% @OMA.S_mo_57310.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨x, y⟩ <;> simp [sq, a_apply]
  · ext ⟨x, y⟩ <;> simp [pow_succ, b_apply] <;> ring
  · have hstep : ∀ p : ℤ × ℤ, (a * b) p = (p.2 - 1, -p.1) := fun p => by
      rw [Equiv.Perm.mul_apply, b_apply, a_apply]
      ext <;> dsimp <;> ring
    ext ⟨x, y⟩
    · simp only [pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, pow_zero, hstep]
      ring
    · simp only [pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, pow_zero, hstep]
      ring
  · intro n
    rw [iter_apply]
    simp
