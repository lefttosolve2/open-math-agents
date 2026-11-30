import OMAStatements.S_mo_235369
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Problem: a Christoffel–Darboux type identity for Hermite polynomials (MathOverflow 235369)
-- Upstream: formal-conjectures statements/mo-235369.lean (declaration OMA.S_mo_235369.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- Induction on n. After the recurrence rewrites H_{n+2} and H_{n+3} in terms of H_n and
-- H_{n+1}, the step R(n+1) - R(n) = H_{n+2}(x) H_{n+1}(y) / (2^{n+1} (n+1)!) is an identity
-- of rational functions, closed by field_simp and ring.

namespace OMA.P235369

open OMA.S_mo_235369

theorem Hrec (k : ℕ) (x : ℝ) :
    H (k + 2) x = 2 * x * H (k + 1) x - 2 * ((k : ℝ) + 1) * H k x := rfl

end OMA.P235369

open OMA.S_mo_235369 OMA.P235369 in
theorem OMA.solution : type_of% @OMA.S_mo_235369.main := by
  intro n x y hxy
  have hyx : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one, Nat.factorial_one, Nat.cast_zero]
    rw [Hrec 0 x, Hrec 0 y]
    simp only [H, Nat.cast_zero]
    field_simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have ex : H (n + 1 + 2) x = 2 * x * H (n + 2) x - 2 * ((n : ℝ) + 2) * H (n + 1) x := by
      rw [Hrec (n + 1) x]; push_cast; ring
    have ey : H (n + 1 + 2) y = 2 * y * H (n + 2) y - 2 * ((n : ℝ) + 2) * H (n + 1) y := by
      rw [Hrec (n + 1) y]; push_cast; ring
    have fx : H (n + 2) x = 2 * x * H (n + 1) x - 2 * ((n : ℝ) + 1) * H n x := Hrec n x
    have fy : H (n + 2) y = 2 * y * H (n + 1) y - 2 * ((n : ℝ) + 1) * H n y := Hrec n y
    have fx' : H (n + 1 + 1) x = H (n + 2) x := rfl
    have fy' : H (n + 1 + 1) y = H (n + 2) y := rfl
    have hF : ((n + 1 + 1).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ (n + 1)]; push_cast; ring
    have hF0 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hn2 : (n : ℝ) + 2 ≠ 0 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      exact ne_of_gt (by linarith)
    rw [ex, ey, fx', fy', fx, fy, hF]
    generalize ((n + 1).factorial : ℝ) = F at hF0 ⊢
    generalize H n x = a
    generalize H (n + 1) x = b
    generalize H n y = c
    generalize H (n + 1) y = d
    push_cast
    field_simp
    ring
