import OMAStatements.S_mo_22687
import Mathlib

/-!
The statement is false. Take `f x = x ^ 2 / 2` with derivative `g x = x`, the starting point
`x₀ = 1`, the constants `c₁ = 1 / 4`, `c₂ = 1 / 2` and the step `a₀ = 1 / 2`, which satisfies the
strong Wolfe conditions. The next point is `x₁ = 1 / 2`, where the derivative is `1 / 2`, not zero.
With `β₁ = -1 / 2` the next direction is `-1 / 2 + (-1 / 2) * (-1) = 0`, so the product in the
last condition is zero for every step.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_22687.main) := by
  intro h
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 2 / 2) ((fun x : ℝ => x) x) x := by
    intro x
    exact ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by norm_num)
  have hw : OMA.S_mo_22687.StrongWolfe (fun x : ℝ => x ^ 2 / 2) (fun x : ℝ => x) (1 / 4) (1 / 2)
      1 (-(fun x : ℝ => x) 1) (1 / 2) := by
    unfold OMA.S_mo_22687.StrongWolfe
    norm_num
  have key := h (fun x : ℝ => x ^ 2 / 2) (fun x : ℝ => x) hd
    ⟨0, fun x => by show (0 : ℝ) ≤ x ^ 2 / 2; positivity⟩
    ⟨1, zero_le_one, fun x y => by show |x - y| ≤ 1 * |x - y|; rw [one_mul]⟩
    (1 / 4) (1 / 2) 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num) one_ne_zero hw (-1 / 2)
  rcases key with h1 | ⟨_, -, h2⟩
  · norm_num at h1
  · apply h2
    norm_num
