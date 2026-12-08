import OMAStatements.S_mo_259475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_259475.main := by
  let f : ℝ → ℝ := fun t => t^3
  let g : ℝ → ℝ := fun t => t^2-1
  have hf (x : ℝ) : deriv f x = 3*x^2 := by aesop
  have hg (x : ℝ) : deriv g x = 2*x := by aesop
  refine ⟨f, g, -1, 0, by dsimp [f]; fun_prop, by dsimp [g]; fun_prop, ?_, by norm_num [g], ?_, ?_⟩
  · grind
  · intro y hy hn
    have hprod : (y - 1) * (y + 1) = 0 := by dsimp [g] at hy; nlinarith
    rcases mul_eq_zero.mp hprod with h | h
    · nlinarith
    · grind
  · intro a _ p i d m
    let x : ℕ → ℝ := fun _ => 0
    let μ : ℕ → ℝ := fun n => match n with
      | 0 => m
      | k+1 => p * g (x k) + i * (∑ j ∈ Finset.range (k+1), g (x j)) +
          d * (g (x k) - (if k = 0 then 0 else g (x (k-1))))
    refine ⟨x, μ, rfl, rfl, ?_, by intro n; rfl, ?_⟩
    · grind
    · norm_num
