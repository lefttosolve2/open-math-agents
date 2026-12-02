import OMAStatements.S_arxiv_2109_08217
import Mathlib

/-!
Using `x_{n+1}^2 + 1 = x_n x_{n+2}`, both `K(x_n, x_{n+1})` and `K(x_{n+1}, x_{n+2})` equal
`(x_n + x_{n+2}) / x_{n+1}`.  So `K(x_n, x_{n+1})` is constant in `n ∈ ℤ` (induction both ways), and
`x_{n+2} = K x_{n+1} - x_n`.
-/

open OMA.S_arxiv_2109_08217

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_08217.main := by
  intro F _ x hx h
  have k1 : ∀ n : ℤ, K (x n) (x (n + 1)) = (x n + x (n + 2)) / x (n + 1) := by
    intro n
    have h0 := hx n
    have h1 := hx (n + 1)
    unfold K
    field_simp
    first
      | linear_combination (x n) * h n
      | linear_combination -(x n) * h n
      | linear_combination (x (n + 1)) * h n
      | linear_combination -(x (n + 1)) * h n
      | linear_combination h n
      | linear_combination -h n
  have k2 : ∀ n : ℤ, K (x (n + 1)) (x (n + 2)) = (x n + x (n + 2)) / x (n + 1) := by
    intro n
    have h1 := hx (n + 1)
    have h2 := hx (n + 2)
    unfold K
    field_simp
    first
      | linear_combination (x (n + 2)) * h n
      | linear_combination -(x (n + 2)) * h n
      | linear_combination (x (n + 1)) * h n
      | linear_combination -(x (n + 1)) * h n
      | linear_combination h n
      | linear_combination -h n
  have step : ∀ n : ℤ, K (x (n + 1)) (x (n + 1 + 1)) = K (x n) (x (n + 1)) := by
    intro n
    rw [show n + 1 + 1 = n + 2 by ring, k2, k1]
  have const : ∀ n : ℤ, K (x n) (x (n + 1)) = K (x 1) (x 2) := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      have := step 0
      simp only [zero_add] at this
      rw [show (1 : ℤ) + 1 = 2 by norm_num] at this
      exact this.symm
    | succ m ih => rw [step, ih]
    | pred m ih =>
      have hs := step (-(m : ℤ) - 1)
      rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring] at hs ⊢
      rw [← hs]
      exact ih
  refine ⟨const, fun n => ?_⟩
  rw [← const n, k1]
  have := hx (n + 1)
  field_simp
  ring
