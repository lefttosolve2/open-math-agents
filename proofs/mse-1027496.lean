import OMAStatements.S_mse_1027496
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1027496.main := by
  have helper : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → z ≤ y → y ≤ x → x + y + z = 3 →
      x * y + y * z + z * x ≤ 9 / 4 + 3 * (x * y * z) / 4 := by
    intro x y z hx hy hz hzy hyx hs
    have hz' : z = 3 - x - y := by linarith
    subst hz'
    nlinarith [mul_nonneg (sq_nonneg (x - y)) (by linarith : (0 : ℝ) ≤ x + y - (3 - x - y)),
      mul_nonneg hz (mul_nonneg (by linarith : (0 : ℝ) ≤ x - (3 - x - y)) (by linarith : (0 : ℝ) ≤ y - (3 - x - y)))]
  intro a b c ha hb hc hs
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;> rcases le_total a c with h3 | h3
  all_goals first
    | (have := helper a b c ha hb hc (by linarith) (by linarith) (by linarith); linarith)
    | (have := helper a c b ha hc hb (by linarith) (by linarith) (by linarith); linarith)
    | (have := helper b a c hb ha hc (by linarith) (by linarith) (by linarith); linarith)
    | (have := helper b c a hb hc ha (by linarith) (by linarith) (by linarith); linarith)
    | (have := helper c a b hc ha hb (by linarith) (by linarith) (by linarith); linarith)
    | (have := helper c b a hc hb ha (by linarith) (by linarith) (by linarith); linarith)
