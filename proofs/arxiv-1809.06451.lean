import OMAStatements.S_arxiv_1809_06451
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_06451.main := by
  intro q hq
  have hQ : (3:ℝ) ≤ q := by exact_mod_cast hq
  have key : ∀ k : ℝ, (q:ℝ) ≤ k → OMA.S_arxiv_1809_06451.target q k =
      k ^ 2 * ((q:ℝ) - 1) / ((q:ℝ) * (k ^ 2 - 2 * k + q - 1)) := by
    intro k hk
    have hk0 : k ≠ 0 := (by linarith : (0:ℝ) < k).ne'
    have hD : k ^ 2 - 2 * k + q - 1 ≠ 0 := (by nlinarith : (0:ℝ) < k ^ 2 - 2 * k + q - 1).ne'
    have hq0 : (q:ℝ) ≠ 0 := (by linarith : (0:ℝ) < q).ne'
    have e1 : k - (k - q + 1) / k - 1 = (k ^ 2 - 2 * k + q - 1) / k := by
      field_simp
      ring
    unfold OMA.S_arxiv_1809_06451.target
    rw [e1]
    field_simp
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Set.mem_Ici] at hx hy
    rw [key x hx, key y hy]
    have hx0 : 0 < x ^ 2 - 2 * x + q - 1 := by nlinarith
    have hy0 : 0 < y ^ 2 - 2 * y + q - 1 := by nlinarith
    have hq0 : (0:ℝ) < q := by linarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : 0 < 2 * x * y - ((q:ℝ) - 1) * (x + y) := by nlinarith
    have h2 : 0 < ((q:ℝ) - 1) * q := by nlinarith
    nlinarith [mul_pos (mul_pos (sub_pos.2 hxy) h1) h2]
  · rw [key q le_rfl]
    have h1 : (q:ℝ) ^ 2 - 2 * q + q - 1 ≠ 0 := (by nlinarith : (0:ℝ) < (q:ℝ) ^ 2 - 2 * q + q - 1).ne'
    have h2 : (q:ℝ) ^ 2 - q - 1 ≠ 0 := (by nlinarith : (0:ℝ) < (q:ℝ) ^ 2 - q - 1).ne'
    have hq0 : (q:ℝ) ≠ 0 := (by linarith : (0:ℝ) < q).ne'
    rw [show (q:ℝ) ^ 2 - 2 * q + q - 1 = (q:ℝ) ^ 2 - q - 1 by ring]
    rw [add_div' _ _ _ h2, div_eq_div_iff (mul_ne_zero hq0 h2) h2]
    ring
