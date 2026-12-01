import OMAStatements.S_mo_496006
import Mathlib

/-! Disproof. For `n = 1` the cosine matrix is the `1 × 1` matrix `(1/√1) = (1)` and the sine
matrix is `0 × 0`, so `g 1 r = 1` for every real `r`. The third conjunct at `r = 1/2`, `s = 1`
would then give an integer `k` with `1/2 = k`, which is impossible. -/

open OMA.S_mo_496006 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496006.main) := by
  intro h
  have hg : ∀ r, g 1 r = 1 := by
    intro r
    unfold g
    have h1 : (cosineMatrix 1 r).det = 1 := by
      show Matrix.det (n := Fin 1) (cosineMatrix 1 r) = 1
      rw [Matrix.det_fin_one]
      simp [cosineMatrix]
    have h2 : (sineMatrix 1 r).det = 1 := by
      show Matrix.det (n := Fin 0) (sineMatrix 1 r) = 1
      exact Matrix.det_isEmpty
    rw [h1, h2, mul_one]
  obtain ⟨-, -, h3⟩ := h 1 one_pos odd_one
  obtain ⟨k, hk, -⟩ := (h3 (1 / 2) 1 (Or.inl rfl)).mp (by rw [hg]; norm_num)
  have h0 : (0 : ℝ) < k := by rw [← hk]; norm_num
  have h1 : (k : ℝ) < 1 := by rw [← hk]; norm_num
  have h0' : (0 : ℤ) < k := by exact_mod_cast h0
  have h1' : k < (1 : ℤ) := by exact_mod_cast h1
  omega
