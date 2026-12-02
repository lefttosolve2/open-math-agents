import OMAStatements.S_mo_105478
import Mathlib

noncomputable def mmul : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => ![x 0 * y 0 - x 1 * y 1, -(x 0 * y 1 + x 1 * y 0)])
    (by intro a b c; ext i; fin_cases i <;> simp <;> ring)
    (by intro r a b; ext i; fin_cases i <;> simp <;> ring)
    (by intro a b c; ext i; fin_cases i <;> simp <;> ring)
    (by intro r a b; ext i; fin_cases i <;> simp <;> ring)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_105478.main) := by
  intro h
  have := (h 2 mmul (by
      intro x y; ext i; fin_cases i <;> simp [mmul] <;> ring)
    (by
      intro x y hxy
      have h0 := congrFun hxy 0
      have h1 := congrFun hxy 1
      simp [mmul] at h0 h1
      by_cases hx : x = 0
      · exact Or.inl hx
      right
      have hx' : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
        intro hc
        apply hx; ext i; fin_cases i
        · simp; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        · simp; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have e0 : (x 0 ^ 2 + x 1 ^ 2) * y 0 = 0 := by linear_combination x 0 * h0 + (-x 1) * h1
      have e1 : (x 0 ^ 2 + x 1 ^ 2) * y 1 = 0 := by linear_combination (-x 1) * h0 + (-x 0) * h1
      ext i; fin_cases i
      · simpa [hx'] using e0
      · simpa [hx'] using e1)).1 ![0,1] ![0,1] ![1,0]
  have h0 := congrFun this 0
  simp [mmul] at h0
  norm_num at h0
