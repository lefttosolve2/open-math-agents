import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R1
import Mathlib

-- READY step Erdos101.erdos_101.R9.H2.R5.H2.R1.H1.R1.H2 | PR 96405 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3cross

theorem prop (x y : Fin 3 → ℝ) (j : Fin 3) (hyj : y j ≠ 0) (h : ∀ k, x k * y j = x j * y k) :
    x = (x j / y j) • y := by
  funext k
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linarith [h k]

theorem ids (a u v : Fin 3 → ℝ) (h1 : a 0 * u 0 + a 1 * u 1 + a 2 * u 2 = 0)
    (h2 : a 0 * v 0 + a 1 * v 1 + a 2 * v 2 = 0) (j : Fin 3) :
    ∀ k, a k * ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] j =
      a j * ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] k := by
  have I01 : a 1 * (u 1 * v 2 - u 2 * v 1) = a 0 * (u 2 * v 0 - u 0 * v 2) := by
    linear_combination v 2 * h1 - u 2 * h2
  have I02 : a 2 * (u 1 * v 2 - u 2 * v 1) = a 0 * (u 0 * v 1 - u 1 * v 0) := by
    linear_combination u 1 * h2 - v 1 * h1
  have I12 : a 2 * (u 2 * v 0 - u 0 * v 2) = a 1 * (u 0 * v 1 - u 1 * v 0) := by
    linear_combination v 0 * h1 - u 0 * h2
  intro k
  fin_cases j <;> fin_cases k <;> simp <;> linarith

theorem H2 : ∀ u v a b : Fin 3 → ℝ, v ≠ 0 → b ≠ 0 → (∀ t : ℝ, u ≠ t • v) →
    (∀ t : ℝ, a ≠ t • b) →
    ¬ ((a 0 * u 0 + a 1 * u 1 + a 2 * u 2 = 0) ∧
       (a 0 * v 0 + a 1 * v 1 + a 2 * v 2 = 0) ∧
       (b 0 * u 0 + b 1 * u 1 + b 2 * u 2 = 0) ∧
       (b 0 * v 0 + b 1 * v 1 + b 2 * v 2 = 0)) := by
  intro u v a b hv hb hu hab ⟨h1, h2, h3, h4⟩
  set w : Fin 3 → ℝ := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] with hwdef
  have hw : w ≠ 0 := by
    intro hw0
    have e0 : u 1 * v 2 - u 2 * v 1 = 0 := by simpa [w] using congrFun hw0 0
    have e1 : u 2 * v 0 - u 0 * v 2 = 0 := by simpa [w] using congrFun hw0 1
    have e2 : u 0 * v 1 - u 1 * v 0 = 0 := by simpa [w] using congrFun hw0 2
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hk : ∀ k, u k * v i = u i * v k := by
      intro k
      fin_cases i <;> fin_cases k <;> simp <;> linarith
    exact hu _ (prop u v i hi hk)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  have ha := ids a u v h1 h2 j
  have hb' := ids b u v h3 h4 j
  have hbj : b j ≠ 0 := by
    intro h0
    apply hb
    funext k
    have := hb' k
    rw [h0, zero_mul] at this
    exact (mul_eq_zero.mp this).resolve_right hj
  have hk : ∀ k, a k * b j = a j * b k := by
    intro k
    apply mul_right_cancel₀ hj
    linear_combination b j * ha k - a j * hb' k
  exact hab _ (prop a b j hbj hk)

end LB3cross

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R1.H2 := LB3cross.H2
