import OMAStatements.S_mo_98025
import Mathlib

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_98025.main := by
  intro B
  set t : ℝ := max B 0 + 1 with ht
  have h1 : 1 ≤ t := by have := le_max_right B 0; linarith
  have h0 : 0 < t := by linarith
  have hB : B < t := by have := le_max_left B 0; linarith
  refine ⟨!![1/2, t/2; 1/(2*t), 1/2], ![t, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp <;> positivity
  · intro i; fin_cases i <;> simp <;> linarith
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring
  · simpa using h1
  · simpa using hB
  · intro z w hw h
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    have ht2 : (t:ℂ) * (t:ℂ)⁻¹ = 1 := mul_inv_cancel₀ ht'
    have e0' : w 0 + t * w 1 = 2 * w 0 * z := by linear_combination (2:ℂ) * e0
    have e1' : w 0 + t * w 1 = 2 * t * w 1 * z := by
      linear_combination (2 * (t:ℂ)) * e1 - w 0 * ht2
    have key : z * (w 0 - t * w 1) = 0 := by linear_combination (e1' - e0') / 2
    by_cases hz : z = 0
    · exact Or.inl hz
    · right
      have hw0 : w 0 = t * w 1 := by
        have := (mul_eq_zero.mp key).resolve_left hz; linear_combination this
      have hw1 : w 1 ≠ 0 := by
        intro h1'; apply hw; ext i; fin_cases i <;> simp [hw0, h1']
      rw [hw0] at e0'
      have h3 : ((t:ℂ) * w 1) * (z - 1) = 0 := by linear_combination (-1/2 : ℂ) * e0'
      have h4 := (mul_eq_zero.mp h3).resolve_left (mul_ne_zero ht' hw1)
      linear_combination h4
