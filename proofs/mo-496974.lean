import OMAStatements.S_mo_496974
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace OMA.P_mo_496974

theorem solution :
    ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ → A * A = 1 →
      A = 1 ∨ A = -1 := by
  intro A hSU hsq
  have hdet : A.det = 1 := hSU.2
  rw [Matrix.det_fin_two] at hdet
  set a : ℂ := A 0 0
  set b : ℂ := A 0 1
  set c : ℂ := A 1 0
  set d : ℂ := A 1 1
  have h00 : a * a + b * c = 1 := by
    have h := congrFun (congrFun hsq 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d] using h
  have h01 : a * b + b * d = 0 := by
    have h := congrFun (congrFun hsq 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d] using h
  have h10 : c * a + d * c = 0 := by
    have h := congrFun (congrFun hsq 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d] using h
  have h11 : c * b + d * d = 1 := by
    have h := congrFun (congrFun hsq 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d] using h
  have hdet' : a * d - b * c = 1 := hdet
  have had_ne : a + d ≠ 0 := by
    intro h0
    have h2 : a * (a + d) = 2 := by
      calc a * (a + d) = (a * a + b * c) + (a * d - b * c) := by ring
        _ = 1 + 1 := by rw [h00, hdet']
        _ = 2 := by norm_num
    rw [h0, mul_zero] at h2
    norm_num at h2
  have hb0 : b = 0 := by
    have h : b * (a + d) = 0 := by
      calc b * (a + d) = a * b + b * d := by ring
        _ = 0 := h01
    exact (mul_eq_zero.mp h).resolve_right had_ne
  have hc0 : c = 0 := by
    have h : c * (a + d) = 0 := by
      calc c * (a + d) = c * a + d * c := by ring
        _ = 0 := h10
    exact (mul_eq_zero.mp h).resolve_right had_ne
  have ha2 : a * a = 1 := by rw [hb0, zero_mul, add_zero] at h00; exact h00
  have had1 : a * d = 1 := by rw [hb0, zero_mul, sub_zero] at hdet'; exact hdet'
  have ha_cases : a = 1 ∨ a = -1 := by
    have h : (a - 1) * (a + 1) = 0 := by
      calc (a - 1) * (a + 1) = a * a - 1 := by ring
        _ = 1 - 1 := by rw [ha2]
        _ = 0 := sub_self 1
    rcases mul_eq_zero.mp h with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  rcases ha_cases with ha1 | ham1
  · left
    have hd1 : d = 1 := by rw [ha1, one_mul] at had1; exact had1
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha1, hb0, hc0, hd1]
  · right
    have hdm1 : d = -1 := by
      rw [ham1, neg_one_mul] at had1
      exact neg_eq_iff_eq_neg.mp had1
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ham1, hb0, hc0, hdm1]

end OMA.P_mo_496974

theorem OMA.solution : type_of% @OMA.S_mo_496974.main :=
  OMA.P_mo_496974.solution
