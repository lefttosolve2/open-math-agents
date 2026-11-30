import OMAStatements.S_mo_293498
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293498.main) := by
  intro H
  let T : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  obtain ⟨h, hh⟩ := H T 2 (by norm_num)
  have hm : (h : Matrix (Fin 2) (Fin 2) ℤ) * (h : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := by
    have := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℤ => (g : Matrix (Fin 2) (Fin 2) ℤ)) hh
    simpa [sq] using this
  have hdet : (h : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := h.2
  rw [Matrix.det_fin_two] at hdet
  have e00 := congrFun (congrFun hm 0) 0
  have e01 := congrFun (congrFun hm 0) 1
  have e10 := congrFun (congrFun hm 1) 0
  have e11 := congrFun (congrFun hm 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  simp at e00 e01 e10 e11
  generalize (h : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = a at *
  generalize (h : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = b at *
  generalize (h : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = c at *
  generalize (h : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = d at *
  -- b * (a + d) = 1 and c * (a + d) = 0
  have hb : b * (a + d) = 1 := by linarith
  have hc : c * (a + d) = 0 := by linarith
  have hu : a + d = 1 ∨ a + d = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hb with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact Or.inl h2
    · exact Or.inr h2
  have hc0 : c = 0 := by
    rcases mul_eq_zero.mp hc with h0 | h0
    · exact h0
    · rcases hu with h1 | h1 <;> omega
  rw [hc0] at e00 e11
  have ha : a * a = 1 := by linarith
  have hd : d * d = 1 := by linarith
  have ha' : a = 1 ∨ a = -1 := Int.eq_one_or_neg_one_of_mul_eq_one' ha |>.imp (fun h => h.1) (fun h => h.1)
  have hd' : d = 1 ∨ d = -1 := Int.eq_one_or_neg_one_of_mul_eq_one' hd |>.imp (fun h => h.1) (fun h => h.1)
  rcases ha' with ha1 | ha1 <;> rcases hd' with hd1 | hd1 <;> rcases hu with hu1 | hu1 <;> omega
