import OMAStatements.S_mo_218665
open OMA.S_mo_218665
open Matrix
namespace OMAAux_S_mo_218665

theorem main_aux : ∀ a b : ℝ, 0 < a → 0 < b →
    (L a b * L a b) 0 2 = a * b ∧ 0 < (L a b * L a b) 0 2 ∧
    (∀ i : Fin 3, ∑ j : Fin 3, L a b i j = 0)  := by
  intro a b ha hb
  have e : (L a b * L a b) 0 2 = a * b := by
    simp [L, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨e, by rw [e]; exact mul_pos ha hb, ?_⟩
  intro i
  fin_cases i <;> simp [L, Fin.sum_univ_three] <;> ring
end OMAAux_S_mo_218665

theorem OMA.solution : type_of% @OMA.S_mo_218665.main := by exact @OMAAux_S_mo_218665.main_aux
