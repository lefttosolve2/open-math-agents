import OMAStatements.S_mo_280601
open OMA.S_mo_280601
namespace OMAAux_S_mo_280601

theorem main_aux : ∀ s : ℝ, 0 < s → s^2=3 →
  (∀ i, ∑ k, p s i k * p s i k = 1) ∧
  (∀ i j, i ≠ j → ∑ k, p s i k * p s j k = -(1:ℝ)/3)  := by
  intro s hs h
  have s0 : s ≠ 0 := hs.ne'
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b⟩
    cases a <;> cases b <;> simp [p, Fin.sum_univ_three] <;> field_simp <;> rw [h] <;> norm_num
  · rintro ⟨a, b⟩ ⟨c, d⟩ hne
    cases a <;> cases b <;> cases c <;> cases d <;>
      first
      | exact absurd rfl hne
      | (simp [p, Fin.sum_univ_three]
         field_simp
         rw [h]
         norm_num)
end OMAAux_S_mo_280601

theorem OMA.solution : type_of% @OMA.S_mo_280601.main := by exact @OMAAux_S_mo_280601.main_aux
