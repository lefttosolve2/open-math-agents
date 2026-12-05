import OMAStatements.S_mo_162458
open OMA.S_mo_162458
open MeasureTheory
namespace OMAAux_S_mo_162458
open MeasureTheory
theorem main_aux : ¬ ∃ A B C : Set ℝ,
    Disjoint A B ∧ A = B ∧ Set.Icc (0 : ℝ) 1 ⊆ A ∪ B ∪ C ∧ volume C = 0  := by
  rintro ⟨A, B, C, hd, he, hs, hc⟩
  subst he
  rw [disjoint_self, Set.bot_eq_empty] at hd
  rw [hd, Set.empty_union, Set.empty_union] at hs
  have := measure_mono_null hs hc
  simp at this
end OMAAux_S_mo_162458

theorem OMA.solution : type_of% @OMA.S_mo_162458.main := by exact @OMAAux_S_mo_162458.main_aux
