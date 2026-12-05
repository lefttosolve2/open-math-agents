import OMAStatements.S_mo_280601
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280601.main := by
  intro s hs hsq
  have hn : s ≠ 0 := ne_of_gt hs
  constructor
  · intro i
    rcases i with ⟨b, c⟩
    cases b <;> cases c <;>
      simp [OMA.S_mo_280601.p, Fin.sum_univ_succ]
      <;> field_simp [hn]
      <;> nlinarith
  · intro i j hij
    rcases i with ⟨b, c⟩
    rcases j with ⟨d, e⟩
    cases b <;> cases c <;> cases d <;> cases e <;>
      simp_all [OMA.S_mo_280601.p, Fin.sum_univ_succ]
      <;> field_simp [hn]
      <;> nlinarith
