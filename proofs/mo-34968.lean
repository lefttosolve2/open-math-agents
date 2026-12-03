import OMAStatements.S_mo_34968

namespace D8PackingTwo
lemma whole : (∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E),
    (‖x‖^2+‖y‖^2)/2 ≤ 1 → ‖x-y‖ ≤ 2) ∧
    (∃ x y : ℝ,(‖x‖^2+‖y‖^2)/2 ≤ 1 ∧ ‖x-y‖=2) := by
  constructor
  · intro E _ _ x y h
    have ht : ‖x-y‖ ≤ ‖x‖+‖y‖ := norm_sub_le x y
    have hs : 0 ≤ (‖x‖-‖y‖)^2 := sq_nonneg _
    have hx := norm_nonneg x
    have hy := norm_nonneg y
    have hd := norm_nonneg (x-y)
    nlinarith
  · refine ⟨1,-1,?_⟩
    norm_num
end D8PackingTwo
theorem OMA.solution : type_of% @OMA.S_mo_34968.main := D8PackingTwo.whole
