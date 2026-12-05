import OMAStatements.S_mo_219223

namespace OMA.P_mo_219223
open OMA.S_mo_219223

theorem solution : ∀ ε : ℝ, 0 < ε → config ε ⊂ config 0 := by
  intro ε hε
  refine ⟨fun x hx i j hij => lt_trans hε (hx i j hij), ?_⟩
  intro hsub
  let x : Fin 2 → ℝ := ![0, ε / 2]
  have hx0 : x ∈ config 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [x]
      exact ne_of_gt hε
    · simp [x]
      exact ne_of_gt hε
    · exact absurd rfl hij
  have hxε := hsub hx0 0 1 (by decide)
  simp [x] at hxε
  rw [abs_of_pos hε] at hxε
  linarith

end OMA.P_mo_219223

theorem OMA.solution : type_of% @OMA.S_mo_219223.main := OMA.P_mo_219223.solution
