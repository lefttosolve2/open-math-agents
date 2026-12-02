import OMAStatements.S_mo_225648

namespace OMA.X_mo_225648

open OMA.S_mo_225648 Finset

theorem result : type_of% @OMA.S_mo_225648.main := by
  let k (i : Fin 2) (j : Fin 3) : ℝ := if i.val=0 then (if j.val=2 then 0 else 1/2) else if j.val=2 then 1 else 0
  let ν (j : Fin 3) : ℝ := if j.val=1 then 0 else 1/2
  refine ⟨k,ν,?_,?_,?_,?_⟩
  · intro x
    fin_cases x <;> constructor
    all_goals first
      | intro i; fin_cases i <;> norm_num [k]
      | simp only [k,Fin.sum_univ_three]; norm_num
  · constructor
    · intro i
      fin_cases i <;> norm_num [ν]
    · simp only [ν,Fin.sum_univ_three]; norm_num
  · have casesE : ∀ E : Finset (Fin 3),
        E = ∅ ∨ E = {0} ∨ E = {1} ∨ E = {2} ∨ E = {0,1} ∨ E = {0,2} ∨
          E = {1,2} ∨ E = univ := by decide
    intro E
    rcases casesE E with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals constructor
    all_goals first
      | refine ⟨0,?_⟩
        solve
        | simp (disch := decide) only [k,ν,Fin.sum_univ_three,sum_empty,sum_insert,sum_singleton]
          norm_num
      | refine ⟨1,?_⟩
        solve
        | simp (disch := decide) only [k,ν,Fin.sum_univ_three,sum_empty,sum_insert,sum_singleton]
          norm_num
  · rintro ⟨μ,_,h⟩
    have h₀ := h 0
    have h₁ := h 1
    norm_num [k,ν,Fin.sum_univ_two,Fin.val_zero,Fin.val_one] at h₀ h₁
    linarith only [h₀,h₁]

end OMA.X_mo_225648

theorem OMA.solution : type_of% @OMA.S_mo_225648.main := OMA.X_mo_225648.result
