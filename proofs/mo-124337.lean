import OMAStatements.S_mo_124337

open OMA.S_mo_124337 in
theorem OMA.solution : type_of% @OMA.S_mo_124337.main := by
  let u : ZMod 2 × ZMod 2 := (0,1)
  let v : ZMod 2 × ZMod 2 := (1,0)
  constructor
  · intro S h
    by_cases hz : (0,0) ∈ S
    · have hs : S ⊆ {(0,0)} := by
        intro x hx
        simp only [Finset.mem_singleton]
        by_contra hne
        simpa using h.2 x hx (0,0) hz hne
      exact (Finset.card_le_card hs).trans (by decide)
    · have hs : S ⊆ {u,v} := by
        rintro ⟨a,b⟩ hab
        have hprod := h.1 _ hab
        fin_cases a <;> fin_cases b <;> first | decide | (exfalso; exact hz hab) | (exfalso; exact (by decide : (1:ZMod 2)*1 ≠ 0) hprod)
      exact (Finset.card_le_card hs).trans (by decide)
  · refine ⟨{u,v}, ?_, by decide⟩
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> decide
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | decide | exact (hxy rfl).elim
