import OMAStatements.S_mo_322598

open OMA.S_mo_322598

theorem OMA.solution : type_of% @OMA.S_mo_322598.main := by
  intro P instFintype instPartialOrder instDecidableRel
  classical
  let f : P → Finset P := fun x => Finset.univ.filter (fun a => a ≤ x)
  refine ⟨f, ?_⟩
  intro x y
  constructor
  · intro h
    have hx : x ∈ f x := by
      simp [f]
    have hxy : x ∈ f y := h hx
    simpa [f] using hxy
  · intro hxy a ha
    have hax : a ≤ x := by
      simpa [f] using ha
    have hay : a ≤ y := le_trans hax hxy
    simpa [f] using hay
