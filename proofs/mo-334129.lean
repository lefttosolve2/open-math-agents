import OMAStatements.S_mo_334129

-- Problem: mo-334129
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_334129.main := by
  intro Γ A B R hR
  have h1 : OMA.S_mo_334129.IsFunctionGraph (OMA.S_mo_334129.abstraction R) := by
    intro γ
    exact ⟨{q | ((γ, q.1), q.2) ∈ R}, rfl, fun G hG => hG⟩
  have h2 : ∀ γ G, (γ, G) ∈ OMA.S_mo_334129.abstraction R → OMA.S_mo_334129.IsFunctionGraph G ∧
      ∀ a, OMA.S_mo_334129.application G a = OMA.S_mo_334129.application R (γ, a) := by
    intro γ G hG
    have hG' : G = {q | ((γ, q.1), q.2) ∈ R} := hG
    subst hG'
    refine ⟨fun a => ?_, fun a => rfl⟩
    obtain ⟨b, hb, hu⟩ := hR (γ, a)
    exact ⟨b, hb, fun b' hb' => hu b' hb'⟩
  refine ⟨h1, h2, OMA.S_mo_334129.abstraction R, ⟨h1, fun γ G hG => (h2 γ G hG).2⟩, ?_⟩
  rintro S ⟨hS, hS2⟩
  ext ⟨γ, G⟩
  constructor
  · intro h
    show G = {q | ((γ, q.1), q.2) ∈ R}
    ext ⟨a, b⟩
    exact Set.ext_iff.1 (hS2 γ G h a) b
  · intro h
    have h' : G = {q | ((γ, q.1), q.2) ∈ R} := h
    obtain ⟨G', hG', _⟩ := hS γ
    have hGG : G' = G := by
      rw [h']
      ext ⟨a, b⟩
      exact Set.ext_iff.1 (hS2 γ G' hG' a) b
    rw [← hGG]
    exact hG'
