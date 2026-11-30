import OMAStatements.S_mo_334129

open OMA.S_mo_334129

theorem OMA.solution : type_of% @OMA.S_mo_334129.main := by
  intro Γ A B R hR
  let sectionGraph (γ : Γ) : Set (A × B) := {q | ((γ, q.1), q.2) ∈ R}
  have hgraph : IsFunctionGraph (abstraction R) := by
    intro γ
    exact ⟨sectionGraph γ, rfl, fun _ h => h⟩
  have happ (γ : Γ) (G : Set (A × B)) (h : (γ, G) ∈ abstraction R) :
      IsFunctionGraph G ∧ ∀ a, application G a = application R (γ, a) := by
    change G = sectionGraph γ at h
    subst G
    exact ⟨fun a => hR (γ, a), fun _ => rfl⟩
  refine ⟨hgraph, happ, abstraction R, ⟨hgraph, fun γ G h => (happ γ G h).2⟩, ?_⟩
  intro S ⟨hS, hβ⟩
  ext ⟨γ, G⟩
  constructor
  · intro h
    change G = sectionGraph γ
    ext ⟨a, b⟩
    exact Set.ext_iff.mp (hβ γ G h a) b
  · intro h
    obtain ⟨G', hG', _⟩ := hS γ
    have h' : G' = sectionGraph γ := by
      ext ⟨a, b⟩
      exact Set.ext_iff.mp (hβ γ G' hG' a) b
    change G = sectionGraph γ at h
    exact (h'.trans h.symm) ▸ hG'
