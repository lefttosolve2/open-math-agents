import OMAStatements.S_mo_334129

namespace OMA.P_mo_334129

open OMA.S_mo_334129

theorem solution : type_of% @OMA.S_mo_334129.main := by
  intro Γ A B R hR
  have habs_graph : IsFunctionGraph (abstraction R) := by
    intro γ
    refine ⟨{q : A × B | ((γ, q.1), q.2) ∈ R}, rfl, ?_⟩
    intro G hG
    exact hG
  have habs_prop : ∀ γ G, (γ, G) ∈ abstraction R → IsFunctionGraph G ∧
      ∀ a, application G a = application R (γ, a) := by
    intro γ G hG
    change G = {q : A × B | ((γ, q.1), q.2) ∈ R} at hG
    subst hG
    refine ⟨fun a => hR (γ, a), fun a => rfl⟩
  refine ⟨habs_graph, habs_prop, abstraction R, ⟨habs_graph, fun γ G hG => (habs_prop γ G hG).2⟩, ?_⟩
  rintro S ⟨hS_graph, hS_app⟩
  ext ⟨γ, G⟩
  constructor
  · intro hmem
    change G = {q : A × B | ((γ, q.1), q.2) ∈ R}
    ext ⟨a, b⟩
    have h1 := hS_app γ G hmem a
    change b ∈ application G a ↔ b ∈ application R (γ, a)
    rw [h1]
  · intro hmem
    change G = {q : A × B | ((γ, q.1), q.2) ∈ R} at hmem
    obtain ⟨G', hG'S, _⟩ := hS_graph γ
    have heq : G' = G := by
      rw [hmem]
      ext ⟨a, b⟩
      have h1 := hS_app γ G' hG'S a
      change b ∈ application G' a ↔ b ∈ application R (γ, a)
      rw [h1]
    exact heq ▸ hG'S

end OMA.P_mo_334129

theorem OMA.solution : type_of% @OMA.S_mo_334129.main :=
  OMA.P_mo_334129.solution
