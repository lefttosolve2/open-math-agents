import OMAStatements.S_mo_334129

open OMA.S_mo_334129

theorem OMA.solution : type_of% @OMA.S_mo_334129.main := by
  intro Γ A B R hR
  let S (γ : Γ) : Set (A×B) := {q | ((γ,q.1),q.2) ∈ R}
  have hG : IsFunctionGraph (abstraction R) := fun γ => ⟨S γ,rfl,fun G h => h⟩
  have hS (γ : Γ) (G : Set (A×B)) (h : (γ,G) ∈ abstraction R) :
      IsFunctionGraph G ∧ ∀ a, application G a = application R (γ,a) := by
    change G=S γ at h
    subst G
    exact ⟨fun a => hR (γ,a),fun _ => rfl⟩
  refine ⟨hG,hS,abstraction R,⟨hG,fun γ G h => (hS γ G h).2⟩,?_⟩
  rintro U ⟨hU,he⟩
  have hsec (γ : Γ) (G : Set (A×B)) (h : (γ,G) ∈ U) : G=S γ := by
    ext ⟨a,b⟩
    exact iff_of_eq (congrArg (fun s : Set B => b ∈ s) (he γ G h a))
  ext ⟨γ,G⟩
  constructor
  · exact hsec γ G
  · intro h
    obtain ⟨H,hH,_⟩ := hU γ
    have h' : G=H := (show G=S γ from h).trans (hsec γ H hH).symm
    exact h' ▸ hH
