import OMAStatements.S_mo_334129

open OMA.S_mo_334129

namespace OMA.P_mo_334129

theorem sec_eq {Γ A B : Type*} (R : Set ((Γ × A) × B)) (γ : Γ) (G : Set (A × B))
    (h : ∀ a, application G a = application R (γ, a)) :
    G = {q | ((γ, q.1), q.2) ∈ R} := by
  ext ⟨a, b⟩
  have h2 : b ∈ application G a ↔ b ∈ application R (γ, a) := by rw [h a]
  exact h2

end OMA.P_mo_334129

theorem OMA.solution : type_of% @OMA.S_mo_334129.main := by
  intro Γ A B R hR
  have h1 : IsFunctionGraph (abstraction R) := by
    intro γ
    exact ⟨{q | ((γ, q.1), q.2) ∈ R}, rfl, fun G hG => hG⟩
  have h2 : ∀ γ G, (γ, G) ∈ abstraction R → IsFunctionGraph G ∧
      ∀ a, application G a = application R (γ, a) := by
    intro γ G hG
    have hG' : G = {q | ((γ, q.1), q.2) ∈ R} := hG
    subst hG'
    exact ⟨fun a => hR (γ, a), fun a => rfl⟩
  refine ⟨h1, h2, abstraction R, ⟨h1, fun γ G hG => (h2 γ G hG).2⟩, ?_⟩
  rintro S ⟨hS, hS2⟩
  ext ⟨γ, G⟩
  constructor
  · intro h
    exact OMA.P_mo_334129.sec_eq R γ G (hS2 γ G h)
  · intro h
    obtain ⟨G', hG', -⟩ := hS γ
    have e1 := OMA.P_mo_334129.sec_eq R γ G' (hS2 γ G' hG')
    have e2 : G = {q | ((γ, q.1), q.2) ∈ R} := h
    rw [e2, ← e1]; exact hG'
