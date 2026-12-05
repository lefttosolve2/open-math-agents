import OMAStatements.S_mo_334129
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_334129.main := by
  intro Γ A B R hR
  have h1 : OMA.S_mo_334129.IsFunctionGraph (OMA.S_mo_334129.abstraction R) := by
    intro γ
    exact ⟨{q : A × B | ((γ, q.1), q.2) ∈ R}, rfl, fun G hG => hG⟩
  have h2 : ∀ γ G, (γ, G) ∈ OMA.S_mo_334129.abstraction R →
      OMA.S_mo_334129.IsFunctionGraph G ∧
      ∀ a, OMA.S_mo_334129.application G a = OMA.S_mo_334129.application R (γ, a) := by
    intro γ G hG
    have hG' : G = {q : A × B | ((γ, q.1), q.2) ∈ R} := hG
    subst hG'
    exact ⟨fun a => hR (γ, a), fun a => rfl⟩
  refine ⟨h1, h2, OMA.S_mo_334129.abstraction R, ⟨h1, fun γ G h => (h2 γ G h).2⟩, ?_⟩
  rintro S ⟨hS1, hS2⟩
  have key : ∀ γ G, (γ, G) ∈ S → G = {q : A × B | ((γ, q.1), q.2) ∈ R} := by
    intro γ G hmem
    ext ⟨a, b⟩
    have h := hS2 γ G hmem a
    rw [Set.ext_iff] at h
    exact h b
  ext ⟨γ, G⟩
  constructor
  · intro h
    exact key γ G h
  · intro h
    have h' : G = {q : A × B | ((γ, q.1), q.2) ∈ R} := h
    obtain ⟨G', hG', -⟩ := hS1 γ
    have hk := key γ G' hG'
    rw [h', ← hk]
    exact hG'
