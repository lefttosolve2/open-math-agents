import OMAStatements.S_mo_334129
import Mathlib

open OMA.S_mo_334129

theorem OMA.solution : type_of% @OMA.S_mo_334129.main := by
  intro Γ A B R hR
  have key : ∀ γ G, (γ, G) ∈ abstraction R ↔ G = {q | ((γ, q.1), q.2) ∈ R} := fun _ _ => Iff.rfl
  have hF : IsFunctionGraph (abstraction R) := fun γ => ⟨{q | ((γ, q.1), q.2) ∈ R}, (key _ _).2 rfl, fun G hG => (key _ _).1 hG⟩
  have hP : ∀ γ G, (γ, G) ∈ abstraction R → IsFunctionGraph G ∧
      ∀ a, application G a = application R (γ, a) := by
    intro γ G hG
    rw [key] at hG
    subst hG
    exact ⟨fun a => hR (γ, a), fun a => rfl⟩
  refine ⟨hF, hP, ⟨abstraction R, ⟨hF, fun γ G h => (hP γ G h).2⟩, ?_⟩⟩
  rintro S ⟨hS, hSp⟩
  ext ⟨γ, G⟩
  constructor
  · intro h
    rw [key]
    ext ⟨a, b⟩
    exact (Set.ext_iff.1 (hSp γ G h a) b)
  · intro h
    rw [key] at h
    obtain ⟨G', hG', -⟩ := hS γ
    have hG'eq : G' = G := by
      rw [h]; ext ⟨a, b⟩
      exact (Set.ext_iff.1 (hSp γ G' hG' a) b)
    rwa [← hG'eq]
