import OMAStatements.S_mo_334129
import Mathlib

/-!
A pair `(γ, G)` lies in the abstraction exactly when `G` is the section `{q | ((γ, q.1), q.2) ∈ R}`.
So the abstraction is a function graph, each of its values is a function graph with the right
applications, and a set `G` all of whose applications agree with those of `R` at `γ` is that
section; hence any function graph `S` with the application property equals the abstraction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_334129.main := by
  intro Γ A B R hR
  have happ : ∀ (γ : Γ) (G : Set (A × B)), G = {q : A × B | ((γ, q.1), q.2) ∈ R} →
      ∀ a, OMA.S_mo_334129.application G a = OMA.S_mo_334129.application R (γ, a) := by
    intro γ G hG a
    subst hG
    rfl
  have hconv : ∀ (γ : Γ) (G : Set (A × B)),
      (∀ a, OMA.S_mo_334129.application G a = OMA.S_mo_334129.application R (γ, a)) →
      G = {q : A × B | ((γ, q.1), q.2) ∈ R} := by
    intro γ G h
    ext ⟨a, b⟩
    exact Set.ext_iff.mp (h a) b
  have hfun : OMA.S_mo_334129.IsFunctionGraph (OMA.S_mo_334129.abstraction R) := by
    intro γ
    exact ⟨{q : A × B | ((γ, q.1), q.2) ∈ R}, rfl, fun G hG => hG⟩
  refine ⟨hfun, ?_, ?_⟩
  · intro γ G hG
    have hG' : G = {q : A × B | ((γ, q.1), q.2) ∈ R} := hG
    refine ⟨?_, happ γ G hG'⟩
    intro a
    rw [hG']
    exact hR (γ, a)
  · refine ⟨OMA.S_mo_334129.abstraction R, ⟨hfun, fun γ G hG => happ γ G hG⟩, ?_⟩
    rintro S ⟨hS, hprop⟩
    ext ⟨γ, G⟩
    constructor
    · intro h
      exact hconv γ G (hprop γ G h)
    · intro h
      obtain ⟨G', hG', _⟩ := hS γ
      have h1 : G' = {q : A × B | ((γ, q.1), q.2) ∈ R} := hconv γ G' (hprop γ G' hG')
      have h2 : G = G' := by
        rw [h1]
        exact h
      rw [h2]
      exact hG'
