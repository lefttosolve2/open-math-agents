import OMAStatements.S_mo_5934

open OMA.S_mo_5934

private lemma mo5934_subset_stab_iff_subset_invForms {n : ℕ}
    (S : Set (LinAut n)) (F : Set (Form n)) :
    S ⊆ (stab F : Set (LinAut n)) ↔ F ⊆ invForms S := by
  constructor
  · intro h f hf g hg
    exact h hg f hf
  · intro h g hg f hf
    exact h hf g hg

private lemma mo5934_invForms_closure {n : ℕ} (S : Set (LinAut n)) :
    invForms (Subgroup.closure S : Set (LinAut n)) = invForms S := by
  ext f
  constructor
  · intro hf g hg
    exact hf g (Subgroup.subset_closure hg)
  · intro hf g hg
    have hsub : S ⊆ (stab ({f} : Set (Form n)) : Set (LinAut n)) := by
      intro g hg
      intro f' hf'
      have hf'eq : f' = f := by simpa using hf'
      rw [hf'eq]
      exact hf g hg
    have hcl : Subgroup.closure S ≤ stab ({f} : Set (Form n)) :=
      (Subgroup.closure_le (stab ({f} : Set (Form n)))).2 hsub
    exact hcl hg f (by simp)

private lemma mo5934_invForms_stab_invForms {n : ℕ} (S : Set (LinAut n)) :
    invForms (stab (invForms S)) = invForms S := by
  ext f
  constructor
  · intro hf g hg
    exact hf g (by
      intro f' hf'
      exact hf' g hg)
  · intro hf g hg
    exact hg f hf

private lemma mo5934_stab_invForms_stab {n : ℕ} (F : Set (Form n)) :
    stab (invForms (stab F)) = stab F := by
  ext g
  constructor
  · intro hg f hf
    have hfE : f ∈ invForms (stab F) := by
      intro h hh
      exact hh f hf
    exact hg f hfE
  · intro hg f hf
    exact hf g hg

theorem OMA.solution : type_of% @OMA.S_mo_5934.main := by
  intro n S F
  constructor
  · exact mo5934_subset_stab_iff_subset_invForms S F
  constructor
  · exact mo5934_invForms_closure S
  constructor
  · constructor
    · exact mo5934_invForms_stab_invForms S
    · intro H hH
      intro g hg f hf
      have hfH : f ∈ invForms H := by
        rw [hH]
        exact hf
      exact hfH g hg
  · constructor
    · exact mo5934_stab_invForms_stab F
    · intro E hE
      intro f hf g hg
      have hgE : g ∈ stab E := by
        rw [hE]
        exact hg
      exact hgE f hf
