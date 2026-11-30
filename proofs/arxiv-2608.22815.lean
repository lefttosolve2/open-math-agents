import OMAStatements.S_arxiv_2608_22815
import Mathlib

/-!
# arxiv-2608.22815: spans after subtracting components in a subspace

AI-assisted (Claude). Credit @timlantin.

Source: https://arxiv.org/abs/2608.22815, Proposition 2 (Soobin Choi, Salar Fattahi,
Shaoning Han, Andrés Gómez, Leonardo Lozano).

Proof. Both inclusions are checked on generators. `f i = (f i - p i) + p i` lies in
`L ⊔ span (range (f - p))` since `p i ∈ L`; and `f i - p i` lies in `L ⊔ span (range f)`
for the same reason.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_22815.main := by
  intro V I _ _ L f p hp
  apply le_antisymm
  · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    have h1 : f i - p i ∈ L ⊔ Submodule.span ℝ (Set.range fun i => f i - p i) :=
      Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
    have h2 : p i ∈ L ⊔ Submodule.span ℝ (Set.range fun i => f i - p i) :=
      Submodule.mem_sup_left (hp i)
    have h3 := add_mem h1 h2
    rw [sub_add_cancel] at h3
    exact h3
  · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    have h1 : f i ∈ L ⊔ Submodule.span ℝ (Set.range f) :=
      Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
    have h2 : p i ∈ L ⊔ Submodule.span ℝ (Set.range f) :=
      Submodule.mem_sup_left (hp i)
    exact sub_mem h1 h2
