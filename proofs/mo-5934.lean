import OMAStatements.S_mo_5934
import Mathlib.Tactic

/-!
# Proof of mo-5934

Proves all four parts of `OMA.S_mo_5934.main` from the Galois connection
`S ⊆ (stab F : Set (LinAut n)) ↔ F ⊆ invForms S` and closure under subgroup operations:
1. Direct unfolding of `stab` and `invForms`.
2. `invForms (Subgroup.closure S) = invForms S` via `Subgroup.closure_le` on `stab {f}`.
3. `stab (invForms S)` is the greatest subgroup with invariant forms `invForms S`.
4. `invForms (stab F)` is the greatest set of forms with stabilizer `stab F`.
-/

namespace OMA.Proof.mo_5934

open OMA.S_mo_5934

end OMA.Proof.mo_5934

open OMA.S_mo_5934 in
theorem OMA.solution : type_of% @OMA.S_mo_5934.main := by
  intro n S F
  have hgc : ∀ (T : Set (LinAut n)) (E : Set (Form n)),
      (T ⊆ (stab E : Set (LinAut n)) ↔ E ⊆ invForms T) := by
    intro T E
    constructor
    · intro h f hf g hg
      exact h hg f hf
    · intro h g hg f hf
      exact h hf g hg
  refine ⟨hgc S F, ?_, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · intro f hf g hg
      exact hf g (Subgroup.subset_closure hg)
    · intro f hf g hg
      have hsub : S ⊆ (stab {f} : Set (LinAut n)) := by
        intro s hs k hk
        rw [Set.mem_singleton_iff] at hk
        subst hk
        exact hf s hs
      have hle : Subgroup.closure S ≤ stab {f} := (Subgroup.closure_le _).mpr hsub
      exact hle hg f rfl
  · refine ⟨?_, ?_⟩
    · apply Set.Subset.antisymm
      · intro f hf g hg
        exact hf g ((hgc S (invForms S)).mpr (Set.Subset.refl _) hg)
      · exact (hgc (stab (invForms S) : Set (LinAut n)) (invForms S)).mp (Set.Subset.refl _)
    · intro H hH
      change (H : Set (LinAut n)) ⊆ (stab (invForms S) : Set (LinAut n))
      rw [hgc, ← hH]
  · refine ⟨?_, ?_⟩
    · apply le_antisymm
      · intro g hg f hf
        exact hg f (fun k hk => hk f hf)
      · intro g hg f hf
        exact hf g hg
    · intro E hE
      have hsub : E ⊆ invForms (stab E : Set (LinAut n)) :=
        (hgc (stab E : Set (LinAut n)) E).mp (Set.Subset.refl _)
      rw [hE] at hsub
      exact hsub
