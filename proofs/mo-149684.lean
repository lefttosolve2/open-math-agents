import OMAStatements.S_mo_149684
import Mathlib

open scoped Matroid

theorem key_149684 {α : Type*} (N : Matroid α) (C : Set α) (hne : C.Nonempty) (hC : C ⊆ N.E) :
    (N.IsCircuit C ∧ N.Spanning C) ↔ ∀ e ∈ C, N.IsBase (C \ {e}) := by
  constructor
  · rintro ⟨hcirc, hspan⟩ e he
    have hind : N.Indep (C \ {e}) :=
      (Matroid.isCircuit_iff_forall_ssubset.mp hcirc).2
        (Set.diff_singleton_ssubset.mpr he)
    apply hind.isBase_of_spanning
    refine ⟨?_, Set.diff_subset.trans hC⟩
    rw [hcirc.closure_sdiff_singleton_eq e]
    exact hspan.closure_eq
  · intro h
    obtain ⟨e0, he0⟩ := hne
    have hB := h e0 he0
    refine ⟨Matroid.isCircuit_iff_forall_ssubset.mpr ⟨?_, ?_⟩, hB.spanning.superset Set.diff_subset hC⟩
    · exact hB.dep_of_ssubset (Set.diff_singleton_ssubset.mpr he0) hC
    · intro I hI
      obtain ⟨e, heC, heI⟩ := Set.exists_of_ssubset hI
      exact (h e heC).indep.subset (fun x hx => ⟨hI.subset hx, fun hxe => heI (hxe ▸ hx)⟩)

theorem compl_149684 {α : Type*} (E C : Set α) (e : α) (he : e ∈ C) (hC : C ⊆ E) :
    E \ (C \ {e}) = insert e (E \ C) := by
  ext x
  simp only [Set.mem_diff, Set.mem_singleton_iff, Set.mem_insert_iff, not_and, not_not]
  constructor
  · rintro ⟨hxE, hx⟩
    by_cases hxC : x ∈ C
    · left
      exact hx hxC
    · right
      exact ⟨hxE, hxC⟩
  · rintro (rfl | ⟨hxE, hxC⟩)
    · exact ⟨hC he, fun _ => rfl⟩
    · exact ⟨hxE, fun h => absurd h hxC⟩

theorem OMA.solution : type_of% @OMA.S_mo_149684.main := by
  intro α M
  constructor
  · rintro ⟨C, h1, h2, h3, h4⟩
    have hC : C ⊆ M.E := h1.subset_ground
    have hne : C.Nonempty := h1.nonempty
    refine ⟨C, hne, hC, fun e he => ⟨(key_149684 M C hne hC).mp ⟨h1, h2⟩ e he, ?_⟩⟩
    have hd := (key_149684 M✶ C hne hC).mp ⟨h3, h4⟩ e he
    rw [Matroid.dual_isBase_iff'] at hd
    rw [← compl_149684 M.E C e he hC]
    exact hd.1
  · rintro ⟨C, hne, hC, h⟩
    refine ⟨C, ?_⟩
    have hM := (key_149684 M C hne hC).mpr (fun e he => (h e he).1)
    have hD := (key_149684 M✶ C hne hC).mpr (fun e he => by
      rw [Matroid.dual_isBase_iff']
      refine ⟨?_, Set.diff_subset.trans hC⟩
      rw [compl_149684 M.E C e he hC]
      exact (h e he).2)
    exact ⟨hM.1, hM.2, hD.1, hD.2⟩
