import OMAStatements.S_mo_149684
import Mathlib

namespace W296A
open Set

theorem key {α : Type*} (N : Matroid α) (C : Set α) :
    (N.IsCircuit C ∧ N.Spanning C) ↔
      (C.Nonempty ∧ C ⊆ N.E ∧ ∀ e ∈ C, N.IsBase (C \ {e})) := by
  constructor
  · rintro ⟨hC, hS⟩
    refine ⟨hC.nonempty, hC.subset_ground, fun e he => ?_⟩
    refine (hC.sdiff_singleton_indep he).isBase_of_spanning ⟨?_, ?_⟩
    · rw [hC.closure_sdiff_singleton_eq e]; exact hS.closure_eq
    · exact sdiff_subset.trans hC.subset_ground
  · rintro ⟨⟨e, he⟩, hCE, h⟩
    refine ⟨Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep.2
      ⟨(h e he).dep_of_ssubset (sdiff_singleton_ssubset.2 he) hCE,
        fun f hf => (h f hf).indep⟩, ?_⟩
    exact (h e he).spanning.superset sdiff_subset hCE

end W296A

open Set in
open scoped Matroid in
theorem OMA.solution : type_of% @OMA.S_mo_149684.main := by
  intro α M
  constructor
  · rintro ⟨C, h1, h2, h3, h4⟩
    obtain ⟨hne, hCE, hb⟩ := (W296A.key M C).1 ⟨h1, h2⟩
    obtain ⟨-, -, hb'⟩ := (W296A.key M✶ C).1 ⟨h3, h4⟩
    refine ⟨C, hne, hCE, fun e he => ⟨hb e he, ?_⟩⟩
    have := (Matroid.dual_isBase_iff'.1 (hb' e he)).1
    have heq : M.E \ (C \ {e}) = insert e (M.E \ C) := by
      ext x
      simp only [mem_sdiff, mem_singleton_iff, mem_insert_iff]
      constructor
      · rintro ⟨hx, hx'⟩
        by_cases hxe : x = e
        · exact Or.inl hxe
        · exact Or.inr ⟨hx, fun hc => hx' ⟨hc, hxe⟩⟩
      · rintro (rfl | ⟨hx, hx'⟩)
        · exact ⟨hCE he, fun h => h.2 rfl⟩
        · exact ⟨hx, fun h => hx' h.1⟩
    rwa [heq] at this
  · rintro ⟨C, hne, hCE, h⟩
    refine ⟨C, ?_⟩
    have A := (W296A.key M C).2 ⟨hne, hCE, fun e he => (h e he).1⟩
    have B := (W296A.key M✶ C).2 ⟨hne, hCE, fun e he => ?_⟩
    · exact ⟨A.1, A.2, B.1, B.2⟩
    refine Matroid.dual_isBase_iff'.2 ⟨?_, sdiff_subset.trans hCE⟩
    have heq : M.E \ (C \ {e}) = insert e (M.E \ C) := by
      ext x
      simp only [mem_sdiff, mem_singleton_iff, mem_insert_iff]
      constructor
      · rintro ⟨hx, hx'⟩
        by_cases hxe : x = e
        · exact Or.inl hxe
        · exact Or.inr ⟨hx, fun hc => hx' ⟨hc, hxe⟩⟩
      · rintro (rfl | ⟨hx, hx'⟩)
        · exact ⟨hCE he, fun h => h.2 rfl⟩
        · exact ⟨hx, fun h => hx' h.1⟩
    rw [heq]; exact (h e he).2
