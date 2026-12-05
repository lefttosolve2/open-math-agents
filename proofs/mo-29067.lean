import OMAStatements.S_mo_29067
import Mathlib

/-!
If `f` were injective, every singleton of `X` would be open, as the preimage of a singleton of the
discrete space of natural numbers. But `X` has two distinct points `x < y`, and in a densely
ordered set with the order topology every neighbourhood of `x` contains a point strictly between
`x` and some `u > x`, so the singleton of `x` is not open.
-/

theorem OMA.solution : type_of% @OMA.S_mo_29067.main := by
  intro X _ _ _ _ f hf hsurj hinj
  obtain ⟨a, ha⟩ := hsurj 0
  obtain ⟨b, hb⟩ := hsurj 1
  have hab : a ≠ b := by
    intro h
    rw [h, hb] at ha
    exact one_ne_zero ha
  have key : ∀ x y : X, x < y → False := by
    intro x y hxy
    have hopen : IsOpen (f ⁻¹' {f x}) := (isOpen_discrete ({f x} : Set ℕ)).preimage hf
    have hsing : f ⁻¹' {f x} = {x} := by
      ext z
      constructor
      · intro hz
        exact Set.mem_singleton_iff.mpr (hinj (Set.mem_singleton_iff.mp hz))
      · intro hz
        rw [Set.mem_singleton_iff.mp hz]
        exact Set.mem_singleton (f x)
    rw [hsing] at hopen
    have hmem : ({x} : Set X) ∈ nhds x := hopen.mem_nhds (Set.mem_singleton x)
    obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds hmem ⟨y, hxy⟩
    obtain ⟨z, hxz, hzu⟩ := exists_between hu
    have hz : z ∈ ({x} : Set X) := hsub ⟨hxz.le, hzu⟩
    exact hxz.ne' (Set.mem_singleton_iff.mp hz)
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h
  · exact key b a h
