import OMAStatements.S_mo_460641
import Mathlib

open CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_460641.main := by
  intro X Y f _ _ η hη _hf
  have hU : (closure (f ⁻¹' ({η} : Set Y)))ᶜ = (∅ : Set X) := by
    rw [Set.compl_empty_iff, Set.eq_univ_iff_forall]
    intro x
    have h1 : η ⤳ f x := by
      rw [specializes_iff_mem_closure, hη.def]
      exact Set.mem_univ _
    obtain ⟨x', hx', hfx'⟩ := Flat.generalizingMap f h1
    have h2 : x ∈ closure ({x'} : Set X) := specializes_iff_mem_closure.mp hx'
    refine closure_mono ?_ h2
    rintro _ rfl
    exact hfx'
  intro U
  refine ⟨isClosed_closure.isOpen_compl, ?_⟩
  intro hd
  have hU' : U = ∅ := hU
  rw [hU', Set.image_empty] at hd
  have := hd η
  simp at this
