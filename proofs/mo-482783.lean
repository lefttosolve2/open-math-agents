import OMAStatements.S_mo_482783
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_482783.main := by
  intro X
  constructor
  · rintro ⟨f, hf, hU⟩
    refine ⟨⟨f ∅⟩, ?_⟩
    have h3 : f Set.univ = f ∅ := by
      have h0 := hU ∅
      rw [Set.sInter_empty, Set.image_empty] at h0
      exact h0
    have key : ∀ x : X, x = f ∅ := by
      intro x
      by_contra hxa
      have hs : ({x} : Set X) ∩ {f ∅} = ∅ := by
        rw [Set.singleton_inter_eq_empty]
        intro hmem
        exact hxa (Set.mem_singleton_iff.mp hmem)
      have h1 := hU {{x}, {f ∅}}
      rw [Set.sInter_insert, Set.sInter_singleton, Set.image_insert_eq, Set.image_singleton,
        hs, hf x, hf (f ∅)] at h1
      have h2 := hU {{x}, Set.univ}
      rw [Set.sInter_insert, Set.sInter_singleton, Set.inter_univ, Set.image_insert_eq,
        Set.image_singleton, hf x, h3] at h2
      exact hxa (h2.trans h1.symm)
    exact ⟨fun x y => (key x).trans (key y).symm⟩
  · rintro ⟨⟨a⟩, hs⟩
    exact ⟨fun _ => a, fun x => Subsingleton.elim _ _, fun U => rfl⟩
