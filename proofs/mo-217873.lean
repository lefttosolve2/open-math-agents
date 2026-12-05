import OMAStatements.S_mo_217873
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_217873.main := by
  classical
  intro X _ _ _ Y hY I r hr hfix hsep hfin
  let F : X → (I → Y) := fun x i => r i x
  have hF : Continuous F := by fun_prop
  have hinj : Function.Injective F := by
    intro x z h
    apply hsep x z
    intro i
    exact congrFun h i
  have hdense : Dense (Set.range F) := by
    rw [dense_iff_inter_open]
    intro U hU hne
    obtain ⟨y, hy⟩ := hne
    rcases isOpen_pi_iff.mp hU y hy with ⟨s, u, hu, hsub⟩
    obtain ⟨z, hz⟩ := hfin s y
    have hzU : F z ∈ U := by
      apply hsub
      intro i hi
      dsimp [F]
      rw [hz i hi]
      exact (hu i hi).2
    exact ⟨F z, hzU, ⟨z, rfl⟩⟩
  have hsurj : Function.Surjective F := by
    intro y
    have hclosed : IsClosed (Set.range F) := hF.isClosedMap.isClosed_range
    have hy : y ∈ closure (Set.range F) := hdense y
    exact hclosed.closure_subset hy
  let e : X ≃ (I → Y) := Equiv.ofBijective F ⟨hinj, hsurj⟩
  have he : Continuous e := hF
  have heinv : Continuous e.symm := by
    rw [continuous_iff_isClosed]
    intro s hs
    have himage : e '' s = e.symm ⁻¹' s := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
      · intro hy
        exact ⟨e.symm y, hy, by simp⟩
    rw [← himage]
    exact hF.isClosedMap s hs
  exact ⟨Homeomorph.mk e he heinv⟩
