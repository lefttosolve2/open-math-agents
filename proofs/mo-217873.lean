import OMAStatements.S_mo_217873
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_217873.main := by
  intro X _ _ _ Y hY I r hr _ hinj hfin
  let f : X → (I → Y) := fun x i => r i x
  have hf : Continuous f := continuous_pi hr
  have hfi : Function.Injective f := fun x z h => hinj x z (fun i => congrFun h i)
  have hfs : Function.Surjective f := by
    have hcl : IsClosed (Set.range f) := (isCompact_range hf).isClosed
    intro v
    by_contra hv
    have hv' : v ∈ (Set.range f)ᶜ := hv
    obtain ⟨s, u, hu, hsub⟩ := isOpen_pi_iff.1 hcl.isOpen_compl v hv'
    obtain ⟨x, hx⟩ := hfin s v
    have hmem : f x ∈ (Set.range f)ᶜ := hsub (fun i hi => by
      have h1 := (hu i hi).2
      show r i x ∈ u i
      rw [hx i hi]
      exact h1)
    exact hmem ⟨x, rfl⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi, hfs⟩) hf⟩
