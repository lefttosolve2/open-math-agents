import OMAStatements.S_mse_1176382
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1176382.main := by
  intro G _ H hH hfin
  obtain ⟨g, hg⟩ : ∃ g, g ∉ H := by
    by_contra h
    push_neg at h
    exact hH (eq_top_iff.mpr fun x _ => h x)
  have hpre : ((fun x => g * x) ⁻¹' ((H : Set G)ᶜ)).Finite :=
    Set.Finite.preimage (fun x _ y _ hxy => mul_left_cancel hxy) hfin
  have hHfin : (H : Set G).Finite := by
    apply hpre.subset
    intro x hx
    simp only [Set.mem_preimage, Set.mem_compl_iff, SetLike.mem_coe] at hx ⊢
    intro hgx
    have := H.mul_mem hgx (H.inv_mem hx)
    simp at this
    exact hg this
  have huniv : (Set.univ : Set G).Finite := by
    have := hHfin.union hfin
    rwa [Set.union_compl_self] at this
  exact Set.finite_univ_iff.mp huniv
