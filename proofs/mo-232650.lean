import OMAStatements.S_mo_232650
import Mathlib

open Set OMA.S_mo_232650
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_232650.main := by
  have hsingle : Dense ({(0 : ℂ)}ᶜ : Set ℂ) := dense_compl_singleton _
  have hS : Dense S := by
    refine (hsingle.prod dense_univ).mono ?_
    intro x hx
    exact Or.inl hx.1
  have h0 : ((0,0) : ℂ × ℂ) ∈ S := Or.inr rfl
  have hbad (U : Set (ℂ × ℂ)) (ho : IsOpen U) (hU : ((0,0) : ℂ × ℂ) ∈ U)
      (hs : U ⊆ S) : False := by
    let i : ℂ → ℂ × ℂ := fun y => (0, y)
    have hci : Continuous i := continuous_const.prodMk continuous_id
    obtain ⟨y, hy0, hy⟩ := hsingle.exists_mem_open (ho.preimage hci) ⟨0, hU⟩
    exact hy0 (show y ∈ ({0} : Set ℂ) from (hs hy).resolve_left (not_not_intro rfl))
  constructor
  · intro h
    have ho : IsOpen (coborder S) := h.isOpen_coborder
    rw [coborder_eq_union_closure_compl, hS.closure_eq, compl_univ, union_empty] at ho
    exact hbad S ho h0 Subset.rfl
  · intro h
    let p : S := ⟨(0,0), h0⟩
    obtain ⟨K, hK, hp⟩ := exists_compact_mem_nhds p
    let I : Set (ℂ × ℂ) := Subtype.val '' K
    have hclosed : IsClosed I := (hK.image continuous_subtype_val).isClosed
    have hI : I ⊆ S := fun _ ⟨x, _, hx⟩ => hx ▸ x.property
    have hN : I ∈ 𝓝[S] ((0,0) : ℂ × ℂ) := mem_nhds_subtype_iff_nhdsWithin.mp hp
    obtain ⟨U, hU, hUI⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hN
    obtain ⟨V, hVU, hoV, hV0⟩ := mem_nhds_iff.mp hU
    have hVI : V ∩ S ⊆ I := fun _ hx => hUI ⟨hVU hx.1, hx.2⟩
    exact hbad V hoV hV0 ((hS.open_subset_closure_inter hoV).trans ((closure_minimal hVI hclosed).trans hI))
