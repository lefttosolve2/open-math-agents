import OMAStatements.S_mo_419092

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_419092.main := by
  classical
  let f : ℚ → ℕ := Encodable.encode
  refine ⟨ℚ,ℕ,inferInstance,inferInstance,inferInstance,inferInstance,f,?_,
    univ,univ_nonempty,isClosed_univ,?_⟩
  · exact fun U _ => (to_countable (f ⁻¹' U)).isGδ_compl
  · intro x _ hx
    have hc : ContinuousAt f x := hx.continuousAt (by simp)
    have h : ∀ᶠ y in 𝓝 x, f y = f x :=
      hc ((isOpen_discrete ({f x} : Set ℕ)).mem_nhds (mem_singleton _))
    have h' : ∀ᶠ y in 𝓝[≠] x, f y = f x := h.filter_mono nhdsWithin_le_nhds
    obtain ⟨y,hy,hy'⟩ := (h'.and (self_mem_nhdsWithin (a := x) (s := {x}ᶜ))).exists
    exact hy' (Encodable.encode_injective hy)
