import OMAStatements.S_mo_136157

open OMA.S_mo_136157

theorem OMA.solution : type_of% @OMA.S_mo_136157.main := by
  intro H _ _ T
  constructor
  · intro h v hv
    let P : Submodule ℂ H := (orbitSpan T v).topologicalClosure
    have hP_closed : IsClosed (P : Set H) := by
      change IsClosed (closure (orbitSpan T v : Set H))
      exact isClosed_closure
    have hspan_inv : ∀ y ∈ orbitSpan T v, T y ∈ orbitSpan T v := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨n, rfl⟩
        exact Submodule.subset_span ⟨n + 1, by dsimp only; rw [Function.iterate_succ_apply']⟩
      | zero => simp
      | add _ _ _ _ hw1 hw2 =>
        rw [map_add]
        exact Submodule.add_mem _ hw1 hw2
      | smul c _ _ hw1 =>
        rw [map_smul]
        exact Submodule.smul_mem _ c hw1
    have hP_inv : ∀ x ∈ P, T x ∈ P := by
      change ∀ x ∈ closure (orbitSpan T v : Set H), T x ∈ closure (orbitSpan T v : Set H)
      have hsub : (orbitSpan T v : Set H) ⊆ T ⁻¹' closure (orbitSpan T v : Set H) := by
        intro y hy
        exact subset_closure (hspan_inv y hy)
      exact closure_minimal hsub (isClosed_closure.preimage T.continuous)
    rcases h P hP_closed hP_inv with hbot | htop
    · exfalso
      have hv_mem : v ∈ P := by
        change v ∈ closure (orbitSpan T v : Set H)
        exact subset_closure (Submodule.subset_span ⟨0, rfl⟩)
      rw [hbot] at hv_mem
      exact hv hv_mem
    · exact htop
  · intro h P hP_closed hP_inv
    by_cases hbot : P = ⊥
    · exact Or.inl hbot
    · right
      have hex : ∃ v ∈ P, v ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hbot (Submodule.eq_bot_iff P |>.mpr hall)
      rcases hex with ⟨v, hvP, hv0⟩
      have horb_le : orbitSpan T v ≤ P := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨n, rfl⟩
        induction n with
        | zero => exact hvP
        | succ k ih =>
          dsimp only
          rw [Function.iterate_succ_apply']
          exact hP_inv _ ih
      have htop := h v hv0
      have hcl : (orbitSpan T v).topologicalClosure ≤ P := by
        intro x hx
        change x ∈ closure (orbitSpan T v : Set H) at hx
        exact (closure_minimal horb_le hP_closed) hx
      rw [htop] at hcl
      exact top_le_iff.mp hcl
