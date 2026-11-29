import OMAStatements.S_mo_136157

open OMA.S_mo_136157

theorem OMA.solution : type_of% @OMA.S_mo_136157.main := by
  intro H _ _ T
  constructor
  · intro h v hv
    let S := orbitSpan T v
    have hvS : v ∈ S := Submodule.subset_span ⟨0,rfl⟩
    have hp : S ≤ S.comap T.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro x ⟨n,rfl⟩
      apply Submodule.subset_span
      exact ⟨n+1,Function.iterate_succ_apply' _ _ _⟩
    have hclosed : IsClosed (S.topologicalClosure : Set H) := S.isClosed_topologicalClosure
    have hinv : ∀ x ∈ S.topologicalClosure, T x ∈ S.topologicalClosure := by
      have hsub : closure (S : Set H) ⊆ T ⁻¹' (S.topologicalClosure : Set H) :=
        closure_minimal (fun x hx => S.le_topologicalClosure (hp hx)) (hclosed.preimage T.continuous)
      intro x hx
      apply hsub
      change x ∈ (S.topologicalClosure : Set H) at hx
      rwa [Submodule.topologicalClosure_coe] at hx
    rcases h _ hclosed hinv with hb | ht
    · have hvW := S.le_topologicalClosure hvS
      rw [hb,Submodule.mem_bot] at hvW
      exact (hv hvW).elim
    · exact ht
  · intro h P hp hi
    by_cases hb : P = ⊥
    · exact Or.inl hb
    · right
      obtain ⟨v,hvP,hv⟩ := P.ne_bot_iff.mp hb
      have horb (n : ℕ) : (T : H → H)^[n] v ∈ P := by
        induction n with
        | zero => exact hvP
        | succ n ih => rw [Function.iterate_succ_apply']; exact hi _ ih
      have hspan : orbitSpan T v ≤ P := Submodule.span_le.mpr (by
        rintro _ ⟨n,rfl⟩
        exact horb n)
      have hcl : (orbitSpan T v).topologicalClosure ≤ P := by
        intro x hx
        apply closure_minimal hspan hp
        change x ∈ ((orbitSpan T v).topologicalClosure : Set H) at hx
        rwa [Submodule.topologicalClosure_coe] at hx
      rw [h v hv] at hcl
      exact top_unique hcl