import OMAStatements.S_mo_92751

-- Problem: Finite Field Grassmannians as Homogeneous Spaces
-- Upstream: formal-conjectures statements/mo-92751.lean:0 (declaration OMA.S_mo_92751.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_92751.main := by
  intro K _ _ n k P hP
  have hsmul : ∀ (g : (Fin n → K) ≃ₗ[K] (Fin n → K)) (S : Submodule K (Fin n → K)),
      g • S = S.map g.toLinearMap := by
    intro g S
    rfl
  have horb : ∀ Q : Submodule K (Fin n → K),
      Module.finrank K Q = k ↔
        Q ∈ MulAction.orbit ((Fin n → K) ≃ₗ[K] (Fin n → K)) P := by
    intro Q
    rw [MulAction.mem_orbit_iff]
    constructor
    · intro hQ
      obtain ⟨P', hP'⟩ := Submodule.exists_isCompl P
      obtain ⟨Q', hQ'⟩ := Submodule.exists_isCompl Q
      have hfinP := Submodule.finrank_add_eq_of_isCompl hP'
      have hfinQ := Submodule.finrank_add_eq_of_isCompl hQ'
      have hPQ' : Module.finrank K P' = Module.finrank K Q' := by
        rw [hP] at hfinP
        rw [hQ] at hfinQ
        omega
      let e1 : P ≃ₗ[K] Q := LinearEquiv.ofFinrankEq P Q (hP.trans hQ.symm)
      let e2 : P' ≃ₗ[K] Q' := LinearEquiv.ofFinrankEq P' Q' hPQ'
      let g : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
        (P.prodEquivOfIsCompl P' hP').symm.trans
          ((e1.prodCongr e2).trans (Q.prodEquivOfIsCompl Q' hQ'))
      have hgP : ∀ y : P, g (y : Fin n → K) = (e1 y : Fin n → K) := by
        intro y
        change (Q.prodEquivOfIsCompl Q' hQ')
          ((e1.prodCongr e2) ((P.prodEquivOfIsCompl P' hP').symm y)) = (e1 y : Fin n → K)
        rw [P.prodEquivOfIsCompl_symm_apply_left P' hP' y]
        change (Q.prodEquivOfIsCompl Q' hQ') (e1 y, e2 0) = (e1 y : Fin n → K)
        rw [map_zero, ← Q.prodEquivOfIsCompl_symm_apply_left Q' hQ' (e1 y),
          LinearEquiv.apply_symm_apply]
      refine ⟨g, ?_⟩
      rw [hsmul]
      ext x
      simp only [Submodule.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        change g (⟨y, hy⟩ : P) ∈ Q
        rw [hgP ⟨y, hy⟩]
        exact (e1 ⟨y, hy⟩).2
      · intro hx
        refine ⟨(e1.symm ⟨x, hx⟩ : Fin n → K), (e1.symm ⟨x, hx⟩).2, ?_⟩
        change g (e1.symm ⟨x, hx⟩ : P) = x
        rw [hgP (e1.symm ⟨x, hx⟩), LinearEquiv.apply_symm_apply]
    · rintro ⟨g, rfl⟩
      rw [hsmul, LinearEquiv.finrank_map_eq, hP]
  exact ⟨(Equiv.subtypeEquivRight horb).trans
    (MulAction.orbitEquivQuotientStabilizer ((Fin n → K) ≃ₗ[K] (Fin n → K)) P)⟩
