import OMAStatements.S_mo_92751

open OMA.S_mo_92751

theorem OMA.solution : type_of% @OMA.S_mo_92751.main := by
  intro K _ _ n k P hP
  let V := Fin n → K
  let G := V ≃ₗ[K] V
  have horb : MulAction.orbit G P = {Q : Submodule K V | Module.finrank K Q = k} := by
    ext Q
    simp only [MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, rfl⟩
      have heq : (g • P) = P.map g.toLinearMap := rfl
      rw [heq, ← hP]
      exact (g.submoduleMap P).symm.finrank_eq
    · intro hQ
      change Module.finrank K Q = k at hQ
      obtain ⟨P', hP'⟩ := Submodule.exists_isCompl P
      obtain ⟨Q', hQ'⟩ := Submodule.exists_isCompl Q
      have hfin_eq : Module.finrank K P' = Module.finrank K Q' := by
        have h1 := Submodule.finrank_add_eq_of_isCompl hP'
        have h2 := Submodule.finrank_add_eq_of_isCompl hQ'
        rw [hP] at h1
        rw [hQ] at h2
        omega
      let e1 : P ≃ₗ[K] Q := LinearEquiv.ofFinrankEq P Q (hP.trans hQ.symm)
      let e2 : P' ≃ₗ[K] Q' := LinearEquiv.ofFinrankEq P' Q' hfin_eq
      let eP : (P × P') ≃ₗ[K] V := Submodule.prodEquivOfIsCompl P P' hP'
      let eQ : (Q × Q') ≃ₗ[K] V := Submodule.prodEquivOfIsCompl Q Q' hQ'
      have heP_app : ∀ (a : P) (b : P'), eP (a, b) = (a : V) + (b : V) := fun _ _ => rfl
      have heQ_app : ∀ (a : Q) (b : Q'), eQ (a, b) = (a : V) + (b : V) := fun _ _ => rfl
      let g : G := eP.symm.trans ((e1.prodCongr e2).trans eQ)
      refine ⟨g, ?_⟩
      change P.map g.toLinearMap = Q
      ext y
      simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx_eq : eP.symm x = (⟨x, hx⟩, 0) := by
          apply eP.injective
          rw [eP.apply_symm_apply, heP_app]
          simp
        simp only [g, LinearEquiv.trans_apply, hx_eq, LinearEquiv.prodCongr_apply,
          map_zero, heQ_app, ZeroMemClass.coe_zero, add_zero]
        exact (e1 ⟨x, hx⟩).2
      · intro hy
        refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
        have hx_eq : eP.symm (e1.symm ⟨y, hy⟩).1 = (e1.symm ⟨y, hy⟩, 0) := by
          apply eP.injective
          rw [eP.apply_symm_apply, heP_app]
          simp
        simp only [g, LinearEquiv.trans_apply, hx_eq, LinearEquiv.prodCongr_apply,
          LinearEquiv.apply_symm_apply, map_zero, heQ_app, ZeroMemClass.coe_zero, add_zero]
  let eq1 : {Q : Submodule K V // Module.finrank K Q = k} ≃ MulAction.orbit G P :=
    Equiv.subtypeEquivRight fun Q => by
      have := congrArg (Q ∈ ·) horb.symm
      simpa using this
  exact ⟨eq1.trans (MulAction.orbitEquivQuotientStabilizer G P)⟩
