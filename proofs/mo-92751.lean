import OMAStatements.S_mo_92751

open OMA.S_mo_92751

private theorem exists_map_eq (K : Type*) (V : Type*) [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (P Q : Submodule K V)
    (h : Module.finrank K P = Module.finrank K Q) :
    ∃ g : V ≃ₗ[K] V, P.map g.toLinearMap = Q := by
  obtain ⟨P', hP⟩ := P.exists_isCompl
  obtain ⟨Q', hQ⟩ := Q.exists_isCompl
  have h' : Module.finrank K P' = Module.finrank K Q' := by
    have a := Submodule.finrank_add_eq_of_isCompl hP
    have b := Submodule.finrank_add_eq_of_isCompl hQ
    omega
  let e := LinearEquiv.ofFinrankEq P Q h
  let e' := LinearEquiv.ofFinrankEq P' Q' h'
  let g := (Submodule.prodEquivOfIsCompl P P' hP).symm.trans
    ((e.prodCongr e').trans (Submodule.prodEquivOfIsCompl Q Q' hQ))
  have hg (x : P) : g (x : V) = (e x : V) := by
    simp [g]
  refine ⟨g, ?_⟩
  ext x
  change (∃ y ∈ P, g y = x) ↔ x ∈ Q
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [hg ⟨y, hy⟩]
    exact (e ⟨y, hy⟩).property
  · intro hx
    let y := e.symm ⟨x, hx⟩
    exact ⟨y, y.property, (hg y).trans (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩))⟩

theorem OMA.solution : type_of% @OMA.S_mo_92751.main := by
  intro K _ _ n k P hP
  let V := Fin n → K
  let G := V ≃ₗ[K] V
  have horbit : MulAction.orbit G P = {Q : Submodule K V | Module.finrank K Q = k} := by
    ext Q
    constructor
    · rintro ⟨g, rfl⟩
      exact ((g.submoduleMap P).finrank_eq.symm.trans hP)
    · intro hQ
      exact exists_map_eq K V P Q (hP.trans hQ.symm)
  exact ⟨(Equiv.setCongr horbit.symm).trans (MulAction.orbitEquivQuotientStabilizer G P)⟩
