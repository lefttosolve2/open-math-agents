import OMAStatements.S_mo_92751
import Mathlib

/-- Any two subspaces of the same dimension are related by a linear automorphism. -/
theorem OMA.trans92751 {K : Type} [Field K] (n : ℕ) (P Q : Submodule K (Fin n → K))
    (h : Module.finrank K P = Module.finrank K Q) :
    ∃ g : (Fin n → K) ≃ₗ[K] (Fin n → K), P.map g.toLinearMap = Q := by
  obtain ⟨P', hP⟩ := exists_isCompl P
  obtain ⟨Q', hQ⟩ := exists_isCompl Q
  have h1 := Submodule.finrank_add_eq_of_isCompl hP
  have h2 := Submodule.finrank_add_eq_of_isCompl hQ
  have h' : Module.finrank K P' = Module.finrank K Q' := by omega
  obtain ⟨e1⟩ : Nonempty (P ≃ₗ[K] Q) := ⟨LinearEquiv.ofFinrankEq P Q h⟩
  obtain ⟨e2⟩ : Nonempty (P' ≃ₗ[K] Q') := ⟨LinearEquiv.ofFinrankEq P' Q' h'⟩
  have hg : ∀ x : P, ((Submodule.prodEquivOfIsCompl P P' hP).symm ≪≫ₗ (e1.prodCongr e2) ≪≫ₗ
      Submodule.prodEquivOfIsCompl Q Q' hQ) (x : Fin n → K) = (e1 x : Fin n → K) := by
    intro x
    simp [Submodule.prodEquivOfIsCompl_symm_apply_left, Submodule.coe_prodEquivOfIsCompl']
  refine ⟨(Submodule.prodEquivOfIsCompl P P' hP).symm ≪≫ₗ (e1.prodCongr e2) ≪≫ₗ
      Submodule.prodEquivOfIsCompl Q Q' hQ, ?_⟩
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have h3 := hg ⟨x, hx⟩
    show ((Submodule.prodEquivOfIsCompl P P' hP).symm ≪≫ₗ (e1.prodCongr e2) ≪≫ₗ
      Submodule.prodEquivOfIsCompl Q Q' hQ) x ∈ Q
    have h4 : ((Submodule.prodEquivOfIsCompl P P' hP).symm ≪≫ₗ (e1.prodCongr e2) ≪≫ₗ
      Submodule.prodEquivOfIsCompl Q Q' hQ) x = (e1 ⟨x, hx⟩ : Fin n → K) := h3
    rw [h4]
    exact (e1 ⟨x, hx⟩).2
  · intro y hy
    refine ⟨(e1.symm ⟨y, hy⟩ : Fin n → K), (e1.symm ⟨y, hy⟩).2, ?_⟩
    show ((Submodule.prodEquivOfIsCompl P P' hP).symm ≪≫ₗ (e1.prodCongr e2) ≪≫ₗ
      Submodule.prodEquivOfIsCompl Q Q' hQ) (e1.symm ⟨y, hy⟩ : Fin n → K) = y
    rw [hg, LinearEquiv.apply_symm_apply]

theorem OMA.solution : type_of% @OMA.S_mo_92751.main := by
  intro K _ _ n k P hP
  have horb : ∀ Q : Submodule K (Fin n → K), Module.finrank K Q = k ↔
      Q ∈ MulAction.orbit ((Fin n → K) ≃ₗ[K] (Fin n → K)) P := by
    intro Q
    constructor
    · intro hQ
      obtain ⟨g, hg⟩ := OMA.trans92751 n P Q (hP.trans hQ.symm)
      exact ⟨g, hg⟩
    · rintro ⟨g, rfl⟩
      show Module.finrank K (P.map g.toLinearMap) = k
      rw [LinearEquiv.finrank_map_eq]
      exact hP
  exact ⟨(Equiv.subtypeEquivRight horb).trans (MulAction.orbitEquivQuotientStabilizer _ P)⟩
